module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kazuhiro Inaba, "Quick Brown Fox in Formal
   Languages", arXiv:1512.08168, https://arxiv.org/abs/1512.08168. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import CslibFrontier.Computability.Complexity.Classes.Space
public import Papers.arxiv_1512_08168.Defs
public import Papers.arxiv_1512_08168.Hardness
public import Papers.arxiv_1512_08168.NFAUnivPSPACE
public import Papers.arxiv_1512_08168.NFAHWordHardness

import CslibFrontier.Computability.Complexity.Reduction
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Data.List.GetD

/-!
# PSPACE-Completeness of NFA Pangram-Cover (Theorem 4.2, NFA Case)

Polynomial-time reduction `NFAUniversality ≤_p NFAPangramCover` (`nfaUnivToCover`) proving
`PSPACEComplete encNFA NFAPangramCover` (`main.tex:290, 301-326`).
-/

public section

namespace Papers.arxiv_1512_08168

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

private theorem dfa_evalRaw_eq (d : DFAInstance) (w : List (Fin d.alphaSize)) :
    d.evalRaw (w.map Fin.val) =
      (w.map Fin.val).foldl (fun s a => d.stepVal s a) (d.start % (d.numStates + 1)) := by
  rw [d.evalRaw_map_val]
  have haux : ∀ (q : Fin (d.numStates + 1)) (u : List (Fin d.alphaSize)),
      (d.toDFA.evalFrom q u).val = (u.map Fin.val).foldl (fun s a => d.stepVal s a) q.val := by
    intro q u
    induction u generalizing q with
    | nil => rfl
    | cons a u ih =>
      rw [DFA.evalFrom_cons, ih, d.toDFA_step]
      rfl
  simpa [DFA.eval, d.toDFA_start] using haux d.toDFA.start w

private theorem nfa_mem_evalFrom_iff {α σ : Type} (M : NFA α σ) (S : Set σ) (w : List α) (q : σ) :
    q ∈ M.evalFrom S w ↔ ∃ s ∈ S, q ∈ M.evalFrom {s} w := by
  rw [NFA.evalFrom_eq_biUnion_singleton]
  simp only [Set.mem_iUnion, exists_prop]

private theorem nfa_mem_evalFrom_cons {α σ : Type} (M : NFA α σ) (q : σ) (a : α) (w : List α)
    (qf : σ) :
    qf ∈ M.evalFrom {q} (a :: w) ↔ ∃ mid ∈ M.step q a, qf ∈ M.evalFrom {mid} w := by
  rw [NFA.evalFrom_cons, nfa_mem_evalFrom_iff]
  simp only [NFA.mem_stepSet, Set.mem_singleton_iff, exists_eq_left]

private theorem nfa_language_congr {N₁ N₂ : NFAInstance} (h : N₁ = N₂)
    (ha : N₁.alphaSize = N₂.alphaSize := congrArg NFAInstance.alphaSize h) :
    N₁.language = ha ▸ N₂.language := by
  subst h; rfl

/-! ### Part 4: `NFAUniversality ≤_p NFAPangramCover` (`main.tex:301-320`) -/

/-- `(a + 2)`-state DFA recognizing `{z : List (Fin a) | List.finRange a <+: z}`. -/
@[expose] def startWithAllDFA (a : ℕ) : DFAInstance where
  alphaSize := a
  numStates := a + 1
  start := 0
  accept := (List.range (a + 2)).map (· == a)
  trans := (List.range (a + 2)).map fun st =>
    (List.range a).map fun c =>
      if decide (st < a) then if c == st then st + 1 else a + 1
      else if st == a then a
      else a + 1

/-- `(startWithAllDFA a).language = {z | List.finRange a <+: z}`. -/
theorem startWithAllDFA_language (a : ℕ) :
    (startWithAllDFA a).language = {z : List (Fin a) | List.finRange a <+: z} := by
  set D := startWithAllDFA a
  have hstep_of : ∀ (st : ℕ) (hst : st < a + 2) (c : Fin a),
      D.stepVal st c.val =
        if st < a then if c.val == st then st + 1 else a + 1
        else if st == a then a
        else a + 1 := by
    intro st hst c
    rw [D.stepVal_eq]
    simp only [D, startWithAllDFA]
    rw [List.getD_eq_getElem _ [] (by simp [hst]), List.getElem_map, List.getElem_range,
      List.getD_eq_getElem _ 0 (by simp [c.isLt]), List.getElem_map, List.getElem_range]
    simp only [decide_eq_true_eq]
    apply Nat.mod_eq_of_lt
    split_ifs <;> omega
  have hfold_acc : ∀ u : List (Fin a),
      (u.map Fin.val).foldl (fun st c => D.stepVal st c) a = a := by
    intro u
    induction u with
    | nil => rfl
    | cons c u ih =>
      rw [List.map_cons, List.foldl_cons, hstep_of a (by omega) c]
      simp [ih]
  have hfold_dead : ∀ u : List (Fin a),
      (u.map Fin.val).foldl (fun st c => D.stepVal st c) (a + 1) = a + 1 := by
    intro u
    induction u with
    | nil => rfl
    | cons c u ih =>
      rw [List.map_cons, List.foldl_cons, hstep_of (a + 1) (by omega) c]
      have hne : (a + 1 == a) = false := beq_false_of_ne (by omega)
      simp [hne, ih]
  have hpref : ∀ (k : ℕ) (hk : k ≤ a) (u : List (Fin a)),
      (u.map Fin.val).foldl (fun st c => D.stepVal st c) k = a ↔
        ((List.finRange a).drop k) <+: u := by
    intro k hk u
    induction u generalizing k with
    | nil =>
      simp only [List.map_nil, List.foldl_nil, List.prefix_nil, List.drop_eq_nil_iff,
        List.length_finRange]
      omega
    | cons c u ih =>
      by_cases hka : k = a
      · subst hka
        rw [List.drop_of_length_le (by simp)]
        simp only [List.nil_prefix, iff_true]
        exact hfold_acc (c :: u)
      · have hlt : k < a := by omega
        have hdrop : (List.finRange a).drop k = ⟨k, hlt⟩ :: (List.finRange a).drop (k + 1) := by
          rw [List.drop_eq_getElem_cons (by simp [hlt])]
          simp
        rw [hdrop, List.cons_prefix_cons, List.map_cons, List.foldl_cons,
          hstep_of k (by omega) c]
        simp only [hlt, ↓reduceIte]
        by_cases hck : c.val = k
        · simp only [hck, beq_self_eq_true, ↓reduceIte]
          rw [ih (k + 1) (by omega)]
          have : (⟨k, hlt⟩ : Fin a) = c := Fin.ext hck.symm
          simp [this]
        · have hne : (c.val == k) = false := beq_false_of_ne hck
          simp only [hne, Bool.false_eq_true, ↓reduceIte, hfold_dead]
          have : (⟨k, hlt⟩ : Fin a) ≠ c := fun h => hck (congrArg Fin.val h).symm
          simp [this]
  ext z
  rw [← DFAInstance.acceptsRaw_eq_true_iff]
  have hev_lt : D.evalRaw (z.map Fin.val) < a + 2 := by
    rw [D.evalRaw_map_val]; exact (D.toDFA.eval z).isLt
  have hacc_iff : ∀ st < a + 2, D.accept.getD st false = true ↔ st = a := by
    intro st hst
    simp only [D, startWithAllDFA]
    rw [List.getD_eq_getElem _ false (by simp [hst]), List.getElem_map, List.getElem_range,
      beq_iff_eq]
  have hst0 : D.start % (D.numStates + 1) = 0 := by simp [D, startWithAllDFA]
  rw [D.acceptsRaw_eq, hacc_iff _ hev_lt, dfa_evalRaw_eq, hst0]
  exact hpref 0 (Nat.zero_le a) z

/-- NFA recognizing `NS_w = {z : List (Fin a) | ¬ (List.finRange a <+: z)}`. -/
@[expose] def notStartWithAllNFA (a : ℕ) : NFAInstance :=
  (startWithAllDFA a).complement.toNFAInstance

/-- `(notStartWithAllNFA a).language = {z | ¬ (List.finRange a <+: z)}`. -/
theorem notStartWithAllNFA_language (a : ℕ) :
    (notStartWithAllNFA a).language = {z : List (Fin a) | ¬ (List.finRange a <+: z)} := by
  unfold notStartWithAllNFA
  rw [DFAInstance.toNFAInstance_language, DFAInstance.complement_language,
    startWithAllDFA_language]
  rfl

/-- Prepend the fixed perfect pangram `List.finRange n.alphaSize` to every word in `n.language`. -/
@[expose] def prependAllNFA (n : NFAInstance) : NFAInstance where
  alphaSize := n.alphaSize
  numStates := if n.alphaSize == 0 then n.numStates else n.alphaSize + n.numStates
  start := if n.alphaSize == 0 then n.start else [0]
  accept :=
    if n.alphaSize == 0 then n.accept
    else (n.accept.filter (fun q => decide (q < n.numStates))).map (· + n.alphaSize)
  trans :=
    if n.alphaSize == 0 then n.trans
    else
      ((List.range (n.alphaSize - 1)).map fun i => (i, i, i + 1)) ++
      ((n.start.filter (fun q => decide (q < n.numStates))).map fun q =>
        (n.alphaSize - 1, n.alphaSize - 1, n.alphaSize + q)) ++
      ((n.trans.filter (fun t =>
          decide (t.1 < n.numStates) && decide (t.2.2 < n.numStates))).map
        fun t => (n.alphaSize + t.1, t.2.1, n.alphaSize + t.2.2))

/-- `(prependAllNFA n).language = {List.finRange n.alphaSize ++ z | z ∈ n.language}`. -/
theorem prependAllNFA_language (n : NFAInstance) :
    (prependAllNFA n).language =
      {u : List (Fin n.alphaSize) | ∃ z ∈ n.language, u = List.finRange n.alphaSize ++ z} := by
  by_cases ha0 : n.alphaSize = 0
  · have hN : prependAllNFA n = n := by
      ext <;> simp [prependAllNFA, ha0]
    have hNlang : (prependAllNFA n).language = n.language := nfa_language_congr hN rfl
    rw [hNlang]
    ext u
    have hfr : List.finRange n.alphaSize = [] := by simp [ha0]
    simp [hfr]
  · have ha_pos : 0 < n.alphaSize := Nat.pos_of_ne_zero ha0
    have hne : (n.alphaSize == 0) = false := beq_false_of_ne ha0
    let M : NFAInstance :=
      { alphaSize := n.alphaSize
        numStates := n.alphaSize + n.numStates
        start := [0]
        accept := (n.accept.filter (fun q => decide (q < n.numStates))).map (· + n.alphaSize)
        trans :=
          ((List.range (n.alphaSize - 1)).map fun i => (i, i, i + 1)) ++
          ((n.start.filter (fun q => decide (q < n.numStates))).map fun q =>
            (n.alphaSize - 1, n.alphaSize - 1, n.alphaSize + q)) ++
          ((n.trans.filter (fun t => decide (t.1 < n.numStates) &&
              decide (t.2.2 < n.numStates))).map
            fun t => (n.alphaSize + t.1, t.2.1, n.alphaSize + t.2.2)) }
    have hMnum : M.numStates = n.alphaSize + n.numStates := rfl
    have hN : prependAllNFA n = M := by
      ext <;> simp [prependAllNFA, M, hne]
    have hMlang : (prependAllNFA n).language = M.language := nfa_language_congr hN rfl
    rw [hMlang]
    -- Part A: transitions inside the shifted `n` component.
    have heval_shifted : ∀ (z : List (Fin n.alphaSize)) (q : Fin n.numStates)
        (qf : Fin (n.alphaSize + n.numStates)),
        qf ∈ M.toNFA.evalFrom {⟨n.alphaSize + q.val, by omega⟩} z ↔
          ∃ h : n.alphaSize ≤ qf.val,
            ⟨qf.val - n.alphaSize, by omega⟩ ∈ n.toNFA.evalFrom {q} z := by
      intro z
      induction z with
      | nil =>
        intro q qf
        simp only [NFA.evalFrom_nil, Set.mem_singleton_iff, Fin.ext_iff]
        exact ⟨fun h => ⟨by omega, by omega⟩, fun ⟨hge, h⟩ => by omega⟩
      | cons c z ih =>
        intro q qf
        rw [nfa_mem_evalFrom_cons]
        simp_rw [nfa_mem_evalFrom_cons]
        have hstep : ∀ mid : Fin (n.alphaSize + n.numStates),
            mid ∈ M.toNFA.step ⟨n.alphaSize + q.val, by omega⟩ c ↔
              ∃ hm : n.alphaSize ≤ mid.val,
                ⟨mid.val - n.alphaSize, by omega⟩ ∈ n.toNFA.step q c := by
          intro mid
          rw [M.mem_toNFA_step]
          simp only [M, List.mem_append, List.mem_map, List.mem_range, List.mem_filter,
            Bool.and_eq_true, decide_eq_true_eq, Prod.mk.injEq]
          constructor
          · rintro ((⟨_, hi, h1, _, _⟩ | ⟨_, _, h1, _, _⟩) |
              ⟨⟨t1, t2, t3⟩, ⟨ht, ht1, ht2⟩, h1, h2, h3⟩)
            · omega
            · omega
            · refine ⟨by dsimp only at h3; omega, (n.mem_toNFA_step _ _ _).mpr ?_⟩
              dsimp only at h1 h2 h3
              have h1' : t1 = q.val := by omega
              have h3' : t3 = mid.val - n.alphaSize := by omega
              subst h1'; subst h2; subst h3'
              exact ht
          · rintro ⟨hm, ht⟩
            rw [n.mem_toNFA_step] at ht
            right
            refine ⟨(q.val, c.val, mid.val - n.alphaSize), ⟨ht, q.isLt, by dsimp only; omega⟩,
              rfl, rfl, by dsimp only; omega⟩
        constructor
        · rintro ⟨mid, hmid, hrest⟩
          obtain ⟨hm, ht⟩ := (hstep mid).mp hmid
          have hm_eq : mid = ⟨n.alphaSize + (mid.val - n.alphaSize), by omega⟩ :=
            Fin.ext (Nat.add_sub_of_le hm).symm
          rw [hm_eq] at hrest
          obtain ⟨hge, hf⟩ := (ih ⟨mid.val - n.alphaSize, by omega⟩ qf).mp hrest
          exact ⟨hge, ⟨mid.val - n.alphaSize, by omega⟩, ht, hf⟩
        · rintro ⟨hge, mid, ht, hf⟩
          refine ⟨⟨n.alphaSize + mid.val, by omega⟩,
            (hstep _).mpr ⟨Nat.le_add_right n.alphaSize mid.val, by simpa using ht⟩, ?_⟩
          exact (ih mid qf).mpr ⟨hge, hf⟩
    -- Part B: reading the prefix `List.finRange a` from state `0 .. a - 1`.
    have hprefix : ∀ (k : ℕ) (hk : k < n.alphaSize) (u : List (Fin n.alphaSize))
        (qf : Fin (n.alphaSize + n.numStates)) (hqf_ge : n.alphaSize ≤ qf.val),
        qf ∈ M.toNFA.evalFrom {⟨k, by omega⟩} u ↔
          ∃ z : List (Fin n.alphaSize), u = (List.finRange n.alphaSize).drop k ++ z ∧
            ⟨qf.val - n.alphaSize, by omega⟩ ∈ n.toNFA.eval z := by
      intro k hk u qf hqf_ge
      induction hn_rem : n.alphaSize - 1 - k generalizing k u with
      | zero =>
        have hka : k = n.alphaSize - 1 := by omega
        subst hka
        cases u with
        | nil =>
          simp only [NFA.evalFrom_nil, Set.mem_singleton_iff, Fin.ext_iff]
          constructor
          · intro h; omega
          · rintro ⟨z, hEq, _⟩
            have := congrArg List.length hEq
            simp only [List.length_nil, List.length_append, List.length_drop,
              List.length_finRange] at this
            omega
        | cons c z =>
          rw [nfa_mem_evalFrom_cons]
          have hstep_last : ∀ s : Fin (n.alphaSize + n.numStates),
              s ∈ M.toNFA.step ⟨n.alphaSize - 1, by omega⟩ c ↔
                c.val = n.alphaSize - 1 ∧ ∃ hs : n.alphaSize ≤ s.val,
                  ⟨s.val - n.alphaSize, by omega⟩ ∈ n.toNFA.start := by
            intro s
            rw [M.mem_toNFA_step]
            simp only [M, List.mem_append, List.mem_map, List.mem_range, List.mem_filter,
              Bool.and_eq_true, decide_eq_true_eq, Prod.mk.injEq]
            constructor
            · rintro ((⟨i, hi, h1, _, _⟩ | ⟨q0, ⟨hq0, hlt⟩, _, h2, h3⟩) | ⟨_, _, h1, _, _⟩)
              · omega
              · refine ⟨h2.symm, by omega, (n.mem_toNFA_start _).mpr ?_⟩
                have : s.val - n.alphaSize = q0 := by omega
                exact this ▸ hq0
              · omega
            · rintro ⟨hc, hs, hstart⟩
              rw [n.mem_toNFA_start] at hstart
              left; right
              exact ⟨s.val - n.alphaSize, ⟨hstart, by omega⟩, trivial, hc.symm, by omega⟩
          have hdrop : (List.finRange n.alphaSize).drop (n.alphaSize - 1) =
              [⟨n.alphaSize - 1, hk⟩] := by
            rw [List.drop_eq_getElem_cons (by simp; omega)]
            have hle : n.alphaSize ≤ n.alphaSize - 1 + 1 := by omega
            simp [List.drop_of_length_le, hle]
          rw [hdrop]
          constructor
          · rintro ⟨s, hs, hrest⟩
            obtain ⟨hc, hs_ge, hst⟩ := (hstep_last s).mp hs
            have hseq : s = ⟨n.alphaSize + (s.val - n.alphaSize), by omega⟩ :=
              Fin.ext (Nat.add_sub_of_le hs_ge).symm
            rw [hseq] at hrest
            obtain ⟨_, hmem⟩ := (heval_shifted z ⟨s.val - n.alphaSize, by omega⟩ qf).mp hrest
            have hc_eq : c = ⟨n.alphaSize - 1, hk⟩ := Fin.ext hc
            refine ⟨z, by simp [hc_eq], ?_⟩
            exact (nfa_mem_evalFrom_iff n.toNFA n.toNFA.start z _).mpr
              ⟨⟨s.val - n.alphaSize, by omega⟩, hst, hmem⟩
          · rintro ⟨z', hEq, hmem⟩
            simp only [List.singleton_append, List.cons.injEq] at hEq
            obtain ⟨hc, rfl⟩ := hEq
            rw [NFA.eval, nfa_mem_evalFrom_iff] at hmem
            obtain ⟨q0, hq0s, hmem'⟩ := hmem
            refine ⟨⟨n.alphaSize + q0.val, by omega⟩,
              (hstep_last _).mpr
                ⟨congrArg Fin.val hc, Nat.le_add_right n.alphaSize q0.val, by simpa using hq0s⟩, ?_⟩
            exact (heval_shifted z q0 qf).mpr ⟨hqf_ge, hmem'⟩
      | succ rem ih =>
        have hk1 : k < n.alphaSize - 1 := by omega
        cases u with
        | nil =>
          simp only [NFA.evalFrom_nil, Set.mem_singleton_iff, Fin.ext_iff]
          constructor
          · intro h; omega
          · rintro ⟨z, hEq, _⟩
            have := congrArg List.length hEq
            simp only [List.length_nil, List.length_append, List.length_drop,
              List.length_finRange] at this
            omega
        | cons c u =>
          rw [nfa_mem_evalFrom_cons]
          have hstep_mid : ∀ s : Fin (n.alphaSize + n.numStates),
              s ∈ M.toNFA.step ⟨k, by omega⟩ c ↔ c.val = k ∧ s.val = k + 1 := by
            intro s
            rw [M.mem_toNFA_step]
            simp only [M, List.mem_append, List.mem_map, List.mem_range, List.mem_filter,
              Bool.and_eq_true, decide_eq_true_eq, Prod.mk.injEq]
            constructor
            · rintro ((⟨i, _, h1, h2, h3⟩ | ⟨_, _, h1, _, _⟩) | ⟨_, _, h1, _, _⟩)
              · exact ⟨h2.symm.trans h1, h3.symm.trans (congrArg (· + 1) h1)⟩
              · omega
              · omega
            · rintro ⟨hc, hs⟩
              left; left
              exact ⟨k, hk1, rfl, hc.symm, hs.symm⟩
          have hdrop : (List.finRange n.alphaSize).drop k =
              ⟨k, hk⟩ :: (List.finRange n.alphaSize).drop (k + 1) := by
            rw [List.drop_eq_getElem_cons (by simp [hk])]
            simp
          rw [hdrop]
          constructor
          · rintro ⟨s, hs, hrest⟩
            obtain ⟨hc, hsval⟩ := (hstep_mid s).mp hs
            have hseq : s = ⟨k + 1, by omega⟩ := Fin.ext hsval
            rw [hseq] at hrest
            obtain ⟨z, rfl, hmem⟩ := (ih (k + 1) (by omega) u (by omega)).mp hrest
            have hc_eq : c = ⟨k, hk⟩ := Fin.ext hc
            exact ⟨z, by simp [hc_eq], hmem⟩
          · rintro ⟨z, hEq, hmem⟩
            simp only [List.cons_append, List.cons.injEq] at hEq
            obtain ⟨hc, rfl⟩ := hEq
            refine ⟨⟨k + 1, by omega⟩, (hstep_mid _).mpr ⟨congrArg Fin.val hc, rfl⟩, ?_⟩
            exact (ih (k + 1) (by omega) _ (by omega)).mpr ⟨z, rfl, hmem⟩
    ext u
    rw [M.mem_language_iff]
    simp only [NFA.mem_accepts]
    have hst : M.toNFA.start = {⟨0, by omega⟩} := by
      ext s
      rw [M.mem_toNFA_start]
      simp [M, Fin.ext_iff]
    rw [hst]
    constructor
    · rintro ⟨qf, hqfa, hqfe⟩
      rw [M.mem_toNFA_accept] at hqfa
      simp only [M, List.mem_map, List.mem_filter, decide_eq_true_eq] at hqfa
      obtain ⟨q0, ⟨hq0a, hq0lt⟩, hqfeq⟩ := hqfa
      have hge : n.alphaSize ≤ qf.val := by omega
      obtain ⟨z, rfl, hmem⟩ := (hprefix 0 ha_pos u qf hge).mp hqfe
      refine ⟨z, (n.mem_language_iff z).mpr ?_, by simp⟩
      refine ⟨⟨qf.val - n.alphaSize, by omega⟩, (n.mem_toNFA_accept _).mpr ?_, hmem⟩
      have : qf.val - n.alphaSize = q0 := by omega
      exact this ▸ hq0a
    · rintro ⟨z, hz, rfl⟩
      rw [n.mem_language_iff] at hz
      obtain ⟨qf, hqfa, hqfe⟩ := hz
      rw [n.mem_toNFA_accept] at hqfa
      refine ⟨⟨n.alphaSize + qf.val, by omega⟩, (M.mem_toNFA_accept _).mpr ?_, ?_⟩
      · simp only [M, List.mem_map, List.mem_filter, decide_eq_true_eq]
        exact ⟨qf.val, ⟨hqfa, qf.isLt⟩, by omega⟩
      · exact (hprefix 0 ha_pos _ ⟨n.alphaSize + qf.val, by omega⟩
          (Nat.le_add_right n.alphaSize qf.val)).mpr ⟨z, by simp, by simpa using hqfe⟩

/-- Inaba's reduction `N ↦ (w_all · L(N)) ∪ NS_{w_all}` from `NFAUniversality` to
`NFAPangramCover` (`main.tex:301-320`). -/
@[expose] def nfaUnivToCover (n : NFAInstance) : NFAInstance :=
  (prependAllNFA n).union (notStartWithAllNFA n.alphaSize)

private theorem computableInPolyTime_startWithAllDFA :
    ComputableInPolyTime startWithAllDFA encUnary encDFA := by
  unfold startWithAllDFA
  have ha2 := unary_add' (id' (encIn := encUnary)) (const 2)
  have hacc : ComputableInPolyTime (fun a : ℕ => (List.range (a + 2)).map (· == a))
      encUnary encBits :=
    mapToBitsWithInput (ComputableInPolyTime.range.comp ha2)
      (unary_beq (snd _ _) (fst _ _))
  have htr : ComputableInPolyTime
      (fun a : ℕ => (List.range (a + 2)).map fun st =>
        (List.range a).map fun c =>
          if decide (st < a) then if c == st then st + 1 else a + 1
          else if st == a then a
          else a + 1)
      encUnary (encList (encList encNat)) := by
    let encP := encPair encUnary encUnary
    let encX := encPair encP encUnary
    have ha : ComputableInPolyTime (fun x : (ℕ × ℕ) × ℕ => x.1.1) encX encUnary :=
      (fst encP encUnary).fst'
    have hst : ComputableInPolyTime (fun x : (ℕ × ℕ) × ℕ => x.1.2) encX encUnary :=
      (fst encP encUnary).snd'
    have hc : ComputableInPolyTime (fun x : (ℕ × ℕ) × ℕ => x.2) encX encUnary :=
      snd encP encUnary
    have hcell : ComputableInPolyTime
        (fun x : (ℕ × ℕ) × ℕ =>
          if decide (x.1.2 < x.1.1) then if x.2 == x.1.2 then x.1.2 + 1 else x.1.1 + 1
          else if x.1.2 == x.1.1 then x.1.1
          else x.1.1 + 1) encX encNat :=
      unary_to_binary.comp <|
        ComputableInPolyTime.ite' (unary_lt' hst ha)
          (ComputableInPolyTime.ite' (unary_beq hc hst)
            (unary_add' hst (const 1)) (unary_add' ha (const 1)))
          (ComputableInPolyTime.ite' (unary_beq hst ha) ha (unary_add' ha (const 1)))
    have hrow := mapWith hcell (id' (encIn := encP))
      (ComputableInPolyTime.range.comp (fst encUnary encUnary))
    exact (mapWith hrow (id' (encIn := encUnary))
      (ComputableInPolyTime.range.comp ha2)).of_enc_eq fun _ => rfl
  exact computableInPolyTime_dfa_mk id' (unary_add' id' (const 1)) (const 0) hacc htr

private theorem computableInPolyTime_prependAllNFA :
    ComputableInPolyTime prependAllNFA encNFA encNFA := by
  let encT := encPair encNat (encPair encNat encNat)
  have ha := computableInPolyTime_nfa_alphaSize
  have hq := computableInPolyTime_nfa_numStates
  have hab := unary_to_binary.comp ha
  have hqb := unary_to_binary.comp hq
  have hacc : ComputableInPolyTime
      (fun n : NFAInstance =>
        (n.accept.filter (fun q => decide (q < n.numStates))).map (· + n.alphaSize))
      encNFA (encList encNat) :=
    mapWith (binary_add' (snd encNat encNat) (fst encNat encNat)) hab
      (filterWith (binary_lt' (snd encNat encNat) (fst encNat encNat)) hqb
        computableInPolyTime_nfa_accept)
  have ht1 : ComputableInPolyTime
      (fun n : NFAInstance => (List.range (n.alphaSize - 1)).map fun i => (i, i, i + 1))
      encNFA (encList encT) := by
    have hf : ComputableInPolyTime
        (fun p : Bool × ℕ => (p.2, p.2, p.2 + 1)) (encPair encBool encUnary) encT :=
      (unary_to_binary.comp (snd encBool encUnary)).prod
        ((unary_to_binary.comp (snd encBool encUnary)).prod
          (unary_to_binary.comp (unary_add' (snd encBool encUnary) (const 1))))
    exact (mapWith hf (const false)
      (ComputableInPolyTime.range.comp (unary_sub' ha (const 1)))).of_enc_eq fun _ => rfl
  have ht2 : ComputableInPolyTime
      (fun n : NFAInstance =>
        (n.start.filter (fun q => decide (q < n.numStates))).map fun q =>
          (n.alphaSize - 1, n.alphaSize - 1, n.alphaSize + q))
      encNFA (encList encT) := by
    let encP := encPair encNat encNat
    have hf : ComputableInPolyTime
        (fun x : (ℕ × ℕ) × ℕ => (x.1.2, x.1.2, x.1.1 + x.2)) (encPair encP encNat) encT :=
      (fst encP encNat).snd'.prod
        ((fst encP encNat).snd'.prod (binary_add' (fst encP encNat).fst' (snd encP encNat)))
    exact (mapWith hf (hab.prod (unary_to_binary.comp (unary_sub' ha (const 1))))
      (filterWith (binary_lt' (snd encNat encNat) (fst encNat encNat)) hqb
        computableInPolyTime_nfa_start)).of_enc_eq fun _ => rfl
  have ht3 : ComputableInPolyTime
      (fun n : NFAInstance =>
        (n.trans.filter (fun t => decide (t.1 < n.numStates) && decide (t.2.2 < n.numStates))).map
          fun t => (n.alphaSize + t.1, t.2.1, n.alphaSize + t.2.2))
      encNFA (encList encT) := by
    have hf : ComputableInPolyTime
        (fun x : ℕ × (ℕ × ℕ × ℕ) => (x.1 + x.2.1, x.2.2.1, x.1 + x.2.2.2))
        (encPair encNat encT) encT :=
      (binary_add' (fst encNat encT) (snd encNat encT).fst').prod
        ((snd encNat encT).snd'.fst'.prod
          (binary_add' (fst encNat encT) (snd encNat encT).snd'.snd'))
    exact (mapWith hf hab
      (filterWith
        (bool_and' (binary_lt' (snd encNat encT).fst' (fst encNat encT))
          (binary_lt' (snd encNat encT).snd'.snd' (fst encNat encT)))
        hqb computableInPolyTime_nfa_trans)).of_enc_eq fun _ => rfl
  have hbody := computableInPolyTime_nfa_mk ha (unary_add' ha hq) (const [0]) hacc
    ((listAppend encT).comp (((listAppend encT).comp (ht1.prod ht2)).prod ht3))
  exact (ComputableInPolyTime.ite' (unary_beq ha (const 0)) id' hbody).of_enc_eq fun n => by
    cases n; simp only [prependAllNFA]; split_ifs <;> rfl

/-- `NFAUniversality` reduces in polynomial time to `NFAPangramCover` (`main.tex:305-320`). -/
theorem polyTimeReducible_nfaUniversality_nfaPangramCover :
    PolyTimeReducible encNFA encNFA NFAUniversality NFAPangramCover := by
  have hcomp : ComputableInPolyTime nfaUnivToCover encNFA encNFA :=
    computableInPolyTime_nfa_union.comp
      (computableInPolyTime_prependAllNFA.prod
        (computableInPolyTime_dfa_toNFAInstance.comp
          (computableInPolyTime_dfa_complement.comp
            (computableInPolyTime_startWithAllDFA.comp computableInPolyTime_nfa_alphaSize))))
  refine ⟨nfaUnivToCover, hcomp, fun n => ?_⟩
  rw [mem_nfaUniversality_iff, mem_nfaPangramCover_iff]
  simp only [nfaUnivToCover]
  have hu := NFAInstance.union_language (prependAllNFA n) (notStartWithAllNFA n.alphaSize) rfl
  dsimp only at hu
  rw [hu, prependAllNFA_language, notStartWithAllNFA_language]
  constructor
  · intro huniv u _
    by_cases hpre : List.finRange n.alphaSize <+: u
    · obtain ⟨z, rfl⟩ := hpre
      exact Or.inl ⟨z, by rw [huniv]; trivial, rfl⟩
    · exact Or.inr hpre
  · intro hcov
    ext z
    simp only [Set.mem_univ, iff_true]
    have hpan : List.finRange n.alphaSize ++ z ∈ pangramLanguage (Fin n.alphaSize) :=
      mem_pangramLanguage_iff.mpr fun c => List.mem_append_left z (List.mem_finRange c)
    rcases hcov hpan with ⟨z', hz', hEq⟩ | hnot
    · exact (List.append_cancel_left hEq) ▸ hz'
    · exact absurd ⟨z, rfl⟩ hnot

/-- **Theorem 4.2 (`NFA` part, `main.tex:290, 316-320`)**: `NFAPangramCover` is `PSPACE`-hard. -/
theorem nfaPangramCover_pspaceHard :
    PSPACEHard encNFA NFAPangramCover :=
  nfaUniversality_pspaceHard.trans polyTimeReducible_nfaUniversality_nfaPangramCover

/-- **Theorem 4.2 (`NFA` part, `main.tex:290`)**: the pangram-cover problem `L(g) ⊇ P_Σ` for
`NFA` is `PSPACE`-complete. -/
theorem nfaPangramCover_pspaceComplete :
    PSPACEComplete encNFA NFAPangramCover :=
  ⟨nfaPangramCover_mem_PSPACE, nfaPangramCover_pspaceHard⟩

end Papers.arxiv_1512_08168
