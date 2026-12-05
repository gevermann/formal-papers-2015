module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kazuhiro Inaba, "Quick Brown Fox in Formal
   Languages", arXiv:1512.08168, https://arxiv.org/abs/1512.08168. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import CslibFrontier.Computability.Complexity.Problems.NCL.HWord.Hardness
public import Papers.arxiv_1512_08168.Defs
public import Papers.arxiv_1512_08168.Hardness
public import Papers.arxiv_1512_08168.NFAUnivPSPACE

import Mathlib.Data.List.GetD

/-!
# H-Word Reconfiguration NFA Gadgets (Framing, Endpoints, and Edge Validity)

Four component automata (`goodFramingDFA`, `goodStartDFA`, `badEndNFA`, `badEdgeNFA`) used to
reduce fixed-digraph `H`-word reconfiguration to `NFAUniversalityᶜ`.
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

/-! ### Part 3: `PSPACE`-Hardness of `NFAUniversality` from Fixed `H`-Word Reconfiguration -/

/-- `(n + 4)`-state DFA recognizing well-framed histories `# w_0 # ... # w_m #` with `m ≥ 0`
and every `w_k ∈ (Fin q)^n` (`n ≥ 1`, delimiter `# = q`). -/
@[expose] def goodFramingDFA (q n : ℕ) : DFAInstance where
  alphaSize := q + 1
  numStates := n + 3
  start := 0
  accept := (List.range (n + 4)).map (· == n + 2)
  trans := (List.range (n + 4)).map fun s =>
    (List.range (q + 1)).map fun c =>
      if s == 0 then if c == q then 1 else n + 3
      else if decide (1 ≤ s) && decide (s ≤ n) then if c == q then n + 3 else s + 1
      else if s == n + 1 then if c == q then n + 2 else n + 3
      else if s == n + 2 then if c == q then n + 3 else 2
      else n + 3

/-- A string `z : List (Fin (q + 1))` is a valid framing of `m + 1` blocks of length `n ≥ 1`. -/
def IsGoodFraming (q n : ℕ) (z : List (Fin (q + 1))) : Prop :=
  ∃ bs : List (List (Fin q)), bs ≠ [] ∧ (∀ b ∈ bs, b.length = n) ∧
    z = ⟨q, Nat.lt_succ_self q⟩ :: bs.flatMap fun b =>
      b.map (fun c => ⟨c.val, by omega⟩) ++ [⟨q, Nat.lt_succ_self q⟩]

theorem isGoodFraming_iff (q n : ℕ) (z : List (Fin (q + 1))) :
    IsGoodFraming q n z ↔
      ∃ bs : List (List (Fin q)), bs ≠ [] ∧ (∀ b ∈ bs, b.length = n) ∧
        z = ⟨q, Nat.lt_succ_self q⟩ :: bs.flatMap fun b =>
          b.map (fun c => ⟨c.val, by omega⟩) ++ [⟨q, Nat.lt_succ_self q⟩] :=
  Iff.rfl

theorem goodFramingDFA_language (q n : ℕ) (hn : 1 ≤ n) :
    (goodFramingDFA q n).language = {z | IsGoodFraming q n z} := by
  set D := goodFramingDFA q n
  have hstep_dead : ∀ c : Fin (q + 1), D.stepVal (n + 3) c.val = n + 3 := by
    intro c
    rw [D.stepVal_eq]
    simp only [D, goodFramingDFA]
    rw [List.getD_eq_getElem _ [] (by simp), List.getElem_map, List.getElem_range,
      List.getD_eq_getElem _ 0 (by simp [c.isLt]), List.getElem_map, List.getElem_range]
    have h0 : (n + 3 == 0) = false := by simp
    have h1 : ¬ (n + 3 ≤ n) := by omega
    have h2 : (n + 3 == n + 1) = false := beq_false_of_ne (by omega)
    have h3 : (n + 3 == n + 2) = false := beq_false_of_ne (by omega)
    simp [h0, h1, h2, h3, Nat.mod_eq_of_lt (by omega : n + 3 < n + 3 + 1)]
  have hfold_dead : ∀ u : List (Fin (q + 1)),
      (u.map Fin.val).foldl (fun s c => D.stepVal s c) (n + 3) = n + 3 := by
    intro u
    induction u with
    | nil => rfl
    | cons c u ih => rw [List.map_cons, List.foldl_cons, hstep_dead, ih]
  have hstep_of : ∀ (s : ℕ) (hs : s < n + 4) (c : Fin (q + 1)),
      D.stepVal s c.val =
        if s == 0 then if c.val == q then 1 else n + 3
        else if decide (1 ≤ s) && decide (s ≤ n) then if c.val == q then n + 3 else s + 1
        else if s == n + 1 then if c.val == q then n + 2 else n + 3
        else if s == n + 2 then if c.val == q then n + 3 else 2
        else n + 3 := by
    intro s hs c
    rw [D.stepVal_eq]
    simp only [D, goodFramingDFA]
    rw [List.getD_eq_getElem _ [] (by simp [hs]), List.getElem_map, List.getElem_range,
      List.getD_eq_getElem _ 0 (by simp [c.isLt]), List.getElem_map, List.getElem_range]
    apply Nat.mod_eq_of_lt
    split_ifs <;> simp_all
    omega
  have hblock : ∀ (k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n + 1) (u : List (Fin q)),
      u.length = n + 1 - k →
      ((u.map fun c => (⟨c.val, by omega⟩ : Fin (q + 1))).map Fin.val).foldl
        (fun s c => D.stepVal s c) k = n + 1 := by
    intro k hk hkn u
    induction u generalizing k with
    | nil => intro hlen; simp only [List.length_nil] at hlen; simp; omega
    | cons c u ih =>
      intro hlen
      simp only [List.length_cons] at hlen
      simp only [List.map_cons, List.foldl_cons]
      have hst : D.stepVal k c.val = k + 1 := by
        rw [hstep_of k (by omega) ⟨c.val, by omega⟩]
        have h0 : (k == 0) = false := beq_false_of_ne (by omega)
        have hle : k ≤ n := by omega
        have hcq : (c.val == q) = false := beq_false_of_ne (by omega)
        simp [h0, hk, hle, hcq]
      rw [hst]
      exact ih (k + 1) (by omega) (by omega) (by omega)
  have hblocks_fwd : ∀ (bs : List (List (Fin q))),
      bs ≠ [] → (∀ b ∈ bs, b.length = n) →
      ((bs.flatMap fun b =>
          b.map (fun c => (⟨c.val, by omega⟩ : Fin (q + 1))) ++
            [⟨q, Nat.lt_succ_self q⟩]).map Fin.val).foldl
        (fun s c => D.stepVal s c) 1 = n + 2 := by
    intro bs
    induction bs with
    | nil => intro h; exact absurd rfl h
    | cons b bs ih =>
      intro _ hall
      have hb : b.length = n := hall b List.mem_cons_self
      simp only [List.flatMap_cons, List.map_append, List.foldl_append]
      have h1 := hblock 1 le_rfl (by omega) b (by omega)
      rw [h1]
      have hhash : D.stepVal (n + 1) q = n + 2 := by
        rw [hstep_of (n + 1) (by omega) ⟨q, Nat.lt_succ_self q⟩]
        have h0 : (n + 1 == 0) = false := by simp
        have hle : ¬ (n + 1 ≤ n) := by omega
        simp [h0, hle]
      simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil, hhash]
      cases bs with
      | nil => rfl
      | cons b2 bs2 =>
        have hb2 : b2.length = n := hall b2 (List.mem_cons_of_mem _ List.mem_cons_self)
        rcases b2 with _ | ⟨c0, b2'⟩
        · simp at hb2; omega
        · have hstep2 : D.stepVal (n + 2) c0.val = 2 := by
            rw [hstep_of (n + 2) (by omega) ⟨c0.val, by omega⟩]
            have h0 : (n + 2 == 0) = false := by simp
            have hle : ¬ (n + 2 ≤ n) := by omega
            have h1' : (n + 2 == n + 1) = false := beq_false_of_ne (by omega)
            have hcq : (c0.val == q) = false := beq_false_of_ne (by omega)
            simp [h0, hle, h1', hcq]
          have hstep1 : D.stepVal 1 c0.val = 2 := by
            rw [hstep_of 1 (by omega) ⟨c0.val, by omega⟩]
            have hcq : (c0.val == q) = false := beq_false_of_ne (by omega)
            simp [hn, hcq]
          have hrec := ih (List.cons_ne_nil _ _) (fun x hx => hall x (List.mem_cons_of_mem _ hx))
          simp only [List.flatMap_cons, List.map_cons, List.cons_append, List.map_append,
            List.foldl_cons] at hrec ⊢
          rw [hstep1] at hrec
          rw [hstep2]
          exact hrec
  have hblocks_bwd : ∀ (u : List (Fin (q + 1))) (s : ℕ),
      1 ≤ s → s ≤ n + 2 →
      (u.map Fin.val).foldl (fun st c => D.stepVal st c) s = n + 2 →
      (s = n + 2 ∧ u = []) ∨
      ∃ (pre : List (Fin q)) (bs : List (List (Fin q))),
        pre.length = (if s = n + 2 then n else n + 1 - s) ∧
        (∀ b ∈ bs, b.length = n) ∧
        u = pre.map (fun c => ⟨c.val, by omega⟩) ++ [⟨q, Nat.lt_succ_self q⟩] ++
          bs.flatMap (fun b =>
            b.map (fun c => ⟨c.val, by omega⟩) ++ [⟨q, Nat.lt_succ_self q⟩]) := by
    intro u
    induction u with
    | nil =>
      intro s _ _ hev
      simp only [List.map_nil, List.foldl_nil] at hev
      exact Or.inl ⟨hev, rfl⟩
    | cons c u ih =>
      intro s hs1 hs2 hev
      simp only [List.map_cons, List.foldl_cons] at hev
      rw [hstep_of s (by omega) c] at hev
      have h0 : (s == 0) = false := beq_false_of_ne (by omega)
      simp only [h0, Bool.false_eq_true, ↓reduceIte] at hev
      by_cases hle : s ≤ n
      · simp only [hs1, hle, decide_true, Bool.and_self, ↓reduceIte] at hev
        by_cases hcq : c.val = q
        · simp only [hcq, beq_self_eq_true, ↓reduceIte, hfold_dead] at hev; omega
        · simp only [beq_false_of_ne hcq, Bool.false_eq_true, ↓reduceIte] at hev
          have hclt : c.val < q := by omega
          rcases ih (s + 1) (by omega) (by omega) hev with ⟨heq, _⟩ | ⟨pre, bs, hplen, hball, hu⟩
          · omega
          · right
            have hne2 : s + 1 ≠ n + 2 := by omega
            have hne2' : s ≠ n + 2 := by omega
            simp only [hne2, ↓reduceIte] at hplen
            refine ⟨⟨c.val, hclt⟩ :: pre, bs, ?_, hball, ?_⟩
            · simp [hne2']; omega
            · rw [hu]; simp
      · by_cases hs1' : s = n + 1
        · subst hs1'
          simp only [hle, decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
            beq_self_eq_true] at hev
          by_cases hcq : c.val = q
          · simp only [hcq, beq_self_eq_true, ↓reduceIte] at hev
            have hc_eq : c = ⟨q, Nat.lt_succ_self q⟩ := Fin.ext hcq
            rcases ih (n + 2) (by omega) le_rfl hev with ⟨_, rfl⟩ | ⟨pre, bs, hplen, hball, hu⟩
            · right
              refine ⟨[], [], by simp, by simp, by simp [hc_eq]⟩
            · right
              simp only [↓reduceIte] at hplen
              refine ⟨[], pre :: bs, by simp, ?_, ?_⟩
              · intro b hb
                rcases List.mem_cons.mp hb with rfl | hb
                · exact hplen
                · exact hball b hb
              · rw [hu, hc_eq]; simp [List.append_assoc]
          · simp only [beq_false_of_ne hcq, Bool.false_eq_true, ↓reduceIte, hfold_dead] at hev
            omega
        · have hs2' : s = n + 2 := by omega
          subst hs2'
          have hne1 : (n + 2 == n + 1) = false := beq_false_of_ne (by omega)
          simp only [hle, decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte, hne1,
            beq_self_eq_true] at hev
          by_cases hcq : c.val = q
          · simp only [hcq, beq_self_eq_true, ↓reduceIte, hfold_dead] at hev; omega
          · simp only [beq_false_of_ne hcq, Bool.false_eq_true, ↓reduceIte] at hev
            have hclt : c.val < q := by omega
            rcases ih 2 (by omega) (by omega) hev with ⟨heq, _⟩ | ⟨pre, bs, hplen, hball, hu⟩
            · omega
            · right
              have hne2 : 2 ≠ n + 2 := by omega
              simp only [hne2, ↓reduceIte] at hplen
              refine ⟨⟨c.val, hclt⟩ :: pre, bs, by simp; omega, hball, ?_⟩
              rw [hu]; simp
  refine Set.ext fun (z : List (Fin (q + 1))) => ?_
  have hacc_iff : ∀ s < n + 4, D.accept.getD s false = true ↔ s = n + 2 := by
    intro s hs
    simp only [D, goodFramingDFA]
    rw [List.getD_eq_getElem _ false (by simp [hs]), List.getElem_map, List.getElem_range,
      beq_iff_eq]
  have hev_lt : D.evalRaw (z.map Fin.val) < n + 4 :=
    (D.evalRaw_map_val z).symm ▸ (D.toDFA.eval z).isLt
  have hev_eq : D.evalRaw (z.map Fin.val) = (z.map Fin.val).foldl (fun s c => D.stepVal s c) 0 := by
    simpa [D, goodFramingDFA, Nat.zero_mod] using dfa_evalRaw_eq D z
  have hmem : (z : List (Fin D.alphaSize)) ∈ D.language ↔
      (z.map Fin.val).foldl (fun s c => D.stepVal s c) 0 = n + 2 := by
    refine (D.acceptsRaw_eq_true_iff z).symm.trans ?_
    rw [D.acceptsRaw_eq]
    exact (hacc_iff _ hev_lt).trans (by rw [hev_eq])
  refine hmem.trans ?_
  change (z.map Fin.val).foldl (fun s c => D.stepVal s c) 0 = n + 2 ↔ IsGoodFraming q n z
  constructor
  · intro hev
    cases z with
    | nil => simp at hev
    | cons c u =>
      simp only [List.map_cons, List.foldl_cons] at hev
      rw [hstep_of 0 (by omega) c] at hev
      simp only [beq_self_eq_true, ↓reduceIte] at hev
      by_cases hcq : c.val = q
      · simp only [hcq, beq_self_eq_true, ↓reduceIte] at hev
        have hc_eq : c = ⟨q, Nat.lt_succ_self q⟩ := Fin.ext hcq
        rcases hblocks_bwd u 1 le_rfl (by omega) hev with ⟨heq, _⟩ | ⟨pre, bs, hplen, hball, hu⟩
        · omega
        · have hne : (1 : ℕ) ≠ n + 2 := by omega
          simp only [hne, ↓reduceIte] at hplen
          rw [Nat.add_sub_cancel] at hplen
          refine ⟨pre :: bs, List.cons_ne_nil _ _, ?_, ?_⟩
          · intro b hb
            rcases List.mem_cons.mp hb with rfl | hb
            · exact hplen
            · exact hball b hb
          · rw [hc_eq, hu]; simp [List.append_assoc]
      · simp only [beq_false_of_ne hcq, Bool.false_eq_true, ↓reduceIte, hfold_dead] at hev
        omega
  · rintro ⟨bs, hbs, hball, rfl⟩
    simp only [List.map_cons, List.foldl_cons]
    have h0 : D.stepVal 0 q = 1 := by
      rw [hstep_of 0 (by omega) ⟨q, Nat.lt_succ_self q⟩]; simp
    rw [h0]
    exact hblocks_fwd bs hbs hball

/-- `(n + 3)`-state DFA recognizing strings starting with `# :: s`. -/
@[expose] def goodStartDFA (q : ℕ) (s : List (Fin q)) : DFAInstance where
  alphaSize := q + 1
  numStates := s.length + 2
  start := 0
  accept := (List.range (s.length + 3)).map (· == s.length + 1)
  trans := (List.range (s.length + 3)).map fun st =>
    (List.range (q + 1)).map fun c =>
      if st == 0 then if c == q then 1 else s.length + 2
      else if decide (1 ≤ st) && decide (st ≤ s.length) then
        if c == (s.map Fin.val).getD (st - 1) (q + 1) then st + 1 else s.length + 2
      else if st == s.length + 1 then s.length + 1
      else s.length + 2

theorem goodStartDFA_language (q : ℕ) (s : List (Fin q)) :
    (goodStartDFA q s).language =
      {z : List (Fin (q + 1)) |
        (⟨q, Nat.lt_succ_self q⟩ :: s.map fun c => ⟨c.val, by omega⟩) <+: z} := by
  set D := goodStartDFA q s
  set n := s.length
  have hstep_of : ∀ (st : ℕ) (hst : st < n + 3) (c : Fin (q + 1)),
      D.stepVal st c.val =
        if st == 0 then if c.val == q then 1 else n + 2
        else if decide (1 ≤ st) && decide (st ≤ n) then
          if c.val == (s.map Fin.val).getD (st - 1) (q + 1) then st + 1 else n + 2
        else if st == n + 1 then n + 1
        else n + 2 := by
    intro st hst c
    rw [D.stepVal_eq]
    simp only [D, goodStartDFA, n]
    rw [List.getD_eq_getElem _ [] (by simpa [n] using hst), List.getElem_map, List.getElem_range,
      List.getD_eq_getElem _ 0 (by simp [c.isLt]), List.getElem_map, List.getElem_range]
    apply Nat.mod_eq_of_lt
    split_ifs <;> simp_all
    omega
  have hfold_acc : ∀ u : List (Fin (q + 1)),
      (u.map Fin.val).foldl (fun st c => D.stepVal st c) (n + 1) = n + 1 := by
    intro u
    induction u with
    | nil => rfl
    | cons c u ih =>
      rw [List.map_cons, List.foldl_cons, hstep_of (n + 1) (by omega) c]
      have h0 : (n + 1 == 0) = false := by simp
      have hle : ¬ (n + 1 ≤ n) := by omega
      simp [h0, hle, ih]
  have hfold_dead : ∀ u : List (Fin (q + 1)),
      (u.map Fin.val).foldl (fun st c => D.stepVal st c) (n + 2) = n + 2 := by
    intro u
    induction u with
    | nil => rfl
    | cons c u ih =>
      rw [List.map_cons, List.foldl_cons, hstep_of (n + 2) (by omega) c]
      have h0 : (n + 2 == 0) = false := by simp
      have hle : ¬ (n + 2 ≤ n) := by omega
      have h1 : (n + 2 == n + 1) = false := beq_false_of_ne (by omega)
      simp [h0, hle, h1, ih]
  have hpref : ∀ (k : ℕ) (hk : k ≤ n) (u : List (Fin (q + 1))),
      (u.map Fin.val).foldl (fun st c => D.stepVal st c) (k + 1) = n + 1 ↔
        ((s.drop k).map fun c => (⟨c.val, by omega⟩ : Fin (q + 1))) <+: u := by
    intro k hk u
    induction u generalizing k with
    | nil =>
      simp only [List.map_nil, List.foldl_nil, List.prefix_nil, List.map_eq_nil_iff,
        List.drop_eq_nil_iff]
      omega
    | cons c u ih =>
      by_cases hkn : k = n
      · subst hkn
        rw [List.drop_of_length_le le_rfl, List.map_nil]
        simp only [List.nil_prefix, iff_true]
        exact hfold_acc (c :: u)
      · have hlt : k < n := by omega
        have hdrop : s.drop k = s[k]'hlt :: s.drop (k + 1) := List.drop_eq_getElem_cons hlt
        rw [hdrop]
        simp only [List.map_cons, List.cons_prefix_cons, List.foldl_cons]
        rw [hstep_of (k + 1) (by omega) c]
        have h0 : (k + 1 == 0) = false := by simp
        have h1 : 1 ≤ k + 1 := Nat.succ_pos _
        have h2 : k + 1 ≤ n := by omega
        have hget : (s.map Fin.val).getD (k + 1 - 1) (q + 1) = (s[k]'hlt).val := by
          simp only [Nat.add_sub_cancel]
          rw [List.getD_eq_getElem _ (q + 1) (by simpa [n] using hlt), List.getElem_map]
        simp only [h0, Bool.false_eq_true, ↓reduceIte, h1, h2, decide_true, Bool.and_self, hget]
        by_cases hceq : c.val = (s[k]'hlt).val
        · simp only [hceq, beq_self_eq_true, ↓reduceIte]
          rw [ih (k + 1) (by omega)]
          have : (⟨(s[k]'hlt).val, by omega⟩ : Fin (q + 1)) = c := Fin.ext hceq.symm
          simp [this]
        · simp only [beq_false_of_ne hceq, Bool.false_eq_true, ↓reduceIte, hfold_dead]
          have : (⟨(s[k]'hlt).val, by omega⟩ : Fin (q + 1)) ≠ c :=
            fun h => hceq (congrArg Fin.val h).symm
          simp [this]
  refine Set.ext fun (z : List (Fin (q + 1))) => ?_
  have hev_lt : D.evalRaw (z.map Fin.val) < n + 3 :=
    (D.evalRaw_map_val z).symm ▸ (D.toDFA.eval z).isLt
  have hev_eq : D.evalRaw (z.map Fin.val) =
      (z.map Fin.val).foldl (fun st c => D.stepVal st c) 0 := by
    simpa [D, goodStartDFA, Nat.zero_mod] using dfa_evalRaw_eq D z
  have hacc_iff : ∀ st < n + 3, D.accept.getD st false = true ↔ st = n + 1 := by
    intro st hst
    simp only [D, goodStartDFA, n]
    rw [List.getD_eq_getElem _ false (by simpa [n] using hst), List.getElem_map, List.getElem_range,
      beq_iff_eq]
  have hmem : (z : List (Fin D.alphaSize)) ∈ D.language ↔
      (z.map Fin.val).foldl (fun st c => D.stepVal st c) 0 = n + 1 := by
    refine (D.acceptsRaw_eq_true_iff z).symm.trans ?_
    rw [D.acceptsRaw_eq]
    exact (hacc_iff _ hev_lt).trans (by rw [hev_eq])
  refine hmem.trans ?_
  change (z.map Fin.val).foldl (fun st c => D.stepVal st c) 0 = n + 1 ↔
    (⟨q, Nat.lt_succ_self q⟩ :: s.map fun c => ⟨c.val, by omega⟩) <+: z
  cases z with
  | nil => simp
  | cons c u =>
    simp only [List.map_cons, List.foldl_cons, List.cons_prefix_cons]
    rw [hstep_of 0 (by omega) c]
    simp only [beq_self_eq_true, ↓reduceIte]
    by_cases hcq : c.val = q
    · simp only [hcq, beq_self_eq_true, ↓reduceIte]
      have hc_eq : (⟨q, Nat.lt_succ_self q⟩ : Fin (q + 1)) = c := Fin.ext hcq.symm
      simpa [hc_eq] using hpref 0 (Nat.zero_le n) u
    · simp only [beq_false_of_ne hcq, Bool.false_eq_true, ↓reduceIte, hfold_dead]
      have : (⟨q, Nat.lt_succ_self q⟩ : Fin (q + 1)) ≠ c := fun h => hcq (congrArg Fin.val h).symm
      simp [this]

/-- `(n + 2)`-state NFA detecting a mismatch against `t` in the final length-`n` block
before `#`. -/
@[expose] def badEndNFA (q : ℕ) (t : List (Fin q)) : NFAInstance :=
  let n := t.length
  { alphaSize := q + 1
    numStates := n + 2
    start := [0]
    accept := [1]
    trans :=
      ((List.range (q + 1)).map fun c => (0, c, 0)) ++
      ((List.range n).flatMap fun i =>
        ((List.range (q + 1)).filter fun c => decide (c ≠ (t.map Fin.val).getD i (q + 1))).map
          fun c => (0, c, 1 + (n - i))) ++
      ((List.range n).flatMap fun r =>
        (List.range (q + 1)).map fun c => (1 + (r + 1), c, 1 + r)) }

theorem badEndNFA_language (q : ℕ) (t : List (Fin q)) :
    (badEndNFA q t).language =
      {z : List (Fin (q + 1)) |
        ∃ (i : ℕ) (hi : i < t.length) (hlt : t.length - i < z.length),
          (z[z.length - 1 - (t.length - i)]'(by omega)).val ≠ (t[i]'hi).val} := by
  set N := badEndNFA q t
  set n := t.length
  have hNnum : N.numStates = n + 2 := rfl
  have hcnt : ∀ (r : ℕ) (hr : r ≤ n) (u : List (Fin (q + 1))),
      ⟨1, by rw [hNnum]; omega⟩ ∈ N.toNFA.evalFrom {⟨1 + r, by rw [hNnum]; omega⟩} u ↔
        u.length = r := by
    intro r hr u
    induction u generalizing r with
    | nil =>
      change (⟨1, by rw [hNnum]; omega⟩ : Fin N.numStates) ∈
          ({⟨1 + r, by rw [hNnum]; omega⟩} : Set (Fin N.numStates)) ↔
        ([] : List (Fin (q + 1))).length = r
      simp only [Set.mem_singleton_iff, Fin.ext_iff, List.length_nil]
      omega
    | cons c u ih =>
      refine (nfa_mem_evalFrom_cons N.toNFA _ c u _).trans ?_
      have hstep : ∀ s : Fin N.numStates, s ∈ N.toNFA.step ⟨1 + r, by rw [hNnum]; omega⟩ c ↔
          ∃ r', r = r' + 1 ∧ s.val = 1 + r' := by
        intro s
        refine (N.mem_toNFA_step _ s c).trans ?_
        simp only [N, badEndNFA, List.mem_append, List.mem_map, List.mem_range, List.mem_flatMap,
          List.mem_filter, decide_eq_true_eq, Prod.mk.injEq]
        constructor
        · rintro ((⟨_, _, h1, _, _⟩ | ⟨_, _, _, _, h1, _, _⟩) | ⟨r0, hr0, c0, _, h1, _, h3⟩)
          · omega
          · omega
          · exact ⟨r0, by omega, h3.symm⟩
        · rintro ⟨r', rfl, hs⟩
          right
          exact ⟨r', by omega, c.val, c.isLt, rfl, rfl, hs.symm⟩
      constructor
      · rintro ⟨s, hs, hrest⟩
        obtain ⟨r', rfl, hsval⟩ := (hstep s).mp hs
        have hseq : s = ⟨1 + r', by rw [hNnum]; omega⟩ := Fin.ext hsval
        rw [hseq] at hrest
        have hlen := (ih r' (by omega)).mp hrest
        simp [hlen]
      · intro hlen
        cases r with
        | zero => simp at hlen
        | succ r' =>
          refine ⟨⟨1 + r', by rw [hNnum]; omega⟩, (hstep _).mpr ⟨r', rfl, rfl⟩, ?_⟩
          exact (ih r' (by omega)).mpr (by simpa using hlen)
  have hfrom0 : ∀ u : List (Fin (q + 1)),
      ⟨1, by rw [hNnum]; omega⟩ ∈ N.toNFA.evalFrom {⟨0, by rw [hNnum]; omega⟩} u ↔
        ∃ (i : ℕ) (hi : i < n) (hlt : n - i < u.length),
          (u[u.length - 1 - (n - i)]'(by omega)).val ≠ (t[i]'hi).val := by
    intro u
    induction u with
    | nil =>
      change (⟨1, by rw [hNnum]; omega⟩ : Fin N.numStates) ∈
          ({⟨0, by rw [hNnum]; omega⟩} : Set (Fin N.numStates)) ↔ _
      simp only [Set.mem_singleton_iff, Fin.ext_iff, List.length_nil]
      constructor
      · intro h; omega
      · rintro ⟨i, hi, hlt, _⟩; omega
    | cons c u ih =>
      refine (nfa_mem_evalFrom_cons N.toNFA _ c u _).trans ?_
      have hstep0 : ∀ s : Fin N.numStates, s ∈ N.toNFA.step ⟨0, by rw [hNnum]; omega⟩ c ↔
          s.val = 0 ∨ ∃ (i : ℕ) (hi : i < n), c.val ≠ (t[i]'hi).val ∧ s.val = 1 + (n - i) := by
        intro s
        refine (N.mem_toNFA_step _ s c).trans ?_
        simp only [N, badEndNFA, List.mem_append, List.mem_map, List.mem_range, List.mem_flatMap,
          List.mem_filter, decide_eq_true_eq, Prod.mk.injEq]
        constructor
        · rintro ((⟨c0, _, _, _, h3⟩ | ⟨i, hi, c0, ⟨_, hne⟩, _, h2, h3⟩) | ⟨_, _, _, _, h1, _, _⟩)
          · exact Or.inl h3.symm
          · rw [List.getD_eq_getElem _ (q + 1) (by simp [hi]), List.getElem_map] at hne
            exact Or.inr ⟨i, hi, h2 ▸ hne, h3.symm⟩
          · omega
        · rintro (hs0 | ⟨i, hi, hne, hsi⟩)
          · left; left; exact ⟨c.val, c.isLt, trivial, rfl, hs0.symm⟩
          · left; right
            refine ⟨i, hi, c.val, ⟨c.isLt, ?_⟩, trivial, rfl, hsi.symm⟩
            rw [List.getD_eq_getElem _ (q + 1) (by simpa [n] using hi), List.getElem_map]
            exact hne
      constructor
      · rintro ⟨s, hs, hrest⟩
        rcases (hstep0 s).mp hs with hs0 | ⟨i, hi, hne, hsi⟩
        · have hseq : s = ⟨0, by rw [hNnum]; omega⟩ := Fin.ext hs0
          rw [hseq] at hrest
          obtain ⟨i, hi, hlt, hne'⟩ := ih.mp hrest
          refine ⟨i, hi, by simp; omega, ?_⟩
          have hidx : u.length - (n - i) = (u.length - 1 - (n - i)) + 1 := by omega
          simp only [List.length_cons, Nat.add_sub_cancel, hidx, List.getElem_cons_succ]
          exact hne'
        · have hseq : s = ⟨1 + (n - i), by rw [hNnum]; omega⟩ := Fin.ext hsi
          rw [hseq] at hrest
          have hlen := (hcnt (n - i) (by omega) u).mp hrest
          refine ⟨i, hi, by simp; omega, ?_⟩
          have hidx : u.length - (n - i) = 0 := by omega
          simp only [List.length_cons, Nat.add_sub_cancel, hidx, List.getElem_cons_zero]
          exact hne
      · rintro ⟨i, hi, hlt, hne⟩
        by_cases hlen : u.length = n - i
        · have hidx : (c :: u).length - 1 - (n - i) = 0 := by simp [hlen]
          simp only [hidx, List.getElem_cons_zero] at hne
          refine ⟨⟨1 + (n - i), by rw [hNnum]; omega⟩,
            (hstep0 _).mpr (Or.inr ⟨i, hi, hne, rfl⟩), ?_⟩
          exact (hcnt (n - i) (by omega) u).mpr hlen
        · have hlt' : n - i < u.length := by simp at hlt; omega
          have hidx : (c :: u).length - 1 - (n - i) = (u.length - 1 - (n - i)) + 1 := by
            simp; omega
          simp only [hidx, List.getElem_cons_succ] at hne
          exact ⟨⟨0, by rw [hNnum]; omega⟩, (hstep0 _).mpr (Or.inl rfl), ih.mpr ⟨i, hi, hlt', hne⟩⟩
  refine Set.ext fun (z : List (Fin (q + 1))) => ?_
  have hmem : (z : List (Fin N.alphaSize)) ∈ N.language ↔
      ∃ qf ∈ N.toNFA.accept, qf ∈ N.toNFA.evalFrom N.toNFA.start z :=
    (N.mem_language_iff z).trans (NFA.mem_accepts (M := N.toNFA) (x := z))
  refine hmem.trans ?_
  have hstep_start : (∃ qf ∈ N.toNFA.accept, qf ∈ N.toNFA.evalFrom N.toNFA.start z) ↔
      ⟨1, by rw [hNnum]; omega⟩ ∈ N.toNFA.evalFrom {⟨0, by rw [hNnum]; omega⟩} z := by
    constructor
    · rintro ⟨qf, hqfa, hqfe⟩
      have hqf_eq : qf = ⟨1, by rw [hNnum]; omega⟩ := by
        have hm := (N.mem_toNFA_accept qf).mp hqfa
        simp only [N, badEndNFA, List.mem_singleton] at hm
        exact Fin.ext hm
      obtain ⟨s0, hs0, hfe⟩ := (nfa_mem_evalFrom_iff N.toNFA N.toNFA.start z qf).mp hqfe
      have hs0_eq : s0 = ⟨0, by rw [hNnum]; omega⟩ := by
        have hm := (N.mem_toNFA_start s0).mp hs0
        simp only [N, badEndNFA, List.mem_singleton] at hm
        exact Fin.ext hm
      rwa [hqf_eq, hs0_eq] at hfe
    · intro h
      have h1a : (⟨1, by rw [hNnum]; omega⟩ : Fin N.numStates) ∈ N.toNFA.accept :=
        (N.mem_toNFA_accept _).mpr (by simp [N, badEndNFA])
      have h0s : (⟨0, by rw [hNnum]; omega⟩ : Fin N.numStates) ∈ N.toNFA.start :=
        (N.mem_toNFA_start _).mpr (by simp [N, badEndNFA])
      exact ⟨⟨1, by rw [hNnum]; omega⟩, h1a,
        (nfa_mem_evalFrom_iff N.toNFA N.toNFA.start z _).mpr ⟨⟨0, by rw [hNnum]; omega⟩, h0s, h⟩⟩
  exact hstep_start.trans (hfrom0 z)

/-- `(q + 2)`-state NFA detecting an illegal adjacent pair `(a, b)` inside some block
(`¬ H.Adj a b`). -/
@[expose] def badEdgeNFA (q : ℕ) (H : Digraph (Fin q)) [DecidableRel H.Adj] : NFAInstance where
  alphaSize := q + 1
  numStates := q + 2
  start := [0]
  accept := [q + 1]
  trans :=
    ((List.range (q + 1)).map fun c => (0, c, 0)) ++
    ((List.range q).map fun a => (0, a, 1 + a)) ++
    ((List.range q).flatMap fun a =>
      (List.range q).flatMap fun b =>
        if h : a < q ∧ b < q then
          if H.Adj ⟨a, h.1⟩ ⟨b, h.2⟩ then [] else [(1 + a, b, q + 1)]
        else []) ++
    ((List.range (q + 1)).map fun c => (q + 1, c, q + 1))

theorem badEdgeNFA_language (q : ℕ) (H : Digraph (Fin q)) [DecidableRel H.Adj] :
    (badEdgeNFA q H).language =
      {z : List (Fin (q + 1)) |
        ∃ (p : ℕ) (hp : p + 1 < z.length) (a b : Fin q),
          (z[p]'(by omega)).val = a.val ∧ (z[p + 1]'hp).val = b.val ∧ ¬ H.Adj a b} := by
  set N := badEdgeNFA q H
  have hNnum : N.numStates = q + 2 := rfl
  have hsink : ∀ u : List (Fin (q + 1)),
      ⟨q + 1, by rw [hNnum]; omega⟩ ∈ N.toNFA.evalFrom {⟨q + 1, by rw [hNnum]; omega⟩} u := by
    intro u
    induction u with
    | nil => exact Set.mem_singleton _
    | cons c u ih =>
      refine (nfa_mem_evalFrom_cons N.toNFA _ c u _).mpr
        ⟨⟨q + 1, by rw [hNnum]; omega⟩, ?_, ih⟩
      refine (N.mem_toNFA_step _ _ c).mpr ?_
      simp only [N, badEdgeNFA, List.mem_append, List.mem_map, List.mem_range]
      right
      exact ⟨c.val, c.isLt, rfl⟩
  have hfromA : ∀ (a : Fin q) (u : List (Fin (q + 1))),
      ⟨q + 1, by rw [hNnum]; omega⟩ ∈ N.toNFA.evalFrom {⟨1 + a.val, by rw [hNnum]; omega⟩} u ↔
        ∃ (b : Fin q) (rest : List (Fin (q + 1))),
          u = ⟨b.val, by omega⟩ :: rest ∧ ¬ H.Adj a b := by
    intro a u
    cases u with
    | nil =>
      change (⟨q + 1, by rw [hNnum]; omega⟩ : Fin N.numStates) ∈
          ({⟨1 + a.val, by rw [hNnum]; omega⟩} : Set (Fin N.numStates)) ↔ _
      simp only [Set.mem_singleton_iff, Fin.ext_iff, reduceCtorEq, false_and, exists_false,
        iff_false]
      omega
    | cons c rest =>
      refine (nfa_mem_evalFrom_cons N.toNFA _ c rest _).trans ?_
      have hstepA : ∀ s : Fin N.numStates, s ∈ N.toNFA.step ⟨1 + a.val, by rw [hNnum]; omega⟩ c ↔
          s.val = q + 1 ∧ ∃ b : Fin q, c.val = b.val ∧ ¬ H.Adj a b := by
        intro s
        refine (N.mem_toNFA_step _ s c).trans ?_
        simp only [N, badEdgeNFA, List.mem_append, List.mem_map, List.mem_range, List.mem_flatMap,
          Prod.mk.injEq]
        constructor
        · rintro (((⟨_, _, h1, _, _⟩ | ⟨_, _, h1, _, _⟩) | ⟨a0, ha0, b0, hb0, hm⟩) |
            ⟨_, _, h1, _, _⟩)
          · omega
          · omega
          · rw [dite_eq_left_of_eq_true (eq_true ⟨ha0, hb0⟩)] at hm
            split_ifs at hm with hadj
            · simp at hm
            · simp only [List.mem_singleton, Prod.mk.injEq] at hm
              have ha_eq : a = ⟨a0, ha0⟩ := Fin.ext (by have := hm.1; dsimp; omega)
              exact ⟨hm.2.2, ⟨b0, hb0⟩, hm.2.1, ha_eq ▸ hadj⟩
          · omega
        · rintro ⟨hs, b, hcb, hnot⟩
          left; right
          refine ⟨a.val, a.isLt, b.val, b.isLt, ?_⟩
          rw [dite_eq_left_of_eq_true (eq_true ⟨a.isLt, b.isLt⟩)]
          simp only [hnot, ↓reduceIte, List.mem_singleton, Prod.mk.injEq]
          exact ⟨trivial, hcb, hs⟩
      constructor
      · rintro ⟨s, hs, _⟩
        obtain ⟨_, b, hcb, hnot⟩ := (hstepA s).mp hs
        exact ⟨b, rest, by rw [show c = ⟨b.val, by omega⟩ from Fin.ext hcb], hnot⟩
      · rintro ⟨b, rest', hEq, hnot⟩
        obtain ⟨rfl, rfl⟩ := List.cons.inj hEq
        exact ⟨⟨q + 1, by rw [hNnum]; omega⟩, (hstepA _).mpr ⟨rfl, b, rfl, hnot⟩, hsink rest⟩
  have hfrom0 : ∀ u : List (Fin (q + 1)),
      ⟨q + 1, by rw [hNnum]; omega⟩ ∈ N.toNFA.evalFrom {⟨0, by rw [hNnum]; omega⟩} u ↔
        ∃ (p : ℕ) (hp : p + 1 < u.length) (a b : Fin q),
          (u[p]'(by omega)).val = a.val ∧ (u[p + 1]'hp).val = b.val ∧ ¬ H.Adj a b := by
    intro u
    induction u with
    | nil =>
      change (⟨q + 1, by rw [hNnum]; omega⟩ : Fin N.numStates) ∈
          ({⟨0, by rw [hNnum]; omega⟩} : Set (Fin N.numStates)) ↔ _
      simp only [Set.mem_singleton_iff, Fin.ext_iff, List.length_nil]
      constructor
      · intro h; omega
      · rintro ⟨_, hp, _⟩; omega
    | cons c u ih =>
      refine (nfa_mem_evalFrom_cons N.toNFA _ c u _).trans ?_
      have hstep0 : ∀ s : Fin N.numStates, s ∈ N.toNFA.step ⟨0, by rw [hNnum]; omega⟩ c ↔
          s.val = 0 ∨ ∃ a : Fin q, c.val = a.val ∧ s.val = 1 + a.val := by
        intro s
        refine (N.mem_toNFA_step _ s c).trans ?_
        simp only [N, badEdgeNFA, List.mem_append, List.mem_map, List.mem_range, List.mem_flatMap,
          Prod.mk.injEq]
        constructor
        · rintro (((⟨_, _, _, _, h3⟩ | ⟨a0, ha0, _, h2, h3⟩) | ⟨a0, ha0, b0, hb0, hm⟩) |
            ⟨_, _, h1, _, _⟩)
          · exact Or.inl h3.symm
          · exact Or.inr ⟨⟨a0, ha0⟩, h2.symm, h3.symm⟩
          · rw [dite_eq_left_of_eq_true (eq_true ⟨ha0, hb0⟩)] at hm
            split_ifs at hm <;> simp at hm
            omega
          · omega
        · rintro (hs0 | ⟨a, hca, hsa⟩)
          · left; left; left; exact ⟨c.val, c.isLt, trivial, rfl, hs0.symm⟩
          · left; left; right; exact ⟨a.val, a.isLt, trivial, hca.symm, hsa.symm⟩
      constructor
      · rintro ⟨s, hs, hrest⟩
        rcases (hstep0 s).mp hs with hs0 | ⟨a, hca, hsa⟩
        · have hseq : s = ⟨0, by rw [hNnum]; omega⟩ := Fin.ext hs0
          rw [hseq] at hrest
          obtain ⟨p, hp, a, b, ha, hb, hnot⟩ := ih.mp hrest
          exact ⟨p + 1, by simp; omega, a, b, ha, hb, hnot⟩
        · have hseq : s = ⟨1 + a.val, by rw [hNnum]; omega⟩ := Fin.ext hsa
          rw [hseq] at hrest
          obtain ⟨b, rest, rfl, hnot⟩ := (hfromA a u).mp hrest
          exact ⟨0, by simp, a, b, hca, rfl, hnot⟩
      · rintro ⟨p, hp, a, b, ha, hb, hnot⟩
        cases p with
        | zero =>
          cases u with
          | nil => simp at hp
          | cons d rest =>
            simp only [List.getElem_cons_zero, List.getElem_cons_succ] at ha hb
            refine ⟨⟨1 + a.val, by rw [hNnum]; omega⟩, (hstep0 _).mpr (Or.inr ⟨a, ha, rfl⟩), ?_⟩
            exact (hfromA a (d :: rest)).mpr
              ⟨b, rest, by rw [show d = ⟨b.val, by omega⟩ from Fin.ext hb], hnot⟩
        | succ p' =>
          simp only [List.getElem_cons_succ] at ha hb
          exact ⟨⟨0, by rw [hNnum]; omega⟩, (hstep0 _).mpr (Or.inl rfl),
            ih.mpr ⟨p', by simp at hp; omega, a, b, ha, hb, hnot⟩⟩
  refine Set.ext fun (z : List (Fin (q + 1))) => ?_
  have hmem : (z : List (Fin N.alphaSize)) ∈ N.language ↔
      ∃ qf ∈ N.toNFA.accept, qf ∈ N.toNFA.evalFrom N.toNFA.start z :=
    (N.mem_language_iff z).trans (NFA.mem_accepts (M := N.toNFA) (x := z))
  refine hmem.trans ?_
  have hstep_start : (∃ qf ∈ N.toNFA.accept, qf ∈ N.toNFA.evalFrom N.toNFA.start z) ↔
      ⟨q + 1, by rw [hNnum]; omega⟩ ∈ N.toNFA.evalFrom {⟨0, by rw [hNnum]; omega⟩} z := by
    constructor
    · rintro ⟨qf, hqfa, hqfe⟩
      have hqf_eq : qf = ⟨q + 1, by rw [hNnum]; omega⟩ := by
        have hm := (N.mem_toNFA_accept qf).mp hqfa
        simp only [N, badEdgeNFA, List.mem_singleton] at hm
        exact Fin.ext hm
      obtain ⟨s0, hs0, hfe⟩ := (nfa_mem_evalFrom_iff N.toNFA N.toNFA.start z qf).mp hqfe
      have hs0_eq : s0 = ⟨0, by rw [hNnum]; omega⟩ := by
        have hm := (N.mem_toNFA_start s0).mp hs0
        simp only [N, badEdgeNFA, List.mem_singleton] at hm
        exact Fin.ext hm
      rwa [hqf_eq, hs0_eq] at hfe
    · intro h
      have hqa : (⟨q + 1, by rw [hNnum]; omega⟩ : Fin N.numStates) ∈ N.toNFA.accept :=
        (N.mem_toNFA_accept _).mpr (by simp [N, badEdgeNFA])
      have h0s : (⟨0, by rw [hNnum]; omega⟩ : Fin N.numStates) ∈ N.toNFA.start :=
        (N.mem_toNFA_start _).mpr (by simp [N, badEdgeNFA])
      exact ⟨⟨q + 1, by rw [hNnum]; omega⟩, hqa,
        (nfa_mem_evalFrom_iff N.toNFA N.toNFA.start z _).mpr
          ⟨⟨0, by rw [hNnum]; omega⟩, h0s, h⟩⟩
  exact hstep_start.trans (hfrom0 z)

end Papers.arxiv_1512_08168
