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
public import Papers.arxiv_1512_08168.DFAPangramCover
public import Papers.arxiv_1512_08168.NFACoverPSPACE
public import Papers.arxiv_1512_08168.CFGPCPBase
public import Papers.arxiv_1512_08168.CFGPCPUniv
public import Mathlib.Computability.Reduce

import Mathlib.Data.List.GetD

/-!
# Pangram-Cover Problems: Undecidability for CFG (Section 4, Theorem 4.2)

Formalization of Inaba's reduction `g ↦ w · L(g) ∪ NS_w` (`cfgUnivToCover`) establishing
undecidability of `CFGPangramCover`, re-exporting all Section 4 results (`DFAPangramCover`,
`NFACoverPSPACE`, `CFGPCPUniv`).
-/

public section

namespace Papers.arxiv_1512_08168

private theorem cfgDerives_append {T : Type*} {G : ContextFreeGrammar T}
    {u₁ v₁ u₂ v₂ : List (Symbol T G.NT)}
    (h1 : G.Derives u₁ v₁) (h2 : G.Derives u₂ v₂) :
    G.Derives (u₁ ++ u₂) (v₁ ++ v₂) :=
  (h1.append_right u₂).trans (h2.append_left v₁)

open Cslib.PostCorrespondence

/-- Many-one reduction from `CFGUniversality` to `CFGPangramCover`: prepends a fixed
pangram `w_0` to `L(g)` and unions with all non-`w_0`-prefixed strings (`main.tex:290-303`). -/
@[expose] def cfgUnivToCover (g : CFGInstance) : CFGInstance :=
  let a := g.alphaSize
  let m := g.numNT + 1
  let sNew := m
  let nsNT := m + 1
  let anyNT := m + 2
  let wSyms : List (Bool × ℕ) := (List.range a).map fun c => (false, c)
  let validOrig := g.rules.filter fun r =>
    decide (r.1 < m) && r.2.all fun s =>
      if s.1 then decide (s.2 < m) else decide (s.2 < a)
  let startRules : List (ℕ × List (Bool × ℕ)) :=
    [(sNew, wSyms ++ [(true, g.initial % m)]), (sNew, [(true, nsNT)])]
  let anyRules : List (ℕ × List (Bool × ℕ)) :=
    (anyNT, []) :: (List.range a).map fun c => (anyNT, [(false, c), (true, anyNT)])
  let nsShort : List (ℕ × List (Bool × ℕ)) :=
    (List.range a).map fun k => (nsNT, (List.range k).map fun i => (false, i))
  let nsMis : List (ℕ × List (Bool × ℕ)) :=
    (List.range a).flatMap fun j =>
      (List.range a).flatMap fun c =>
        if c == j then []
        else [(nsNT, (List.range j).map (fun i => (false, i)) ++ [(false, c), (true, anyNT)])]
  { alphaSize := a
    numNT := g.numNT + 3
    initial := sNew
    rules := validOrig ++ startRules ++ anyRules ++ nsShort ++ nsMis }

private theorem primrec_cfgUnivToCover : Primrec cfgUnivToCover := by
  unfold cfgUnivToCover
  have ha : Primrec CFGInstance.alphaSize := primrec_cfg_alphaSize
  have hm : Primrec (fun g : CFGInstance => g.numNT + 1) :=
    Primrec.nat_add.comp primrec_cfg_numNT (Primrec.const 1)
  have hnumNT : Primrec (fun g : CFGInstance => g.numNT + 3) :=
    Primrec.nat_add.comp primrec_cfg_numNT (Primrec.const 3)
  have hinit : Primrec (fun g : CFGInstance => g.initial % (g.numNT + 1)) :=
    Primrec.nat_mod.comp primrec_cfg_initial hm
  have hvalidSym : Primrec (fun p : (ℕ × ℕ) × (Bool × ℕ) =>
      if p.2.1 then decide (p.2.2 < p.1.2) else decide (p.2.2 < p.1.1)) := by
    have hltM : Primrec (fun p : (ℕ × ℕ) × (Bool × ℕ) => decide (p.2.2 < p.1.2)) :=
      (Primrec.ite (Primrec.nat_lt.comp (Primrec.snd.comp Primrec.snd)
          (Primrec.snd.comp Primrec.fst))
        (Primrec.const true) (Primrec.const false)).of_eq fun p => by
        by_cases h : p.2.2 < p.1.2 <;> simp [h]
    have hltA : Primrec (fun p : (ℕ × ℕ) × (Bool × ℕ) => decide (p.2.2 < p.1.1)) :=
      (Primrec.ite (Primrec.nat_lt.comp (Primrec.snd.comp Primrec.snd)
          (Primrec.fst.comp Primrec.fst))
        (Primrec.const true) (Primrec.const false)).of_eq fun p => by
        by_cases h : p.2.2 < p.1.1 <;> simp [h]
    exact Primrec.ite (Primrec.eq.comp (Primrec.fst.comp Primrec.snd) (Primrec.const true))
      hltM hltA
  have hallValid : Primrec (fun p : (ℕ × ℕ) × List (Bool × ℕ) =>
      p.2.all fun s => if s.1 then decide (s.2 < p.1.2) else decide (s.2 < p.1.1)) := by
    have hsymP : PrimrecPred (fun q : ((ℕ × ℕ) × List (Bool × ℕ)) × (Bool × ℕ) =>
        (if q.2.1 then decide (q.2.2 < q.1.1.2) else decide (q.2.2 < q.1.1.1)) = true) :=
      Primrec.eq.comp
        (hvalidSym.comp (Primrec.pair (Primrec.fst.comp Primrec.fst) Primrec.snd))
        (Primrec.const true)
    have hflat : Primrec (fun p : (ℕ × ℕ) × List (Bool × ℕ) =>
        (p.2.flatMap fun s =>
          if (if s.1 then decide (s.2 < p.1.2) else decide (s.2 < p.1.1)) then []
          else [true]).length) :=
      Primrec.list_length.comp
        (Primrec.list_flatMap Primrec.snd
          (Primrec.ite hsymP (Primrec.const []) (Primrec.const [true])))
    refine (Primrec.ite (Primrec.eq.comp hflat (Primrec.const 0))
      (Primrec.const true) (Primrec.const false)).of_eq fun p => ?_
    induction p.2 with
    | nil => rfl
    | cons s l ih =>
      simp only [List.all_cons, List.flatMap_cons, List.length_append]
      by_cases hs : (if s.1 then decide (s.2 < p.1.2) else decide (s.2 < p.1.1)) = true
      · simp only [hs, ↓reduceIte, List.length_nil, Nat.zero_add, Bool.true_and]
        exact ih
      · simp only [hs, ↓reduceIte, List.length_cons, List.length_nil, Bool.false_eq_true,
          Bool.false_and]
        simp
  have hvalidOrig : Primrec (fun g : CFGInstance =>
      g.rules.filter fun r =>
        decide (r.1 < g.numNT + 1) && r.2.all fun s =>
          if s.1 then decide (s.2 < g.numNT + 1) else decide (s.2 < g.alphaSize)) := by
    have hf : Primrec (fun g : CFGInstance =>
        g.rules.flatMap fun r =>
          if decide (r.1 < g.numNT + 1) && r.2.all (fun s =>
              if s.1 then decide (s.2 < g.numNT + 1) else decide (s.2 < g.alphaSize)) then [r]
          else []) := by
      refine Primrec.list_flatMap primrec_cfg_rules ?_
      have hlt : Primrec (fun p : CFGInstance × (ℕ × List (Bool × ℕ)) =>
          decide (p.2.1 < p.1.numNT + 1)) :=
        (Primrec.ite (Primrec.nat_lt.comp (Primrec.fst.comp Primrec.snd) (hm.comp Primrec.fst))
          (Primrec.const true) (Primrec.const false)).of_eq fun p => by
          by_cases h : p.2.1 < p.1.numNT + 1 <;> simp [h]
      have hcondB : Primrec (fun p : CFGInstance × (ℕ × List (Bool × ℕ)) =>
          decide (p.2.1 < p.1.numNT + 1) && p.2.2.all (fun s =>
            if s.1 then decide (s.2 < p.1.numNT + 1) else decide (s.2 < p.1.alphaSize))) :=
        Primrec.and.comp hlt
          (hallValid.comp
            (Primrec.pair (Primrec.pair (ha.comp Primrec.fst) (hm.comp Primrec.fst))
              (Primrec.snd.comp Primrec.snd)))
      exact Primrec.ite (Primrec.eq.comp hcondB (Primrec.const true))
        (Primrec.list_cons.comp Primrec.snd (Primrec.const [])) (Primrec.const [])
    refine hf.of_eq fun g => ?_
    induction g.rules with
    | nil => rfl
    | cons r rs ih =>
      simp only [List.filter_cons, List.flatMap_cons]
      split_ifs <;> simp [ih]
  have hwSyms : Primrec (fun n : ℕ => (List.range n).map fun c => (false, c)) :=
    Primrec.list_map primrec_list_range (Primrec.pair (Primrec.const false) Primrec.snd)
  have hstart : Primrec (fun g : CFGInstance =>
      [(g.numNT + 1, (List.range g.alphaSize).map (fun c => (false, c)) ++
          [(true, g.initial % (g.numNT + 1))]),
       (g.numNT + 1, [(true, g.numNT + 1 + 1)])]) :=
    Primrec.list_cons.comp
      (Primrec.pair hm
        (Primrec.list_append.comp (hwSyms.comp ha)
          (Primrec.list_cons.comp (Primrec.pair (Primrec.const true) hinit) (Primrec.const []))))
      (Primrec.list_cons.comp
        (Primrec.pair hm
          (Primrec.list_cons.comp
            (Primrec.pair (Primrec.const true) (Primrec.nat_add.comp hm (Primrec.const 1)))
            (Primrec.const [])))
        (Primrec.const []))
  have hany : Primrec (fun g : CFGInstance =>
      (g.numNT + 1 + 2, ([] : List (Bool × ℕ))) ::
        (List.range g.alphaSize).map fun c =>
          (g.numNT + 1 + 2, [(false, c), (true, g.numNT + 1 + 2)])) := by
    have hanyNT := Primrec.nat_add.comp hm (Primrec.const 2)
    refine Primrec.list_cons.comp (Primrec.pair hanyNT (Primrec.const [])) ?_
    refine Primrec.list_map (primrec_list_range.comp ha) ?_
    exact Primrec.pair (hanyNT.comp Primrec.fst)
      (Primrec.list_cons.comp (Primrec.pair (Primrec.const false) Primrec.snd)
        (Primrec.list_cons.comp (Primrec.pair (Primrec.const true) (hanyNT.comp Primrec.fst))
          (Primrec.const [])))
  have hnsShort : Primrec (fun g : CFGInstance =>
      (List.range g.alphaSize).map fun k =>
        (g.numNT + 1 + 1, (List.range k).map fun i => (false, i))) := by
    have hnsNT := Primrec.nat_add.comp hm (Primrec.const 1)
    refine Primrec.list_map (primrec_list_range.comp ha) ?_
    exact Primrec.pair (hnsNT.comp Primrec.fst) (hwSyms.comp Primrec.snd)
  have hnsMisAux : Primrec (fun q : (ℕ × ℕ) × ℕ =>
      (List.range q.1.1).flatMap fun j =>
        (List.range q.1.1).flatMap fun c =>
          if c == j then []
          else [(q.1.2,
            (List.range j).map (fun i => (false, i)) ++ [(false, c), (true, q.2)])]) := by
    have hinner : Primrec₂ (fun (y : ((ℕ × ℕ) × ℕ) × ℕ) (c : ℕ) =>
        if c = y.2 then ([] : List (ℕ × List (Bool × ℕ)))
        else [(y.1.1.2,
          (List.range y.2).map (fun i => (false, i)) ++ [(false, c), (true, y.1.2)])]) :=
      Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.snd.comp Primrec.fst))
        (Primrec.const [])
        (Primrec.list_cons.comp
          (Primrec.pair (Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
            (Primrec.list_append.comp (hwSyms.comp (Primrec.snd.comp Primrec.fst))
              (Primrec.list_cons.comp (Primrec.pair (Primrec.const false) Primrec.snd)
                (Primrec.list_cons.comp
                  (Primrec.pair (Primrec.const true)
                    (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
                  (Primrec.const [])))))
          (Primrec.const []))
    have hmid : Primrec₂ (fun (q : (ℕ × ℕ) × ℕ) (j : ℕ) =>
        (List.range q.1.1).flatMap fun c =>
          if c == j then []
          else [(q.1.2,
            (List.range j).map (fun i => (false, i)) ++ [(false, c), (true, q.2)])]) :=
      (Primrec.list_flatMap
        (primrec_list_range.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
        hinner).of_eq fun y => by
        congr 1; funext c; by_cases h : c = y.2 <;> simp [h]
    exact Primrec.list_flatMap (primrec_list_range.comp (Primrec.fst.comp Primrec.fst)) hmid
  have hnsMis : Primrec (fun g : CFGInstance =>
      (List.range g.alphaSize).flatMap fun j =>
        (List.range g.alphaSize).flatMap fun c =>
          if c == j then []
          else [(g.numNT + 1 + 1,
            (List.range j).map (fun i => (false, i)) ++
              [(false, c), (true, g.numNT + 1 + 2)])]) :=
    hnsMisAux.comp (Primrec.pair (Primrec.pair ha (Primrec.nat_add.comp hm (Primrec.const 1)))
      (Primrec.nat_add.comp hm (Primrec.const 2)))
  have hrules := Primrec.list_append.comp
    (Primrec.list_append.comp
      (Primrec.list_append.comp
        (Primrec.list_append.comp hvalidOrig hstart) hany) hnsShort) hnsMis
  exact primrec_cfg_mk.comp (Primrec.pair ha (Primrec.pair hnumNT (Primrec.pair hm hrules)))

/-- Exact language characterization of `cfgUnivToCover g`:
`L(cfgUnivToCover g) = (w · L(g)) ∪ NS_w` where `w = List.finRange g.alphaSize`
(`main.tex:301-311`). -/
theorem cfgUnivToCover_language (g : CFGInstance) :
    (cfgUnivToCover g).language =
      {u : List (Fin g.alphaSize) | ∃ z ∈ g.language, u = List.finRange g.alphaSize ++ z} ∪
      {u : List (Fin g.alphaSize) | ¬ (List.finRange g.alphaSize <+: u)} := by
  set G := cfgUnivToCover g
  set a := g.alphaSize
  set m := g.numNT + 1
  have hG_a : G.alphaSize = a := rfl
  have hG_m : G.numNT + 1 = m + 3 := by simp [G, cfgUnivToCover, m]
  let liftNT (x : Fin m) : Fin (g.numNT + 4) := ⟨x.val, by omega⟩
  let liftSym : Symbol (Fin a) (Fin m) → Symbol (Fin a) (Fin (g.numNT + 4))
    | .terminal t => .terminal t
    | .nonterminal x => .nonterminal (liftNT x)
  have hlift_inj : Function.Injective liftSym := by
    intro x y h
    cases x with
    | terminal a =>
      cases y with
      | terminal b => exact congrArg Symbol.terminal (Symbol.terminal.inj h)
      | nonterminal _ => cases h
    | nonterminal a =>
      cases y with
      | terminal _ => cases h
      | nonterminal b =>
        have h' : Symbol.nonterminal (liftNT a) = Symbol.nonterminal (liftNT b) := h
        have hval : (liftNT a).val = (liftNT b).val := congrArg Fin.val (Symbol.nonterminal.inj h')
        exact congrArg Symbol.nonterminal (Fin.ext hval)
  have hrule_of : ∀ (lhs : Fin (g.numNT + 4)) (rhs : List (Symbol (Fin a) (Fin (g.numNT + 4)))),
      (lhs.val, rhs.map CFGInstance.encodeSymbol) ∈ G.rules →
      (⟨lhs, rhs⟩ : ContextFreeRule (Fin a) (Fin (g.numNT + 4))) ∈ G.toCFG.rules :=
    fun lhs rhs hmem => G.mem_toCFG_rules_iff.mpr hmem
  have henc_inj : Function.Injective (CFGInstance.encodeSymbol (a := a) (m := g.numNT + 3)) := by
    intro x y h
    cases x <;> cases y <;>
      simp only [CFGInstance.encodeSymbol_terminal, CFGInstance.encodeSymbol_nonterminal,
        Prod.mk.injEq, true_and, Bool.false_eq_true, Bool.true_eq_false, false_and] at h
    · exact congrArg Symbol.terminal (Fin.ext h)
    · exact congrArg Symbol.nonterminal (Fin.ext h)
  have helim : ∀ (A : Fin (g.numNT + 4)) (u : List (Fin a)),
      G.toCFG.Derives [.nonterminal A] (u.map .terminal) →
      ∃ r : ContextFreeRule (Fin a) (Fin (g.numNT + 4)),
        r ∈ G.toCFG.rules ∧ r.input = A ∧ G.toCFG.Derives r.output (u.map .terminal) :=
    fun _ _ h => cfg_derives_nonterminal_elim h
  have hsplit : ∀ {α β : List (Symbol (Fin a) (Fin (g.numNT + 4)))} {u : List (Fin a)},
      G.toCFG.Derives (α ++ β) (u.map .terminal) →
      ∃ w₁ w₂ : List (Fin a), u = w₁ ++ w₂ ∧
        G.toCFG.Derives α (w₁.map .terminal) ∧ G.toCFG.Derives β (w₂.map .terminal) :=
    fun h => cfg_derives_append_terminals h
  have hterms : ∀ (l₁ l₂ : List (Fin a)),
      G.toCFG.Derives (l₁.map .terminal) (l₂.map .terminal) → l₂ = l₁ := by
    intro l₁
    induction l₁ with
    | nil =>
      intro l₂ hd'
      rcases hd'.eq_or_head with hEq | ⟨_, hp, _⟩
      · exact List.map_eq_nil_iff.mp hEq.symm
      · obtain ⟨_, _, hrw⟩ := hp
        obtain ⟨p, q, hpq, _⟩ := hrw.exists_parts
        change [] = p ++ _ ++ q at hpq
        cases p <;> simp at hpq
    | cons x xs ihx =>
      intro l₂ hd'
      obtain ⟨a₁, a₂, rfl, ha₁, ha₂⟩ :=
        hsplit (α := [.terminal x]) (β := xs.map .terminal) hd'
      obtain rfl := cfg_derives_terminal_singleton ha₁
      rw [ihx a₂ ha₂]; rfl
  -- Rules with LHS `< m` in `G` are precisely lifted rules of `g`.
  have horig_rule_iff : ∀ (r : ContextFreeRule (Fin a) (Fin (g.numNT + 4))),
      r.input.val < m →
      (r ∈ G.toCFG.rules ↔
        ∃ r₀ : ContextFreeRule (Fin a) (Fin m), r₀ ∈ g.toCFG.rules ∧
          r.input = liftNT r₀.input ∧ r.output = r₀.output.map liftSym) := by
    intro r hlt
    have hmem_r : r ∈ G.toCFG.rules ↔
        (r.input.val, r.output.map CFGInstance.encodeSymbol) ∈ G.rules := G.mem_toCFG_rules_iff
    rw [hmem_r]
    constructor
    · intro hmem
      simp only [G, cfgUnivToCover, List.mem_append, List.mem_filter, List.mem_cons,
        List.not_mem_nil, or_false, List.mem_map, List.mem_flatMap, List.mem_range,
        Prod.mk.injEq, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hmem
      have hfilt : (r.input.val, r.output.map CFGInstance.encodeSymbol) ∈ g.rules ∧
          (∀ s ∈ r.output.map CFGInstance.encodeSymbol,
            if s.1 then s.2 < m else s.2 < a) := by
        rcases hmem with ((((h | h) | h) | h) | h)
        · refine ⟨h.1, fun s hs => ?_⟩
          have h2 := h.2.2 s (List.mem_map.mp hs)
          rcases s with ⟨b, val⟩
          cases b <;>
            simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at h2 ⊢ <;> omega
        · rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
        · rcases h with ⟨h1, _⟩ | ⟨_, _, h1, _⟩ <;> omega
        · obtain ⟨_, _, h1, _⟩ := h; omega
        · obtain ⟨_, _, _, _, h2⟩ := h
          split_ifs at h2 with hc
          · simp at h2
          · simp only [List.mem_singleton, Prod.mk.injEq] at h2; omega
      have hsym_lt : ∀ s ∈ r.output,
        match s with | .terminal _ => True | .nonterminal x => x.val < m := by
        intro s hs
        have h2 := hfilt.2 (CFGInstance.encodeSymbol s) (List.mem_map_of_mem hs)
        cases s with
        | terminal _ => trivial
        | nonterminal x => simpa using h2
      let lowerSym : (s : Symbol (Fin a) (Fin (g.numNT + 4))) →
          (match s with | .terminal _ => True | .nonterminal x => x.val < m) →
          Symbol (Fin a) (Fin m)
        | .terminal t, _ => .terminal t
        | .nonterminal x, hx => .nonterminal ⟨x.val, hx⟩
      let rhs₀ : List (Symbol (Fin a) (Fin m)) := r.output.pmap lowerSym hsym_lt
      have hrhs_eq : rhs₀.map liftSym = r.output := by
        have haux : ∀ (l : List (Symbol (Fin a) (Fin (g.numNT + 4))))
            (hl : ∀ s ∈ l, match s with | .terminal _ => True | .nonterminal x => x.val < m),
            (l.pmap lowerSym hl).map liftSym = l := by
          intro l
          induction l with
          | nil => intro _; rfl
          | cons s l ih =>
            intro hl
            simp only [List.pmap, List.map_cons]
            congr 1
            · cases s <;> rfl
            · exact ih fun s' hs' => hl s' (List.mem_cons_of_mem _ hs')
        exact haux r.output hsym_lt
      let r₀ : ContextFreeRule (Fin a) (Fin m) := ⟨⟨r.input.val, hlt⟩, rhs₀⟩
      have henc_eq : rhs₀.map CFGInstance.encodeSymbol = r.output.map CFGInstance.encodeSymbol := by
        rw [← hrhs_eq, List.map_map]
        congr 1; funext s; cases s <;> simp [liftSym, liftNT]
      refine ⟨r₀, g.mem_toCFG_rules_iff.mpr ?_, rfl, hrhs_eq.symm⟩
      simpa [r₀, henc_eq] using hfilt.1
    · rintro ⟨r₀, hr₀, hin, hout⟩
      have hmem₀ := g.mem_toCFG_rules_iff.mp hr₀
      simp only [G, cfgUnivToCover, List.mem_append, List.mem_filter, Bool.and_eq_true,
        decide_eq_true_eq, List.all_eq_true]
      left; left; left; left
      have henc_eq : r.output.map CFGInstance.encodeSymbol =
        r₀.output.map CFGInstance.encodeSymbol := by
        rw [hout, List.map_map]
        congr 1; funext s; cases s <;> simp [liftSym, liftNT]
      refine ⟨?_, hlt, ?_⟩
      · simpa [hin, liftNT, henc_eq] using hmem₀
      · intro s hs
        rw [henc_eq] at hs
        obtain ⟨sym, _, rfl⟩ := List.mem_map.mp hs
        cases sym with
        | terminal t =>
          simp only [CFGInstance.encodeSymbol_terminal, Bool.false_eq_true, ↓reduceIte,
            decide_eq_true_eq]
          exact t.isLt
        | nonterminal x => simp [x.isLt]
  -- Original nonterminals derive exactly the same terminal words in `G` and `g`.
  have horig_der : ∀ (A : Fin m) (z : List (Fin a)),
      G.toCFG.Derives [.nonterminal (liftNT A)] (z.map .terminal) ↔
      g.toCFG.Derives [.nonterminal A] (z.map .terminal) := by
    intro A z
    constructor
    · intro hd
      have hgen : ∀ (α : List (Symbol (Fin a) (Fin m))) (β : List (Symbol (Fin a) (Fin (g.numNT +
        4)))),
          G.toCFG.Derives (α.map liftSym) β →
          ∃ α' : List (Symbol (Fin a) (Fin m)), β = α'.map liftSym ∧ g.toCFG.Derives α α' := by
        intro α β hd'
        induction hd' with
        | refl => exact ⟨α, rfl, .refl _⟩
        | tail _ hprod ih =>
          obtain ⟨α₁, rfl, hder₁⟩ := ih
          change ∃ r : ContextFreeRule (Fin a) (Fin (g.numNT + 4)),
            r ∈ G.toCFG.rules ∧ r.Rewrites (α₁.map liftSym) _ at hprod
          obtain ⟨r, hr, hrw⟩ := hprod
          obtain ⟨p, q, hpq, rfl⟩ := hrw.exists_parts
          have hmem_in : Symbol.nonterminal r.input ∈ α₁.map liftSym := by
            rw [hpq]; simp
          obtain ⟨sym, _, hsym⟩ := List.mem_map.mp hmem_in
          have hlt_in : r.input.val < m := by
            cases sym with
            | terminal _ => simp [liftSym] at hsym
            | nonterminal x =>
              have hEq : liftNT x = r.input := Symbol.nonterminal.inj hsym
              rw [← hEq]; exact x.isLt
          obtain ⟨r₀, hr₀, hin, hout⟩ := (horig_rule_iff r hlt_in).mp hr
          have hlen_p : p.length ≤ α₁.length := by
            have := congrArg List.length hpq
            simp only [List.length_map, List.length_append, List.length_singleton] at this
            omega
          let p₀ := α₁.take p.length
          let q₀ := α₁.drop (p.length + 1)
          have hp_eq : p = p₀.map liftSym := by
            have htake := congrArg (List.take p.length) hpq
            rw [List.append_assoc, List.take_left' rfl, ← List.map_take] at htake
            exact htake.symm
          have hq_eq : q = q₀.map liftSym := by
            have hdrop := congrArg (List.drop (p.length + 1)) hpq
            have hp1 : (p ++ [Symbol.nonterminal r.input]).length = p.length + 1 := by simp
            rw [← hp1, List.drop_left' rfl, hp1, ← List.map_drop] at hdrop
            exact hdrop.symm
          have hα₁_eq : α₁ = p₀ ++ [Symbol.nonterminal r₀.input] ++ q₀ := by
            apply List.map_injective_iff.mpr hlift_inj
            rw [hpq, hp_eq, hq_eq, hin]
            simp only [List.map_append, List.map_cons, List.map_nil, liftSym]
          refine ⟨p₀ ++ r₀.output ++ q₀, ?_, ?_⟩
          · rw [hp_eq, hq_eq, hout]
            simp only [List.map_append]
          · have hrw₀ : r₀.Rewrites (p₀ ++ [Symbol.nonterminal r₀.input] ++ q₀)
                (p₀ ++ r₀.output ++ q₀) := by
              clear hα₁_eq hpq hp_eq hq_eq
              induction p₀ with
              | nil => simpa using ContextFreeRule.Rewrites.head q₀
              | cons x xs ihp => simpa [List.cons_append] using ContextFreeRule.Rewrites.cons x ihp
            exact hder₁.tail ⟨r₀, hr₀, hα₁_eq.symm ▸ hrw₀⟩
      obtain ⟨α', hα', hder⟩ := hgen [.nonterminal A] (z.map .terminal) hd
      have hα'_eq : α' = z.map .terminal := by
        apply List.map_injective_iff.mpr hlift_inj
        rw [← hα', List.map_map]; rfl
      exact hα'_eq ▸ hder
    · intro hd
      have hlift_der : ∀ {α₁ α₂ : List (Symbol (Fin a) (Fin m))},
          g.toCFG.Derives α₁ α₂ →
          G.toCFG.Derives (α₁.map liftSym) (α₂.map liftSym) := by
        intro α₁ α₂ hd'
        induction hd' using Relation.ReflTransGen.head_induction_on with
        | refl => exact .refl _
        | head hprod _ ih =>
          change ∃ r₀ : ContextFreeRule (Fin a) (Fin m),
            r₀ ∈ g.toCFG.rules ∧ r₀.Rewrites _ _ at hprod
          obtain ⟨r₀, hr₀, hrw⟩ := hprod
          obtain ⟨p₀, q₀, rfl, rfl⟩ := hrw.exists_parts
          let r : ContextFreeRule (Fin a) (Fin (g.numNT + 4)) :=
            ⟨liftNT r₀.input, r₀.output.map liftSym⟩
          have hr : r ∈ G.toCFG.rules :=
            (horig_rule_iff r r₀.input.isLt).mpr ⟨r₀, hr₀, rfl, rfl⟩
          have hrew : r.Rewrites
              ((p₀ ++ [Symbol.nonterminal r₀.input] ++ q₀).map liftSym)
              ((p₀ ++ r₀.output ++ q₀).map liftSym) := by
            rw [List.map_append, List.map_append, List.map_append, List.map_append,
              List.map_singleton]
            dsimp only [liftSym]
            generalize p₀.map liftSym = ps
            generalize q₀.map liftSym = qs
            induction ps with
            | nil => simpa [r] using ContextFreeRule.Rewrites.head qs
            | cons x xs ihp => simpa [List.cons_append] using ContextFreeRule.Rewrites.cons x ihp
          exact Relation.ReflTransGen.head ⟨r, hr, hrew⟩ ih
      have h2 : (z.map Symbol.terminal).map liftSym = z.map Symbol.terminal := by
        rw [List.map_map]; rfl
      exact h2 ▸ hlift_der hd
  -- `anyNT = m + 2` generates all strings over `Fin a`.
  have hany_fwd : ∀ u : List (Fin a),
      G.toCFG.Derives [.nonterminal ⟨m + 2, by omega⟩] (u.map .terminal) := by
    intro u
    induction u with
    | nil =>
      apply Relation.ReflTransGen.single
      refine ⟨⟨⟨m + 2, by omega⟩, []⟩, hrule_of _ _ ?_, ContextFreeRule.Rewrites.input_output⟩
      simp only [G, cfgUnivToCover, m, List.mem_append, List.mem_cons]
      left; left; right; left; rfl
    | cons c u ih =>
      have hr : (⟨⟨m + 2, by omega⟩, [.terminal c, .nonterminal ⟨m + 2, by omega⟩]⟩ :
          ContextFreeRule (Fin a) (Fin (g.numNT + 4))) ∈ G.toCFG.rules := by
        apply hrule_of
        simp only [G, cfgUnivToCover, m, CFGInstance.encodeSymbol_terminal,
          CFGInstance.encodeSymbol_nonterminal, List.map_cons, List.map_nil,
          List.mem_append, List.mem_cons, List.mem_map, List.mem_range]
        left; left; right; right
        exact ⟨c.val, c.isLt, rfl⟩
      have h1 : G.toCFG.Derives [.nonterminal ⟨m + 2, by omega⟩]
          [.terminal c, .nonterminal ⟨m + 2, by omega⟩] :=
        Relation.ReflTransGen.single ⟨_, hr, ContextFreeRule.Rewrites.input_output⟩
      exact h1.trans (cfgDerives_append (.refl [.terminal c]) ih)
  -- `nsNT = m + 1` generates exactly `{u | ¬ (List.finRange a <+: u)}`.
  have hns_iff : ∀ u : List (Fin a),
      G.toCFG.Derives [.nonterminal ⟨m + 1, by omega⟩] (u.map .terminal) ↔
      ¬ (List.finRange a <+: u) := by
    intro u
    have hmap_range : ∀ k (hk : k ≤ a),
        ((List.finRange a).take k).map (fun c => CFGInstance.encodeSymbol (m :=
          g.numNT + 3) (.terminal c)) =
          (List.range k).map fun i => (false, i) := by
      intro k hk
      apply List.ext_getElem
      · simp [Nat.min_eq_left hk]
      · intro i hi1 hi2
        simp
    constructor
    · intro hd
      obtain ⟨r, hr, hrin, hrest⟩ := helim ⟨m + 1, by omega⟩ u hd
      have hrmem := G.mem_toCFG_rules_iff.mp hr
      have hrin_val : r.input.val = m + 1 := congrArg Fin.val hrin
      simp only [G, cfgUnivToCover, List.mem_append, List.mem_filter, List.mem_cons,
        List.not_mem_nil, or_false, List.mem_map, List.mem_flatMap, List.mem_range,
        Prod.mk.injEq, Bool.and_eq_true, decide_eq_true_eq] at hrmem
      rcases hrmem with ((((h | h) | h) | h) | h)
      · omega
      · rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
      · rcases h with ⟨h1, _⟩ | ⟨_, _, h1, _⟩ <;> omega
      · -- `nsShort`: `u = (List.finRange a).take k` for some `k < a`
        obtain ⟨k, hk, _, h2⟩ := h
        have hrout : r.output = ((List.finRange a).take k).map .terminal := by
          refine List.map_injective_iff.mpr henc_inj ?_
          rw [← h2, List.map_map]
          exact (hmap_range k (Nat.le_of_lt hk)).symm
        rw [hrout] at hrest
        have hu_eq : u = (List.finRange a).take k := hterms _ u hrest
        intro hpre
        have hlen := hpre.length_le
        rw [hu_eq] at hlen
        simp only [List.length_take, List.length_finRange] at hlen
        omega
      · -- `nsMis`: `u` has `c ≠ j` at position `j < a`
        obtain ⟨j, hj, c, hc, h2⟩ := h
        have hj' : j < a := hj
        have hc' : c < a := hc
        split_ifs at h2 with hcj
        · simp at h2
        · simp only [List.mem_singleton, Prod.mk.injEq] at h2
          have hrout : r.output = ((List.finRange a).take j).map .terminal ++
              [.terminal ⟨c, hc'⟩, .nonterminal ⟨m + 2, by omega⟩] := by
            refine List.map_injective_iff.mpr henc_inj ?_
            rw [h2.2, List.map_append, List.map_cons, List.map_singleton, List.map_map]
            congr 1
            · exact (hmap_range j (Nat.le_of_lt hj')).symm
            · simp [m]
          rw [hrout] at hrest
          have hsp : G.toCFG.Derives
              (((List.finRange a).take j).map .terminal ++
                ([.terminal ⟨c, hc'⟩] ++ [.nonterminal ⟨m + 2, by omega⟩]))
              (u.map .terminal) := hrest
          obtain ⟨w₁, w₂₃, rfl, hw₁, hw₂₃⟩ := hsplit hsp
          have hw₁_eq : w₁ = (List.finRange a).take j := hterms _ w₁ hw₁
          subst hw₁_eq
          obtain ⟨w₂, w₃, rfl, hw₂, _⟩ := hsplit hw₂₃
          obtain rfl := cfg_derives_terminal_singleton hw₂
          intro ⟨rest, hpre⟩
          have hget := congrArg (fun l : List (Fin a) => l[j]?) hpre
          have h1 : (List.finRange a ++ rest)[j]? = some ⟨j, hj'⟩ := by
            rw [List.getElem?_append_left (by simp [hj']),
              List.getElem?_eq_getElem (by simp [hj'])]
            simp
          have h2' : ((List.finRange a).take j ++ ([⟨c, hc'⟩] ++ w₃))[j]? = some ⟨c, hc'⟩ := by
            rw [List.getElem?_append_right (by simp)]
            simp [Nat.min_eq_left (Nat.le_of_lt hj')]
          have h12 : some (⟨j, hj'⟩ : Fin a) = some ⟨c, hc'⟩ := h1.symm.trans (hget.trans h2')
          have : j = c := congrArg Fin.val (Option.some.inj h12)
          exact hcj (by simp [this])
    · intro hnot
      -- Find first index `j < a` where `u[j]? ≠ some ⟨j, hj⟩`.
      have hex : ∃ j : ℕ, ∃ hj : j < a, u[j]? ≠ some ⟨j, hj⟩ := by
        by_contra hall
        push Not at hall
        apply hnot
        refine ⟨u.drop a, ?_⟩
        apply List.ext_getElem?
        intro i
        by_cases hi : i < a
        · rw [List.getElem?_append_left (by simp [hi]),
            List.getElem?_eq_getElem (by simp [hi])]
          simpa using (hall i hi).symm
        · rw [List.getElem?_append_right (by simp; omega)]
          simp [Nat.add_sub_cancel' (by omega : a ≤ i)]
      classical
      let j := Nat.find hex
      have hj_spec := Nat.find_spec hex
      have hj : j < a := hj_spec.1
      have hne_j : u[j]? ≠ some ⟨j, hj⟩ := hj_spec.2
      have hlt_eq : ∀ i (hi : i < j), u[i]? = some ⟨i, Nat.lt_trans hi hj⟩ := fun i hi => by
        by_contra h
        exact Nat.find_min hex hi ⟨Nat.lt_trans hi hj, h⟩
      by_cases hju : j < u.length
      · -- Mismatch at `j` with `c = u[j] ≠ j`
        let c := u[j]'hju
        have hcj : c.val ≠ j := fun heq => hne_j (by
          rw [List.getElem?_eq_getElem hju]
          exact congrArg some (Fin.ext heq))
        have hu_eq : u = (List.finRange a).take j ++ [c] ++ u.drop (j + 1) := by
          apply List.ext_getElem?
          intro i
          by_cases h1 : i < j
          · have hi_a : i < a := Nat.lt_trans h1 hj
            rw [hlt_eq i h1, List.append_assoc, List.getElem?_append_left (by simp [hi_a, h1]),
              List.getElem?_take_of_lt h1, List.getElem?_eq_getElem (by simp [hi_a])]
            simp
          · by_cases h2 : i = j
            · subst h2
              rw [List.append_assoc, List.getElem?_append_right (by simp)]
              simp [Nat.min_eq_left (Nat.le_of_lt hj), List.getElem?_eq_getElem hju, c]
            · rw [List.append_assoc, List.getElem?_append_right (by simp; omega)]
              simp only [List.length_take, List.length_finRange, Nat.min_eq_left (Nat.le_of_lt hj)]
              have hsub : i - j = (i - (j + 1)) + 1 := by omega
              rw [hsub, List.singleton_append, List.getElem?_cons_succ, List.getElem?_drop]
              congr 1; omega
        have hr : (⟨⟨m + 1, by omega⟩, ((List.finRange a).take j).map .terminal ++
            [.terminal c, .nonterminal ⟨m + 2, by omega⟩]⟩ :
            ContextFreeRule (Fin a) (Fin (g.numNT + 4))) ∈ G.toCFG.rules := by
          apply hrule_of
          simp only [G, cfgUnivToCover, m, List.mem_append, List.mem_flatMap, List.mem_range]
          right
          refine ⟨j, hj, c.val, c.isLt, ?_⟩
          have hbeq : (c.val == j) = false := beq_false_of_ne hcj
          simp only [hbeq, Bool.false_eq_true, ↓reduceIte, List.mem_singleton, Prod.mk.injEq,
            List.map_append, List.map_cons, List.map_nil, List.map_map]
          refine ⟨trivial, ?_⟩
          congr 1
          · exact hmap_range j (Nat.le_of_lt hj)
          · simp
        have hst : G.toCFG.Derives [.nonterminal ⟨m + 1, by omega⟩]
            ((((List.finRange a).take j).map .terminal ++ [.terminal c]) ++
              [.nonterminal ⟨m + 2, by omega⟩]) := by
          have h0 : G.toCFG.Derives [.nonterminal ⟨m + 1, by omega⟩]
              (((List.finRange a).take j).map .terminal ++
                [.terminal c, .nonterminal ⟨m + 2, by omega⟩]) :=
            Relation.ReflTransGen.single ⟨_, hr, ContextFreeRule.Rewrites.input_output⟩
          have hassoc : ((List.finRange a).take j).map (Symbol.terminal (N := Fin (g.numNT + 4))) ++
              [.terminal c, .nonterminal ⟨m + 2, by omega⟩] =
              (((List.finRange a).take j).map .terminal ++ [.terminal c]) ++
                [.nonterminal ⟨m + 2, by omega⟩] := by simp [List.append_assoc]
          exact hassoc ▸ h0
        have hd := cfgDerives_append
          (G := G.toCFG) (u₁ := ((List.finRange a).take j).map .terminal ++ [.terminal c])
          (.refl _) (hany_fwd (u.drop (j + 1)))
        have hmap : (((List.finRange a).take j).map (Symbol.terminal (N := Fin (g.numNT + 4))) ++
            [.terminal c]) ++ (u.drop (j + 1)).map .terminal =
            (((List.finRange a).take j ++ [c]) ++ u.drop (j + 1)).map .terminal := by
          simp [List.map_append]
        exact hu_eq.symm ▸ hmap ▸ hst.trans hd
      · -- `u.length = j < a` and `u = (List.finRange a).take j`
        have hlen_u : u.length = j := by
          have hle : u.length ≤ j := Nat.le_of_not_lt hju
          have hge : j ≤ u.length := by
            by_contra hlt
            have := hlt_eq u.length (by omega)
            rw [List.getElem?_eq_none le_rfl] at this
            cases this
          omega
        have hu_eq : u = (List.finRange a).take j := by
          apply List.ext_getElem?
          intro i
          by_cases hi : i < j
          · have hi_a : i < a := Nat.lt_trans hi hj
            rw [hlt_eq i hi, List.getElem?_take_of_lt hi, List.getElem?_eq_getElem (by simp [hi_a])]
            simp
          · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp; omega)]
        have hr : (⟨⟨m + 1, by omega⟩, ((List.finRange a).take j).map .terminal⟩ :
            ContextFreeRule (Fin a) (Fin (g.numNT + 4))) ∈ G.toCFG.rules := by
          apply hrule_of
          simp only [G, cfgUnivToCover, m, List.mem_append, List.mem_map, List.mem_range]
          left; right
          refine ⟨j, hj, ?_⟩
          simp only [Prod.mk.injEq, List.map_map]
          exact ⟨trivial, (hmap_range j (Nat.le_of_lt hj)).symm⟩
        rw [hu_eq]
        exact Relation.ReflTransGen.single ⟨_, hr, ContextFreeRule.Rewrites.input_output⟩
  -- Finally, evaluate the start symbol `sNew = m`.
  have hinit_G : G.toCFG.initial = ⟨m, by omega⟩ := by
    apply Fin.ext
    simp only [G, cfgUnivToCover, CFGInstance.toCFG_initial, m]
    exact Nat.mod_eq_of_lt (by omega)
  ext u
  rw [G.mem_language_iff]
  simp only [ContextFreeGrammar.mem_language_iff]
  rw [hinit_G]
  constructor
  · intro hd
    obtain ⟨r, hr, hrin, hrest⟩ := helim ⟨m, by omega⟩ u hd
    have hrmem := G.mem_toCFG_rules_iff.mp hr
    have hrin_m : r.input.val = m := congrArg Fin.val hrin
    simp only [G, cfgUnivToCover, List.mem_append, List.mem_filter, List.mem_cons,
      List.not_mem_nil, or_false, List.mem_map, List.mem_flatMap, List.mem_range,
      Prod.mk.injEq, Bool.and_eq_true, decide_eq_true_eq] at hrmem
    have hcases : r.output =
      (List.finRange a).map .terminal ++ [.nonterminal (liftNT g.toCFG.initial)] ∨
        r.output = [.nonterminal ⟨m + 1, by omega⟩] := by
      rcases hrmem with ((((h | h) | h) | h) | h)
      · omega
      · rcases h with ⟨_, h2⟩ | ⟨_, h2⟩
        · left
          refine List.map_injective_iff.mpr henc_inj ?_
          rw [h2, List.map_append, List.map_singleton, List.map_map]
          congr 1
          · apply List.ext_getElem
            · simp [a]
            · intro i hi1 hi2; simp
          · simp [liftNT, m]
        · right
          refine List.map_injective_iff.mpr henc_inj ?_
          rw [h2]; simp [m]
      · rcases h with ⟨h1, _⟩ | ⟨_, _, h1, _⟩ <;> omega
      · obtain ⟨_, _, h1, _⟩ := h; omega
      · obtain ⟨_, _, _, _, h2⟩ := h
        split_ifs at h2 with hc
        · simp at h2
        · simp only [List.mem_singleton, Prod.mk.injEq] at h2; omega
    rcases hcases with h1 | h2
    · rw [h1] at hrest
      obtain ⟨w₁, w₂, rfl, hw₁, hw₂⟩ := hsplit hrest
      have hw₁_eq : w₁ = List.finRange a := hterms _ w₁ hw₁
      subst hw₁_eq
      exact Or.inl ⟨w₂, (g.mem_language_iff w₂).mpr ((horig_der g.toCFG.initial w₂).mp hw₂), rfl⟩
    · rw [h2] at hrest
      exact Or.inr ((hns_iff u).mp hrest)
  · rintro (⟨z, hz, rfl⟩ | hnot)
    · have hr : (⟨⟨m, by omega⟩,
          (List.finRange a).map .terminal ++ [.nonterminal (liftNT g.toCFG.initial)]⟩ :
          ContextFreeRule (Fin a) (Fin (g.numNT + 4))) ∈ G.toCFG.rules := by
        apply hrule_of
        simp only [G, cfgUnivToCover, m, List.mem_append, List.mem_cons, Prod.mk.injEq,
          List.map_append, List.map_singleton, List.map_map]
        left; left; left; right; left
        refine ⟨trivial, ?_⟩
        congr 1
        · apply List.ext_getElem
          · simp [a]
          · intro i hi1 hi2; simp
        · simp [liftNT]
      have hst : G.toCFG.Derives [.nonterminal ⟨m, by omega⟩]
          ((List.finRange a).map .terminal ++ [.nonterminal (liftNT g.toCFG.initial)]) :=
        Relation.ReflTransGen.single ⟨_, hr, ContextFreeRule.Rewrites.input_output⟩
      have hd := cfgDerives_append
        (G := G.toCFG) (u₁ := (List.finRange a).map .terminal)
        (.refl _) ((horig_der g.toCFG.initial z).mpr ((g.mem_language_iff z).mp hz))
      have hmap : (List.finRange a).map (Symbol.terminal (N := Fin (g.numNT + 4))) ++
          z.map .terminal = (List.finRange a ++ z).map .terminal := by
        simp [List.map_append]
      exact hmap ▸ hst.trans hd
    · have hr : (⟨⟨m, by omega⟩, [.nonterminal ⟨m + 1, by omega⟩]⟩ :
          ContextFreeRule (Fin a) (Fin (g.numNT + 4))) ∈ G.toCFG.rules := by
        apply hrule_of
        simp [G, cfgUnivToCover, m]
      exact (Relation.ReflTransGen.single ⟨_, hr, ContextFreeRule.Rewrites.input_output⟩).trans
        ((hns_iff u).mpr hnot)

/-- `CFGUniversality` many-one reduces to `CFGPangramCover` via `cfgUnivToCover`
(`main.tex:305-315`). -/
theorem cfgUniversality_manyOneReducible_cfgPangramCover :
    (fun g : CFGInstance => g ∈ CFGUniversality) ≤₀
      (fun g : CFGInstance => g ∈ CFGPangramCover) := by
  refine ⟨cfgUnivToCover, primrec_cfgUnivToCover.to_comp, fun g => ?_⟩
  dsimp only
  rw [mem_cfgUniversality_iff, mem_cfgPangramCover_iff]
  change g.language = Set.univ ↔
    pangramLanguage (Fin g.alphaSize) ⊆ (cfgUnivToCover g).language
  rw [cfgUnivToCover_language]
  constructor
  · intro huniv u _
    by_cases hpre : List.finRange g.alphaSize <+: u
    · obtain ⟨z, rfl⟩ := hpre
      exact Or.inl ⟨z, by rw [huniv]; trivial, rfl⟩
    · exact Or.inr hpre
  · intro hcov
    ext z
    simp only [Set.mem_univ, iff_true]
    have hpan : List.finRange g.alphaSize ++ z ∈ pangramLanguage (Fin g.alphaSize) :=
      mem_pangramLanguage_iff.mpr fun c => List.mem_append_left z (List.mem_finRange c)
    rcases hcov hpan with ⟨z', hz', hEq⟩ | hnot
    · exact (List.append_cancel_left hEq) ▸ hz'
    · exact absurd ⟨z, rfl⟩ hnot

/-- **Theorem 4.2 (`CFG` part, `main.tex:287-291, 299-315`)**: the pangram-cover problem
`L(g) ⊇ P_Σ` for `CFG` is undecidable. -/
theorem not_computablePred_cfgPangramCover :
    ¬ ComputablePred (fun g : CFGInstance => g ∈ CFGPangramCover) := fun h =>
  not_computablePred_cfgUniversality
    (ComputablePred.computable_of_manyOneReducible
      cfgUniversality_manyOneReducible_cfgPangramCover h)

end Papers.arxiv_1512_08168
