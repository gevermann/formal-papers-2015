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
public import Papers.arxiv_1512_08168.CFGPCPBase
public import Mathlib.Computability.Reduce

import CslibFrontier.Computability.PostCorrespondence.Undecidable
import Mathlib.Data.List.GetD

/-!
# Undecidability of CFG Universality (`not_computablePred_cfgUniversality`)

Proves `pcpToUnivCFG_mem_universality_iff` and derives undecidability of `CFGUniversality` from
`Cslib.PostCorrespondence.not_computablePred_solvable_bool`.
-/

public section

namespace Papers.arxiv_1512_08168

private theorem cfgDerives_append {T : Type*} {G : ContextFreeGrammar T}
    {u₁ v₁ u₂ v₂ : List (Symbol T G.NT)}
    (h1 : G.Derives u₁ v₁) (h2 : G.Derives u₂ v₂) :
    G.Derives (u₁ ++ u₂) (v₁ ++ v₂) :=
  (h1.append_right u₂).trans (h2.append_left v₁)

open Cslib.PostCorrespondence

private theorem list_eq_of_map_encodeSymbol {a m : ℕ}
    {l₁ l₂ : List (Symbol (Fin a) (Fin (m + 1)))}
    (h : l₁.map CFGInstance.encodeSymbol = l₂.map CFGInstance.encodeSymbol) : l₁ = l₂ :=
  List.map_injective_iff.mpr (fun x y hxy => by
    cases x <;> cases y <;>
      simp only [CFGInstance.encodeSymbol_terminal, CFGInstance.encodeSymbol_nonterminal,
        Prod.mk.injEq, Bool.false_eq_true, Bool.true_eq_false, false_and, true_and] at hxy
    · exact congrArg Symbol.terminal (Fin.ext hxy)
    · exact congrArg Symbol.nonterminal (Fin.ext hxy)) h

theorem pcpToUnivCFG_mem_universality_iff (P : List (Domino Bool)) :
    pcpToUnivCFG P ∈ CFGUniversality ↔ ¬ Solvable P := by
  set G := pcpToUnivCFG P
  set k := P.length
  set a := k + 3
  have ha_eq : G.alphaSize = a := rfl
  have hm_eq : G.numNT = 10 := rfl
  let nt (i : ℕ) (hi : i < 11) : Fin 11 := ⟨i, hi⟩
  -- Helper: check rule membership in `G.toCFG.rules`
  have hrule_of : ∀ (lhs : Fin 11) (rhs : List (Symbol (Fin a) (Fin 11))),
      (lhs.val, rhs.map CFGInstance.encodeSymbol) ∈ G.rules →
      (⟨lhs, rhs⟩ : ContextFreeRule (Fin a) (Fin 11)) ∈ G.toCFG.rules := by
    intro lhs rhs hmem
    exact (G.mem_toCFG_rules_iff (r := ⟨lhs, rhs⟩)).mpr hmem
  have hrule_elim : ∀ {A : Fin 11} {w : List (Fin a)},
      G.toCFG.Derives [.nonterminal A] (w.map .terminal) →
      ∃ (rhs : List (Symbol (Fin a) (Fin 11))),
        (A.val, rhs.map CFGInstance.encodeSymbol) ∈ G.rules ∧
        G.toCFG.Derives rhs (w.map .terminal) := by
    intro A w hd
    obtain ⟨r, hr, hrin, hrest⟩ := cfg_derives_nonterminal_elim hd
    have hrm : (r.input.val, r.output.map CFGInstance.encodeSymbol) ∈ G.rules :=
      (G.mem_toCFG_rules_iff (r := r)).mp hr
    have hA : r.input.val = A.val := congrArg Fin.val hrin
    exact ⟨r.output, hA ▸ hrm, hrest⟩
  have happend_elim : ∀ {α β : List (Symbol (Fin a) (Fin 11))} {w : List (Fin a)},
      G.toCFG.Derives (α ++ β) (w.map .terminal) →
      ∃ w₁ w₂ : List (Fin a), w = w₁ ++ w₂ ∧ G.toCFG.Derives α (w₁.map .terminal) ∧
        G.toCFG.Derives β (w₂.map .terminal) :=
    fun hd => cfg_derives_append_terminals hd
  have hterm_elim : ∀ {t : Fin a} {w : List (Fin a)},
      G.toCFG.Derives [.terminal t] (w.map .terminal) → w = [t] :=
    fun hd => cfg_derives_terminal_singleton hd
  have hnil_elim : ∀ {w : List (Fin a)},
      G.toCFG.Derives ([] : List (Symbol (Fin a) (Fin 11))) (w.map .terminal) → w = [] := by
    intro w hd
    rcases hd.eq_or_head with h | ⟨_, hprod, _⟩
    · exact List.map_eq_nil_iff.mp h.symm
    · obtain ⟨_, _, hrw⟩ := hprod
      obtain ⟨p, q, hpq, _⟩ := hrw.exists_parts
      cases p <;> simp at hpq
  have hbf0 : (boolToFin k false).val = 0 := rfl
  have hbf1 : (boolToFin k true).val = 1 := rfl
  have h2lt : 2 < a := by omega
  let hash : Fin a := ⟨2, h2lt⟩
  have hhash_val : hash.val = 2 := rfl
  have h3lt : ∀ i : Fin k, 3 + i.val < a := fun i => by omega
  have hcast_l : ∀ {u v z : List (Symbol (Fin a) (Fin 11))},
      u = v → G.toCFG.Derives u z → G.toCFG.Derives v z :=
    fun h hd => h ▸ hd
  have hcast_r : ∀ {u : List (Symbol (Fin a) (Fin 11))} {w₁ w₂ : List (Fin a)},
      w₁ = w₂ → G.toCFG.Derives u (w₁.map .terminal) → G.toCFG.Derives u (w₂.map .terminal) :=
    fun h hd => h ▸ hd
  have hcast_r2 : ∀ {u z₁ z₂ : List (Symbol (Fin a) (Fin 11))},
      z₁ = z₂ → G.toCFG.Derives u z₁ → G.toCFG.Derives u z₂ :=
    fun h hd => h ▸ hd
  have hterms_elim : ∀ (l₁ l₂ : List (Fin a)),
      G.toCFG.Derives (l₁.map .terminal) (l₂.map .terminal) → l₂ = l₁ := by
    intro l₁
    induction l₁ with
    | nil => intro l₂ hd'; exact hnil_elim hd'
    | cons x xs ihx =>
      intro l₂ hd'
      obtain ⟨a₁, a₂, rfl, ha₁, ha₂⟩ :=
        happend_elim (α := [.terminal x]) (β := xs.map .terminal) hd'
      have ha1 := hterm_elim ha₁
      subst ha1
      rw [ihx a₂ ha₂]; rfl
  -- Exact language of `NT 6` (`AnyAll`): all strings over `Fin a`.
  have h6 : ∀ w : List (Fin a),
    G.toCFG.Derives [.nonterminal (nt 6 (by omega))] (w.map .terminal) := by
    intro w
    induction w with
    | nil =>
      apply Relation.ReflTransGen.single
      refine ⟨⟨nt 6 (by omega), []⟩, hrule_of (nt 6 (by omega)) [] ?_,
        ContextFreeRule.Rewrites.input_output⟩
      simp [G, pcpToUnivCFG_rules, nt]
    | cons c w ih =>
      have hr : (⟨nt 6 (by omega), [.terminal c, .nonterminal (nt 6 (by omega))]⟩ :
          ContextFreeRule (Fin a) (Fin 11)) ∈ G.toCFG.rules := by
        apply hrule_of
        simp only [G, pcpToUnivCFG_rules, nt, CFGInstance.encodeSymbol_terminal,
          CFGInstance.encodeSymbol_nonterminal, List.map_cons, List.map_nil,
          List.mem_append, List.mem_cons, List.mem_map, List.mem_range]
        left; left; left; left; right; right
        exact ⟨c.val, c.isLt, rfl⟩
      have h1 : G.toCFG.Derives [.nonterminal (nt 6 (by omega))]
          ([.terminal c] ++ [.nonterminal (nt 6 (by omega))]) :=
        ContextFreeGrammar.Produces.single (g :=
          G.toCFG) ⟨_, hr, ContextFreeRule.Rewrites.input_output⟩
      exact h1.trans (cfgDerives_append (.refl _) ih)
  -- Exact language of `NT 7` (`AnyBits`): strings over `{0, 1}`.
  have h7_fwd : ∀ u : List Bool,
      G.toCFG.Derives [.nonterminal (nt 7 (by omega))] ((u.map (boolToFin k)).map .terminal) := by
    intro u
    induction u with
    | nil =>
      apply Relation.ReflTransGen.single
      refine ⟨⟨nt 7 (by omega), []⟩, hrule_of (nt 7 (by omega)) [] ?_,
        ContextFreeRule.Rewrites.input_output⟩
      simp [G, pcpToUnivCFG_rules, nt]
    | cons b u ih =>
      have hr : (⟨nt 7 (by omega), [.terminal (boolToFin k b), .nonterminal (nt 7 (by omega))]⟩ :
          ContextFreeRule (Fin a) (Fin 11)) ∈ G.toCFG.rules := by
        apply hrule_of
        cases b <;> simp [G, pcpToUnivCFG_rules, nt, hbf0, hbf1, CFGInstance.encodeSymbol_terminal,
          CFGInstance.encodeSymbol_nonterminal]
      have h1 : G.toCFG.Derives [.nonterminal (nt 7 (by omega))]
          ([.terminal (boolToFin k b)] ++ [.nonterminal (nt 7 (by omega))]) :=
        ContextFreeGrammar.Produces.single (g :=
          G.toCFG) ⟨_, hr, ContextFreeRule.Rewrites.input_output⟩
      exact h1.trans (cfgDerives_append (.refl _) ih)
  have h7_bwd : ∀ w : List (Fin a),
      G.toCFG.Derives [.nonterminal (nt 7 (by omega))] (w.map .terminal) →
      ∃ u : List Bool, w = u.map (boolToFin k) := by
    intro w
    induction hn : w.length using Nat.strong_induction_on generalizing w with
    | ind n ih =>
      intro hd
      obtain ⟨rhs, hrmem, hrest⟩ := hrule_elim hd
      have h7cases : rhs = [] ∨
          rhs = [.terminal (boolToFin k false), .nonterminal (nt 7 (by omega))] ∨
          rhs = [.terminal (boolToFin k true), .nonterminal (nt 7 (by omega))] := by
        simp only [G, pcpToUnivCFG_rules, nt, List.mem_append, List.mem_cons,
          List.not_mem_nil, or_false, List.mem_flatMap, List.mem_map, List.mem_range,
          Prod.mk.injEq] at hrmem
        rcases hrmem with ((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h)
        · rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1,
          _⟩ <;> omega
        · rcases h with ⟨h1, _⟩ | ⟨_, _, h2⟩
          · omega
          · split_ifs at h2 with hc
            · simp at h2
            · simp only [List.mem_singleton, Prod.mk.injEq] at h2; omega
        · omega
        · obtain ⟨_, _, h1, _⟩ := h; omega
        · rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
        · omega
        · rcases h with ⟨h1, _⟩ | ⟨_, _, h1, _⟩ <;> omega
        · rcases h with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩
          · left; exact List.map_eq_nil_iff.mp h2
          · right; left
            exact list_eq_of_map_encodeSymbol (by simpa [CFGInstance.encodeSymbol_terminal,
              CFGInstance.encodeSymbol_nonterminal, hbf0, hbf1, nt] using h2)
          · right; right
            exact list_eq_of_map_encodeSymbol (by simpa [CFGInstance.encodeSymbol_terminal,
              CFGInstance.encodeSymbol_nonterminal, hbf0, hbf1, nt] using h2)
        · rcases h with ⟨h1, _⟩ | ⟨_, _, h1, _⟩ <;> omega
        · have := fst_eq_of_mem_pcpSideMismatchRules h; dsimp at this; omega
        · have := fst_eq_of_mem_pcpSideMismatchRules h; dsimp at this; omega
      rcases h7cases with hr0 | hrF | hrT
      · rw [hr0] at hrest
        have hw0 : w = [] := hnil_elim hrest
        exact ⟨[], by simp [hw0]⟩
      · rw [hrF] at hrest
        change G.toCFG.Derives ([.terminal (boolToFin k false)] ++ [.nonterminal (nt 7 (by omega))])
          (w.map .terminal) at hrest
        obtain ⟨w₁, w₂, rfl, h1, h2⟩ := happend_elim hrest
        obtain rfl := hterm_elim h1
        obtain ⟨u, rfl⟩ := ih w₂.length (by simp at hn; omega) w₂ rfl h2
        exact ⟨false :: u, rfl⟩
      · rw [hrT] at hrest
        change G.toCFG.Derives ([.terminal (boolToFin k true)] ++ [.nonterminal (nt 7 (by omega))])
          (w.map .terminal) at hrest
        obtain ⟨w₁, w₂, rfl, h1, h2⟩ := happend_elim hrest
        obtain rfl := hterm_elim h1
        obtain ⟨u, rfl⟩ := ih w₂.length (by simp at hn; omega) w₂ rfl h2
        exact ⟨true :: u, rfl⟩
  -- Exact language of `NT 8` (`AnyIdx`): strings over `{3, ..., k + 2}`.
  have h8_fwd : ∀ is : List (Fin k),
      G.toCFG.Derives [.nonterminal (nt 8 (by omega))] ((idxToRevFin k is).map .terminal) := by
    have haux : ∀ rs : List (Fin k),
        G.toCFG.Derives [.nonterminal (nt 8 (by omega))]
          ((rs.map fun i : Fin k => (⟨3 + i.val, h3lt i⟩ : Fin a)).map .terminal) := by
      intro rs
      induction rs with
      | nil =>
        apply Relation.ReflTransGen.single
        refine ⟨⟨nt 8 (by omega), []⟩, hrule_of (nt 8 (by omega)) [] ?_,
          ContextFreeRule.Rewrites.input_output⟩
        simp [G, pcpToUnivCFG_rules, nt]
      | cons i rs ih =>
        have hr : (⟨nt 8 (by omega),
            [.terminal ⟨3 + i.val, h3lt i⟩, .nonterminal (nt 8 (by omega))]⟩ :
            ContextFreeRule (Fin a) (Fin 11)) ∈ G.toCFG.rules := by
          apply hrule_of
          simp only [G, pcpToUnivCFG_rules, nt, CFGInstance.encodeSymbol_terminal,
            CFGInstance.encodeSymbol_nonterminal, List.map_cons, List.map_nil,
            List.mem_append, List.mem_cons, List.mem_map, List.mem_range]
          left; left; right; right
          exact ⟨i.val, i.isLt, rfl⟩
        have h1 : G.toCFG.Derives [.nonterminal (nt 8 (by omega))]
            ([.terminal ⟨3 + i.val, h3lt i⟩] ++ [.nonterminal (nt 8 (by omega))]) :=
          ContextFreeGrammar.Produces.single (g := G.toCFG)
            ⟨_, hr, ContextFreeRule.Rewrites.input_output⟩
        exact h1.trans (cfgDerives_append (.refl _) ih)
    intro is
    exact haux is.reverse
  have h8_bwd : ∀ w : List (Fin a),
      G.toCFG.Derives [.nonterminal (nt 8 (by omega))] (w.map .terminal) →
      ∃ is : List (Fin k), w = idxToRevFin k is := by
    intro w
    induction hn : w.length using Nat.strong_induction_on generalizing w with
    | ind n ih =>
      intro hd
      obtain ⟨rhs, hrmem, hrest⟩ := hrule_elim hd
      have h8cases : rhs = [] ∨
          ∃ i : Fin k, rhs =
            [.terminal ⟨3 + i.val, h3lt i⟩, .nonterminal (nt 8 (by omega))] := by
        simp only [G, pcpToUnivCFG_rules, nt, List.mem_append, List.mem_cons,
          List.not_mem_nil, or_false, List.mem_flatMap, List.mem_map, List.mem_range,
          Prod.mk.injEq] at hrmem
        rcases hrmem with ((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h)
        · rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1,
          _⟩ <;> omega
        · rcases h with ⟨h1, _⟩ | ⟨_, _, h2⟩
          · omega
          · split_ifs at h2 with hc
            · simp at h2
            · simp only [List.mem_singleton, Prod.mk.injEq] at h2; omega
        · omega
        · obtain ⟨_, _, h1, _⟩ := h; omega
        · rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
        · omega
        · rcases h with ⟨h1, _⟩ | ⟨_, _, h1, _⟩ <;> omega
        · rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
        · rcases h with ⟨_, h2⟩ | ⟨i, hi, _, h2⟩
          · left; exact List.map_eq_nil_iff.mp h2
          · right
            refine ⟨⟨i, hi⟩, list_eq_of_map_encodeSymbol ?_⟩
            simpa [CFGInstance.encodeSymbol_terminal, CFGInstance.encodeSymbol_nonterminal,
              nt] using h2.symm
        · have := fst_eq_of_mem_pcpSideMismatchRules h; dsimp at this; omega
        · have := fst_eq_of_mem_pcpSideMismatchRules h; dsimp at this; omega
      rcases h8cases with hr0 | ⟨i, hri⟩
      · rw [hr0] at hrest
        have hw0 : w = [] := hnil_elim hrest
        exact ⟨[], by simp [hw0]⟩
      · rw [hri] at hrest
        change G.toCFG.Derives
          ([.terminal ⟨3 + i.val, h3lt i⟩] ++ [.nonterminal (nt 8 (by omega))])
          (w.map .terminal) at hrest
        obtain ⟨w₁, w₂, rfl, h1, h2⟩ := happend_elim hrest
        have hw1 := hterm_elim h1
        subst hw1
        have hlt_w2 : w₂.length < n := by
          have h1len : w₂.length + 1 = n := hn
          omega
        obtain ⟨is, rfl⟩ := ih w₂.length hlt_w2 w₂ rfl h2
        refine ⟨is ++ [i], ?_⟩
        simp; rfl
  -- Helper: `NT m` (`m = 9` for top, `m = 10` for bottom) characterizes mismatching words.
  have hmis_spec : ∀ (m : ℕ) (hm : m < 11) (isTop : Bool),
      ((m = 9 ∧ isTop = true) ∨ (m = 10 ∧ isTop = false)) →
      let side : List (Fin k) → List Bool := fun is =>
        if isTop then tops (is.map P.get) else bottoms (is.map P.get)
      (∀ (u : List Bool) (is : List (Fin k)),
        u ≠ side is →
        G.toCFG.Derives [.nonterminal (nt m hm)]
          ((u.map (boolToFin k) ++ [hash] ++ idxToRevFin k is).map .terminal)) ∧
      (∀ z : List (Fin a),
        G.toCFG.Derives [.nonterminal (nt m hm)] (z.map .terminal) →
        ∃ (u : List Bool) (is : List (Fin k)),
          z = u.map (boolToFin k) ++ [hash] ++ idxToRevFin k is ∧ u ≠ side is) := by
    intro m hm isTop hcase
    dsimp only
    have hrule_mis : ∀ (rhs : List (Symbol (Fin a) (Fin 11))),
        (m, rhs.map CFGInstance.encodeSymbol) ∈ pcpSideMismatchRules m isTop P →
        (⟨nt m hm, rhs⟩ : ContextFreeRule (Fin a) (Fin 11)) ∈ G.toCFG.rules := by
      intro rhs hmem
      apply hrule_of
      rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp only [G, pcpToUnivCFG_rules, List.mem_append]; left; right; exact hmem
      · simp only [G, pcpToUnivCFG_rules, List.mem_append]; right; exact hmem
    have hside_cons : ∀ (i : Fin k) (is : List (Fin k)),
        (if isTop then tops ((i :: is).map P.get) else bottoms ((i :: is).map P.get)) =
          (if isTop then (P.get i).top else (P.get i).bottom) ++
            (if isTop then tops (is.map P.get) else bottoms (is.map P.get)) := by
      intro i is
      cases isTop <;> simp
    have hmap_b2t : ∀ l : List Bool,
        ((l.map (boolToFin k)).map Symbol.terminal).map
          (CFGInstance.encodeSymbol (a := a) (m := 10)) = l.map boolToTerm := by
      intro l
      induction l with
      | nil => rfl
      | cons b l ih =>
        cases b
        · simp only [List.map_cons, boolToTerm_false, hbf0, CFGInstance.encodeSymbol_terminal, ih]
        · simp only [List.map_cons, boolToTerm_true, hbf1, CFGInstance.encodeSymbol_terminal, ih]
    constructor
    · -- Completeness: every mismatching `(u, is)` is derived from `nt m`.
      intro u is
      induction is generalizing u with
      | nil =>
        intro hne
        have hne' : u ≠ [] := by cases isTop <;> simpa using hne
        cases u with
        | nil => exact absurd rfl hne'
        | cons b u' =>
          have hr : (⟨nt m hm, [.terminal (boolToFin k b), .nonterminal (nt 7 (by omega)),
              .terminal hash]⟩ : ContextFreeRule (Fin a) (Fin 11)) ∈ G.toCFG.rules := by
            apply hrule_mis
            cases b <;> simp [mem_pcpSideMismatchRules_iff, hbf0, hbf1, hhash_val, nt,
              CFGInstance.encodeSymbol_terminal, CFGInstance.encodeSymbol_nonterminal]
          have h1 : G.toCFG.Derives [.nonterminal (nt m hm)]
              ([.terminal (boolToFin k b)] ++ [.nonterminal (nt 7 (by omega))] ++
                [.terminal hash]) :=
            ContextFreeGrammar.Produces.single (g := G.toCFG)
              ⟨_, hr, ContextFreeRule.Rewrites.input_output⟩
          have h2 : G.toCFG.Derives
              ([.terminal (boolToFin k b)] ++ [.nonterminal (nt 7 (by omega))] ++
                [.terminal hash])
              ([.terminal (boolToFin k b)] ++ (u'.map (boolToFin k)).map .terminal ++
                [.terminal hash]) :=
            cfgDerives_append
              (cfgDerives_append (.refl _) (h7_fwd u')) (.refl _)
          exact hcast_r2 (by
            change ([.terminal (boolToFin k b)] ++ (u'.map (boolToFin k)).map .terminal ++
              [.terminal hash] : List (Symbol (Fin a) (Fin 11))) =
              ((boolToFin k b :: u'.map (boolToFin k) ++ [hash] ++ idxToRevFin k []).map .terminal)
            simp) (h1.trans h2)
      | cons i is' ih =>
        intro hne
        rw [hside_cons] at hne
        set wi := if isTop then (P.get i).top else (P.get i).bottom
        have hwi_eq : (if isTop = true then P[i.val].top else P[i.val].bottom) = wi := by
          simp [wi]
        by_cases hpre : wi <+: u
        · obtain ⟨u', rfl⟩ := hpre
          have hne' : u' ≠ (if isTop then tops (is'.map P.get) else bottoms (is'.map P.get)) :=
            fun heq => hne (by rw [heq])
          have hr : (⟨nt m hm, (wi.map (boolToFin k)).map .terminal ++
              [.nonterminal (nt m hm), .terminal ⟨3 + i.val, h3lt i⟩]⟩ :
              ContextFreeRule (Fin a) (Fin 11)) ∈ G.toCFG.rules := by
            apply hrule_mis
            rw [mem_pcpSideMismatchRules_iff]
            right
            refine ⟨i.val, i.isLt, ?_⟩
            rw [List.getElem?_eq_getElem i.isLt]
            simp only [List.mem_cons, Prod.mk.injEq, List.map_append,
              List.map_cons, List.map_nil]
            left
            refine ⟨trivial, ?_⟩
            congr 1
            · rw [hmap_b2t, hwi_eq]
            · simp [CFGInstance.encodeSymbol_terminal, CFGInstance.encodeSymbol_nonterminal, nt]
          have h1 := ContextFreeGrammar.Produces.single (g := G.toCFG)
            ⟨_, hr, ContextFreeRule.Rewrites.input_output⟩
          have hsub := ih u' hne'
          have h2 : G.toCFG.Derives
              ((wi.map (boolToFin k)).map .terminal ++
                ([.nonterminal (nt m hm)] ++ [.terminal ⟨3 + i.val, h3lt i⟩]))
              ((wi.map (boolToFin k)).map .terminal ++
                (((u'.map (boolToFin k) ++ [hash] ++ idxToRevFin k is').map .terminal) ++
                  [.terminal ⟨3 + i.val, h3lt i⟩])) :=
            cfgDerives_append (.refl _)
              (cfgDerives_append hsub (.refl _))
          have h3 := h1.trans h2
          exact hcast_r2 (by
            change ((wi.map (boolToFin k)).map .terminal ++
              (((u'.map (boolToFin k) ++ [hash] ++ idxToRevFin k is').map .terminal) ++
                [.terminal ⟨3 + i.val, h3lt i⟩]) : List (Symbol (Fin a) (Fin 11))) =
              (((wi ++ u').map (boolToFin k) ++ [hash] ++ idxToRevFin k (i :: is')).map .terminal)
            simp [List.map_append, List.append_assoc]) h3
        · rcases exists_first_mismatch_of_not_prefix hpre with
            ⟨j, hj, rfl⟩ | ⟨j, hj, rest, rfl⟩
          · -- Short case (Base 2)
            have hr : (⟨nt m hm, ((wi.take j).map (boolToFin k)).map .terminal ++
                [.terminal hash, .nonterminal (nt 8 (by omega)),
                  .terminal ⟨3 + i.val, h3lt i⟩]⟩ :
                ContextFreeRule (Fin a) (Fin 11)) ∈ G.toCFG.rules := by
              apply hrule_mis
              rw [mem_pcpSideMismatchRules_iff]
              right
              refine ⟨i.val, i.isLt, ?_⟩
              rw [List.getElem?_eq_getElem i.isLt]
              simp only [List.mem_cons, List.mem_append, List.mem_map, List.mem_range,
                Prod.mk.injEq, List.map_append, List.map_cons, List.map_nil]
              right; left
              refine ⟨j, hwi_eq.symm ▸ hj, trivial, ?_⟩
              congr 1
              · rw [hmap_b2t, hwi_eq]
              · simp [CFGInstance.encodeSymbol_terminal, CFGInstance.encodeSymbol_nonterminal,
                  hhash_val, nt]
            have h1 := ContextFreeGrammar.Produces.single (g := G.toCFG)
              ⟨_, hr, ContextFreeRule.Rewrites.input_output⟩
            have h2 := cfgDerives_append
              (.refl (((wi.take j).map (boolToFin k)).map .terminal ++ [.terminal hash]))
              (cfgDerives_append (h8_fwd is')
                (.refl ([.terminal ⟨3 + i.val, h3lt i⟩] : List (Symbol (Fin a) (Fin 11)))))
            have h3 := h1.trans
              (hcast_l (by
                change (((wi.take j).map (boolToFin k)).map .terminal ++ [.terminal hash]) ++
                  ([.nonterminal (nt 8 (by omega))] ++ [.terminal ⟨3 + i.val, h3lt i⟩]) =
                  (((wi.take j).map (boolToFin k)).map .terminal ++
                    [.terminal hash, .nonterminal (nt 8 (by omega)), .terminal ⟨3 + i.val, h3lt i⟩]
                    : List (Symbol (Fin a) (Fin 11)))
                simp only [List.append_assoc, List.cons_append, List.nil_append]) h2)
            exact hcast_r2 (by
              change (((wi.take j).map (boolToFin k)).map .terminal ++ [.terminal hash]) ++
                ((idxToRevFin k is').map .terminal ++ [.terminal ⟨3 + i.val, h3lt i⟩]) =
                (((wi.take j).map (boolToFin k) ++ [hash] ++ idxToRevFin k (i :: is')).map .terminal
                  : List (Symbol (Fin a) (Fin 11)))
              simp [List.map_append, List.append_assoc]) h3
          · -- Mismatch case (Base 3)
            have hr : (⟨nt m hm, ((wi.take j).map (boolToFin k)).map .terminal ++
                [.terminal (boolToFin k !wi[j]), .nonterminal (nt 7 (by omega)),
                 .terminal hash, .nonterminal (nt 8 (by omega)),
                 .terminal ⟨3 + i.val, h3lt i⟩]⟩ :
                ContextFreeRule (Fin a) (Fin 11)) ∈ G.toCFG.rules := by
              apply hrule_mis
              rw [mem_pcpSideMismatchRules_iff]
              right
              refine ⟨i.val, i.isLt, ?_⟩
              rw [List.getElem?_eq_getElem i.isLt]
              simp only [List.mem_cons, List.mem_append, List.mem_map, List.mem_range,
                Prod.mk.injEq, List.map_append, List.map_cons, List.map_nil]
              right; right
              refine ⟨j, hwi_eq.symm ▸ hj, trivial, ?_⟩
              congr 1
              · rw [hmap_b2t, hwi_eq]
              · simp only [hwi_eq, List.getElem?_eq_getElem hj, Option.getD_some,
                  CFGInstance.encodeSymbol_terminal, CFGInstance.encodeSymbol_nonterminal,
                  hhash_val, nt]
                cases wi[j] <;> simp [ hbf0, hbf1]
            have h1 := ContextFreeGrammar.Produces.single (g := G.toCFG)
              ⟨_, hr, ContextFreeRule.Rewrites.input_output⟩
            have hmid : G.toCFG.Derives
                ([.terminal (boolToFin k !wi[j])] ++ [.nonterminal (nt 7 (by omega))] ++
                  ([.terminal hash] ++ [.nonterminal (nt 8 (by omega))] ++
                    [.terminal ⟨3 + i.val, h3lt i⟩]))
                ([.terminal (boolToFin k !wi[j])] ++ (rest.map (boolToFin k)).map .terminal ++
                  ([.terminal hash] ++ (idxToRevFin k is').map .terminal ++
                    [.terminal ⟨3 + i.val, h3lt i⟩])) :=
              cfgDerives_append
                (cfgDerives_append (.refl _) (h7_fwd rest))
                (cfgDerives_append
                  (cfgDerives_append (.refl _) (h8_fwd is')) (.refl _))
            have h2 := cfgDerives_append
              (.refl (((wi.take j).map (boolToFin k)).map .terminal)) hmid
            have h3 := h1.trans
              (hcast_l (by
                change ((wi.take j).map (boolToFin k)).map .terminal ++
                  ([.terminal (boolToFin k !wi[j])] ++ [.nonterminal (nt 7 (by omega))] ++
                    ([.terminal hash] ++ [.nonterminal (nt 8 (by omega))] ++
                      [.terminal ⟨3 + i.val, h3lt i⟩])) =
                  (((wi.take j).map (boolToFin k)).map .terminal ++
                    [.terminal (boolToFin k !wi[j]), .nonterminal (nt 7 (by omega)),
                     .terminal hash, .nonterminal (nt 8 (by omega)),
                     .terminal ⟨3 + i.val, h3lt i⟩] : List (Symbol (Fin a) (Fin 11)))
                simp only [List.cons_append, List.nil_append]) h2)
            exact hcast_r2 (by
              change ((wi.take j).map (boolToFin k)).map .terminal ++
                ([.terminal (boolToFin k !wi[j])] ++ (rest.map (boolToFin k)).map .terminal ++
                  ([.terminal hash] ++ (idxToRevFin k is').map .terminal ++
                    [.terminal ⟨3 + i.val, h3lt i⟩])) =
                (((wi.take j ++ [!wi[j]] ++ rest).map (boolToFin k) ++ [hash] ++
                  idxToRevFin k (i :: is')).map .terminal : List (Symbol (Fin a) (Fin 11)))
              simp [List.map_append, List.append_assoc]) h3
    · -- Soundness: every terminal word derived from `nt m` has form `u ++ [#] ++ idxRev`,
      -- with `u ≠ side is`.
      intro z
      induction hlen : z.length using Nat.strong_induction_on generalizing z with
      | ind n ih =>
        intro hd
        obtain ⟨rhs, hrmem, hrest⟩ := hrule_elim hd
        have hmis_mem : (m, rhs.map CFGInstance.encodeSymbol) ∈
            pcpSideMismatchRules m isTop P := by
          simp only [G, pcpToUnivCFG_rules, nt, List.mem_append, List.mem_cons, List.not_mem_nil,
            or_false,
            List.mem_flatMap, List.mem_map, List.mem_range, Prod.mk.injEq] at hrmem
          have hm910 : m = 9 ∨ m = 10 := by rcases hcase with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
          rcases hrmem with ((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h)
          · rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1,
            _⟩ <;> omega
          · rcases h with ⟨h1, _⟩ | ⟨_, _, h2⟩
            · omega
            · split_ifs at h2 with hc
              · simp at h2
              · simp only [List.mem_singleton, Prod.mk.injEq] at h2; omega
          · omega
          · obtain ⟨_, _, h1, _⟩ := h; omega
          · rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
          · omega
          · rcases h with ⟨h1, _⟩ | ⟨_, _, h1, _⟩ <;> omega
          · rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
          · rcases h with ⟨h1, _⟩ | ⟨_, _, h1, _⟩ <;> omega
          · rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact h
            · have := fst_eq_of_mem_pcpSideMismatchRules h; dsimp at this; omega
          · rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · have := fst_eq_of_mem_pcpSideMismatchRules h; dsimp at this; omega
            · exact h
        simp only [mem_pcpSideMismatchRules_iff, Prod.mk.injEq] at hmis_mem
        rcases hmis_mem with (⟨_, h2⟩ | ⟨_, h2⟩) | ⟨i, hi, h2⟩
        · -- Base 1 (`0 · 7 · #`)
          have hrout : rhs = [.terminal (boolToFin k false), .nonterminal (nt 7 (by omega)),
              .terminal hash] :=
            list_eq_of_map_encodeSymbol (by simpa [hbf0, hbf1, hhash_val, nt,
              CFGInstance.encodeSymbol_terminal,
              CFGInstance.encodeSymbol_nonterminal] using h2)
          rw [hrout] at hrest
          change G.toCFG.Derives ([.terminal (boolToFin k false)] ++
            ([.nonterminal (nt 7 (by omega))] ++ [.terminal hash])) (z.map .terminal) at hrest
          obtain ⟨w₁, w₂₃, rfl, hw₁, hw₂₃⟩ := happend_elim hrest
          have h1e := hterm_elim hw₁; subst h1e
          obtain ⟨w₂, w₃, rfl, hw₂, hw₃⟩ := happend_elim hw₂₃
          have h3e := hterm_elim hw₃; subst h3e
          obtain ⟨u', rfl⟩ := h7_bwd w₂ hw₂
          refine ⟨false :: u', [], by simp, ?_⟩
          cases isTop <;> simp
        · -- Base 1 (`1 · 7 · #`)
          have hrout : rhs = [.terminal (boolToFin k true), .nonterminal (nt 7 (by omega)),
              .terminal hash] :=
            list_eq_of_map_encodeSymbol (by simpa [hbf0, hbf1, hhash_val, nt,
              CFGInstance.encodeSymbol_terminal,
              CFGInstance.encodeSymbol_nonterminal] using h2)
          rw [hrout] at hrest
          change G.toCFG.Derives ([.terminal (boolToFin k true)] ++
            ([.nonterminal (nt 7 (by omega))] ++ [.terminal hash])) (z.map .terminal) at hrest
          obtain ⟨w₁, w₂₃, rfl, hw₁, hw₂₃⟩ := happend_elim hrest
          have h1e := hterm_elim hw₁; subst h1e
          obtain ⟨w₂, w₃, rfl, hw₂, hw₃⟩ := happend_elim hw₂₃
          have h3e := hterm_elim hw₃; subst h3e
          obtain ⟨u', rfl⟩ := h7_bwd w₂ hw₂
          refine ⟨true :: u', [], by simp, ?_⟩
          cases isTop <;> simp
        · -- Per-domino rules (`i < k`)
          rw [List.getElem?_eq_getElem hi] at h2
          simp only [List.mem_cons, List.mem_append, List.mem_map, List.mem_range,
            Prod.mk.injEq] at h2
          set idx : Fin k := ⟨i, hi⟩
          set wi := if isTop then (P.get idx).top else (P.get idx).bottom
          have hwi_eq : (if isTop = true then P[i].top else P[i].bottom) = wi := by
            simp [wi, idx]
          rcases h2 with ⟨_, hpeel⟩ | ⟨j, hj, _, hshort⟩ | ⟨j, hj, _, hmis⟩
          · -- Peel rule
            have hrout : rhs = (wi.map (boolToFin k)).map .terminal ++
                [.nonterminal (nt m hm), .terminal ⟨3 + idx.val, h3lt idx⟩] := by
              refine list_eq_of_map_encodeSymbol ?_
              rw [hpeel, List.map_append, List.map_cons, List.map_singleton]
              congr 1
              · rw [hmap_b2t, hwi_eq]
              · simp [CFGInstance.encodeSymbol_terminal, CFGInstance.encodeSymbol_nonterminal, nt,
                idx]
            rw [hrout] at hrest
            have hsplit1 : G.toCFG.Derives
                (((wi.map (boolToFin k)).map .terminal) ++
                  ([.nonterminal (nt m hm)] ++ [.terminal ⟨3 + idx.val, h3lt idx⟩]))
                (z.map .terminal) := hrest
            obtain ⟨w₁, w₂₃, rfl, hw₁, hw₂₃⟩ := happend_elim hsplit1
            have hw₁_eq : w₁ = wi.map (boolToFin k) := hterms_elim (wi.map (boolToFin k)) w₁ hw₁
            subst hw₁_eq
            obtain ⟨w₂, w₃, rfl, hw₂, hw₃⟩ := happend_elim hw₂₃
            have h3e := hterm_elim hw₃; subst h3e
            have hlt_w2 : w₂.length < n := by
              have hlen' : ((wi.map (boolToFin k) ++ (w₂ ++ [⟨3 + idx.val, h3lt idx⟩])) :
                  List (Fin a)).length = n := hlen
              simp only [List.length_append, List.length_cons, List.length_nil] at hlen'
              omega
            obtain ⟨u', is', rfl, hne'⟩ := ih w₂.length hlt_w2 w₂ rfl hw₂
            refine ⟨wi ++ u', idx :: is', ?_, ?_⟩
            · simp [idx, List.append_assoc]; rfl
            · rw [hside_cons]
              intro heq
              exact hne' (List.append_cancel_left heq)
          · -- Short rule (Base 2)
            have hrout : rhs = ((wi.take j).map (boolToFin k)).map .terminal ++
                [.terminal hash, .nonterminal (nt 8 (by omega)),
                  .terminal ⟨3 + idx.val, h3lt idx⟩] := by
              refine list_eq_of_map_encodeSymbol ?_
              rw [← hshort, List.map_append, List.map_cons, List.map_cons, List.map_singleton]
              congr 1
              · rw [hmap_b2t, hwi_eq]
              · simp [CFGInstance.encodeSymbol_terminal, CFGInstance.encodeSymbol_nonterminal,
                  hhash_val, nt, idx]
            rw [hrout] at hrest
            have hsplit : G.toCFG.Derives
                (((wi.take j).map (boolToFin k)).map .terminal ++
                  ([.terminal hash] ++
                    ([.nonterminal (nt 8 (by omega))] ++ [.terminal ⟨3 + idx.val, h3lt idx⟩])))
                (z.map .terminal) := hrest
            obtain ⟨w₁, w₂₃₄, rfl, hw₁, hw₂₃₄⟩ := happend_elim hsplit
            have hw₁_eq : w₁ = (wi.take j).map (boolToFin k) := hterms_elim _ w₁ hw₁
            subst hw₁_eq
            obtain ⟨w₂, w₃₄, rfl, hw₂, hw₃₄⟩ := happend_elim hw₂₃₄
            have h2e := hterm_elim hw₂; subst h2e
            obtain ⟨w₃, w₄, rfl, hw₃, hw₄⟩ := happend_elim hw₃₄
            have h4e := hterm_elim hw₄; subst h4e
            obtain ⟨is', rfl⟩ := h8_bwd w₃ hw₃
            refine ⟨wi.take j, idx :: is', ?_, ?_⟩
            · simp [idx, List.append_assoc]; rfl
            · rw [hside_cons]
              intro heq
              have hlen_eq := congrArg List.length heq
              simp only [List.length_take, List.length_append] at hlen_eq
              have hj_lt : j < wi.length := hwi_eq ▸ hj
              have hwi_len : (if isTop = true then (P.get idx).top else (P.get idx).bottom).length =
                  wi.length := rfl
              rw [hwi_len] at hlen_eq
              omega
          · -- Mismatch rule (Base 3)
            have hj_lt : j < wi.length := hwi_eq ▸ hj
            have hrout : rhs = ((wi.take j).map (boolToFin k)).map .terminal ++
                [.terminal (boolToFin k !wi[j]), .nonterminal (nt 7 (by omega)),
                 .terminal hash, .nonterminal (nt 8 (by omega)),
                 .terminal ⟨3 + idx.val, h3lt idx⟩] := by
              refine list_eq_of_map_encodeSymbol ?_
              rw [← hmis, List.map_append, List.map_cons, List.map_cons, List.map_cons,
                List.map_cons, List.map_singleton]
              congr 1
              · rw [hmap_b2t, hwi_eq]
              · simp only [hwi_eq, List.getElem?_eq_getElem hj_lt, Option.getD_some,
                  CFGInstance.encodeSymbol_terminal, CFGInstance.encodeSymbol_nonterminal,
                  hhash_val, nt, idx]
                cases wi[j] <;> simp [ hbf0, hbf1]
            rw [hrout] at hrest
            have hsplit : G.toCFG.Derives
                (((wi.take j).map (boolToFin k)).map .terminal ++
                  ([.terminal (boolToFin k !wi[j])] ++
                    ([.nonterminal (nt 7 (by omega))] ++
                      ([.terminal hash] ++
                        ([.nonterminal (nt 8 (by omega))] ++ [.terminal ⟨3 +
                          idx.val, h3lt idx⟩])))))
                (z.map .terminal) := hrest
            obtain ⟨w₁, r₁, rfl, hw₁, hr₁⟩ := happend_elim hsplit
            have hw₁_eq : w₁ = (wi.take j).map (boolToFin k) := hterms_elim _ w₁ hw₁
            subst hw₁_eq
            obtain ⟨w₂, r₂, rfl, hw₂, hr₂⟩ := happend_elim hr₁
            have h2e := hterm_elim hw₂; subst h2e
            obtain ⟨w₃, r₃, rfl, hw₃, hr₃⟩ := happend_elim hr₂
            obtain ⟨w₄, r₄, rfl, hw₄, hr₄⟩ := happend_elim hr₃
            have h4e := hterm_elim hw₄; subst h4e
            obtain ⟨w₅, w₆, rfl, hw₅, hw₆⟩ := happend_elim hr₄
            have h6e := hterm_elim hw₆; subst h6e
            obtain ⟨u', rfl⟩ := h7_bwd w₃ hw₃
            obtain ⟨is', rfl⟩ := h8_bwd w₅ hw₅
            refine ⟨wi.take j ++ [!wi[j]] ++ u', idx :: is', ?_, ?_⟩
            · simp [idx, List.append_assoc]; rfl
            · rw [hside_cons]
              intro heq
              have hget := congrArg (fun l : List Bool => l[j]?) heq
              have hl : (wi.take j ++ [!wi[j]] ++ u')[j]? = some !wi[j] := by
                rw [List.append_assoc, List.getElem?_append_right (by simp [Nat.le_of_lt hj_lt])]
                simp [Nat.min_eq_left (Nat.le_of_lt hj_lt)]
              have hr : (wi ++ (if isTop then tops (is'.map P.get)
                  else bottoms (is'.map P.get)))[j]? = some wi[j] := by
                rw [List.getElem?_append_left hj_lt, List.getElem?_eq_getElem hj_lt]
              rw [hl, hr] at hget
              cases hval : wi[j] <;> simp [hval] at hget
  -- Helper: check `NT 1..5` rules are sound against well-formed solution words.
  have hS_to : ∀ (j : ℕ) (hj : j < 11),
      j ∈ [1, 2, 3, 4, 5, 9, 10] →
      G.toCFG.Derives [.nonterminal G.toCFG.initial] [.nonterminal (nt j hj)] := by
    intro j hj hmem
    have hinit : G.toCFG.initial = nt 0 (by omega) := rfl
    rw [hinit]
    apply Relation.ReflTransGen.single
    refine ⟨⟨nt 0 (by omega), [.nonterminal (nt j hj)]⟩,
      hrule_of (nt 0 (by omega)) [.nonterminal (nt j hj)] ?_,
      ContextFreeRule.Rewrites.input_output⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [G, pcpToUnivCFG_rules, nt, CFGInstance.encodeSymbol_nonterminal]
  -- Prove the equivalence `G.language = Set.univ ↔ ¬ Solvable P`.
  rw [mem_cfgUniversality_iff]
  rw [solvable_iff_exists_indices]
  constructor
  · -- If `G` is universal, then no nonempty `is` satisfies `tops = bottoms`.
    rintro huniv ⟨is, hne, heq⟩
    let u : List Bool := tops (is.map P.get)
    let z : List (Fin a) := u.map (boolToFin k) ++ [hash] ++ idxToRevFin k is
    have hz : z ∈ G.language := by rw [huniv]; trivial
    have hz_der : G.toCFG.Derives [.nonterminal (nt 0 (by omega))] (z.map .terminal) :=
      (G.mem_language_iff z).mp hz
    obtain ⟨rhs, hrmem, hrest⟩ := hrule_elim hz_der
    -- `rhs` must be one of the 7 start rules from `0`.
    have hbranch : rhs = [.nonterminal (nt 1 (by omega))] ∨
        rhs = [.nonterminal (nt 2 (by omega))] ∨
        rhs = [.nonterminal (nt 3 (by omega))] ∨
        rhs = [.nonterminal (nt 4 (by omega))] ∨
        rhs = [.nonterminal (nt 5 (by omega))] ∨
        rhs = [.nonterminal (nt 9 (by omega))] ∨
        rhs = [.nonterminal (nt 10 (by omega))] := by
      simp only [G, pcpToUnivCFG_rules, nt, List.mem_append, List.mem_cons,
        List.not_mem_nil, or_false, List.mem_flatMap, List.mem_map, List.mem_range,
        Prod.mk.injEq] at hrmem
      rcases hrmem with ((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h)
      · rcases h with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩
        · left; exact list_eq_of_map_encodeSymbol (by simpa [nt,
          CFGInstance.encodeSymbol_nonterminal] using h2)
        · right; left; exact list_eq_of_map_encodeSymbol (by simpa [nt,
          CFGInstance.encodeSymbol_nonterminal] using h2)
        · right; right; left; exact list_eq_of_map_encodeSymbol (by simpa [nt,
          CFGInstance.encodeSymbol_nonterminal] using h2)
        · right; right; right; left; exact list_eq_of_map_encodeSymbol (by simpa [nt,
          CFGInstance.encodeSymbol_nonterminal] using h2)
        · right; right; right; right; left; exact list_eq_of_map_encodeSymbol (by simpa [nt,
          CFGInstance.encodeSymbol_nonterminal] using h2)
        · right; right; right; right; right; left; exact list_eq_of_map_encodeSymbol (by simpa [nt,
          CFGInstance.encodeSymbol_nonterminal] using h2)
        · right; right; right; right; right; right; exact list_eq_of_map_encodeSymbol (by simpa [nt,
          CFGInstance.encodeSymbol_nonterminal] using h2)
      · rcases h with ⟨h1, _⟩ | ⟨_, _, h2⟩
        · omega
        · split_ifs at h2 with hc
          · simp at h2
          · simp only [List.mem_singleton, Prod.mk.injEq] at h2; omega
      · omega
      · obtain ⟨_, _, h1, _⟩ := h; omega
      · rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
      · omega
      · rcases h with ⟨h1, _⟩ | ⟨_, _, h1, _⟩ <;> omega
      · rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
      · rcases h with ⟨h1, _⟩ | ⟨_, _, h1, _⟩ <;> omega
      · have := fst_eq_of_mem_pcpSideMismatchRules h; dsimp at this; omega
      · have := fst_eq_of_mem_pcpSideMismatchRules h; dsimp at this; omega
    -- Properties of `z`: unique `#` at `u.length`, bits before `#`, nonempty indices after `#`.
    have hno2_u : hash ∉ u.map (boolToFin k) := by
      intro hm
      obtain ⟨b, -, hb⟩ := List.mem_map.mp hm
      cases b <;> (have := congrArg Fin.val hb; simp only [hbf0, hbf1, hhash_val] at this; omega)
    have hno2_r : hash ∉ idxToRevFin k is := by
      intro hm
      obtain ⟨i, -, hi⟩ := List.mem_map.mp hm
      have := congrArg Fin.val hi; dsimp [hash] at this; omega
    -- Unique splitting of `z` at `#`:
    have hz_split : ∀ p q : List (Fin a), z = p ++ [hash] ++ q →
        p = u.map (boolToFin k) ∧ q = idxToRevFin k is := by
      intro p q hpq
      have hpref_len : p.length = (u.map (boolToFin k)).length := by
        by_contra hne_len
        rcases lt_or_gt_of_ne hne_len with hlt | hgt
        · have hmem : hash ∈ u.map (boolToFin k) := by
            have hget := congrArg (fun l : List (Fin a) => l[p.length]?) hpq
            have h1 : (p ++ [hash] ++ q)[p.length]? = some hash := by
              rw [List.append_assoc, List.getElem?_append_right le_rfl]; simp
            have h2 : z[p.length]? = (u.map (boolToFin k))[p.length]? := by
              simp only [z, List.append_assoc]
              rw [List.getElem?_append_left hlt]
            rw [h1, h2] at hget
            exact List.mem_of_getElem? hget
          exact hno2_u hmem
        · have hmem : hash ∈ idxToRevFin k is := by
            have hget := congrArg (fun l : List (Fin a) => l[p.length]?) hpq
            have h1 : (p ++ [hash] ++ q)[p.length]? = some hash := by
              rw [List.append_assoc, List.getElem?_append_right le_rfl]; simp
            have h2 : z[p.length]? =
              (idxToRevFin k is)[p.length - (u.map (boolToFin k)).length - 1]? := by
              simp only [z, List.append_assoc]
              rw [List.getElem?_append_right (by omega)]
              have hsub : p.length - (u.map (boolToFin k)).length =
                  (p.length - (u.map (boolToFin k)).length - 1) + 1 := by omega
              conv_lhs => rw [hsub]
              simp only [List.singleton_append, List.getElem?_cons_succ]
            rw [h1, h2] at hget
            exact List.mem_of_getElem? hget
          exact hno2_r hmem
      have hp_eq : p = u.map (boolToFin k) := by
        have := congrArg (List.take p.length) hpq
        simpa [z, hpref_len] using this.symm
      subst hp_eq
      have hq_eq : q = idxToRevFin k is := by
        simp only [z, List.append_assoc] at hpq
        exact (List.cons.inj (List.append_cancel_left hpq)).2.symm
      exact ⟨rfl, hq_eq⟩
    -- Helper to rule out each of the 7 branches:
    rcases hbranch with hr1 | hr2 | hr3 | hr4 | hr5 | hr9 | hr10
    · -- Branch 1 (`NoHash`): every word from `1` has no `2`.
      rw [hr1] at hrest
      have h1_no2 : ∀ w : List (Fin a),
          G.toCFG.Derives [.nonterminal (nt 1 (by omega))] (w.map .terminal) →
          hash ∉ w := by
        intro w
        induction hn' : w.length using Nat.strong_induction_on generalizing w with
        | ind n' ih' =>
          intro hd'
          obtain ⟨rhs', hrm', hrest'⟩ := hrule_elim hd'
          simp only [G, pcpToUnivCFG_rules, nt, List.mem_append, List.mem_cons,
            List.not_mem_nil, or_false, List.mem_flatMap, List.mem_map, List.mem_range,
            Prod.mk.injEq] at hrm'
          have h1c : rhs' = [] ∨
              ∃ c : Fin a, c.val ≠ 2 ∧ rhs' = [.terminal c, .nonterminal (nt 1 (by omega))] := by
            rcases hrm' with ((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h)
            · rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1,
              _⟩ <;> omega
            · rcases h with ⟨_, h2⟩ | ⟨c, hc, h2⟩
              · left; exact List.map_eq_nil_iff.mp h2
              · split_ifs at h2 with hc2
                · simp at h2
                · simp only [List.mem_singleton, Prod.mk.injEq] at h2
                  right
                  refine ⟨⟨c, hc⟩, by simpa using hc2, list_eq_of_map_encodeSymbol ?_⟩
                  simpa [CFGInstance.encodeSymbol_terminal, CFGInstance.encodeSymbol_nonterminal,
                    nt] using h2.2
            · omega
            · obtain ⟨_, _, h1, _⟩ := h; omega
            · rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
            · omega
            · rcases h with ⟨h1, _⟩ | ⟨_, _, h1, _⟩ <;> omega
            · rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
            · rcases h with ⟨h1, _⟩ | ⟨_, _, h1, _⟩ <;> omega
            · have := fst_eq_of_mem_pcpSideMismatchRules h; dsimp at this; omega
            · have := fst_eq_of_mem_pcpSideMismatchRules h; dsimp at this; omega
          rcases h1c with h0 | ⟨c, hc2, hcons⟩
          · rw [h0] at hrest'
            have hw0 : w = [] := hnil_elim hrest'
            simp [hw0]
          · rw [hcons] at hrest'
            change G.toCFG.Derives ([.terminal c] ++ [.nonterminal (nt 1 (by omega))])
              (w.map .terminal) at hrest'
            obtain ⟨w₁, w₂, rfl, hw₁, hw₂⟩ := happend_elim hrest'
            have h1e := hterm_elim hw₁; subst h1e
            simp only [List.singleton_append, List.mem_cons, not_or]
            exact ⟨fun h => hc2 (congrArg Fin.val h.symm),
              ih' w₂.length (by simp only [List.length_append, List.length_cons,
                List.length_nil] at hn'; omega) w₂ rfl hw₂⟩
      exact h1_no2 z hrest (by simp [z])
    · -- Branch 2 (`TwoHash`): `z` has only one `2`.
      rw [hr2] at hrest
      obtain ⟨rhs', hrm', hrest'⟩ := hrule_elim hrest
      have h2out : rhs' = [.nonterminal (nt 6 (by omega)), .terminal hash,
          .nonterminal (nt 6 (by omega)), .terminal hash, .nonterminal (nt 6 (by omega))] := by
        simp only [G, pcpToUnivCFG_rules, nt, List.mem_append, List.mem_cons,
          List.not_mem_nil, or_false, List.mem_flatMap, List.mem_map, List.mem_range,
          Prod.mk.injEq] at hrm'
        rcases hrm' with ((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h)
        · rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1,
          _⟩ <;> omega
        · rcases h with ⟨h1, _⟩ | ⟨_, _, h2⟩
          · omega
          · split_ifs at h2 with hc
            · simp at h2
            · simp only [List.mem_singleton, Prod.mk.injEq] at h2; omega
        · exact list_eq_of_map_encodeSymbol (by simpa [nt, hhash_val,
            CFGInstance.encodeSymbol_terminal,
            CFGInstance.encodeSymbol_nonterminal] using h.2)
        · obtain ⟨_, _, h1, _⟩ := h; omega
        · rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
        · omega
        · rcases h with ⟨h1, _⟩ | ⟨_, _, h1, _⟩ <;> omega
        · rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
        · rcases h with ⟨h1, _⟩ | ⟨_, _, h1, _⟩ <;> omega
        · have := fst_eq_of_mem_pcpSideMismatchRules h; dsimp at this; omega
        · have := fst_eq_of_mem_pcpSideMismatchRules h; dsimp at this; omega
      rw [h2out] at hrest'
      have hsp : G.toCFG.Derives
          ([.nonterminal (nt 6 (by omega))] ++ ([.terminal hash] ++
            ([.nonterminal (nt 6 (by omega))] ++ ([.terminal hash] ++
              [.nonterminal (nt 6 (by omega))])))) (z.map .terminal) := hrest'
      obtain ⟨w₁, t₁, hz1, _, ht₁⟩ := happend_elim hsp
      obtain ⟨w₂, t₂, rfl, hw₂, ht₂⟩ := happend_elim ht₁
      have h2e := hterm_elim hw₂; subst h2e
      obtain ⟨w₃, t₃, rfl, _, ht₃⟩ := happend_elim ht₂
      obtain ⟨w₄, w₅, rfl, hw₄, _⟩ := happend_elim ht₃
      have h4e := hterm_elim hw₄; subst h4e
      have ⟨_, hq⟩ := hz_split w₁ (w₃ ++ [hash] ++ w₅) (by rw [hz1]; simp [List.append_assoc])
      exact hno2_r (hq ▸ by simp)
    · -- Branch 3 (`BadLeft`): index symbol before `#`.
      rw [hr3] at hrest
      obtain ⟨rhs', hrm', hrest'⟩ := hrule_elim hrest
      have h3out : ∃ i : Fin k, rhs' =
          [.nonterminal (nt 6 (by omega)), .terminal ⟨3 + i.val, h3lt i⟩,
           .nonterminal (nt 6 (by omega)), .terminal hash,
           .nonterminal (nt 6 (by omega))] := by
        simp only [G, pcpToUnivCFG_rules, nt, List.mem_append, List.mem_cons,
          List.not_mem_nil, or_false, List.mem_flatMap, List.mem_map, List.mem_range,
          Prod.mk.injEq] at hrm'
        rcases hrm' with ((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h)
        · rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1,
          _⟩ <;> omega
        · rcases h with ⟨h1, _⟩ | ⟨_, _, h2⟩
          · omega
          · split_ifs at h2 with hc
            · simp at h2
            · simp only [List.mem_singleton, Prod.mk.injEq] at h2; omega
        · omega
        · obtain ⟨i, hi, _, h2⟩ := h
          exact ⟨⟨i, hi⟩, list_eq_of_map_encodeSymbol (by simpa [nt, hhash_val,
            CFGInstance.encodeSymbol_terminal,
            CFGInstance.encodeSymbol_nonterminal] using h2.symm)⟩
        · rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
        · omega
        · rcases h with ⟨h1, _⟩ | ⟨_, _, h1, _⟩ <;> omega
        · rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
        · rcases h with ⟨h1, _⟩ | ⟨_, _, h1, _⟩ <;> omega
        · have := fst_eq_of_mem_pcpSideMismatchRules h; dsimp at this; omega
        · have := fst_eq_of_mem_pcpSideMismatchRules h; dsimp at this; omega
      obtain ⟨i, h3eq⟩ := h3out
      rw [h3eq] at hrest'
      have hsp : G.toCFG.Derives
          ([.nonterminal (nt 6 (by omega))] ++ ([.terminal ⟨3 + i.val, h3lt i⟩] ++
            ([.nonterminal (nt 6 (by omega))] ++ ([.terminal hash] ++
              [.nonterminal (nt 6 (by omega))])))) (z.map .terminal) := hrest'
      obtain ⟨w₁, t₁, hz1, _, ht₁⟩ := happend_elim hsp
      obtain ⟨w₂, t₂, rfl, hw₂, ht₂⟩ := happend_elim ht₁
      have h2e := hterm_elim hw₂; subst h2e
      obtain ⟨w₃, t₃, rfl, _, ht₃⟩ := happend_elim ht₂
      obtain ⟨w₄, w₅, rfl, hw₄, _⟩ := happend_elim ht₃
      have h4e := hterm_elim hw₄; subst h4e
      have ⟨hp, _⟩ := hz_split (w₁ ++ [⟨3 + i.val, h3lt i⟩] ++ w₃) w₅
        (by rw [hz1]; simp [List.append_assoc]; rfl)
      have hmem : (⟨3 + i.val, h3lt i⟩ : Fin a) ∈ u.map (boolToFin k) := hp ▸ by simp
      obtain ⟨b, -, hb⟩ := List.mem_map.mp hmem
      cases b <;> (have := congrArg Fin.val hb; simp only [hbf0, hbf1] at this; omega)
    · -- Branch 4 (`BadRight`): bit after `#`.
      rw [hr4] at hrest
      obtain ⟨rhs', hrm', hrest'⟩ := hrule_elim hrest
      have h4out : ∃ b : Bool, rhs' =
          [.nonterminal (nt 6 (by omega)), .terminal hash,
           .nonterminal (nt 6 (by omega)), .terminal (boolToFin k b),
           .nonterminal (nt 6 (by omega))] := by
        simp only [G, pcpToUnivCFG_rules, nt, List.mem_append, List.mem_cons,
          List.not_mem_nil, or_false, List.mem_flatMap, List.mem_map, List.mem_range,
          Prod.mk.injEq] at hrm'
        rcases hrm' with ((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h)
        · rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1,
          _⟩ <;> omega
        · rcases h with ⟨h1, _⟩ | ⟨_, _, h2⟩
          · omega
          · split_ifs at h2 with hc
            · simp at h2
            · simp only [List.mem_singleton, Prod.mk.injEq] at h2; omega
        · omega
        · obtain ⟨_, _, h1, _⟩ := h; omega
        · rcases h with ⟨_, h2⟩ | ⟨_, h2⟩
          · exact ⟨false, list_eq_of_map_encodeSymbol (by simpa [nt, hbf0, hbf1, hhash_val,
              CFGInstance.encodeSymbol_terminal, CFGInstance.encodeSymbol_nonterminal] using h2)⟩
          · exact ⟨true, list_eq_of_map_encodeSymbol (by simpa [nt, hbf0, hbf1, hhash_val,
              CFGInstance.encodeSymbol_terminal, CFGInstance.encodeSymbol_nonterminal] using h2)⟩
        · omega
        · rcases h with ⟨h1, _⟩ | ⟨_, _, h1, _⟩ <;> omega
        · rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
        · rcases h with ⟨h1, _⟩ | ⟨_, _, h1, _⟩ <;> omega
        · have := fst_eq_of_mem_pcpSideMismatchRules h; dsimp at this; omega
        · have := fst_eq_of_mem_pcpSideMismatchRules h; dsimp at this; omega
      obtain ⟨b, h4eq⟩ := h4out
      rw [h4eq] at hrest'
      have hsp : G.toCFG.Derives
          ([.nonterminal (nt 6 (by omega))] ++ ([.terminal hash] ++
            ([.nonterminal (nt 6 (by omega))] ++ ([.terminal (boolToFin k b)] ++
              [.nonterminal (nt 6 (by omega))])))) (z.map .terminal) := hrest'
      obtain ⟨w₁, t₁, hz1, _, ht₁⟩ := happend_elim hsp
      obtain ⟨w₂, t₂, rfl, hw₂, ht₂⟩ := happend_elim ht₁
      have h2e := hterm_elim hw₂; subst h2e
      obtain ⟨w₃, t₃, rfl, _, ht₃⟩ := happend_elim ht₂
      obtain ⟨w₄, w₅, rfl, hw₄, _⟩ := happend_elim ht₃
      have h4e := hterm_elim hw₄; subst h4e
      have ⟨_, hq⟩ := hz_split w₁ (w₃ ++ [boolToFin k b] ++ w₅)
        (by rw [hz1]; simp [List.append_assoc])
      have hmem : boolToFin k b ∈ idxToRevFin k is := hq ▸ by simp
      obtain ⟨i, -, hi⟩ := List.mem_map.mp hmem
      cases b <;> (have := congrArg Fin.val hi; simp only [hbf0, hbf1] at this; omega)
    · -- Branch 5 (`EmptyRight`): `z` ends with `#`.
      rw [hr5] at hrest
      obtain ⟨rhs', hrm', hrest'⟩ := hrule_elim hrest
      have h5out : rhs' = [.nonterminal (nt 6 (by omega)), .terminal hash] := by
        simp only [G, pcpToUnivCFG_rules, nt, List.mem_append, List.mem_cons,
          List.not_mem_nil, or_false, List.mem_flatMap, List.mem_map, List.mem_range,
          Prod.mk.injEq] at hrm'
        rcases hrm' with ((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h)
        · rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1,
          _⟩ <;> omega
        · rcases h with ⟨h1, _⟩ | ⟨_, _, h2⟩
          · omega
          · split_ifs at h2 with hc
            · simp at h2
            · simp only [List.mem_singleton, Prod.mk.injEq] at h2; omega
        · omega
        · obtain ⟨_, _, h1, _⟩ := h; omega
        · rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
        · exact list_eq_of_map_encodeSymbol (by simpa [nt, hhash_val,
            CFGInstance.encodeSymbol_terminal,
            CFGInstance.encodeSymbol_nonterminal] using h.2)
        · rcases h with ⟨h1, _⟩ | ⟨_, _, h1, _⟩ <;> omega
        · rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
        · rcases h with ⟨h1, _⟩ | ⟨_, _, h1, _⟩ <;> omega
        · have := fst_eq_of_mem_pcpSideMismatchRules h; dsimp at this; omega
        · have := fst_eq_of_mem_pcpSideMismatchRules h; dsimp at this; omega
      rw [h5out] at hrest'
      change G.toCFG.Derives ([.nonterminal (nt 6 (by omega))] ++ [.terminal hash])
        (z.map .terminal) at hrest'
      obtain ⟨w₁, w₂, hz1, _, hw₂⟩ := happend_elim hrest'
      have h2e := hterm_elim hw₂; subst h2e
      have ⟨_, hq⟩ := hz_split w₁ [] (by rw [hz1]; simp)
      have hnil : is = [] := by
        have := List.map_eq_nil_iff.mp hq.symm
        exact List.reverse_eq_nil_iff.mp this
      exact hne hnil
    · -- Branch 9 (`MisTop`)
      rw [hr9] at hrest
      obtain ⟨u', is', hz', hne_top⟩ := (hmis_spec 9 (by omega) true (Or.inl ⟨rfl, rfl⟩)).2 z hrest
      obtain ⟨hp, hq⟩ := hz_split (u'.map (boolToFin k)) (idxToRevFin k is') hz'
      have hu_eq : u' = u := List.map_injective_iff.mpr (boolToFin_injective k) hp
      have his_eq : is' = is := idxToRevFin_injective k hq
      subst hu_eq; subst his_eq
      exact hne_top rfl
    · -- Branch 10 (`MisBot`)
      rw [hr10] at hrest
      obtain ⟨u', is', hz', hne_bot⟩ :=
        (hmis_spec 10 (by omega) false (Or.inr ⟨rfl, rfl⟩)).2 z hrest
      obtain ⟨hp, hq⟩ := hz_split (u'.map (boolToFin k)) (idxToRevFin k is') hz'
      have hu_eq : u' = u := List.map_injective_iff.mpr (boolToFin_injective k) hp
      have his_eq : is' = is := idxToRevFin_injective k hq
      subst hu_eq; subst his_eq
      exact hne_bot heq
  · -- If `P` has no solution, then every `z : List (Fin a)` is in `G.language`.
    intro hnosol
    refine Set.ext fun (z : List (Fin a)) => ?_
    refine (G.mem_language_iff z).trans ⟨fun _ => Set.mem_univ z, fun _ => ?_⟩
    -- Case 1: `2 ∉ z` → branch 1 (`NoHash`).
    by_cases h2z : hash ∉ z
    · have h1_der : ∀ w : List (Fin a), hash ∉ w →
          G.toCFG.Derives [.nonterminal (nt 1 (by omega))] (w.map .terminal) := by
        intro w
        induction w with
        | nil =>
          intro _
          apply Relation.ReflTransGen.single
          refine ⟨⟨nt 1 (by omega), []⟩, hrule_of (nt 1 (by omega)) [] ?_,
            ContextFreeRule.Rewrites.input_output⟩
          simp [G, pcpToUnivCFG_rules, nt]
        | cons c w ih =>
          intro hnot
          have hc2 : c.val ≠ 2 := fun h => hnot (by
            have : c = hash := Fin.ext h
            simp [this])
          have hr : (⟨nt 1 (by omega), [.terminal c, .nonterminal (nt 1 (by omega))]⟩ :
              ContextFreeRule (Fin a) (Fin 11)) ∈ G.toCFG.rules := by
            apply hrule_of
            simp only [G, pcpToUnivCFG_rules, nt, CFGInstance.encodeSymbol_terminal,
              CFGInstance.encodeSymbol_nonterminal, List.map_cons, List.map_nil,
              List.mem_append, List.mem_cons, List.mem_flatMap, List.mem_range]
            left; left; left; left; left; left; left; left; left; right; right
            refine ⟨c.val, c.isLt, ?_⟩
            have hbeq : (c.val == 2) = false := beq_false_of_ne hc2
            simp [hbeq]
          have hstep : G.toCFG.Derives [.nonterminal (nt 1 (by omega))]
              ([.terminal c] ++ [.nonterminal (nt 1 (by omega))]) :=
            ContextFreeGrammar.Produces.single (g := G.toCFG)
              ⟨_, hr, ContextFreeRule.Rewrites.input_output⟩
          exact hstep.trans
            (cfgDerives_append (.refl _) (ih fun h => hnot (List.mem_cons_of_mem _ h)))
      exact (hS_to 1 (by omega) (by simp)).trans (h1_der z h2z)
    · push Not at h2z
      obtain ⟨p, q, rfl⟩ := List.append_of_mem h2z
      -- Case 2: `2 ∈ p ∨ 2 ∈ q` → branch 2 (`TwoHash`).
      by_cases h2p : hash ∈ p ∨ hash ∈ q
      · have hr2 : (⟨nt 2 (by omega),
            [.nonterminal (nt 6 (by omega)), .terminal hash,
             .nonterminal (nt 6 (by omega)), .terminal hash,
             .nonterminal (nt 6 (by omega))]⟩ :
            ContextFreeRule (Fin a) (Fin 11)) ∈ G.toCFG.rules := by
          apply hrule_of
          simp [G, pcpToUnivCFG_rules, nt, hhash_val, CFGInstance.encodeSymbol_terminal,
            CFGInstance.encodeSymbol_nonterminal]
        have hgo2 : ∀ w₁ w₂ w₃ : List (Fin a),
            G.toCFG.Derives [.nonterminal (nt 2 (by omega))]
              ((w₁ ++ [hash] ++ w₂ ++ [hash] ++ w₃).map .terminal) := by
          intro w₁ w₂ w₃
          have hst : G.toCFG.Derives [.nonterminal (nt 2 (by omega))]
              ([.nonterminal (nt 6 (by omega))] ++ ([.terminal hash] ++
                ([.nonterminal (nt 6 (by omega))] ++ ([.terminal hash] ++
                  [.nonterminal (nt 6 (by omega))])))) :=
            ContextFreeGrammar.Produces.single (g := G.toCFG)
              ⟨_, hr2, ContextFreeRule.Rewrites.input_output⟩
          have hd := cfgDerives_append (h6 w₁)
            (cfgDerives_append (ContextFreeGrammar.Derives.refl [.terminal hash])
              (cfgDerives_append (h6 w₂)
                (cfgDerives_append (ContextFreeGrammar.Derives.refl [.terminal hash]) (h6 w₃))))
          exact hcast_r2 (by
            change (w₁.map .terminal ++ ([.terminal hash] ++
              (w₂.map .terminal ++ ([.terminal hash] ++ w₃.map .terminal))) :
              List (Symbol (Fin a) (Fin 11))) =
              (w₁ ++ [hash] ++ w₂ ++ [hash] ++ w₃).map .terminal
            simp [List.append_assoc, List.map_append]) (hst.trans hd)
        rcases h2p with hp2 | hq2
        · obtain ⟨p₁, p₂, rfl⟩ := List.append_of_mem hp2
          exact (hS_to 2 (by omega) (by simp)).trans
            (hcast_r (by simp [List.append_assoc]) (hgo2 p₁ p₂ q))
        · obtain ⟨q₁, q₂, rfl⟩ := List.append_of_mem hq2
          exact (hS_to 2 (by omega) (by simp)).trans
            (hcast_r (by simp [List.append_assoc]) (hgo2 p q₁ q₂))
      · push Not at h2p
        -- Case 3: some `c ∈ p` has `3 ≤ c.val` → branch 3 (`BadLeft`).
        by_cases hbadL : ∃ c ∈ p, 3 ≤ c.val
        · obtain ⟨c, hc, hc3⟩ := hbadL
          obtain ⟨p₁, p₂, rfl⟩ := List.append_of_mem hc
          let idx : Fin k := ⟨c.val - 3, by omega⟩
          have hcval : c.val = 3 + idx.val := by simp [idx]; omega
          have hr3 : (⟨nt 3 (by omega),
              [.nonterminal (nt 6 (by omega)), .terminal c,
               .nonterminal (nt 6 (by omega)), .terminal hash,
               .nonterminal (nt 6 (by omega))]⟩ :
              ContextFreeRule (Fin a) (Fin 11)) ∈ G.toCFG.rules := by
            apply hrule_of
            simp only [G, pcpToUnivCFG_rules, nt, hhash_val, CFGInstance.encodeSymbol_terminal,
              CFGInstance.encodeSymbol_nonterminal, List.map_cons, List.map_nil,
              List.mem_append, List.mem_map, List.mem_range, hcval]
            left; left; left; left; left; left; left; right
            exact ⟨idx.val, idx.isLt, rfl⟩
          have hst : G.toCFG.Derives [.nonterminal (nt 3 (by omega))]
              ([.nonterminal (nt 6 (by omega))] ++ ([.terminal c] ++
                ([.nonterminal (nt 6 (by omega))] ++ ([.terminal hash] ++
                  [.nonterminal (nt 6 (by omega))])))) :=
            ContextFreeGrammar.Produces.single (g := G.toCFG)
              ⟨_, hr3, ContextFreeRule.Rewrites.input_output⟩
          have hd := cfgDerives_append (h6 p₁)
            (cfgDerives_append (ContextFreeGrammar.Derives.refl [.terminal c])
              (cfgDerives_append (h6 p₂)
                (cfgDerives_append (ContextFreeGrammar.Derives.refl [.terminal hash]) (h6 q))))
          exact (hS_to 3 (by omega) (by simp)).trans
            (hcast_r2 (by
              change (p₁.map .terminal ++ ([.terminal c] ++
                (p₂.map .terminal ++ ([.terminal hash] ++ q.map .terminal))) :
                List (Symbol (Fin a) (Fin 11))) =
                (p₁ ++ c :: p₂ ++ hash :: q).map .terminal
              simp [List.append_assoc, List.map_append]) (hst.trans hd))
        · -- Case 4: some `c ∈ q` has `c.val < 2` → branch 4 (`BadRight`).
          by_cases hbadR : ∃ c ∈ q, c.val < 2
          · obtain ⟨c, hc, hc2⟩ := hbadR
            obtain ⟨q₁, q₂, rfl⟩ := List.append_of_mem hc
            have hr4 : (⟨nt 4 (by omega),
                [.nonterminal (nt 6 (by omega)), .terminal hash,
                 .nonterminal (nt 6 (by omega)), .terminal c,
                 .nonterminal (nt 6 (by omega))]⟩ :
                ContextFreeRule (Fin a) (Fin 11)) ∈ G.toCFG.rules := by
              apply hrule_of
              have hc01 : c.val = 0 ∨ c.val = 1 := by omega
              rcases hc01 with h0 | h1
              · simp [G, pcpToUnivCFG_rules, nt, hhash_val, CFGInstance.encodeSymbol_terminal,
                  CFGInstance.encodeSymbol_nonterminal, h0]
              · simp [G, pcpToUnivCFG_rules, nt, hhash_val, CFGInstance.encodeSymbol_terminal,
                  CFGInstance.encodeSymbol_nonterminal, h1]
            have hst : G.toCFG.Derives [.nonterminal (nt 4 (by omega))]
                ([.nonterminal (nt 6 (by omega))] ++ ([.terminal hash] ++
                  ([.nonterminal (nt 6 (by omega))] ++ ([.terminal c] ++
                    [.nonterminal (nt 6 (by omega))])))) :=
              ContextFreeGrammar.Produces.single (g := G.toCFG)
                ⟨_, hr4, ContextFreeRule.Rewrites.input_output⟩
            have hd := cfgDerives_append (h6 p)
              (cfgDerives_append (ContextFreeGrammar.Derives.refl [.terminal hash])
                (cfgDerives_append (h6 q₁)
                  (cfgDerives_append (ContextFreeGrammar.Derives.refl [.terminal c]) (h6 q₂))))
            exact (hS_to 4 (by omega) (by simp)).trans
              (hcast_r2 (by
                change (p.map .terminal ++ ([.terminal hash] ++
                  (q₁.map .terminal ++ ([.terminal c] ++ q₂.map .terminal))) :
                  List (Symbol (Fin a) (Fin 11))) =
                  (p ++ hash :: (q₁ ++ c :: q₂)).map .terminal
                simp [List.map_append]) (hst.trans hd))
          · -- Case 5: `q = []` → branch 5 (`EmptyRight`).
            by_cases hqnil : q = []
            · subst hqnil
              have hr5 : (⟨nt 5 (by omega),
                  [.nonterminal (nt 6 (by omega)), .terminal hash]⟩ :
                  ContextFreeRule (Fin a) (Fin 11)) ∈ G.toCFG.rules := by
                apply hrule_of
                simp [G, pcpToUnivCFG_rules, nt, hhash_val, CFGInstance.encodeSymbol_terminal,
                  CFGInstance.encodeSymbol_nonterminal]
              have hst : G.toCFG.Derives [.nonterminal (nt 5 (by omega))]
                  ([.nonterminal (nt 6 (by omega))] ++ [.terminal hash]) :=
                ContextFreeGrammar.Produces.single (g := G.toCFG)
                  ⟨_, hr5, ContextFreeRule.Rewrites.input_output⟩
              have hd := cfgDerives_append (h6 p)
                (ContextFreeGrammar.Derives.refl [.terminal hash])
              exact (hS_to 5 (by omega) (by simp)).trans
                (hcast_r2 (by
                  change (p.map .terminal ++ [.terminal hash] : List (Symbol (Fin a) (Fin 11))) =
                    (p ++ [hash]).map .terminal
                  simp) (hst.trans hd))
            · -- Now `p = u.map (boolToFin k)` and `q = idxToRevFin k is` with `is ≠ []`!
              push Not at hbadL hbadR
              have hp_bits : ∀ c ∈ p, c.val < 2 := fun c hc => by
                have hlt3 := hbadL c hc
                have hne2 : c.val ≠ 2 := fun h =>
                  h2p.1 ((Fin.ext h : c = hash) ▸ hc)
                omega
              have hq_idx : ∀ c ∈ q, 3 ≤ c.val := fun c hc => by
                have hge2 := hbadR c hc
                have hne2 : c.val ≠ 2 := fun h =>
                  h2p.2 ((Fin.ext h : c = hash) ▸ hc)
                omega
              let u : List Bool := p.map fun c => decide (c.val = 1)
              have hp_eq : u.map (boolToFin k) = p := by
                rw [List.map_map]
                have hpt : ∀ c ∈ p, boolToFin k (decide (c.val = 1)) = c := by
                  intro c hc
                  have := hp_bits c hc
                  by_cases h1 : c.val = 1
                  · ext; simp only [h1, decide_true, hbf1]
                  · ext; simp only [h1, decide_false, hbf0]; omega
                have hmap_id : ∀ {α : Type} {f : α → α} {l : List α},
                    (∀ x ∈ l, f x = x) → l.map f = l := by
                  intro α f l
                  induction l with
                  | nil => intro _; rfl
                  | cons x xs ih =>
                    intro h
                    simp [h x List.mem_cons_self, ih fun y hy => h y (List.mem_cons_of_mem _ hy)]
                exact hmap_id hpt
              let is : List (Fin k) := (q.pmap (fun c hc => ⟨c.val - 3, by omega⟩) hq_idx).reverse
              have hq_eq : idxToRevFin k is = q := by
                simp only [is, idxToRevFin_reverse]
                have haux : ∀ (l : List (Fin a)) (hl : ∀ c ∈ l, 3 ≤ c.val),
                    (l.pmap (fun c hc => (⟨c.val - 3, by omega⟩ : Fin k)) hl).map
                      (fun i : Fin k => (⟨3 + i.val, h3lt i⟩ : Fin a)) = l := by
                  intro l
                  induction l with
                  | nil => intro _; rfl
                  | cons c l ih =>
                    intro hl
                    simp only [List.pmap, List.map_cons]
                    congr 1
                    · ext; dsimp; have := hl c List.mem_cons_self; omega
                    · exact ih fun c' hc' => hl c' (List.mem_cons_of_mem _ hc')
                exact haux q hq_idx
              have his_ne : is ≠ [] := by
                intro hnil
                have := hq_eq
                rw [hnil] at this
                exact hqnil this.symm
              by_cases htop : u = tops (is.map P.get)
              · have hbot : u ≠ bottoms (is.map P.get) := fun hb =>
                  hnosol ⟨is, his_ne, htop.symm.trans hb⟩
                have h10 := (hmis_spec 10 (by omega) false (Or.inr ⟨rfl, rfl⟩)).1 u is hbot
                rw [hp_eq, hq_eq] at h10
                exact (hS_to 10 (by omega) (by simp)).trans
                  (hcast_r (by simp [List.append_assoc]) h10)
              · have h9 := (hmis_spec 9 (by omega) true (Or.inl ⟨rfl, rfl⟩)).1 u is htop
                rw [hp_eq, hq_eq] at h9
                exact (hS_to 9 (by omega) (by simp)).trans
                  (hcast_r (by simp [List.append_assoc]) h9)

/-- **Theorem 4.2 (universality lemma, `main.tex:299-300`)**: `CFGUniversality` is undecidable
(proved directly from `Cslib.PostCorrespondence.not_computablePred_solvable_bool`). -/
theorem not_computablePred_cfgUniversality :
    ¬ ComputablePred (fun g : CFGInstance => g ∈ CFGUniversality) := by
  intro hcomp
  have hnot : ComputablePred (fun g : CFGInstance => g ∉ CFGUniversality) := by
    obtain ⟨inst, h⟩ := hcomp
    refine ⟨fun g => @instDecidableNot _ (inst g), ?_⟩
    simpa only [decide_not] using Primrec.not.to_comp.comp h
  have hred : (Solvable : List (Domino Bool) → Prop) ≤₀
      (fun g : CFGInstance => g ∉ CFGUniversality) :=
    ⟨pcpToUnivCFG, primrec_pcpToUnivCFG.to_comp, fun P => by
      simp [pcpToUnivCFG_mem_universality_iff P]⟩
  exact not_computablePred_solvable_bool (ComputablePred.computable_of_manyOneReducible hred hnot)

end Papers.arxiv_1512_08168
