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
public import Papers.arxiv_1512_08168.Hardness
public import Papers.arxiv_1512_08168.SLTToNFA
public import Papers.arxiv_1512_08168.AlwaysPangram
public import CslibFrontier.Computability.Complexity.Classes.P
public import CslibFrontier.Computability.Complexity.Reduction

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListBinaryLookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD

/-!
# Always-Perfect-Pangram Problem (Corollary 7.2) and Table 1 Always-Pangram Corollaries

Formalization of **Corollary 7.2** (`main.tex:499-510`, `CFGAlwaysPerfectPangram ∈ P encCFG`)
and all Table 1 (`tbl:summary`) always-pangram `P` and trivial-cell characterizations across
`NFA`, `DFA`, `FinDFA`, `CofinDFA`, `2-SLT`, `3-SLT`, and `k-SPT`.
-/

public section

namespace Papers.arxiv_1512_08168

private theorem cfgDerives_append {T : Type*} {G : ContextFreeGrammar T}
    {u₁ v₁ u₂ v₂ : List (Symbol T G.NT)}
    (h1 : G.Derives u₁ v₁) (h2 : G.Derives u₂ v₂) :
    G.Derives (u₁ ++ u₂) (v₁ ++ v₂) :=
  (h1.append_right u₂).trans (h2.append_left v₁)

open Turing.MultiTapeTM ComputableInPolyTime Cslib.Complexity

/-! ### Corollary 7.2: Always-Perfect-Pangram (`L(g) ⊆ E_Σ`) in `P` -/

/-- Nonterminal `A` is useful (generating and reachable from `g.toCFG.initial` via rules whose
RHS nonterminals are all generating). -/
inductive CFGInstance.GenReach (g : CFGInstance) : Fin (g.numNT + 1) → Prop where
  | init (h : g.IsGenerating g.toCFG.initial) : g.GenReach g.toCFG.initial
  | step {A B : Fin (g.numNT + 1)} (r : ContextFreeRule (Fin g.alphaSize) (Fin (g.numNT + 1)))
      (hA : g.GenReach A) (hr : r ∈ g.toCFG.rules) (hin : r.input = A)
      (hgen : ∀ C : Fin (g.numNT + 1), Symbol.nonterminal C ∈ r.output → g.IsGenerating C)
      (hmem : Symbol.nonterminal B ∈ r.output) :
      g.GenReach B

private theorem nodup_of_toFinset_card_eq {α : Type*} [DecidableEq α] {l : List α}
    (h : l.toFinset.card = l.length) : l.Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a xs ih =>
    by_cases ha : a ∈ xs
    · rw [List.toFinset_cons, Finset.insert_eq_of_mem (List.mem_toFinset.mpr ha)] at h
      have hle := List.toFinset_card_le xs
      simp only [List.length_cons] at h
      omega
    · rw [List.toFinset_cons, Finset.card_insert_of_notMem (by simpa using ha)] at h
      simp only [List.length_cons] at h
      exact List.nodup_cons.mpr ⟨ha, ih (by omega)⟩

private theorem genReach_isGenerating {g : CFGInstance} {A : Fin (g.numNT + 1)}
    (h : g.GenReach A) : g.IsGenerating A := by
  cases h with
  | init h0 => exact h0
  | step _ _ _ _ hgen hmem => exact hgen A hmem

/-- Every `GenReach` nonterminal `A` can be embedded into a derivation `S ⇒* u ++ A ++ t` with
terminal strings `u, t`. -/
private theorem exists_context_of_genReach {g : CFGInstance} {A : Fin (g.numNT + 1)}
    (h : g.GenReach A) :
    ∃ u t : List (Fin g.alphaSize),
      g.toCFG.Derives [.nonterminal g.toCFG.initial]
        (u.map .terminal ++ [.nonterminal A] ++ t.map .terminal) := by
  have hgen_list : ∀ l : List (Symbol (Fin g.alphaSize) (Fin (g.numNT + 1))),
      (∀ C, Symbol.nonterminal C ∈ l → g.IsGenerating C) →
      ∃ w : List (Fin g.alphaSize), g.toCFG.Derives l (w.map .terminal) := by
    intro l
    induction l with
    | nil => intro _; exact ⟨[], Relation.ReflTransGen.refl⟩
    | cons s rest ih =>
      intro hl
      obtain ⟨w₂, hw₂⟩ := ih fun C hC => hl C (List.mem_cons_of_mem _ hC)
      cases s with
      | terminal c =>
        exact ⟨c :: w₂, cfgDerives_append (u₁ := [.terminal c]) Relation.ReflTransGen.refl hw₂⟩
      | nonterminal C =>
        obtain ⟨w₁, hw₁⟩ := hl C List.mem_cons_self
        refine ⟨w₁ ++ w₂, ?_⟩
        have hcat := cfgDerives_append hw₁ hw₂
        rw [← List.map_append] at hcat
        exact hcat
  induction h with
  | init _ => exact ⟨[], [], by simpa using Relation.ReflTransGen.refl⟩
  | @step _ B r _ hr hin hgen hmem ih =>
    obtain ⟨u₁, t₁, hctx⟩ := ih
    obtain ⟨p, q, hpq⟩ := List.append_of_mem hmem
    obtain ⟨wp, hwp⟩ := hgen_list p fun C hC => hgen C (hpq ▸ by simp [hC])
    obtain ⟨wq, hwq⟩ := hgen_list q fun C hC => hgen C (hpq ▸ by simp [hC])
    have hstep1 : g.toCFG.Derives
        (u₁.map .terminal ++ [.nonterminal r.input] ++ t₁.map .terminal)
        (u₁.map .terminal ++ (p ++ [.nonterminal B] ++ q) ++ t₁.map .terminal) := by
      have h1 : g.toCFG.Derives [.nonterminal r.input] (p ++ [.nonterminal B] ++ q) := by
        have hrw : p ++ [.nonterminal B] ++ q = r.output := by simp [hpq]
        exact hrw.symm ▸ Relation.ReflTransGen.single ⟨r, hr, ContextFreeRule.Rewrites.input_output⟩
      exact cfgDerives_append
        (cfgDerives_append Relation.ReflTransGen.refl h1) Relation.ReflTransGen.refl
    have hstep2 : g.toCFG.Derives
        (u₁.map .terminal ++ (p ++ [.nonterminal B] ++ q) ++ t₁.map .terminal)
        ((u₁ ++ wp).map .terminal ++ [.nonterminal B] ++ (wq ++ t₁).map .terminal) := by
      let bSym : Symbol (Fin g.alphaSize) (Fin (g.numNT + 1)) := .nonterminal B
      have hmid : g.toCFG.Derives (p ++ [bSym] ++ q)
          (wp.map .terminal ++ [bSym] ++ wq.map .terminal) :=
        cfgDerives_append
          (cfgDerives_append hwp (Relation.ReflTransGen.refl (a := [bSym]))) hwq
      have hd : g.toCFG.Derives
          (u₁.map Symbol.terminal ++ (p ++ [bSym] ++ q) ++ t₁.map Symbol.terminal)
          (u₁.map Symbol.terminal ++ (wp.map Symbol.terminal ++ [bSym] ++ wq.map Symbol.terminal) ++
            t₁.map Symbol.terminal) :=
        cfgDerives_append
          (cfgDerives_append (Relation.ReflTransGen.refl (a := u₁.map Symbol.terminal)) hmid)
          (Relation.ReflTransGen.refl (a := t₁.map Symbol.terminal))
      have hr : u₁.map Symbol.terminal ++ (wp.map Symbol.terminal ++ [bSym] ++
            wq.map Symbol.terminal) ++ t₁.map Symbol.terminal =
          (u₁ ++ wp).map Symbol.terminal ++ [bSym] ++ (wq ++ t₁).map Symbol.terminal := by
        simp [List.map_append, List.append_assoc]
      exact hr ▸ hd
    rw [← hin] at hctx
    exact ⟨u₁ ++ wp, wq ++ t₁, (hctx.trans hstep1).trans hstep2⟩

private theorem derives_all_isGenerating {g : CFGInstance}
    {α : List (Symbol (Fin g.alphaSize) g.toCFG.NT)} {w : List (Fin g.alphaSize)}
    (hder : g.toCFG.Derives α (w.map .terminal)) :
    ∀ C : g.toCFG.NT, Symbol.nonterminal C ∈ α → g.IsGenerating C := by
  have hgen_ind : ∀ C : g.toCFG.NT, Symbol.nonterminal C ∈ α → GenInd g C := by
    refine Relation.ReflTransGen.head_induction_on hder ?_ ?_
    · intro C hC
      obtain ⟨_, _, h⟩ := List.mem_map.mp hC
      cases h
    · intro β γ hprod _ ih C hC
      obtain ⟨r, hr, hrw⟩ := hprod
      obtain ⟨p, q, hpq, rfl⟩ := hrw.exists_parts
      rw [hpq] at hC
      simp only [List.mem_append, List.mem_singleton] at hC
      rcases hC with (h1 | h2) | h3
      · exact ih C (by simp [h1])
      · have hCin : C = r.input := Symbol.nonterminal.inj h2
        subst hCin
        exact GenInd.rule r hr fun D hD =>
          ih D (List.mem_append_left _ (List.mem_append_right _ hD))
      · exact ih C (by simp [h3])
  exact fun C hC => (genInd_iff_isGenerating g C).mp (hgen_ind C hC)

private theorem derives_length_eq_of_consistent {g : CFGInstance}
    (len : Fin (g.numNT + 1) → ℕ)
    (hcons : ∀ r ∈ g.toCFG.rules, g.GenReach r.input →
      (∀ B : Fin (g.numNT + 1), Symbol.nonterminal B ∈ r.output → g.IsGenerating B) →
      len r.input = (r.output.map fun s =>
        match s with | .terminal _ => 1 | .nonterminal B => len B).sum)
    {α : List (Symbol (Fin g.alphaSize) g.toCFG.NT)} {w : List (Fin g.alphaSize)}
    (hder : g.toCFG.Derives α (w.map .terminal))
    (hα : ∀ A : g.toCFG.NT, Symbol.nonterminal A ∈ α → g.GenReach A) :
    w.length = (α.map fun s =>
      match s with | .terminal _ => 1 | .nonterminal B => len B).sum := by
  refine Relation.ReflTransGen.head_induction_on hder ?_ ?_ hα
  · intro _
    rw [List.map_map]
    have : (w.map fun _ => 1).sum = w.length := by
      induction w with | nil => simp | cons _ _ ih => simp; omega
    exact this.symm
  · intro β γ hprod hrest ih hβ
    obtain ⟨r, hr, hrw⟩ := hprod
    obtain ⟨p, q, hpq, rfl⟩ := hrw.exists_parts
    have hrin : g.GenReach r.input :=
      hβ r.input (hpq ▸ List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self))
    have hrgen : ∀ B : Fin (g.numNT + 1), Symbol.nonterminal B ∈ r.output → g.IsGenerating B :=
      fun B hB => derives_all_isGenerating hrest B
        (List.mem_append_left _ (List.mem_append_right _ hB))
    have hmid : ∀ C : g.toCFG.NT, Symbol.nonterminal C ∈ p ++ r.output ++ q → g.GenReach C := by
      intro C hC
      rw [List.mem_append, List.mem_append] at hC
      rcases hC with (hp | hro) | hq
      · exact hβ C (hpq ▸ List.mem_append_left _ (List.mem_append_left _ hp))
      · exact CFGInstance.GenReach.step r hrin hr rfl hrgen hro
      · exact hβ C (hpq ▸ List.mem_append_right _ hq)
    rw [hpq, ih hmid]
    simp only [List.map_append, List.map_singleton, List.sum_append, List.sum_singleton]
    rw [hcons r hr hrin hrgen]

/-- **Corollary 7.2 characterization (`main.tex:495-506`)**:
`g ∈ CFGAlwaysPerfectPangram` iff `g ∈ CFGAlwaysPangram` and either `¬ g.IsGenerating S` or
there exists a nonterminal length assignment `len` with `len S = g.alphaSize` consistent with
every generating rule of every `GenReach` nonterminal. -/
theorem cfgAlwaysPerfectPangram_iff_uniqueLength (g : CFGInstance) :
    g ∈ CFGAlwaysPerfectPangram ↔
      g ∈ CFGAlwaysPangram ∧
      (¬ g.IsGenerating g.toCFG.initial ∨
        ∃ len : Fin (g.numNT + 1) → ℕ,
          len g.toCFG.initial = g.alphaSize ∧
          ∀ r ∈ g.toCFG.rules, g.GenReach r.input →
            (∀ B : Fin (g.numNT + 1), Symbol.nonterminal B ∈ r.output → g.IsGenerating B) →
            len r.input = (r.output.map fun s =>
              match s with | .terminal _ => 1 | .nonterminal B => len B).sum) := by
  have hsubE : g ∈ CFGAlwaysPerfectPangram ↔
      g ∈ CFGAlwaysPangram ∧ ∀ w ∈ g.language, w.length = g.alphaSize := by
    rw [mem_cfgAlwaysPerfectPangram_iff, mem_cfgAlwaysPangram_iff]
    constructor
    · intro h
      refine ⟨fun w hw => perfectPangramLanguage_subset_pangramLanguage _ (h hw), fun w hw => ?_⟩
      simpa using length_eq_card_of_mem_perfectPangramLanguage (h hw)
    · rintro ⟨hP, hlen⟩ w hw
      rw [mem_perfectPangramLanguage_iff]
      have hwP := mem_pangramLanguage_iff.mp (hP hw)
      refine ⟨?_, hwP⟩
      have hfin : w.toFinset = Finset.univ := by ext c; simp [hwP c]
      have hcard : w.toFinset.card = w.length := by
        rw [hfin, Finset.card_univ, Fintype.card_fin, hlen w hw]
      exact nodup_of_toFinset_card_eq hcard
  rw [hsubE]
  refine and_congr_right fun _ => ?_
  constructor
  · intro hall
    by_cases hgen0 : g.IsGenerating g.toCFG.initial
    · right
      classical
      let len : Fin (g.numNT + 1) → ℕ := fun A =>
        if h : g.IsGenerating A then (Classical.choose h).length else 0
      -- For every `GenReach` nonterminal `A`, all derived terminal words have length `len A`.
      have huniq : ∀ A : Fin (g.numNT + 1), g.GenReach A →
          ∀ w : List (Fin g.alphaSize),
            g.toCFG.Derives [.nonterminal A] (w.map .terminal) → w.length = len A := by
        intro A hA w hw
        have hgenA := genReach_isGenerating hA
        have hchoose := Classical.choose_spec hgenA
        obtain ⟨u, t, hctx⟩ := exists_context_of_genReach hA
        have h1 : u ++ w ++ t ∈ g.language := by
          rw [CFGInstance.mem_language_iff]
          have hd := cfgDerives_append
            (cfgDerives_append (u₁ := u.map .terminal) Relation.ReflTransGen.refl hw)
            (Relation.ReflTransGen.refl (a := t.map .terminal))
          simpa [List.map_append] using hctx.trans hd
        have h2 : u ++ Classical.choose hgenA ++ t ∈ g.language := by
          rw [CFGInstance.mem_language_iff]
          have hd := cfgDerives_append
            (cfgDerives_append (u₁ := u.map .terminal) Relation.ReflTransGen.refl hchoose)
            (Relation.ReflTransGen.refl (a := t.map .terminal))
          simpa [List.map_append] using hctx.trans hd
        have hl1 := hall _ h1
        have hl2 := hall _ h2
        simp only [List.length_append] at hl1 hl2
        simp only [len, hgenA, ↓reduceDIte]
        omega
      refine ⟨len, ?_, fun r hr hrin hrgen => ?_⟩
      · have h0 := Classical.choose_spec hgen0
        have hl := hall (Classical.choose hgen0) ((g.mem_language_iff _).mpr h0)
        simp only [len, hgen0, ↓reduceDIte]
        exact hl
      · have hder_rhs : ∀ l : List (Symbol (Fin g.alphaSize) (Fin (g.numNT + 1))),
            (∀ B, Symbol.nonterminal B ∈ l → g.GenReach B) →
            ∃ w : List (Fin g.alphaSize), g.toCFG.Derives l (w.map .terminal) ∧
              w.length = (l.map fun s =>
                match s with | .terminal _ => 1 | .nonterminal B => len B).sum := by
          intro l
          induction l with
          | nil => intro _; exact ⟨[], Relation.ReflTransGen.refl, rfl⟩
          | cons s rest ih =>
            intro hl
            obtain ⟨w₂, hw₂, hl₂⟩ := ih fun B hB => hl B (List.mem_cons_of_mem _ hB)
            cases s with
            | terminal c =>
              exact ⟨c :: w₂,
                cfgDerives_append (u₁ := [.terminal c]) Relation.ReflTransGen.refl hw₂,
                by simp [hl₂]; omega⟩
            | nonterminal B =>
              have hB := hl B List.mem_cons_self
              have hgenB := genReach_isGenerating hB
              refine ⟨Classical.choose hgenB ++ w₂, ?_, ?_⟩
              · have hcat := cfgDerives_append (Classical.choose_spec hgenB) hw₂
                rw [← List.map_append] at hcat
                exact hcat
              · simp [len, hgenB, hl₂]
        obtain ⟨w, hw, hwl⟩ := hder_rhs r.output fun B hB =>
          CFGInstance.GenReach.step r hrin hr rfl hrgen hB
        have hderA : g.toCFG.Derives [.nonterminal r.input] (w.map .terminal) :=
          Relation.ReflTransGen.head ⟨r, hr, ContextFreeRule.Rewrites.input_output⟩ hw
        rw [← huniq r.input hrin w hderA, hwl]
        rfl
    · exact Or.inl hgen0
  · rintro (hno | ⟨len, hinit, hcons⟩) w hw
    · exact absurd ⟨w, (g.mem_language_iff w).mp hw⟩ hno
    · have hw' : g.toCFG.Derives [.nonterminal g.toCFG.initial] (w.map .terminal) :=
        (g.mem_language_iff w).mp hw
      have hgen0 : g.IsGenerating g.toCFG.initial := ⟨w, hw'⟩
      have hres := derives_length_eq_of_consistent len hcons hw' (fun A hA => by
        rw [List.mem_singleton] at hA
        exact (Symbol.nonterminal.inj hA) ▸ CFGInstance.GenReach.init hgen0)
      simp only [List.map_singleton, List.sum_singleton, hinit] at hres
      exact hres

/-! ### Polynomial-Time Decider for `CFGAlwaysPerfectPangram` -/

/-- One reachability step for `GenReach` given the precomputed generating table `gen`. -/
private def reachStep (g : CFGInstance) (gen reach : List Bool) : List Bool :=
  let m := g.numNT + 1
  let a := g.alphaSize
  (List.range m).map fun B =>
    reach.getD B false ||
      g.rules.any fun r =>
        decide (r.1 < m) && reach.getD r.1 false &&
        r.2.all (fun s =>
          if s.1 then decide (s.2 < m) && gen.getD s.2 false else decide (s.2 < a)) &&
        r.2.any (fun s => s.1 && s.2 == B)

/-- Useful nonterminals (`GenReach`) table computed in `g.numNT + 1` iterations. -/
private def cfgReachTable (g : CFGInstance) : List Bool :=
  let m := g.numNT + 1
  let gen := cfgGenTable g
  let initIdx := g.initial % m
  let initTab := (List.range m).map fun i => (i == initIdx) && gen.getD initIdx false
  (List.range m).foldl (fun tab _ => reachStep g gen tab) initTab

/-- One bottom-up length-assignment step (`(known, val)` per nonterminal). -/
private def lenStep (g : CFGInstance) (tab : List (Bool × ℕ)) : List (Bool × ℕ) :=
  let m := g.numNT + 1
  let a := g.alphaSize
  (List.range m).map fun A =>
    let cur := tab.getD A (false, 0)
    if cur.1 then cur
    else
      match g.rules.find? fun r =>
          (r.1 == A) && r.2.all fun s =>
            if s.1 then decide (s.2 < m) && (tab.getD s.2 (false, 0)).1
            else decide (s.2 < a) with
      | none => (false, 0)
      | some r =>
        let sumLen := (r.2.map fun s => if s.1 then (tab.getD s.2 (false, 0)).2 else 1).sum
        -- Cap at `g.alphaSize + 1` so bit-lengths stay tiny across `foldl` iterations!
        (true, min (g.alphaSize + 1) sumLen)

/-- Bottom-up length table (capped at `g.alphaSize + 1`) computed in `g.numNT + 1` iterations. -/
private def cfgLenTable (g : CFGInstance) : List (Bool × ℕ) :=
  (List.range (g.numNT + 1)).foldl (fun tab _ => lenStep g tab)
    (List.replicate (g.numNT + 1) (false, 0))

/-- Polynomial-time decider for `CFGAlwaysPerfectPangram` (`main.tex:495-506`). -/
def cfgAlwaysPerfectPangramBool (g : CFGInstance) : Bool :=
  cfgAlwaysPangramBool g &&
    (!cfgNonemptyBool g ||
      (let m := g.numNT + 1
       let a := g.alphaSize
       let gen := cfgGenTable g
       let reach := cfgReachTable g
       let ltab := cfgLenTable g
       let initIdx := g.initial % m
       (ltab.getD initIdx (false, 0)).1 && ((ltab.getD initIdx (false, 0)).2 == a) &&
         g.rules.all fun r =>
           !(decide (r.1 < m) && reach.getD r.1 false &&
             r.2.all (fun s => if s.1 then decide (s.2 < m) && gen.getD s.2 false
               else decide (s.2 < a))) ||
           ((ltab.getD r.1 (false, 0)).1 &&
             (ltab.getD r.1 (false, 0)).2 ==
               (r.2.map fun s => if s.1 then (ltab.getD s.2 (false, 0)).2 else 1).sum)))

private theorem cfgReachTable_getD_iff (g : CFGInstance) (B : Fin (g.numNT + 1)) :
    (cfgReachTable g).getD B.val false = true ↔ g.GenReach B := by
  let m := g.numNT + 1
  let gen := cfgGenTable g
  let initTab := (List.range m).map fun i =>
    (i == g.initial % m) && gen.getD (g.initial % m) false
  let iter : ℕ → List Bool := fun k =>
    (List.range k).foldl (fun tab _ => reachStep g gen tab) initTab
  have hiter_succ : ∀ k, iter (k + 1) = reachStep g gen (iter k) := fun k => by
    simp [iter, List.range_succ]
  have hstep_spec : ∀ (tab : List Bool) (C : Fin m),
      (reachStep g gen tab).getD C.val false = true ↔
        tab.getD C.val false = true ∨
        ∃ r ∈ g.toCFG.rules, tab.getD r.input.val false = true ∧
          (∀ D : Fin m, Symbol.nonterminal D ∈ r.output → g.IsGenerating D) ∧
          Symbol.nonterminal C ∈ r.output := by
    intro tab C
    simp only [reachStep]
    rw [List.getD_eq_getElem _ false
        (by simp only [List.length_map, List.length_range]; exact C.isLt),
      List.getElem_map, List.getElem_range]
    simp only [Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      List.all_eq_true, beq_iff_eq]
    constructor
    · rintro (h | ⟨r, hr, ⟨⟨⟨hlt, htr⟩, hall⟩, ⟨s, hs, hs1, hs2⟩⟩⟩)
      · exact Or.inl h
      · right
        have hsym : ∀ x ∈ r.2, (x.1 = true → x.2 < m) ∧ (x.1 = false → x.2 < g.alphaSize) := by
          intro x hx
          have := hall x hx
          cases hb : x.1
          · simp only [hb, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at this
            exact ⟨fun h => absurd h (by decide), fun _ => this⟩
          · simp only [hb, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at this
            exact ⟨fun _ => this.1, fun h => absurd h (by decide)⟩
        let decSym : (x : Bool × ℕ) →
            ((x.1 = true → x.2 < m) ∧ (x.1 = false → x.2 < g.alphaSize)) →
            Symbol (Fin g.alphaSize) (Fin m) := fun x hx =>
          if h1 : x.1 = true then .nonterminal ⟨x.2, hx.1 h1⟩
          else .terminal ⟨x.2, hx.2 (Bool.eq_false_iff.mpr h1)⟩
        let rhs := r.2.pmap decSym hsym
        have henc : rhs.map CFGInstance.encodeSymbol = r.2 := by
          have haux : ∀ (l : List (Bool × ℕ))
              (hl : ∀ x ∈ l, (x.1 = true → x.2 < m) ∧ (x.1 = false → x.2 < g.alphaSize)),
              (l.pmap decSym hl).map CFGInstance.encodeSymbol = l := by
            intro l
            induction l with
            | nil => intro _; rfl
            | cons x xs ih =>
              intro hl
              simp only [List.pmap, List.map_cons]
              congr 1
              · rcases x with ⟨b, n⟩
                cases b <;> simp [decSym, CFGInstance.encodeSymbol_terminal,
                  CFGInstance.encodeSymbol_nonterminal]
              · exact ih fun x' hx' => hl x' (List.mem_cons_of_mem _ hx')
          exact haux r.2 hsym
        refine ⟨⟨⟨r.1, hlt⟩, rhs⟩, g.mem_toCFG_rules_iff.mpr (by simpa [henc] using hr),
          htr, ?_, ?_⟩
        · intro D hD
          have hmem : (true, D.val) ∈ r.2 :=
            henc ▸ List.mem_map.mpr ⟨.nonterminal D, hD, CFGInstance.encodeSymbol_nonterminal D⟩
          have hval := hall (true, D.val) hmem
          simp only [↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hval
          exact (cfgGenTable_getD_iff g D).mp hval.2
        · have hs_eq : s = (true, C.val) := by
            rcases s with ⟨b, n⟩; simp at hs1 hs2; simp [hs1, hs2]
          rw [hs_eq, ← henc] at hs
          obtain ⟨sym, hsym', heq⟩ := List.mem_map.mp hs
          cases sym with
          | terminal t => simp [CFGInstance.encodeSymbol_terminal] at heq
          | nonterminal D =>
            simp only [CFGInstance.encodeSymbol_nonterminal, Prod.mk.injEq, true_and] at heq
            exact (Fin.ext heq) ▸ hsym'
    · rintro (h | ⟨r, hr, htr, hgen, hmem⟩)
      · exact Or.inl h
      · right
        refine ⟨(r.input.val, r.output.map CFGInstance.encodeSymbol),
          g.mem_toCFG_rules_iff.mp hr, ⟨⟨⟨r.input.isLt, htr⟩, fun s hs => ?_⟩, ?_⟩⟩
        · obtain ⟨sym, hsym, rfl⟩ := List.mem_map.mp hs
          cases sym with
          | terminal t => simp [CFGInstance.encodeSymbol_terminal, t.isLt]
          | nonterminal D =>
            rw [CFGInstance.encodeSymbol_nonterminal]
            simp only [↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]
            exact ⟨D.isLt, (cfgGenTable_getD_iff g D).mpr (hgen D hsym)⟩
        · exact ⟨(true, C.val),
            List.mem_map.mpr ⟨.nonterminal C, hmem, CFGInstance.encodeSymbol_nonterminal C⟩,
            rfl, rfl⟩
  have hmono : ∀ k (C : Fin m), (iter k).getD C.val false = true →
      (iter (k + 1)).getD C.val false = true := fun k C hC => by
    rw [hiter_succ, hstep_spec]; exact Or.inl hC
  have hsound : ∀ k (C : Fin m), (iter k).getD C.val false = true → g.GenReach C := by
    intro k
    induction k with
    | zero =>
      intro C hC
      simp only [iter, List.range_zero, List.foldl_nil, initTab] at hC
      rw [List.getD_eq_getElem _ false
          (by simp only [List.length_map, List.length_range]; exact C.isLt),
        List.getElem_map, List.getElem_range] at hC
      simp only [Bool.and_eq_true, beq_iff_eq] at hC
      have hCeq : C = g.toCFG.initial := Fin.ext hC.1
      rw [hCeq]
      exact CFGInstance.GenReach.init ((cfgGenTable_getD_iff g g.toCFG.initial).mp hC.2)
    | succ k ih =>
      intro C hC
      rw [hiter_succ, hstep_spec] at hC
      rcases hC with h1 | ⟨r, hr, htr, hgen, hmem⟩
      · exact ih C h1
      · exact CFGInstance.GenReach.step r (ih r.input htr) hr rfl hgen hmem
  have hstab : ∀ C : Fin m, (iter (m + 1)).getD C.val false = true →
      (iter m).getD C.val false = true := by
    have hcount : ∃ j ≤ m, ∀ C : Fin m, (iter (j + 1)).getD C.val false = true →
        (iter j).getD C.val false = true := by
      by_contra hno
      push Not at hno
      have hcnt : ∀ k, (∀ j < k, ∃ C : Fin m, (iter (j + 1)).getD C.val false = true ∧
            (iter j).getD C.val false = false) →
          k ≤ ((Finset.univ : Finset (Fin m)).filter fun C =>
            (iter k).getD C.val false = true).card := by
        intro k
        induction k with
        | zero => intro _; exact Nat.zero_le _
        | succ k ih =>
          intro hs
          have hsub : ((Finset.univ : Finset (Fin m)).filter fun C =>
                (iter k).getD C.val false = true) ⊂
              ((Finset.univ : Finset (Fin m)).filter fun C =>
                (iter (k + 1)).getD C.val false = true) := by
            rw [Finset.ssubset_iff_of_subset]
            · obtain ⟨C, h1, h0⟩ := hs k (Nat.lt_succ_self k)
              refine ⟨C, ?_, ?_⟩
              · rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, h1⟩
              · rw [Finset.mem_filter]; intro h; rw [h0] at h; cases h.2
            · intro C hC; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hC ⊢
              exact hmono k C hC
          have hlt := Finset.card_lt_card hsub
          have hih := ih fun j hj => hs j (Nat.lt_succ_of_lt hj)
          omega
      have hall : ∀ j < m + 1, ∃ C : Fin m, (iter (j + 1)).getD C.val false = true ∧
          (iter j).getD C.val false = false := fun j hj => by
        obtain ⟨C, h1, h0⟩ := hno j (by omega); exact ⟨C, h1, Bool.eq_false_iff.mpr h0⟩
      have h1 := hcnt (m + 1) hall
      have h2 : ((Finset.univ : Finset (Fin m)).filter fun C =>
          (iter (m + 1)).getD C.val false = true).card ≤ m := by
        simpa using Finset.card_filter_le (Finset.univ : Finset (Fin m)) _
      omega
    obtain ⟨j, hj, hfix⟩ := hcount
    have hconst : ∀ d (C : Fin m), (iter (j + d)).getD C.val false = (iter j).getD C.val false := by
      intro d
      induction d with
      | zero => intro _; rfl
      | succ d ih =>
        intro C
        have hstep_eq : ∀ D : Fin m,
            (iter (j + d + 1)).getD D.val false = (iter (j + d)).getD D.val false := by
          intro D
          cases hb : (iter (j + d)).getD D.val false with
          | true => exact hmono (j + d) D hb
          | false =>
            cases hb1 : (iter (j + d + 1)).getD D.val false with
            | false => rfl
            | true =>
              exfalso
              rw [hiter_succ, hstep_spec] at hb1
              rcases hb1 with h1 | ⟨r, hr, htr, hgen, hmem⟩
              · rw [hb] at h1; cases h1
              · have hnext : (iter (j + 1)).getD D.val false = true := by
                  rw [hiter_succ, hstep_spec]
                  exact Or.inr ⟨r, hr, (ih r.input) ▸ htr, hgen, hmem⟩
                have := hfix D hnext
                rw [← ih D, hb] at this; cases this
        exact (hstep_eq C).trans (ih C)
    intro C hC
    have h1 := hconst (m - j) C
    have h2 := hconst (m + 1 - j) C
    rw [show j + (m - j) = m by omega] at h1
    rw [show j + (m + 1 - j) = m + 1 by omega] at h2
    rw [h1, ← h2]; exact hC
  change (iter m).getD B.val false = true ↔ g.GenReach B
  constructor
  · exact hsound m B
  · intro h
    induction h with
    | init hgen0 =>
      have h0 : (iter 0).getD g.toCFG.initial.val false = true := by
        simp only [iter, List.range_zero, List.foldl_nil, initTab]
        rw [List.getD_eq_getElem _ false (by
            simp only [List.length_map, List.length_range]; exact g.toCFG.initial.isLt),
          List.getElem_map, List.getElem_range]
        have hval : g.toCFG.initial.val = g.initial % m := rfl
        simp only [hval, beq_self_eq_true, Bool.true_and]
        exact (cfgGenTable_getD_iff g g.toCFG.initial).mpr hgen0
      have hlift : ∀ k, (iter k).getD g.toCFG.initial.val false = true := fun k => by
        induction k with | zero => exact h0 | succ k ih => exact hmono k _ ih
      exact hlift m
    | step r _ hr hin hgen hmem ih =>
      apply hstab _
      rw [hiter_succ, hstep_spec]
      exact Or.inr ⟨r, hr, hin ▸ ih, hgen, hmem⟩

/-- Correctness of `cfgAlwaysPerfectPangramBool` (`main.tex:495-506`). -/
theorem cfgAlwaysPerfectPangramBool_eq_true_iff (g : CFGInstance) :
    cfgAlwaysPerfectPangramBool g = true ↔ g ∈ CFGAlwaysPerfectPangram := by
  rw [cfgAlwaysPerfectPangram_iff_uniqueLength]
  unfold cfgAlwaysPerfectPangramBool
  rw [Bool.and_eq_true, cfgAlwaysPangramBool_eq_true_iff]
  refine and_congr_right fun _ => ?_
  let m := g.numNT + 1
  let a := g.alphaSize
  let ltab := cfgLenTable g
  have hnonemp : cfgNonemptyBool g = true ↔ g.IsGenerating g.toCFG.initial := by
    rw [cfgNonemptyBool_eq_true_iff]
    simp [Set.Nonempty, CFGInstance.mem_language_iff, ContextFreeGrammar.mem_language_iff,
      CFGInstance.isGenerating_iff]
  let liter : ℕ → List (Bool × ℕ) := fun k =>
    (List.range k).foldl (fun tab _ => lenStep g tab) (List.replicate m (false, 0))
  have hliter_succ : ∀ k, liter (k + 1) = lenStep g (liter k) := fun k => by
    simp [liter, List.range_succ]
  have hliter_sound : ∀ k (A : Fin (g.numNT + 1)), ((liter k).getD A.val (false, 0)).1 = true →
      ∃ w : List (Fin g.alphaSize), g.toCFG.Derives [.nonterminal A] (w.map .terminal) ∧
        ((liter k).getD A.val (false, 0)).2 = min (g.alphaSize + 1) w.length := by
    intro k
    induction k with
    | zero =>
      intro A hA
      simp only [liter, List.range_zero, List.foldl_nil] at hA
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_replicate]; exact A.isLt),
        List.getElem_replicate] at hA
      cases hA
    | succ k ih =>
      intro A hA
      rw [hliter_succ, lenStep, List.getD_eq_getElem _ _
          (by simp only [List.length_map, List.length_range]; exact A.isLt),
        List.getElem_map, List.getElem_range] at hA ⊢
      by_cases hcur : ((liter k).getD A.val (false, 0)).1 = true
      · simp only [hcur, ↓reduceIte]
        exact ih A hcur
      · have hcur_f : ((liter k).getD A.val (false, 0)).1 = false := Bool.eq_false_iff.mpr hcur
        simp only [hcur_f, Bool.false_eq_true, ↓reduceIte] at hA ⊢
        cases hfind : g.rules.find? (fun r =>
            (r.1 == A.val) && r.2.all fun s =>
              if s.1 then decide (s.2 < g.numNT + 1) && ((liter k).getD s.2 (false, 0)).1
              else decide (s.2 < g.alphaSize)) with
        | none => simp only [hfind] at hA; cases hA
        | some r =>
          have hr_mem : r ∈ g.rules := List.mem_of_find?_eq_some hfind
          have hr_p := List.find?_some hfind
          simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hr_p
          obtain ⟨hrA, hall⟩ := hr_p
          have hsym : ∀ s ∈ r.2,
              (s.1 = true → s.2 < g.numNT + 1) ∧ (s.1 = false → s.2 < g.alphaSize) := by
            intro s hs; have := hall s hs
            cases hb : s.1
            · simp only [hb, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at this
              exact ⟨fun h => absurd h (by decide), fun _ => this⟩
            · simp only [hb, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at this
              exact ⟨fun _ => this.1, fun h => absurd h (by decide)⟩
          let decSym : (s : Bool × ℕ) →
              ((s.1 = true → s.2 < g.numNT + 1) ∧ (s.1 = false → s.2 < g.alphaSize)) →
              Symbol (Fin g.alphaSize) (Fin (g.numNT + 1)) := fun s hs =>
            if h1 : s.1 = true then .nonterminal ⟨s.2, hs.1 h1⟩
            else .terminal ⟨s.2, hs.2 (Bool.eq_false_iff.mpr h1)⟩
          let rhs := r.2.pmap decSym hsym
          have henc : rhs.map CFGInstance.encodeSymbol = r.2 := by
            have haux : ∀ (l : List (Bool × ℕ))
                (hl : ∀ s ∈ l,
                  (s.1 = true → s.2 < g.numNT + 1) ∧ (s.1 = false → s.2 < g.alphaSize)),
                (l.pmap decSym hl).map CFGInstance.encodeSymbol = l := by
              intro l; induction l with
              | nil => intro _; rfl
              | cons s xs ihs =>
                intro hl; simp only [List.pmap, List.map_cons]; congr 1
                · rcases s with ⟨b, n⟩
                  cases b <;> simp [decSym, CFGInstance.encodeSymbol_terminal,
                    CFGInstance.encodeSymbol_nonterminal]
                · exact ihs fun s' hs' => hl s' (List.mem_cons_of_mem _ hs')
            exact haux r.2 hsym
          have hr_cfg :
              (⟨A, rhs⟩ : ContextFreeRule (Fin g.alphaSize) (Fin (g.numNT + 1))) ∈ g.toCFG.rules :=
            g.mem_toCFG_rules_iff.mpr (by rw [henc, ← hrA]; exact hr_mem)
          have hder_rhs : ∀ (l : List (Symbol (Fin g.alphaSize) (Fin (g.numNT + 1)))),
              (∀ B : Fin (g.numNT + 1), Symbol.nonterminal B ∈ l →
                ((liter k).getD B.val (false, 0)).1 = true) →
              ∃ w : List (Fin g.alphaSize), g.toCFG.Derives l (w.map .terminal) ∧
                min (g.alphaSize + 1) ((l.map fun s =>
                  match s with
                  | .terminal _ => 1
                  | .nonterminal B => ((liter k).getD B.val (false, 0)).2).sum) =
                min (g.alphaSize + 1) w.length := by
            intro l
            induction l with
            | nil => intro _; exact ⟨[], Relation.ReflTransGen.refl, rfl⟩
            | cons s xs ihs =>
              intro hl
              obtain ⟨w₂, hw₂, hmin₂⟩ := ihs fun B hB => hl B (List.mem_cons_of_mem _ hB)
              cases s with
              | terminal c =>
                refine ⟨c :: w₂,
                  cfgDerives_append (u₁ := [.terminal c]) Relation.ReflTransGen.refl hw₂, ?_⟩
                simp only [List.map_cons, List.sum_cons, List.length_cons]
                omega
              | nonterminal B =>
                obtain ⟨w₁, hw₁, hmin₁⟩ := ih B (hl B List.mem_cons_self)
                refine ⟨w₁ ++ w₂, ?_, ?_⟩
                · have hcat := cfgDerives_append hw₁ hw₂
                  rw [← List.map_append] at hcat
                  exact hcat
                · simp only [List.map_cons, List.sum_cons, List.length_append]
                  rw [hmin₁]
                  omega
          obtain ⟨w, hw, hmin⟩ := hder_rhs rhs fun B hB => by
            have hmem : (true, B.val) ∈ r.2 :=
              henc ▸ List.mem_map.mpr ⟨.nonterminal B, hB, CFGInstance.encodeSymbol_nonterminal B⟩
            have hval := hall (true, B.val) hmem
            simp only [↓reduceIte, Bool.and_eq_true] at hval
            exact hval.2
          refine ⟨w,
            Relation.ReflTransGen.head ⟨_, hr_cfg, ContextFreeRule.Rewrites.input_output⟩ hw, ?_⟩
          have hsum_eq :
              (r.2.map fun s => if s.1 then ((liter k).getD s.2 (false, 0)).2 else 1).sum =
              (rhs.map fun s =>
                match s with
                | .terminal _ => 1
                | .nonterminal B => ((liter k).getD B.val (false, 0)).2).sum := by
            rw [← henc, List.map_map]
            congr 1
            refine List.map_congr_left fun s _ => ?_
            cases s with
            | terminal t => simp [CFGInstance.encodeSymbol_terminal]
            | nonterminal B => simp [CFGInstance.encodeSymbol_nonterminal]
          dsimp only
          rw [hsum_eq]; exact hmin
  have hltab_gen : ∀ A : Fin m, g.IsGenerating A → (ltab.getD A.val (false, 0)).1 = true := by
    let giter : ℕ → List Bool := fun k =>
      (List.range k).foldl (fun tab _ => genStep g tab) (List.replicate m false)
    have hgiter_succ : ∀ k, giter (k + 1) = genStep g (giter k) := fun k => by
      simp [giter, List.range_succ]
    have hfst_eq : ∀ k (A : Fin m), ((liter k).getD A.val (false, 0)).1 =
        (giter k).getD A.val false := by
      intro k
      induction k with
      | zero =>
        intro A
        simp only [liter, giter, List.range_zero, List.foldl_nil]
        rw [List.getD_eq_getElem _ _ (by simp only [List.length_replicate]; exact A.isLt),
          List.getD_eq_getElem _ _ (by simp only [List.length_replicate]; exact A.isLt),
          List.getElem_replicate, List.getElem_replicate]
      | succ k ih =>
        intro A
        rw [hliter_succ, hgiter_succ]
        rw [List.getD_eq_getElem (lenStep g (liter k)) (false, 0)
              (by simp only [lenStep, List.length_map, List.length_range]; exact A.isLt),
          List.getD_eq_getElem (genStep g (giter k)) false
              (by rw [length_genStep]; exact A.isLt)]
        rw [getElem_genStep]
        simp only [lenStep, List.getElem_map, List.getElem_range]
        rw [← ih A]
        by_cases h1 : ((liter k).getD A.val (false, 0)).1 = true
        · simp only [h1, ↓reduceIte, Bool.true_or]
        · have h1f : ((liter k).getD A.val (false, 0)).1 = false := Bool.eq_false_iff.mpr h1
          simp only [h1f, Bool.false_eq_true, ↓reduceIte, Bool.false_or]
          have hpred : (fun r : ℕ × List (Bool × ℕ) =>
              (r.1 == A.val) && r.2.all fun s =>
                if s.1 then decide (s.2 < g.numNT + 1) && ((liter k).getD s.2 (false, 0)).1
                else decide (s.2 < g.alphaSize)) =
              (fun r : ℕ × List (Bool × ℕ) =>
                (r.1 == A.val) && r.2.all fun s =>
                  if s.1 then decide (s.2 < g.numNT + 1) && (giter k).getD s.2 false
                  else decide (s.2 < g.alphaSize)) := by
            funext r; congr 1; congr 1; funext s
            cases hb : s.1
            · rfl
            · by_cases hs2 : s.2 < m
              · simp only [↓reduceIte, hs2, decide_true, Bool.true_and, m]
                exact ih ⟨s.2, hs2⟩
              · simp only [↓reduceIte, hs2, decide_false, Bool.false_and, m]
          rw [hpred]
          cases hfind : g.rules.find? (fun r : ℕ × List (Bool × ℕ) =>
              (r.1 == A.val) && r.2.all fun s =>
                if s.1 then decide (s.2 < g.numNT + 1) && (giter k).getD s.2 false
                else decide (s.2 < g.alphaSize)) with
          | none =>
            symm
            rw [List.any_eq_false]
            exact fun r hr ht => absurd ht (List.find?_eq_none.mp hfind r hr)
          | some r =>
            symm
            have hps := List.find?_some hfind
            exact List.any_eq_true.mpr ⟨r, List.mem_of_find?_eq_some hfind, hps⟩
    intro A hA
    rw [show ltab = liter m from rfl, hfst_eq m A]
    exact (cfgGenTable_getD_iff g A).mpr hA
  by_cases hgen0 : g.IsGenerating g.toCFG.initial
  · have hne_t : cfgNonemptyBool g = true := hnonemp.mpr hgen0
    simp only [hne_t, Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
      Bool.or_eq_true, Bool.not_eq_true', hgen0, not_true_eq_false, false_or]
    constructor
    · rintro ⟨⟨hinit1, hinit2⟩, hall⟩
      refine ⟨fun A => (ltab.getD A.val (false, 0)).2, hinit2, fun r hr hrin hrgen => ?_⟩
      have hrmem := g.mem_toCFG_rules_iff.mp hr
      have hcheck := hall _ hrmem
      have hcond : (decide (r.input.val < m) && (cfgReachTable g).getD r.input.val false &&
          (r.output.map CFGInstance.encodeSymbol).all fun s =>
            if s.1 then decide (s.2 < m) && (cfgGenTable g).getD s.2 false
            else decide (s.2 < a)) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
        refine ⟨⟨r.input.isLt, (cfgReachTable_getD_iff g r.input).mpr hrin⟩, fun s hs => ?_⟩
        obtain ⟨sym, hsym, rfl⟩ := List.mem_map.mp hs
        cases sym with
        | terminal t => simp [CFGInstance.encodeSymbol_terminal, a, t.isLt]
        | nonterminal B =>
          rw [CFGInstance.encodeSymbol_nonterminal]
          simp only [↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨B.isLt, (cfgGenTable_getD_iff g B).mpr (hrgen B hsym)⟩
      rcases hcheck with hfalse | ⟨_, heq⟩
      · rw [hcond] at hfalse; cases hfalse
      · let outL : List (Symbol (Fin g.alphaSize) (Fin (g.numNT + 1))) := r.output
        have hsum_eq : ((outL.map CFGInstance.encodeSymbol).map fun s =>
            if s.1 then (ltab.getD s.2 (false, 0)).2 else 1).sum =
            (outL.map fun s =>
              match s with
              | .terminal _ => 1
              | .nonterminal B => (ltab.getD B.val (false, 0)).2).sum := by
          rw [List.map_map]
          congr 1
          refine List.map_congr_left fun s _ => ?_
          cases s with
          | terminal t => simp [CFGInstance.encodeSymbol_terminal]
          | nonterminal B => simp [CFGInstance.encodeSymbol_nonterminal]
        exact heq.trans hsum_eq
    · rintro ⟨len, hlenInit, hlenCons⟩
      have hltab_eq : ∀ A : Fin (g.numNT + 1), g.GenReach A →
          (ltab.getD A.val (false, 0)).1 = true ∧ (ltab.getD A.val (false, 0)).2 = len A := by
        have hlen_le_a : ∀ A : Fin (g.numNT + 1), g.GenReach A → len A ≤ a := by
          intro A hA
          obtain ⟨u, t, hctx⟩ := exists_context_of_genReach hA
          obtain ⟨wA, hwA⟩ := genReach_isGenerating hA
          have hder : g.toCFG.Derives [.nonterminal g.toCFG.initial]
              ((u ++ wA ++ t).map .terminal) := by
            have hd := cfgDerives_append
              (cfgDerives_append (u₁ := u.map .terminal) Relation.ReflTransGen.refl hwA)
              (Relation.ReflTransGen.refl (a := t.map .terminal))
            simpa [List.map_append] using hctx.trans hd
          have h1 := derives_length_eq_of_consistent len hlenCons hwA (fun C hC => by
            rw [List.mem_singleton] at hC; exact (Symbol.nonterminal.inj hC) ▸ hA)
          have h2 := derives_length_eq_of_consistent len hlenCons hder (fun C hC => by
            rw [List.mem_singleton] at hC
            exact (Symbol.nonterminal.inj hC) ▸ CFGInstance.GenReach.init hgen0)
          simp only [List.map_singleton, List.sum_singleton, List.length_append, hlenInit] at h1 h2
          omega
        intro A hA
        have h1 : (ltab.getD A.val (false, 0)).1 = true := hltab_gen A (genReach_isGenerating hA)
        obtain ⟨w, hw, hmin⟩ := hliter_sound m A h1
        have hlen_w : w.length = len A := by
          have h := derives_length_eq_of_consistent len hlenCons hw (fun C hC => by
            rw [List.mem_singleton] at hC; exact (Symbol.nonterminal.inj hC) ▸ hA)
          simp only [List.map_singleton, List.sum_singleton] at h
          exact h
        have hle := hlen_le_a A hA
        refine ⟨h1, ?_⟩
        change ((liter m).getD A.val (false, 0)).2 = len A
        rw [hmin, hlen_w, Nat.min_eq_right (by omega)]
      have hinit_r := hltab_eq g.toCFG.initial (CFGInstance.GenReach.init hgen0)
      refine ⟨⟨hinit_r.1, hinit_r.2.trans hlenInit⟩, fun r hr => ?_⟩
      by_cases hcond : (decide (r.1 < m) && (cfgReachTable g).getD r.1 false &&
          r.2.all fun s => if s.1 then decide (s.2 < m) && (cfgGenTable g).getD s.2 false
            else decide (s.2 < a)) = true
      · right
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hcond
        obtain ⟨⟨hlt, hreach⟩, hall⟩ := hcond
        have hrin : g.GenReach ⟨r.1, hlt⟩ := (cfgReachTable_getD_iff g ⟨r.1, hlt⟩).mp hreach
        have hsym : ∀ s ∈ r.2, (s.1 = true → s.2 < m) ∧ (s.1 = false → s.2 < a) := by
          intro s hs; have := hall s hs
          cases hb : s.1
          · simp only [hb, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at this
            exact ⟨fun h => absurd h (by decide), fun _ => this⟩
          · simp only [hb, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at this
            exact ⟨fun _ => this.1, fun h => absurd h (by decide)⟩
        let decSym : (s : Bool × ℕ) → ((s.1 = true → s.2 < m) ∧ (s.1 = false → s.2 < a)) →
            Symbol (Fin g.alphaSize) (Fin (g.numNT + 1)) := fun s hs =>
          if h1 : s.1 = true then .nonterminal ⟨s.2, hs.1 h1⟩
          else .terminal ⟨s.2, hs.2 (Bool.eq_false_iff.mpr h1)⟩
        let rhs := r.2.pmap decSym hsym
        have henc : rhs.map CFGInstance.encodeSymbol = r.2 := by
          have haux : ∀ (l : List (Bool × ℕ))
              (hl : ∀ s ∈ l, (s.1 = true → s.2 < m) ∧ (s.1 = false → s.2 < a)),
              (l.pmap decSym hl).map CFGInstance.encodeSymbol = l := by
            intro l; induction l with
            | nil => intro _; rfl
            | cons s xs ihs =>
              intro hl; simp only [List.pmap, List.map_cons]; congr 1
              · rcases s with ⟨b, n⟩
                cases b <;> simp [decSym, CFGInstance.encodeSymbol_terminal,
                  CFGInstance.encodeSymbol_nonterminal]
              · exact ihs fun s' hs' => hl s' (List.mem_cons_of_mem _ hs')
          exact haux r.2 hsym
        let rule : ContextFreeRule (Fin g.alphaSize) (Fin (g.numNT + 1)) := ⟨⟨r.1, hlt⟩, rhs⟩
        have hrule_mem : rule ∈ g.toCFG.rules :=
          g.mem_toCFG_rules_iff.mpr (by simpa [rule, henc] using hr)
        have hrgen : ∀ B : Fin (g.numNT + 1), Symbol.nonterminal B ∈ rhs → g.IsGenerating B :=
          fun B hB => by
            have hmem : (true, B.val) ∈ r.2 :=
              henc ▸ List.mem_map.mpr ⟨.nonterminal B, hB, CFGInstance.encodeSymbol_nonterminal B⟩
            have hval := hall (true, B.val) hmem
            simp only [↓reduceIte, Bool.and_eq_true] at hval
            exact (cfgGenTable_getD_iff g B).mp hval.2
        have hA := hltab_eq ⟨r.1, hlt⟩ hrin
        refine ⟨hA.1, ?_⟩
        have hlen_rule := hlenCons rule hrule_mem hrin hrgen
        change len ⟨r.1, hlt⟩ = (rhs.map fun s : Symbol (Fin g.alphaSize) (Fin (g.numNT + 1)) =>
          match s with | .terminal _ => 1 | .nonterminal B => len B).sum at hlen_rule
        rw [hA.2, hlen_rule, ← henc, List.map_map]
        congr 1
        refine List.map_congr_left fun sym hsym' => ?_
        cases sym with
        | terminal t =>
          simp only [Function.comp_apply, CFGInstance.encodeSymbol_terminal, Bool.false_eq_true,
            ↓reduceIte]
        | nonterminal B =>
          have hBr := CFGInstance.GenReach.step rule hrin hrule_mem rfl hrgen hsym'
          simpa only [Function.comp_apply, CFGInstance.encodeSymbol_nonterminal, ↓reduceIte] using
            (hltab_eq B hBr).2.symm
      · exact Or.inl (Bool.eq_false_iff.mpr hcond)
  · have hne_f : cfgNonemptyBool g = false := Bool.eq_false_iff.mpr (mt hnonemp.mp hgen0)
    simp only [hne_f, Bool.not_false, Bool.true_or, true_iff]
    exact Or.inl hgen0

private theorem computableInPolyTime_allSymGenBits :
    ComputableInPolyTime
      (fun q : (ℕ × ℕ × List Bool) × List (Bool × ℕ) =>
        q.2.all fun s =>
          if s.1 then decide (s.2 < q.1.2.1) && q.1.2.2.getD s.2 false
          else decide (s.2 < q.1.1))
      (encPair (encPair encUnary (encPair encUnary encBits)) (encList (encPair encBool encNat)))
      encBool := by
  let encQ := encPair encUnary (encPair encUnary encBits)
  let encS := encPair encBool encNat
  have h1 := bool_and'
    (binary_lt' (snd encQ encS).snd' (unary_to_binary.comp (fst encQ encS).snd'.fst'))
    (listGetD_binary (encA := encBool) false (fst encQ encS).snd'.snd' (snd encQ encS).snd')
  have h2 := binary_lt' (snd encQ encS).snd' (unary_to_binary.comp (fst encQ encS).fst')
  have hsym := ComputableInPolyTime.ite' (snd encQ encS).fst' h1 h2
  exact (allWith hsym (fst encQ (encList encS)) (snd encQ (encList encS))).of_enc_eq fun _ => rfl

private theorem computableInPolyTime_cfgReachTable :
    ComputableInPolyTime cfgReachTable encCFG encBits := by
  let encRule := encPair encNat (encList (encPair encBool encNat))
  have hm : ComputableInPolyTime (fun g : CFGInstance => g.numNT + 1) encCFG encUnary :=
    unary_add' computableInPolyTime_cfg_numNT (const (encOut := encUnary) 1)
  have hgen := computableInPolyTime_cfgGenTable
  have hinitIdx : ComputableInPolyTime (fun g : CFGInstance => g.initial % (g.numNT + 1))
      encCFG encNat :=
    binary_mod.comp (computableInPolyTime_cfg_initial.prod (unary_to_binary.comp hm))
  have hinitTab : ComputableInPolyTime
      (fun g : CFGInstance =>
        (List.range (g.numNT + 1)).map fun i =>
          (i == g.initial % (g.numNT + 1)) &&
            (cfgGenTable g).getD (g.initial % (g.numNT + 1)) false)
      encCFG encBits := by
    have hr : ComputableInPolyTime (fun g : CFGInstance => List.range (g.numNT + 1))
        encCFG (encList encUnary) := ComputableInPolyTime.range.comp hm
    refine mapToBitsWithInput hr ?_
    have hidx' := hinitIdx.comp (fst encCFG encUnary)
    have hget' := listGetD_binary (encA := encBool) false (hgen.comp (fst encCFG encUnary)) hidx'
    exact bool_and'
      (ComputableInPolyTime.beq (unary_to_binary.comp (snd encCFG encUnary)) hidx') hget'
  have hstep : ComputableInPolyTime
      (fun p : (CFGInstance × List Bool) × List Bool => reachStep p.1.1 p.1.2 p.2)
      (encPair (encPair encCFG encBits) encBits) encBits := by
    have hm' : ComputableInPolyTime
        (fun p : (CFGInstance × List Bool) × List Bool => p.1.1.numNT + 1)
        (encPair (encPair encCFG encBits) encBits) encUnary :=
      unary_add' (computableInPolyTime_cfg_numNT.comp (fst _ _).fst') (const (encOut := encUnary) 1)
    have hr' : ComputableInPolyTime
        (fun p : (CFGInstance × List Bool) × List Bool => List.range (p.1.1.numNT + 1))
        (encPair (encPair encCFG encBits) encBits) (encList encUnary) :=
      ComputableInPolyTime.range.comp hm'
    refine mapToBitsWithInput hr' ?_
    let encX := encPair (encPair (encPair encCFG encBits) encBits) encUnary
    have hreach : ComputableInPolyTime
        (fun x : ((CFGInstance × List Bool) × List Bool) × ℕ => x.1.2) encX encBits :=
      (fst _ _).snd'
    have hB : ComputableInPolyTime
        (fun x : ((CFGInstance × List Bool) × List Bool) × ℕ => x.2) encX encUnary := snd _ _
    have hgetB := bitsGetDWithInput hreach hB false
    have hany : ComputableInPolyTime
        (fun x : ((CFGInstance × List Bool) × List Bool) × ℕ =>
          x.1.1.1.rules.any fun r =>
            decide (r.1 < x.1.1.1.numNT + 1) && x.1.2.getD r.1 false &&
            r.2.all (fun s =>
              if s.1 then decide (s.2 < x.1.1.1.numNT + 1) && x.1.1.2.getD s.2 false
              else decide (s.2 < x.1.1.1.alphaSize)) &&
            r.2.any (fun s => s.1 && s.2 == x.2)) encX encBool := by
      let encP := encPair encUnary (encPair encUnary (encPair encBits (encPair encBits encUnary)))
      let encY := encPair encP encRule
      have hpar : ComputableInPolyTime
          (fun x : ((CFGInstance × List Bool) × List Bool) × ℕ =>
            (x.1.1.1.alphaSize, x.1.1.1.numNT + 1, x.1.1.2, x.1.2, x.2)) encX encP :=
        (computableInPolyTime_cfg_alphaSize.comp (fst _ _).fst'.fst').prod
          ((unary_add' (computableInPolyTime_cfg_numNT.comp (fst _ _).fst'.fst')
              (const (encOut := encUnary) 1)).prod
            (((fst _ _).fst'.snd').prod (hreach.prod hB)))
      have hlt1 := binary_lt' (snd encP encRule).fst'
        (unary_to_binary.comp (fst encP encRule).snd'.fst')
      have hr1 := listGetD_binary (encA := encBool) false
        (fst encP encRule).snd'.snd'.snd'.fst' (snd encP encRule).fst'
      have hallS : ComputableInPolyTime
          (fun y : (ℕ × ℕ × List Bool × List Bool × ℕ) × (ℕ × List (Bool × ℕ)) =>
            y.2.2.all fun s => if s.1 then decide (s.2 < y.1.2.1) && y.1.2.2.1.getD s.2 false
              else decide (s.2 < y.1.1)) encY encBool :=
        computableInPolyTime_allSymGenBits.comp
          (((fst encP encRule).fst'.prod
            ((fst encP encRule).snd'.fst'.prod (fst encP encRule).snd'.snd'.fst')).prod
            (snd encP encRule).snd')
      have hanyB : ComputableInPolyTime
          (fun y : (ℕ × ℕ × List Bool × List Bool × ℕ) × (ℕ × List (Bool × ℕ)) =>
            y.2.2.any fun s => s.1 && s.2 == y.1.2.2.2.2) encY encBool := by
        let encS := encPair encBool encNat
        have hsym := bool_and' (snd encUnary encS).fst'
          (ComputableInPolyTime.beq (snd encUnary encS).snd'
            (unary_to_binary.comp (fst encUnary encS)))
        exact (anyWith hsym (fst encP encRule).snd'.snd'.snd'.snd'
          (snd encP encRule).snd').of_enc_eq fun _ => rfl
      have hrule : ComputableInPolyTime
          (fun y : (ℕ × ℕ × List Bool × List Bool × ℕ) × (ℕ × List (Bool × ℕ)) =>
            decide (y.2.1 < y.1.2.1) && y.1.2.2.2.1.getD y.2.1 false &&
            (y.2.2.all fun s => if s.1 then decide (s.2 < y.1.2.1) && y.1.2.2.1.getD s.2 false
              else decide (s.2 < y.1.1)) &&
            (y.2.2.any fun s => s.1 && s.2 == y.1.2.2.2.2)) encY encBool :=
        bool_and' (bool_and' (bool_and' hlt1 hr1) hallS) hanyB
      exact (anyWith hrule hpar
        (computableInPolyTime_cfg_rules.comp (fst _ _).fst'.fst')).of_enc_eq fun _ => rfl
    exact bool_or' hgetB hany
  have hstep' : ComputableInPolyTime
      (fun p : ((CFGInstance × List Bool) × List Bool) × ℕ => reachStep p.1.1.1 p.1.1.2 p.1.2)
      (encPair (encPair (encPair encCFG encBits) encBits) encUnary) encBits := hstep.comp (fst _ _)
  have hr : ComputableInPolyTime (fun g : CFGInstance => List.range (g.numNT + 1))
      encCFG (encList encUnary) := ComputableInPolyTime.range.comp hm
  refine foldlWith_of_bounded_growth
    (step := fun (par : CFGInstance × List Bool) (acc : List Bool) (_ : ℕ) =>
      reachStep par.1 par.2 acc)
    ((id' (encIn := encCFG)).prod hgen) hr hinitTab hstep'
    (growth := fun g => g.numNT + 1) hm.polyBounded ?_
  intro g acc _ _
  simp only [encBits_apply, reachStep, List.length_map, List.length_range]
  omega

private theorem computableInPolyTime_cfgLenTable :
    ComputableInPolyTime cfgLenTable encCFG (encList (encPair encBool encNat)) := by
  let encEntry := encPair encBool encNat
  let encRule := encPair encNat (encList (encPair encBool encNat))
  have hm : ComputableInPolyTime (fun g : CFGInstance => g.numNT + 1) encCFG encUnary :=
    unary_add' computableInPolyTime_cfg_numNT (const (encOut := encUnary) 1)
  have hstep : ComputableInPolyTime
      (fun p : CFGInstance × List (Bool × ℕ) => lenStep p.1 p.2)
      (encPair encCFG (encList encEntry)) (encList encEntry) := by
    let encBase := encPair encCFG (encList encEntry)
    let encX := encPair encBase encUnary
    have hm' : ComputableInPolyTime (fun p : CFGInstance × List (Bool × ℕ) => p.1.numNT + 1)
        encBase encUnary :=
      unary_add' (computableInPolyTime_cfg_numNT.comp (fst _ _)) (const (encOut := encUnary) 1)
    have hr' : ComputableInPolyTime
        (fun p : CFGInstance × List (Bool × ℕ) => List.range (p.1.numNT + 1))
        encBase (encList encUnary) :=
      ComputableInPolyTime.range.comp hm'
    have htab : ComputableInPolyTime (fun x : (CFGInstance × List (Bool × ℕ)) × ℕ => x.1.2)
        encX (encList encEntry) := (fst encBase encUnary).snd'
    have hA : ComputableInPolyTime (fun x : (CFGInstance × List (Bool × ℕ)) × ℕ => x.2)
        encX encUnary := snd encBase encUnary
    have hcur : ComputableInPolyTime
        (fun x : (CFGInstance × List (Bool × ℕ)) × ℕ => x.1.2.getD x.2 (false, 0)) encX encEntry :=
      listGetDWithInput htab hA (false, 0)
    let encP := encPair encUnary (encPair encUnary (encPair (encList encEntry) encUnary))
    let encY := encPair encP encRule
    have hpred : ComputableInPolyTime
        (fun y : (ℕ × ℕ × List (Bool × ℕ) × ℕ) × (ℕ × List (Bool × ℕ)) =>
          (y.2.1 == y.1.2.2.2) && y.2.2.all fun s =>
            if s.1 then decide (s.2 < y.1.2.1) && (y.1.2.2.1.getD s.2 (false, 0)).1
            else decide (s.2 < y.1.1)) encY encBool := by
      have hEqA := ComputableInPolyTime.beq (snd encP encRule).fst'
        (unary_to_binary.comp (fst encP encRule).snd'.snd'.snd')
      have hallS : ComputableInPolyTime
          (fun y : (ℕ × ℕ × List (Bool × ℕ) × ℕ) × (ℕ × List (Bool × ℕ)) =>
            y.2.2.all fun s =>
              if s.1 then decide (s.2 < y.1.2.1) && (y.1.2.2.1.getD s.2 (false, 0)).1
              else decide (s.2 < y.1.1)) encY encBool := by
        let encQ := encPair encUnary (encPair encUnary (encList encEntry))
        let encS := encPair encBool encNat
        have hget := listGetD_binary (encA := encEntry) (false, 0)
          (fst encQ encS).snd'.snd' (snd encQ encS).snd'
        have h1 := bool_and'
          (binary_lt' (snd encQ encS).snd' (unary_to_binary.comp (fst encQ encS).snd'.fst'))
          hget.fst'
        have h2 := binary_lt' (snd encQ encS).snd' (unary_to_binary.comp (fst encQ encS).fst')
        have hsym := ComputableInPolyTime.ite' (snd encQ encS).fst' h1 h2
        exact (allWith hsym
          ((fst encP encRule).fst'.prod
            ((fst encP encRule).snd'.fst'.prod (fst encP encRule).snd'.snd'.fst'))
          (snd encP encRule).snd').of_enc_eq fun _ => rfl
      exact bool_and' hEqA hallS
    have hpar : ComputableInPolyTime
        (fun x : (CFGInstance × List (Bool × ℕ)) × ℕ =>
          (x.1.1.alphaSize, x.1.1.numNT + 1, x.1.2, x.2)) encX encP :=
      (computableInPolyTime_cfg_alphaSize.comp (fst encBase encUnary).fst').prod
        ((unary_add' (computableInPolyTime_cfg_numNT.comp (fst encBase encUnary).fst')
            (const (encOut := encUnary) 1)).prod
          (htab.prod hA))
    have hfilt := filterWith hpred hpar
      (computableInPolyTime_cfg_rules.comp (fst encBase encUnary).fst')
    have hnonemp := bool_not.comp
      (unary_beq ((length (enc := encRule) (encL := encList encRule)).comp hfilt)
        (const (encOut := encUnary) 0))
    have hr0 := listGetDWithInput hfilt (const (encOut := encUnary) 0) (0, [])
    have hsum : ComputableInPolyTime
        (fun x : (CFGInstance × List (Bool × ℕ)) × ℕ =>
          (((x.1.1.rules.filter fun r =>
              (r.1 == x.2) && r.2.all fun s =>
                if s.1 then decide (s.2 < x.1.1.numNT + 1) && (x.1.2.getD s.2 (false, 0)).1
                else decide (s.2 < x.1.1.alphaSize)).getD 0 (0, [])).2.map fun s =>
            if s.1 then (x.1.2.getD s.2 (false, 0)).2 else 1).sum)
        encX encNat := by
      let encS := encPair encBool encNat
      have hget := listGetD_binary (encA := encEntry) (false, 0)
        (fst (encList encEntry) encS) (snd (encList encEntry) encS).snd'
      have hsym := ComputableInPolyTime.ite' (snd (encList encEntry) encS).fst' hget.snd'
        (const (encOut := encNat) 1)
      exact (binary_sum.comp (mapWith hsym htab hr0.snd')).of_enc_eq fun _ => rfl
    have ha1 := unary_to_binary.comp
      (unary_add' (computableInPolyTime_cfg_alphaSize.comp (fst encBase encUnary).fst')
        (const (encOut := encUnary) 1))
    have hmin := ComputableInPolyTime.ite' (binary_lt' ha1 hsum) ha1 hsum
    have hbranch := ComputableInPolyTime.ite' hnonemp
      ((const (encOut := encBool) true).prod hmin) (const (encOut := encEntry) (false, 0))
    have hinner : ComputableInPolyTime
        (fun x : (CFGInstance × List (Bool × ℕ)) × ℕ =>
          let cur := x.1.2.getD x.2 (false, 0)
          if cur.1 then cur
          else
            match x.1.1.rules.find? fun r =>
                (r.1 == x.2) && r.2.all fun s =>
                  if s.1 then decide (s.2 < x.1.1.numNT + 1) && (x.1.2.getD s.2 (false, 0)).1
                  else decide (s.2 < x.1.1.alphaSize) with
            | none => (false, 0)
            | some r =>
              (true, min (x.1.1.alphaSize + 1)
                ((r.2.map fun s => if s.1 then (x.1.2.getD s.2 (false, 0)).2 else 1).sum)))
        encX encEntry := by
      refine (ComputableInPolyTime.ite' hcur.fst' hcur hbranch).of_enc_eq fun x =>
        congrArg encEntry ?_
      rcases x with ⟨⟨g, tab⟩, A⟩
      dsimp only
      by_cases h1 : (tab.getD A (false, 0)).1 = true
      · simp only [h1, ↓reduceIte]
      · have h1f : (tab.getD A (false, 0)).1 = false := Bool.eq_false_iff.mpr h1
        simp only [h1f, Bool.false_eq_true, ↓reduceIte]
        have hfind_filt : ∀ (l : List (ℕ × List (Bool × ℕ))) (p : ℕ × List (Bool × ℕ) → Bool),
            (match l.find? p with
             | none => (false, 0)
             | some r => (true, min (g.alphaSize + 1)
                 ((r.2.map fun s => if s.1 then (tab.getD s.2 (false, 0)).2 else 1).sum))) =
            (if !((l.filter p).length == 0) then
              (true, if decide (g.alphaSize + 1 < (((l.filter p).getD 0 (0, [])).2.map
                  (fun s => if s.1 then (tab.getD s.2 (false, 0)).2 else 1)).sum)
                then g.alphaSize + 1
                else (((l.filter p).getD 0 (0, [])).2.map
                  (fun s => if s.1 then (tab.getD s.2 (false, 0)).2 else 1)).sum)
             else (false, 0)) := by
          intro l p
          induction l with
          | nil => simp
          | cons r rs ih =>
            simp only [List.find?_cons, List.filter_cons]
            cases hp : p r with
            | true =>
              simp only [↓reduceIte, List.getD_cons_zero]
              have hne : (!((r :: rs.filter p).length == 0)) = true := rfl
              rw [hne]
              simp only [↓reduceIte, Prod.mk.injEq, true_and, decide_eq_true_eq]
              split_ifs <;> omega
            | false => simpa [hp] using ih
        exact hfind_filt g.rules _
    exact (mapWith hinner (id' (encIn := encBase)) hr').of_enc_eq fun _ => rfl
  have hinit : ComputableInPolyTime (fun g : CFGInstance => List.replicate (g.numNT + 1) (false, 0))
      encCFG (encList encEntry) :=
    ComputableInPolyTime.replicate hm (const (encOut := encEntry) (false, 0))
  have hstep' : ComputableInPolyTime
      (fun p : (CFGInstance × List (Bool × ℕ)) × ℕ => lenStep p.1.1 p.1.2)
      (encPair (encPair encCFG (encList encEntry)) encUnary) (encList encEntry) :=
    hstep.comp (fst _ _)
  have hinv_enc : ∀ g : CFGInstance, ∀ l : List (Bool × ℕ),
      l.length ≤ g.numNT + 1 → (∀ e ∈ l, e.2 ≤ g.alphaSize + 1) →
      (encList encEntry l).length ≤ (g.numNT + 1) * (2 * (2 * (g.alphaSize + 1) + 16) + 1) := by
    intro g l hlen hval
    have hitem : ∀ e ∈ l, (encEntry e).length ≤ 2 * (g.alphaSize + 1) + 16 := by
      intro ⟨b, v⟩ he
      have hv : v ≤ g.alphaSize + 1 := hval (b, v) he
      have hbl : (encNat v).length ≤ v + 1 := by
        rw [encNat_apply, Nat.size_eq_bits_len]
        exact (Nat.size_le.mpr Nat.lt_two_pow_self).trans (Nat.le_succ v)
      simp only [encEntry, encPair_apply, List.length_append, length_frame, encBool_apply,
        List.length_singleton]
      omega
    have hlist : ∀ (xs : List (Bool × ℕ)),
        (∀ e ∈ xs, (encEntry e).length ≤ 2 * (g.alphaSize + 1) + 16) →
        (encList encEntry xs).length ≤ xs.length * (2 * (2 * (g.alphaSize + 1) + 16) + 1) := by
      intro xs
      induction xs with
      | nil => intro _; simp [encList_nil]
      | cons e es ih =>
        intro hb
        rw [encList_cons, List.length_append, length_frame, List.length_cons]
        have h1 := hb e List.mem_cons_self
        have h2 := ih fun e' he' => hb e' (List.mem_cons_of_mem _ he')
        rw [Nat.add_mul, Nat.one_mul]; omega
    exact (hlist l hitem).trans (Nat.mul_le_mul_right _ hlen)
  have hr : ComputableInPolyTime (fun g : CFGInstance => List.range (g.numNT + 1))
      encCFG (encList encUnary) := ComputableInPolyTime.range.comp hm
  exact (foldlWith_spec id' hr hinit hstep'
    (fun (g : CFGInstance) (_ : List ℕ) (l : List (Bool × ℕ)) =>
      l.length ≤ g.numNT + 1 ∧ ∀ e ∈ l, e.2 ≤ g.alphaSize + 1)
    (fun g => ⟨by simp, fun e he => by
      obtain ⟨rfl⟩ := (List.mem_replicate.mp he).2; omega⟩)
    (fun g _ acc _ _ ⟨hlen, hval⟩ => by
      refine ⟨by simp [lenStep], fun e he => ?_⟩
      simp only [lenStep, List.mem_map, List.mem_range] at he
      obtain ⟨A, hA, rfl⟩ := he
      split_ifs with hcur
      · by_cases hlt : A < acc.length
        · rw [List.getD_eq_getElem _ _ hlt]; exact hval _ (List.getElem_mem hlt)
        · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hlt)]; omega
      · cases g.rules.find? _ with
        | none => simp
        | some _ => simp)
    (size := fun g => (g.numNT + 1) * (2 * (2 * (g.alphaSize + 1) + 16) + 1))
    (by
      have h1 := hm.polyBounded
      have h2 := computableInPolyTime_cfg_alphaSize.polyBounded
      have h3 := (PolyBounded.const 2).mul (h2.add (PolyBounded.const 1))
      have h4 := ((PolyBounded.const 2).mul (h3.add (PolyBounded.const 16))).add
        (PolyBounded.const 1)
      exact h1.mul h4)
    (fun g _ acc _ hinv => hinv_enc g acc hinv.1 hinv.2)).1

/-- **Corollary 7.2 (`main.tex:495-506`)**: `CFGAlwaysPerfectPangram ∈ P encCFG`. -/
theorem cfgAlwaysPerfectPangram_mem_P :
    CFGAlwaysPerfectPangram ∈ P encCFG := by
  refine ⟨cfgAlwaysPerfectPangramBool, ?_,
    fun g => (cfgAlwaysPerfectPangramBool_eq_true_iff g).symm⟩
  let encEntry := encPair encBool encNat
  let encRule := encPair encNat (encList (encPair encBool encNat))
  have ha := computableInPolyTime_cfg_alphaSize
  have hm := unary_add' computableInPolyTime_cfg_numNT (const (encOut := encUnary) 1)
  have hgen := computableInPolyTime_cfgGenTable
  have hreach := computableInPolyTime_cfgReachTable
  have hltab := computableInPolyTime_cfgLenTable
  have hinitIdx : ComputableInPolyTime (fun g : CFGInstance => g.initial % (g.numNT + 1))
      encCFG encNat :=
    binary_mod.comp (computableInPolyTime_cfg_initial.prod (unary_to_binary.comp hm))
  have hinitEnt := listGetD_binary (encA := encEntry) (false, 0) hltab hinitIdx
  have hinitOk := bool_and' hinitEnt.fst'
    (ComputableInPolyTime.beq hinitEnt.snd' (unary_to_binary.comp ha))
  have hallRules : ComputableInPolyTime
      (fun g : CFGInstance => g.rules.all fun r =>
        !(decide (r.1 < g.numNT + 1) && (cfgReachTable g).getD r.1 false &&
          r.2.all (fun s =>
            if s.1 then decide (s.2 < g.numNT + 1) && (cfgGenTable g).getD s.2 false
            else decide (s.2 < g.alphaSize))) ||
        (((cfgLenTable g).getD r.1 (false, 0)).1 &&
          ((cfgLenTable g).getD r.1 (false, 0)).2 ==
            (r.2.map fun s => if s.1 then ((cfgLenTable g).getD s.2 (false, 0)).2 else 1).sum))
      encCFG encBool := by
    let encP := encPair encUnary (encPair encUnary (encPair encBits
      (encPair encBits (encList encEntry))))
    let encY := encPair encP encRule
    have hpar : ComputableInPolyTime
        (fun g : CFGInstance =>
          (g.alphaSize, g.numNT + 1, cfgGenTable g, cfgReachTable g, cfgLenTable g))
        encCFG encP :=
      ha.prod (hm.prod (hgen.prod (hreach.prod hltab)))
    have hlt1 := binary_lt' (snd encP encRule).fst'
      (unary_to_binary.comp (fst encP encRule).snd'.fst')
    have hr1 := listGetD_binary (encA := encBool) false
      (fst encP encRule).snd'.snd'.snd'.fst' (snd encP encRule).fst'
    have hallS : ComputableInPolyTime
        (fun y : (ℕ × ℕ × List Bool × List Bool × List (Bool × ℕ)) × (ℕ × List (Bool × ℕ)) =>
          y.2.2.all fun s => if s.1 then decide (s.2 < y.1.2.1) && y.1.2.2.1.getD s.2 false
            else decide (s.2 < y.1.1)) encY encBool :=
      computableInPolyTime_allSymGenBits.comp
        (((fst encP encRule).fst'.prod
          ((fst encP encRule).snd'.fst'.prod (fst encP encRule).snd'.snd'.fst')).prod
          (snd encP encRule).snd')
    have hlenA := listGetD_binary (encA := encEntry) (false, 0)
      (fst encP encRule).snd'.snd'.snd'.snd' (snd encP encRule).fst'
    have hsum : ComputableInPolyTime
        (fun y : (ℕ × ℕ × List Bool × List Bool × List (Bool × ℕ)) × (ℕ × List (Bool × ℕ)) =>
          (y.2.2.map fun s => if s.1 then (y.1.2.2.2.2.getD s.2 (false, 0)).2 else 1).sum)
        encY encNat := by
      let encS := encPair encBool encNat
      have hget := listGetD_binary (encA := encEntry) (false, 0)
        (fst (encList encEntry) encS) (snd (encList encEntry) encS).snd'
      have hsym := ComputableInPolyTime.ite' (snd (encList encEntry) encS).fst' hget.snd'
        (const (encOut := encNat) 1)
      exact (binary_sum.comp
        (mapWith hsym (fst encP encRule).snd'.snd'.snd'.snd'
          (snd encP encRule).snd')).of_enc_eq fun _ => rfl
    have hrule := bool_or' (bool_not.comp (bool_and' (bool_and' hlt1 hr1) hallS))
      (bool_and' hlenA.fst' (ComputableInPolyTime.beq hlenA.snd' hsum))
    exact (allWith hrule hpar computableInPolyTime_cfg_rules).of_enc_eq fun _ => rfl
  have halways : ComputableInPolyTime cfgAlwaysPangramBool encCFG encBool :=
    computableInPolyTime_cfgAlwaysPangramBool
  exact (bool_and' halways
    (bool_or' (bool_not.comp computableInPolyTime_cfgNonemptyBool)
      (bool_and' hinitOk hallRules))).of_enc_eq fun _ => rfl

/-! ### Table 1 Corollaries: Always-Pangram & Always-Perfect-Pangram in `P` and Trivial Cells -/

/-- **Table 1 (`main.tex:549`)**: `NFAAlwaysPangram ∈ P encNFA`. -/
theorem nfaAlwaysPangram_mem_P : NFAAlwaysPangram ∈ P encNFA :=
  PolyTimeReducible.mem_P
    ⟨NFAInstance.toCFGInstance, computableInPolyTime_nfa_toCFGInstance, fun n => by
      rw [mem_nfaAlwaysPangram_iff, mem_cfgAlwaysPangram_iff, n.toCFGInstance_language]; rfl⟩
    cfgAlwaysPangram_mem_P

/-- **Table 1 (`main.tex:549`)**: `NFAAlwaysPerfectPangram ∈ P encNFA`. -/
theorem nfaAlwaysPerfectPangram_mem_P : NFAAlwaysPerfectPangram ∈ P encNFA :=
  PolyTimeReducible.mem_P
    ⟨NFAInstance.toCFGInstance, computableInPolyTime_nfa_toCFGInstance, fun n => by
      rw [mem_nfaAlwaysPerfectPangram_iff, mem_cfgAlwaysPerfectPangram_iff,
        n.toCFGInstance_language]; rfl⟩ cfgAlwaysPerfectPangram_mem_P

/-- **Table 1 (`main.tex:547`)**: `DFAAlwaysPangram ∈ P encDFA`. -/
theorem dfaAlwaysPangram_mem_P : DFAAlwaysPangram ∈ P encDFA :=
  PolyTimeReducible.mem_P
    ⟨DFAInstance.toNFAInstance, computableInPolyTime_dfa_toNFAInstance, fun d => by
      rw [mem_dfaAlwaysPangram_iff, mem_nfaAlwaysPangram_iff, d.toNFAInstance_language]; rfl⟩
    nfaAlwaysPangram_mem_P

/-- **Table 1 (`main.tex:547`)**: `DFAAlwaysPerfectPangram ∈ P encDFA`. -/
theorem dfaAlwaysPerfectPangram_mem_P : DFAAlwaysPerfectPangram ∈ P encDFA :=
  PolyTimeReducible.mem_P
    ⟨DFAInstance.toNFAInstance, computableInPolyTime_dfa_toNFAInstance, fun d => by
      rw [mem_dfaAlwaysPerfectPangram_iff, mem_nfaAlwaysPerfectPangram_iff,
        d.toNFAInstance_language]; rfl⟩ nfaAlwaysPerfectPangram_mem_P

/-- **Table 1 (`main.tex:545`)**: `FinDFAAlwaysPangram ∈ P encFinDFA`. -/
theorem finDFAAlwaysPangram_mem_P : FinDFAAlwaysPangram ∈ P encFinDFA :=
  PolyTimeReducible.mem_P
    ⟨Subtype.val, computableInPolyTime_finDFA_val, fun d => by
      rw [mem_finDFAAlwaysPangram_iff, mem_dfaAlwaysPangram_iff]⟩ dfaAlwaysPangram_mem_P

/-- **Table 1 (`main.tex:545`)**: `FinDFAAlwaysPerfectPangram ∈ P encFinDFA`. -/
theorem finDFAAlwaysPerfectPangram_mem_P : FinDFAAlwaysPerfectPangram ∈ P encFinDFA :=
  PolyTimeReducible.mem_P
    ⟨Subtype.val, computableInPolyTime_finDFA_val, fun d => by
      rw [mem_finDFAAlwaysPerfectPangram_iff, mem_dfaAlwaysPerfectPangram_iff]⟩
    dfaAlwaysPerfectPangram_mem_P

/-- **Table 1 (`main.tex:535`)**: `SLTAlwaysPangram 2 ∈ P encSLT`. -/
theorem slt2AlwaysPangram_mem_P : SLTAlwaysPangram 2 ∈ P encSLT :=
  PolyTimeReducible.mem_P
    ⟨slt2ToNFA, computableInPolyTime_slt2ToNFA, fun s => by
      rw [mem_sltAlwaysPangram_iff, mem_nfaAlwaysPangram_iff, slt2ToNFA_language]; rfl⟩
    nfaAlwaysPangram_mem_P

/-- **Table 1 (`main.tex:535`)**: `SLTAlwaysPerfectPangram 2 ∈ P encSLT`. -/
theorem slt2AlwaysPerfectPangram_mem_P : SLTAlwaysPerfectPangram 2 ∈ P encSLT :=
  PolyTimeReducible.mem_P
    ⟨slt2ToNFA, computableInPolyTime_slt2ToNFA, fun s => by
      rw [mem_sltAlwaysPerfectPangram_iff, mem_nfaAlwaysPerfectPangram_iff, slt2ToNFA_language]
      rfl⟩
    nfaAlwaysPerfectPangram_mem_P

/-- **Table 1 (`main.tex:537`)**: `SLTAlwaysPangram 3 ∈ P encSLT`. -/
theorem slt3AlwaysPangram_mem_P : SLTAlwaysPangram 3 ∈ P encSLT :=
  PolyTimeReducible.mem_P
    ⟨slt3ToNFA, computableInPolyTime_slt3ToNFA, fun s => by
      rw [mem_sltAlwaysPangram_iff, mem_nfaAlwaysPangram_iff, slt3ToNFA_language]; rfl⟩
    nfaAlwaysPangram_mem_P

/-- **Table 1 (`main.tex:537`)**: `SLTAlwaysPerfectPangram 3 ∈ P encSLT`. -/
theorem slt3AlwaysPerfectPangram_mem_P : SLTAlwaysPerfectPangram 3 ∈ P encSLT :=
  PolyTimeReducible.mem_P
    ⟨slt3ToNFA, computableInPolyTime_slt3ToNFA, fun s => by
      rw [mem_sltAlwaysPerfectPangram_iff, mem_nfaAlwaysPerfectPangram_iff, slt3ToNFA_language]
      rfl⟩
    nfaAlwaysPerfectPangram_mem_P

/-- Table 1 remark (`main.tex:539, 541`): over any nonempty alphabet, a `k-SPT` language is
always-pangram iff it is empty (i.e., `[] ∈ s.forbidden`), since every nonempty downward-closed
language contains `[]`. -/
theorem sptAlwaysPangram_iff_nil_mem (k : ℕ) (s : SPTInstance) (hpos : 0 < s.alphaSize) :
    s.language k ⊆ pangramLanguage (Fin s.alphaSize) ↔ [] ∈ s.forbidden := by
  constructor
  · intro hsub
    by_contra hnot
    have hnil : ([] : List (Fin s.alphaSize)) ∈ s.language k := by
      rw [SPTInstance.mem_language_iff]
      intro f hf _ hsub'
      cases f with
      | nil => exact hnot hf
      | cons _ _ => simp at hsub'
    have hpan := (mem_pangramLanguage_iff).mp (hsub hnil) ⟨0, hpos⟩
    exact List.not_mem_nil hpan
  · intro hnil w hw
    rw [SPTInstance.mem_language_iff] at hw
    exact absurd (List.nil_sublist _) (hw [] hnil (Nat.zero_le k))

/-- Table 1 remark (`main.tex:543`): over any nonempty alphabet, a cofinite language can never
satisfy `L(d) ⊆ E_Σ`, since `E_Σ` is finite while `L(d)` is infinite. -/
theorem cofinDFAAlwaysPerfectPangram_false_of_pos (d : CofinDFA) (hpos : 0 < d.val.alphaSize) :
    ¬ (d.val.language ⊆ perfectPangramLanguage (Fin d.val.alphaSize)) := by
  intro hsub
  have : Nonempty (Fin d.val.alphaSize) := ⟨⟨0, hpos⟩⟩
  have hfin : d.val.language.Finite :=
    (finite_perfectPangramLanguage (Fin d.val.alphaSize)).subset hsub
  have huniv : (Set.univ : Set (List (Fin d.val.alphaSize))).Finite := by
    rw [← Set.union_compl_self d.val.language]
    exact hfin.union d.property
  exact infinite_pangramLanguage (Fin d.val.alphaSize) (huniv.subset (Set.subset_univ _))

end Papers.arxiv_1512_08168
