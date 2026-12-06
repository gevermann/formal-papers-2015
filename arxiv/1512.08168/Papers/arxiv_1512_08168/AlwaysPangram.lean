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
public import CslibFrontier.Computability.Complexity.Classes.P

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
# Always-Pangram Problem for CFGs (Section 7, Theorem 7.1)

Formalization of **Theorem 7.1** (`main.tex:482-493`): terminal-dropping characterization
(`cfgAlwaysPangram_iff_dropTerminal_empty`), bottom-up generating nonterminal fixed-point
computation, and `CFGAlwaysPangram ∈ P encCFG`.
-/

public section

namespace Papers.arxiv_1512_08168

private theorem cfgDerives_append {T : Type*} {G : ContextFreeGrammar T}
    {u₁ v₁ u₂ v₂ : List (Symbol T G.NT)}
    (h1 : G.Derives u₁ v₁) (h2 : G.Derives u₂ v₂) :
    G.Derives (u₁ ++ u₂) (v₁ ++ v₂) :=
  (h1.append_right u₂).trans (h2.append_left v₁)

open Turing.MultiTapeTM ComputableInPolyTime Cslib.Complexity

/-! ### Grammar Terminal-Dropping & Theorem 7.1 Characterization -/

/-- Drop all rules of `g` whose RHS contains terminal `σ` (`main.tex:487-490`). -/
@[expose] def CFGInstance.dropTerminal (g : CFGInstance) (σ : ℕ) : CFGInstance where
  alphaSize := g.alphaSize
  numNT := g.numNT
  initial := g.initial
  rules := g.rules.filter fun r => r.2.all fun s => !(!s.1 && s.2 == σ)

/-- Alphabet size of `g.dropTerminal σ`. -/
@[simp] theorem CFGInstance.dropTerminal_alphaSize (g : CFGInstance) (σ : ℕ) :
    (g.dropTerminal σ).alphaSize = g.alphaSize := rfl

/-- Nonterminal count parameter of `g.dropTerminal σ`. -/
@[simp] theorem CFGInstance.dropTerminal_numNT (g : CFGInstance) (σ : ℕ) :
    (g.dropTerminal σ).numNT = g.numNT := rfl

/-- Start nonterminal index of `g.dropTerminal σ`. -/
@[simp] theorem CFGInstance.dropTerminal_initial (g : CFGInstance) (σ : ℕ) :
    (g.dropTerminal σ).initial = g.initial := rfl

/-- Filtered production list of `g.dropTerminal σ`. -/
@[simp] theorem CFGInstance.dropTerminal_rules (g : CFGInstance) (σ : ℕ) :
    (g.dropTerminal σ).rules = g.rules.filter (fun r => r.2.all fun s => !(!s.1 && s.2 == σ)) :=
  rfl

/-- Exact language characterization of `CFGInstance.dropTerminal`:
`L(g.dropTerminal σ) = {w ∈ L(g) | σ ∉ w}` (`main.tex:487-490`). -/
theorem CFGInstance.dropTerminal_language (g : CFGInstance) (σ : Fin g.alphaSize) :
    (g.dropTerminal σ.val).language = {w ∈ g.language | σ ∉ w} := by
  let h := g.dropTerminal σ.val
  have hrules : ∀ r : ContextFreeRule (Fin g.alphaSize) g.toCFG.NT,
      r ∈ h.toCFG.rules ↔ r ∈ g.toCFG.rules ∧ Symbol.terminal σ ∉ r.output := by
    intro r
    have h1 : r ∈ h.toCFG.rules ↔ (r.input.val, r.output.map CFGInstance.encodeSymbol) ∈ h.rules :=
      h.mem_toCFG_rules_iff (r := r)
    have h2 : r ∈ g.toCFG.rules ↔ (r.input.val, r.output.map CFGInstance.encodeSymbol) ∈ g.rules :=
      g.mem_toCFG_rules_iff (r := r)
    rw [h1, h2]
    simp only [h, CFGInstance.dropTerminal, List.mem_filter, List.all_eq_true, Bool.not_eq_true',
      Bool.and_eq_false_imp]
    constructor
    · rintro ⟨hr, hall⟩
      refine ⟨hr, fun hmem => ?_⟩
      have := hall (false, σ.val)
        (List.mem_map.mpr ⟨Symbol.terminal σ, hmem, CFGInstance.encodeSymbol_terminal σ⟩)
      simp at this
    · rintro ⟨hr, hnot⟩
      refine ⟨hr, fun s hs => ?_⟩
      obtain ⟨sym, hsym, rfl⟩ := List.mem_map.mp hs
      intro hf
      cases sym with
      | nonterminal _ => simp [CFGInstance.encodeSymbol_nonterminal] at hf
      | terminal t =>
        simp only [CFGInstance.encodeSymbol_terminal, beq_eq_false_iff_ne, ne_eq]
        intro ht
        exact hnot ((Fin.ext ht) ▸ hsym)
  ext w
  simp only [CFGInstance.mem_language_iff, ContextFreeGrammar.mem_language_iff]
  change h.toCFG.Derives [.nonterminal g.toCFG.initial] (w.map .terminal) ↔
    g.toCFG.Derives [.nonterminal g.toCFG.initial] (w.map .terminal) ∧ σ ∉ w
  constructor
  · intro hd
    have hgen : ∀ {α β : List (Symbol (Fin g.alphaSize) g.toCFG.NT)},
        h.toCFG.Derives α β →
        g.toCFG.Derives α β ∧ (Symbol.terminal σ ∉ α → Symbol.terminal σ ∉ β) := by
      intro α β hd'
      induction hd' using Relation.ReflTransGen.head_induction_on with
      | refl => exact ⟨Relation.ReflTransGen.refl, fun h => h⟩
      | head hprod _ ih =>
        obtain ⟨r, hr, hrw⟩ := hprod
        obtain ⟨hrg, hnoσ⟩ := (hrules r).mp hr
        refine ⟨Relation.ReflTransGen.head ⟨r, hrg, hrw⟩ ih.1, fun hna => ih.2 ?_⟩
        obtain ⟨p, q, hpq, rfl⟩ := hrw.exists_parts
        intro hmem
        change Symbol.terminal (T := Fin h.alphaSize) σ ∈ p ++ r.output ++ q at hmem
        rw [List.mem_append, List.mem_append] at hmem
        rcases hmem with (hp | hro) | hq
        · exact hna (hpq ▸ List.mem_append_left _ (List.mem_append_left _ hp))
        · exact hnoσ hro
        · exact hna (hpq ▸ List.mem_append_right _ hq)
    have ⟨hg, hno⟩ := hgen hd
    refine ⟨hg, fun hmem => hno (fun h0 => by cases List.mem_singleton.mp h0)
      (List.mem_map_of_mem hmem)⟩
  · rintro ⟨hd, hnoσ⟩
    have hgen : ∀ {α β : List (Symbol (Fin g.alphaSize) g.toCFG.NT)},
        g.toCFG.Derives α β →
        (∀ s ∈ α, Symbol.terminal σ ≠ s) →
        (∀ s ∈ β, Symbol.terminal σ ≠ s) →
        h.toCFG.Derives α β := by
      intro α β hd'
      induction hd' using Relation.ReflTransGen.head_induction_on with
      | refl => intro _ _; exact Relation.ReflTransGen.refl
      | head hprod hrest ih =>
        intro hα hβ
        have hterm_persist : ∀ {u v : List (Symbol (Fin g.alphaSize) g.toCFG.NT)},
            g.toCFG.Derives u v → Symbol.terminal σ ∈ u → Symbol.terminal σ ∈ v := by
          intro u v huv
          induction huv using Relation.ReflTransGen.head_induction_on with
          | refl => exact id
          | head hp _ ihp =>
            intro hmem
            apply ihp
            obtain ⟨r', -, hrw'⟩ := hp
            obtain ⟨p', q', hpq', rfl⟩ := hrw'.exists_parts
            rw [hpq', List.mem_append, List.mem_append, List.mem_singleton] at hmem
            rcases hmem with (hp' | hnt) | hq'
            · simp [hp']
            · cases hnt
            · simp [hq']
        obtain ⟨r, hr, hrw⟩ := hprod
        obtain ⟨p, q, hpq, rfl⟩ := hrw.exists_parts
        have hno_mid : ∀ s ∈ p ++ r.output ++ q, Symbol.terminal σ ≠ s := by
          intro s hs hEq
          subst hEq
          have hmem_β := hterm_persist hrest hs
          exact hβ _ hmem_β rfl
        have hno_r : Symbol.terminal σ ∉ r.output := fun hmem =>
          hno_mid _ (by simp [hmem]) rfl
        have hrh : r ∈ h.toCFG.rules := (hrules r).mpr ⟨hr, hno_r⟩
        exact Relation.ReflTransGen.head ⟨r, hrh, hrw⟩ (ih hno_mid hβ)
    exact hgen hd
      (fun s hs hEq => by cases hEq; cases List.mem_singleton.mp hs)
      (fun s hs hEq => by
        subst hEq
        obtain ⟨t, ht, heq⟩ := List.mem_map.mp hs
        exact hnoσ ((Symbol.terminal.inj heq) ▸ ht))

/-- **Theorem 7.1 characterization (`main.tex:482-493`)**:
`L(g) ⊆ P_Σ` iff for every letter `σ : Fin g.alphaSize`, `(g.dropTerminal σ.val).language = ∅`. -/
theorem cfgAlwaysPangram_iff_dropTerminal_empty (g : CFGInstance) :
    g ∈ CFGAlwaysPangram ↔ ∀ σ : Fin g.alphaSize, (g.dropTerminal σ.val).language = ∅ := by
  rw [mem_cfgAlwaysPangram_iff]
  simp only [Set.subset_def, mem_pangramLanguage_iff]
  constructor
  · intro hsub σ
    ext w
    simp only [Set.mem_empty_iff_false, iff_false]
    have hmem : w ∈ (g.dropTerminal σ.val).language ↔ w ∈ g.language ∧ σ ∉ w := by
      rw [g.dropTerminal_language σ]; rfl
    rw [hmem]
    rintro ⟨hwL, hwNo⟩
    exact hwNo (hsub w hwL σ)
  · intro hall w hwL σ
    by_contra hno
    have hmem : w ∈ (g.dropTerminal σ.val).language := by
      rw [g.dropTerminal_language σ]
      exact ⟨hwL, hno⟩
    rw [hall σ] at hmem
    exact hmem

/-! ### Generating & Useful Nonterminals and Bottom-Up Fixed-Point Computation -/

/-- A nonterminal `A` of `g` is generating iff it derives at least one terminal string. -/
@[expose] def CFGInstance.IsGenerating (g : CFGInstance) (A : Fin (g.numNT + 1)) : Prop :=
  ∃ w : List (Fin g.alphaSize), g.toCFG.Derives [.nonterminal A] (w.map .terminal)

/-- Characterization of `CFGInstance.IsGenerating`. -/
theorem CFGInstance.isGenerating_iff (g : CFGInstance) (A : Fin (g.numNT + 1)) :
    g.IsGenerating A ↔
      ∃ w : List (Fin g.alphaSize), g.toCFG.Derives [.nonterminal A] (w.map .terminal) := by rfl

/-- Inductive characterization of generating nonterminals (matches standard bottom-up marking). -/
inductive GenInd (g : CFGInstance) : Fin (g.numNT + 1) → Prop where
  | rule (r : ContextFreeRule (Fin g.alphaSize) (Fin (g.numNT + 1)))
      (hr : r ∈ g.toCFG.rules)
      (hsub : ∀ B : Fin (g.numNT + 1), Symbol.nonterminal B ∈ r.output → GenInd g B) :
      GenInd g r.input

theorem genInd_iff_isGenerating (g : CFGInstance) (A : Fin (g.numNT + 1)) :
    GenInd g A ↔ g.IsGenerating A := by
  constructor
  · intro h
    induction h with
    | rule r hr _ ih =>
      have hall : ∀ l : List (Symbol (Fin g.alphaSize) (Fin (g.numNT + 1))),
          (∀ B, Symbol.nonterminal B ∈ l → g.IsGenerating B) →
          ∃ w : List (Fin g.alphaSize), g.toCFG.Derives l (w.map .terminal) := by
        intro l
        induction l with
        | nil => intro _; exact ⟨[], Relation.ReflTransGen.refl⟩
        | cons s rest ihr =>
          intro hl
          obtain ⟨w₂, hw₂⟩ := ihr fun B hB => hl B (List.mem_cons_of_mem _ hB)
          cases s with
          | terminal t =>
            exact ⟨t :: w₂, cfgDerives_append (u₁ := [.terminal t]) Relation.ReflTransGen.refl hw₂⟩
          | nonterminal B =>
            obtain ⟨w₁, hw₁⟩ := hl B List.mem_cons_self
            refine ⟨w₁ ++ w₂, ?_⟩
            have hcat := cfgDerives_append hw₁ hw₂
            rw [← List.map_append] at hcat
            exact hcat
      obtain ⟨w, hw⟩ := hall r.output ih
      exact ⟨w, Relation.ReflTransGen.head ⟨r, hr, ContextFreeRule.Rewrites.input_output⟩ hw⟩
  · rintro ⟨w, hw⟩
    have hsteps : ∀ {α β : List (Symbol (Fin g.alphaSize) g.toCFG.NT)},
        g.toCFG.Derives α β →
        (∀ B, Symbol.nonterminal B ∈ β → GenInd g B) →
        ∀ B, Symbol.nonterminal B ∈ α → GenInd g B := by
      intro α β hder
      induction hder using Relation.ReflTransGen.head_induction_on with
      | refl => exact id
      | head hprod _ ih =>
        intro hβ B hB
        obtain ⟨r, hr, hrw⟩ := hprod
        obtain ⟨p, q, hpq, rfl⟩ := hrw.exists_parts
        rw [hpq, List.mem_append, List.mem_append, List.mem_singleton] at hB
        rcases hB with (hp | hEq) | hq
        · exact ih hβ B (by simp [hp])
        · have hBin : B = r.input := Symbol.nonterminal.inj hEq
          subst hBin
          exact GenInd.rule r hr fun C hC =>
            ih hβ C (List.mem_append_left _ (List.mem_append_right _ hC))
        · exact ih hβ B (by simp [hq])
    exact hsteps hw (fun B hB => by
      obtain ⟨_, _, h⟩ := List.mem_map.mp hB; cases h) A List.mem_cons_self

/-- One bottom-up marking step for `IsGenerating` over a Boolean table of length `g.numNT + 1`. -/
@[expose] def genStep (g : CFGInstance) (tab : List Bool) : List Bool :=
  let m := g.numNT + 1
  let a := g.alphaSize
  (List.range m).map fun A =>
    tab.getD A false ||
      g.rules.any fun r =>
        (r.1 == A) && r.2.all fun s =>
          if s.1 then decide (s.2 < m) && tab.getD s.2 false
          else decide (s.2 < a)

/-- Bottom-up generating table computed in `g.numNT + 1` iterations. -/
@[expose] def cfgGenTable (g : CFGInstance) : List Bool :=
  (List.range (g.numNT + 1)).foldl (fun tab _ => genStep g tab)
    (List.replicate (g.numNT + 1) false)

/-- Polynomial-time CFG emptiness check (`true` iff `g.language ≠ ∅`). -/
def cfgNonemptyBool (g : CFGInstance) : Bool :=
  (cfgGenTable g).getD (g.initial % (g.numNT + 1)) false

/-- Length of `genStep g tab`. -/
@[simp] theorem length_genStep (g : CFGInstance) (tab : List Bool) :
    (genStep g tab).length = g.numNT + 1 := by
  have _ := g.numNT
  simp [genStep]

/-- Entrywise characterization of `genStep g tab` at index `A < (genStep g tab).length`. -/
theorem getElem_genStep (g : CFGInstance) (tab : List Bool) (A : ℕ)
    (hA : A < (genStep g tab).length) :
    (genStep g tab)[A]'hA =
      (tab.getD A false ||
        g.rules.any fun r =>
          (r.1 == A) && r.2.all fun s =>
            if s.1 then decide (s.2 < g.numNT + 1) && tab.getD s.2 false
            else decide (s.2 < g.alphaSize)) := by
  have _ := g.rules
  simp [genStep]

private theorem genStep_spec (g : CFGInstance) (tab : List Bool) (A : Fin (g.numNT + 1)) :
    (genStep g tab).getD A.val false = true ↔
      tab.getD A.val false = true ∨
      ∃ r ∈ g.toCFG.rules, r.input = A ∧
        ∀ B : Fin (g.numNT + 1), Symbol.nonterminal B ∈ r.output → tab.getD B.val false = true := by
  simp only [genStep]
  rw [List.getD_eq_getElem _ false (by simp [A.isLt]), List.getElem_map, List.getElem_range]
  simp only [Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, List.all_eq_true]
  constructor
  · rintro (h | ⟨r, hr, hA, hall⟩)
    · exact Or.inl h
    · right
      have hsym : ∀ s ∈ r.2,
          (s.1 = true → s.2 < g.numNT + 1) ∧ (s.1 = false → s.2 < g.alphaSize) := by
        intro s hs
        have := hall s hs
        cases hb : s.1
        · simp [hb] at this; simp [this]
        · simp [hb] at this; simp [this.1]
      let decSym : (s : Bool × ℕ) →
          ((s.1 = true → s.2 < g.numNT + 1) ∧ (s.1 = false → s.2 < g.alphaSize)) →
          Symbol (Fin g.alphaSize) (Fin (g.numNT + 1)) := fun s hs =>
        if h1 : s.1 = true then .nonterminal ⟨s.2, hs.1 h1⟩
        else .terminal ⟨s.2, hs.2 (Bool.eq_false_iff.mpr h1)⟩
      let rhs := r.2.pmap decSym hsym
      have henc : rhs.map CFGInstance.encodeSymbol = r.2 := by
        have haux : ∀ (l : List (Bool × ℕ))
            (hl : ∀ s ∈ l, (s.1 = true → s.2 < g.numNT + 1) ∧ (s.1 = false → s.2 < g.alphaSize)),
            (l.pmap decSym hl).map CFGInstance.encodeSymbol = l := by
          intro l
          induction l with
          | nil => intro _; rfl
          | cons s xs ih =>
            intro hl
            simp only [List.pmap, List.map_cons]
            congr 1
            · rcases s with ⟨b, n⟩
              cases b <;> simp [decSym, CFGInstance.encodeSymbol_terminal,
                CFGInstance.encodeSymbol_nonterminal]
            · exact ih fun s' hs' => hl s' (List.mem_cons_of_mem _ hs')
        exact haux r.2 hsym
      have hr' : (A.val, rhs.map CFGInstance.encodeSymbol) ∈ g.rules := by
        rw [henc, ← hA]; exact hr
      refine ⟨⟨A, rhs⟩, g.mem_toCFG_rules_iff.mpr hr', rfl, ?_⟩
      intro B hB
      have hmem : (true, B.val) ∈ r.2 :=
        henc ▸ List.mem_map.mpr ⟨.nonterminal B, hB, CFGInstance.encodeSymbol_nonterminal B⟩
      have hval := hall (true, B.val) hmem
      simp only [ite_true, Bool.and_eq_true] at hval
      exact hval.2
  · rintro (h | ⟨r, hr, rfl, hall⟩)
    · exact Or.inl h
    · right
      refine ⟨(r.input.val, r.output.map CFGInstance.encodeSymbol),
        g.mem_toCFG_rules_iff.mp hr, rfl, fun s hs => ?_⟩
      obtain ⟨sym, hsym, rfl⟩ := List.mem_map.mp hs
      cases sym with
      | terminal t => simp [CFGInstance.encodeSymbol_terminal, t.isLt]
      | nonterminal B =>
        rw [CFGInstance.encodeSymbol_nonterminal]
        simp only [ite_true, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨B.isLt, hall B hsym⟩

/-- `cfgGenTable g` marks exactly the generating nonterminals of `g`. -/
theorem cfgGenTable_getD_iff (g : CFGInstance) (A : Fin (g.numNT + 1)) :
    (cfgGenTable g).getD A.val false = true ↔ g.IsGenerating A := by
  let m := g.numNT + 1
  let iter : ℕ → List Bool := fun k =>
    (List.range k).foldl (fun tab _ => genStep g tab) (List.replicate m false)
  have hiter_succ : ∀ k, iter (k + 1) = genStep g (iter k) := fun k => by
    simp [iter, List.range_succ]
  have hiter_len : ∀ k, (iter k).length = m := fun k => by
    induction k with
    | zero => simp [iter]
    | succ k _ => rw [hiter_succ, length_genStep]
  have hiter_mono : ∀ k (B : Fin m), (iter k).getD B.val false = true →
      (iter (k + 1)).getD B.val false = true := fun k B hB => by
    rw [hiter_succ, genStep_spec]; exact Or.inl hB
  have hiter_sound : ∀ k (B : Fin m), (iter k).getD B.val false = true → GenInd g B := by
    intro k
    induction k with
    | zero =>
      intro B hB
      simp only [iter, List.range_zero, List.foldl_nil] at hB
      rw [List.getD_eq_getElem _ false (by simp [B.isLt])] at hB
      simp at hB
    | succ k ih =>
      intro B hB
      rw [hiter_succ, genStep_spec] at hB
      rcases hB with h1 | ⟨r, hr, rfl, hall⟩
      · exact ih B h1
      · exact GenInd.rule r hr fun C hC => ih C (hall C hC)
  -- Pigeonhole: `iter` stabilizes by step `m` since the marked subset of `Fin m` grows strictly
  -- whenever `iter (k + 1) ≠ iter k`.
  have hstab : ∀ B : Fin m, (iter (m + 1)).getD B.val false = true →
      (iter m).getD B.val false = true := by
    have hcount : ∃ j ≤ m, ∀ B : Fin m, (iter (j + 1)).getD B.val false = true →
        (iter j).getD B.val false = true := by
      by_contra hno
      push Not at hno
      have hcnt : ∀ k, (∀ j < k, ∃ B : Fin m, (iter (j + 1)).getD B.val false = true ∧
            (iter j).getD B.val false = false) →
          k ≤ ((Finset.univ : Finset (Fin m)).filter fun B =>
            (iter k).getD B.val false = true).card := by
        intro k
        induction k with
        | zero => intro _; exact Nat.zero_le _
        | succ k ih =>
          intro hstrict
          have hsub : ((Finset.univ : Finset (Fin m)).filter fun B =>
                (iter k).getD B.val false = true) ⊂
              ((Finset.univ : Finset (Fin m)).filter fun B =>
                (iter (k + 1)).getD B.val false = true) := by
            rw [Finset.ssubset_iff_of_subset]
            · obtain ⟨B, hB1, hB0⟩ := hstrict k (Nat.lt_succ_self k)
              refine ⟨B, ?_, ?_⟩
              · rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, hB1⟩
              · rw [Finset.mem_filter]; intro h; rw [hB0] at h; cases h.2
            · intro B hB; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hB ⊢
              exact hiter_mono k B hB
          have hlt := Finset.card_lt_card hsub
          have hih := ih fun j hj => hstrict j (Nat.lt_succ_of_lt hj)
          omega
      have hall_strict : ∀ j < m + 1, ∃ B : Fin m, (iter (j + 1)).getD B.val false = true ∧
          (iter j).getD B.val false = false := by
        intro j hj
        obtain ⟨B, hB1, hB0⟩ := hno j (by omega)
        exact ⟨B, hB1, Bool.eq_false_iff.mpr hB0⟩
      have hle1 := hcnt (m + 1) hall_strict
      have hle2 : ((Finset.univ : Finset (Fin m)).filter fun B =>
          (iter (m + 1)).getD B.val false = true).card ≤ m := by
        simpa using Finset.card_filter_le (Finset.univ : Finset (Fin m)) _
      omega
    obtain ⟨j, hj, hfix⟩ := hcount
    have hconst : ∀ d (B : Fin m), (iter (j + d)).getD B.val false = (iter j).getD B.val false := by
      intro d
      induction d with
      | zero => intro _; rfl
      | succ d ih =>
        intro B
        have hstep_eq : ∀ C : Fin m,
            (iter (j + d + 1)).getD C.val false = (iter (j + d)).getD C.val false := by
          intro C
          cases hb : (iter (j + d)).getD C.val false with
          | true => exact hiter_mono (j + d) C hb
          | false =>
            cases hb1 : (iter (j + d + 1)).getD C.val false with
            | false => rfl
            | true =>
              exfalso
              rw [hiter_succ, genStep_spec] at hb1
              rcases hb1 with h1 | ⟨r, hr, rfl, hall⟩
              · rw [hb] at h1; cases h1
              · let rin : Fin m := r.input
                have hnext : (iter (j + 1)).getD rin.val false = true := by
                  rw [hiter_succ, genStep_spec]
                  exact Or.inr ⟨r, hr, rfl, fun D hD => by rw [← ih D]; exact hall D hD⟩
                have := hfix rin hnext
                rw [← ih rin, hb] at this; cases this
        exact (hstep_eq B).trans (ih B)
    intro B hB
    have h1 := hconst (m - j) B
    have h2 := hconst (m + 1 - j) B
    rw [show j + (m - j) = m by omega] at h1
    rw [show j + (m + 1 - j) = m + 1 by omega] at h2
    rw [h1, ← h2]; exact hB
  rw [← genInd_iff_isGenerating]
  change (iter m).getD A.val false = true ↔ GenInd g A
  constructor
  · exact hiter_sound m A
  · intro h
    induction h with
    | rule r hr _ ih =>
      apply hstab r.input
      rw [hiter_succ, genStep_spec]
      exact Or.inr ⟨r, hr, rfl, ih⟩

/-- `cfgNonemptyBool g = true ↔ g.language.Nonempty`. -/
theorem cfgNonemptyBool_eq_true_iff (g : CFGInstance) :
    cfgNonemptyBool g = true ↔ g.language.Nonempty := by
  unfold cfgNonemptyBool
  have hinit : g.toCFG.initial = ⟨g.initial % (g.numNT + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩ := rfl
  have := cfgGenTable_getD_iff g g.toCFG.initial
  simpa [hinit, CFGInstance.IsGenerating, Set.Nonempty, CFGInstance.mem_language_iff,
    ContextFreeGrammar.mem_language_iff, ContextFreeGrammar.Generates] using this

/-- Polynomial-time decider for `CFGAlwaysPangram` (`main.tex:482-493`). -/
def cfgAlwaysPangramBool (g : CFGInstance) : Bool :=
  (List.range g.alphaSize).all fun σ => !cfgNonemptyBool (g.dropTerminal σ)

theorem cfgAlwaysPangramBool_eq_true_iff (g : CFGInstance) :
    cfgAlwaysPangramBool g = true ↔ g ∈ CFGAlwaysPangram := by
  rw [cfgAlwaysPangram_iff_dropTerminal_empty]
  simp only [cfgAlwaysPangramBool, List.all_eq_true, List.mem_range, Bool.not_eq_true']
  constructor
  · intro h σ
    rw [Set.eq_empty_iff_forall_notMem]
    intro w hw
    have hne := (cfgNonemptyBool_eq_true_iff (g.dropTerminal σ.val)).mpr ⟨w, hw⟩
    rw [h σ.val σ.isLt] at hne; cases hne
  · intro h σ hσ
    cases hb : cfgNonemptyBool (g.dropTerminal σ) with
    | false => rfl
    | true =>
      obtain ⟨w, hw⟩ := (cfgNonemptyBool_eq_true_iff _).mp hb
      rw [h ⟨σ, hσ⟩] at hw; exact absurd hw id

theorem computableInPolyTime_cfgGenTable :
    ComputableInPolyTime cfgGenTable encCFG encBits := by
  unfold cfgGenTable
  let encRule := encPair encNat (encList (encPair encBool encNat))
  have hstep : ComputableInPolyTime (fun p : CFGInstance × List Bool => genStep p.1 p.2)
      (encPair encCFG encBits) encBits := by
    unfold genStep
    have hm : ComputableInPolyTime (fun p : CFGInstance × List Bool => p.1.numNT + 1)
        (encPair encCFG encBits) encUnary :=
      unary_add' (computableInPolyTime_cfg_numNT.comp (fst _ _)) (const 1)
    refine mapToBitsWithInput (ComputableInPolyTime.range.comp hm) ?_
    let encX := encPair (encPair encCFG encBits) encUnary
    have htab : ComputableInPolyTime (fun x : (CFGInstance × List Bool) × ℕ => x.1.2)
        encX encBits := (fst _ _).snd'
    have hA : ComputableInPolyTime (fun x : (CFGInstance × List Bool) × ℕ => x.2)
        encX encUnary := snd _ _
    have hgetA : ComputableInPolyTime
        (fun x : (CFGInstance × List Bool) × ℕ => x.1.2.getD x.2 false) encX encBool :=
      bitsGetDWithInput htab hA false
    have hany : ComputableInPolyTime
        (fun x : (CFGInstance × List Bool) × ℕ =>
          x.1.1.rules.any fun r =>
            (r.1 == x.2) && r.2.all fun s =>
              if s.1 then decide (s.2 < x.1.1.numNT + 1) && x.1.2.getD s.2 false
              else decide (s.2 < x.1.1.alphaSize)) encX encBool := by
      have hpar : ComputableInPolyTime
          (fun x : (CFGInstance × List Bool) × ℕ =>
            (x.1.1.alphaSize, x.1.1.numNT + 1, x.1.2, x.2))
          encX (encPair encUnary (encPair encUnary (encPair encBits encUnary))) :=
        (computableInPolyTime_cfg_alphaSize.comp (fst _ _).fst').prod
          ((unary_add' (computableInPolyTime_cfg_numNT.comp (fst _ _).fst') (const 1)).prod
            (htab.prod hA))
      let encY := encPair (encPair encUnary (encPair encUnary (encPair encBits encUnary))) encRule
      have hEqA : ComputableInPolyTime
          (fun y : (ℕ × ℕ × List Bool × ℕ) × (ℕ × List (Bool × ℕ)) => y.2.1 == y.1.2.2.2)
          encY encBool :=
        beq (snd _ _).fst' (unary_to_binary.comp (fst _ _).snd'.snd'.snd')
      let encZ := encPair (encPair encUnary (encPair encUnary encBits)) (encPair encBool encNat)
      have h1 : ComputableInPolyTime
          (fun z : (ℕ × ℕ × List Bool) × (Bool × ℕ) =>
            decide (z.2.2 < z.1.2.1) && z.1.2.2.getD z.2.2 false) encZ encBool :=
        bool_and' (binary_lt' (snd _ _).snd' (unary_to_binary.comp (fst _ _).snd'.fst'))
          (listGetD_binary false (fst _ _).snd'.snd' (snd _ _).snd')
      have h2 : ComputableInPolyTime
          (fun z : (ℕ × ℕ × List Bool) × (Bool × ℕ) => decide (z.2.2 < z.1.1)) encZ encBool :=
        binary_lt' (snd _ _).snd' (unary_to_binary.comp (fst _ _).fst')
      have hsym : ComputableInPolyTime
          (fun z : (ℕ × ℕ × List Bool) × (Bool × ℕ) =>
            if z.2.1 then decide (z.2.2 < z.1.2.1) && z.1.2.2.getD z.2.2 false
            else decide (z.2.2 < z.1.1)) encZ encBool :=
        ComputableInPolyTime.ite' (snd _ _).fst' h1 h2
      have hallS : ComputableInPolyTime
          (fun y : (ℕ × ℕ × List Bool × ℕ) × (ℕ × List (Bool × ℕ)) =>
            y.2.2.all fun s =>
              if s.1 then decide (s.2 < y.1.2.1) && y.1.2.2.1.getD s.2 false
              else decide (s.2 < y.1.1)) encY encBool :=
        (allWith hsym
          ((fst _ _).fst'.prod ((fst _ _).snd'.fst'.prod (fst _ _).snd'.snd'.fst'))
          (snd _ _).snd').of_enc_eq fun _ => rfl
      exact (anyWith (bool_and' hEqA hallS) hpar
        (computableInPolyTime_cfg_rules.comp (fst _ _).fst')).of_enc_eq fun _ => rfl
    exact bool_or' hgetA hany
  have hm : ComputableInPolyTime (fun g : CFGInstance => g.numNT + 1) encCFG encUnary :=
    unary_add' computableInPolyTime_cfg_numNT (const 1)
  have hinit : ComputableInPolyTime (fun g : CFGInstance => List.replicate (g.numNT + 1) false)
      encCFG encBits := (bitsReplicate false).comp hm
  have hstep' : ComputableInPolyTime (fun p : (CFGInstance × List Bool) × ℕ => genStep p.1.1 p.1.2)
      (encPair (encPair encCFG encBits) encUnary) encBits := hstep.comp (fst _ _)
  refine foldlWith_of_bounded_growth id' (ComputableInPolyTime.range.comp hm) hinit hstep'
    (growth := fun g => g.numNT + 1) hm.polyBounded ?_
  intro g acc _ _
  simp only [encBits_apply, length_genStep]
  exact Nat.le_add_left _ _

theorem computableInPolyTime_cfgNonemptyBool :
    ComputableInPolyTime cfgNonemptyBool encCFG encBool := by
  unfold cfgNonemptyBool
  have hidx : ComputableInPolyTime (fun g : CFGInstance => g.initial % (g.numNT + 1))
      encCFG encNat :=
    binary_mod.comp
      (computableInPolyTime_cfg_initial.prod
        (unary_to_binary.comp (unary_add' computableInPolyTime_cfg_numNT (const 1))))
  exact listGetD_binary false computableInPolyTime_cfgGenTable hidx

theorem computableInPolyTime_cfg_dropTerminal :
    ComputableInPolyTime (fun p : CFGInstance × ℕ => p.1.dropTerminal p.2)
      (encPair encCFG encUnary) encCFG := by
  unfold CFGInstance.dropTerminal
  let encRule := encPair encNat (encList (encPair encBool encNat))
  have hsym : ComputableInPolyTime
      (fun q : ℕ × (Bool × ℕ) => !(!q.2.1 && q.2.2 == q.1))
      (encPair encUnary (encPair encBool encNat)) encBool :=
    bool_not.comp
      (bool_and' (bool_not.comp (snd _ _).fst')
        (beq (snd _ _).snd' (unary_to_binary.comp (fst _ _))))
  have hall : ComputableInPolyTime
      (fun q : ℕ × (ℕ × List (Bool × ℕ)) =>
        q.2.2.all fun s => !(!s.1 && s.2 == q.1))
      (encPair encUnary encRule) encBool :=
    (allWith hsym (fst _ _) (snd _ _).snd').of_enc_eq fun _ => rfl
  have hrules : ComputableInPolyTime
      (fun p : CFGInstance × ℕ => p.1.rules.filter fun r =>
        r.2.all fun s => !(!s.1 && s.2 == p.2))
      (encPair encCFG encUnary) (encList encRule) :=
    (filterWith hall (snd _ _)
      (computableInPolyTime_cfg_rules.comp (fst _ _))).of_enc_eq fun _ => rfl
  exact computableInPolyTime_cfg_mk
    (computableInPolyTime_cfg_alphaSize.comp (fst _ _))
    (computableInPolyTime_cfg_numNT.comp (fst _ _))
    (computableInPolyTime_cfg_initial.comp (fst _ _)) hrules

/-- `cfgAlwaysPangramBool` is computable in polynomial time. -/
theorem computableInPolyTime_cfgAlwaysPangramBool :
    ComputableInPolyTime cfgAlwaysPangramBool encCFG encBool := by
  unfold cfgAlwaysPangramBool
  exact allWith (bool_not.comp (computableInPolyTime_cfgNonemptyBool.comp
    computableInPolyTime_cfg_dropTerminal)) id'
    (ComputableInPolyTime.range.comp computableInPolyTime_cfg_alphaSize)

/-- **Theorem 7.1 (`main.tex:482-493`)**: `CFGAlwaysPangram ∈ P encCFG`. -/
theorem cfgAlwaysPangram_mem_P :
    CFGAlwaysPangram ∈ P encCFG :=
  ⟨cfgAlwaysPangramBool, computableInPolyTime_cfgAlwaysPangramBool,
    fun g => (cfgAlwaysPangramBool_eq_true_iff g).symm⟩

end Papers.arxiv_1512_08168
