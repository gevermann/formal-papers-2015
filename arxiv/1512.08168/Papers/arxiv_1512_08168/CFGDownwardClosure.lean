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
public import CslibFrontier.Computability.Complexity.Reduction
public import Papers.arxiv_1512_08168.Defs
public import Papers.arxiv_1512_08168.CFGMembership

import CslibFrontier.Computability.Complexity.Classes.NP.Witness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Data.List.Sublists

/-!
# CFG Downward Closure and Theorem 3.6 (`CFG` Pangram ∈ NP)

Formalization of **Theorem 3.6** (`thm:cfg-p-np`, `main.tex:239-248`): polynomial-time
construction of a context-free grammar for the subsequence downward closure `L(g)_↓`
(`CFGInstance.downwardClosure`), reducing `CFGPangram` to `CFGPerfectPangram` and placing
`CFGPangram ∈ NP encCFG`.

## Main definitions

* `CFGInstance.downwardClosure`: replaces each terminal `t` by a fresh nullable nonterminal
  `T_t` with productions `T_t → t | ε`.

## Main results

* `CFGInstance.downwardClosure_language`:
  `(g.downwardClosure).language = downwardClosure g.language`.
* `computableInPolyTime_cfg_downwardClosure`: polynomial-time computability of downward closure.
* `polyTimeReducible_cfgPangram_cfgPerfectPangram`, `cfgPangram_mem_NP`: Theorem 3.6.
-/

public section

namespace Papers.arxiv_1512_08168

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-! ### CFG Downward Closure and Theorem 3.6: Pangram Problem for `CFG` is in `NP` -/

/-- Validity check for a raw CFG symbol `(isNT, idx)` against alphabet size `a` and `m` NTs. -/
def dcValidSymBool (a m : ℕ) : Bool × ℕ → Bool
  | (false, t) => decide (t < a)
  | (true, nt) => decide (nt < m)

private def dcValidRuleBool (a m : ℕ) (r : ℕ × List (Bool × ℕ)) : Bool :=
  decide (r.1 < m) && r.2.all (dcValidSymBool a m)

private theorem dcValidRuleBool_iff_decodeRule {a m : ℕ} {r : ℕ × List (Bool × ℕ)} :
    dcValidRuleBool a (m + 1) r = true ↔ (CFGInstance.decodeRule a m r).isSome := by
  have hrhs : ∀ l : List (Bool × ℕ),
      l.all (dcValidSymBool a (m + 1)) = true ↔ (CFGInstance.decodeRHS a m l).isSome := by
    intro l
    induction l with
    | nil => simp [CFGInstance.decodeRHS_nil]
    | cons s rest ih =>
      simp only [List.all_cons, Bool.and_eq_true, CFGInstance.decodeRHS_cons, ih]
      rcases s with ⟨b, idx⟩
      cases b
      · simp only [dcValidSymBool, CFGInstance.decodeSymbol_false, decide_eq_true_eq]
        split_ifs with h
        · cases CFGInstance.decodeRHS a m rest <;> simp [h]
        · simp [h]
      · simp only [dcValidSymBool, CFGInstance.decodeSymbol_true, decide_eq_true_eq]
        split_ifs with h
        · cases CFGInstance.decodeRHS a m rest <;> simp [h]
        · simp [h]
  simp only [dcValidRuleBool, Bool.and_eq_true, decide_eq_true_eq, CFGInstance.decodeRule_eq, hrhs]
  split_ifs with h
  · cases CFGInstance.decodeRHS a m r.2 <;> simp [h]
  · simp [h]

/-- Polynomial-time downward closure `g_↓` of a `CFGInstance`: add one wrapper nonterminal
`T_t = g.numNT + 1 + t` per terminal `t < g.alphaSize` with rules `T_t → t` and `T_t → ε`, and
replace every terminal `t` in every valid original rule by `T_t`. -/
@[expose] def CFGInstance.downwardClosure (g : CFGInstance) : CFGInstance :=
  let m := g.numNT + 1
  let a := g.alphaSize
  let liftSym : Bool × ℕ → Bool × ℕ := fun s =>
    if s.1 then s
    else if decide (s.2 < a) then (true, m + min a s.2) else s
  let liftedRules := g.rules.flatMap fun r =>
    if decide (r.1 < m) && r.2.all (dcValidSymBool a m) then
      [(r.1, r.2.map liftSym)]
    else []
  let termRules := (List.range a).flatMap fun t =>
    [(m + t, [(false, t)]), (m + t, [])]
  { alphaSize := a
    numNT := g.numNT + a
    initial := g.initial % m
    rules := liftedRules ++ termRules }

private def dcLiftSym (a m : ℕ) :
    Symbol (Fin a) (Fin (m + 1)) → Symbol (Fin a) (Fin (m + a + 1))
  | .terminal t => .nonterminal ⟨m + 1 + t.val, by omega⟩
  | .nonterminal nt => .nonterminal ⟨nt.val, by omega⟩

/-- Coverage relation connecting a sentential form of `g` to a sentential form of
`g.downwardClosure` whose terminals form a subsequence of the original terminals. -/
private inductive DCCovers (a m : ℕ) :
    List (Symbol (Fin a) (Fin (m + 1))) → List (Symbol (Fin a) (Fin (m + a + 1))) → Prop where
  | nil : DCCovers a m [] []
  | nt {α β} (A : Fin (m + 1)) :
      DCCovers a m α β → DCCovers a m (.nonterminal A :: α) (.nonterminal ⟨A.val, by omega⟩ :: β)
  | wrap {α β} (t : Fin a) :
      DCCovers a m α β → DCCovers a m (.terminal t :: α)
        (.nonterminal ⟨m + 1 + t.val, by omega⟩ :: β)
  | keep {α β} (t : Fin a) :
      DCCovers a m α β → DCCovers a m (.terminal t :: α) (.terminal t :: β)
  | drop {α β} (t : Fin a) :
      DCCovers a m α β → DCCovers a m (.terminal t :: α) β

private theorem dcCovers_append {a m : ℕ} {α₁ α₂ β₁ β₂}
    (h1 : DCCovers a m α₁ β₁) (h2 : DCCovers a m α₂ β₂) :
    DCCovers a m (α₁ ++ α₂) (β₁ ++ β₂) := by
  induction h1 with
  | nil => exact h2
  | nt A _ ih => exact .nt A ih
  | wrap t _ ih => exact .wrap t ih
  | keep t _ ih => exact .keep t ih
  | drop t _ ih => exact .drop t ih

private theorem dcCovers_map_lift {a m : ℕ} (α : List (Symbol (Fin a) (Fin (m + 1)))) :
    DCCovers a m α (α.map (dcLiftSym a m)) := by
  induction α with
  | nil => exact .nil
  | cons s rest ih =>
    cases s with
    | terminal t => exact .wrap t ih
    | nonterminal A => exact .nt A ih

private theorem dcCovers_split {a m : ℕ} {α β₁ β₂}
    (h : DCCovers a m α (β₁ ++ β₂)) :
    ∃ α₁ α₂, α = α₁ ++ α₂ ∧ DCCovers a m α₁ β₁ ∧ DCCovers a m α₂ β₂ := by
  induction β₁ generalizing α with
  | nil => exact ⟨[], α, rfl, .nil, h⟩
  | cons b β₁ ih =>
    generalize hβ : b :: β₁ ++ β₂ = β at h
    induction h generalizing b β₁ with
    | nil => cases hβ
    | nt A h' ih' =>
      obtain ⟨rfl, rfl⟩ := List.cons.inj hβ
      obtain ⟨α₁, α₂, rfl, h1, h2⟩ := ih h'
      exact ⟨.nonterminal A :: α₁, α₂, rfl, .nt A h1, h2⟩
    | wrap t h' ih' =>
      obtain ⟨rfl, rfl⟩ := List.cons.inj hβ
      obtain ⟨α₁, α₂, rfl, h1, h2⟩ := ih h'
      exact ⟨.terminal t :: α₁, α₂, rfl, .wrap t h1, h2⟩
    | keep t h' ih' =>
      obtain ⟨rfl, rfl⟩ := List.cons.inj hβ
      obtain ⟨α₁, α₂, rfl, h1, h2⟩ := ih h'
      exact ⟨.terminal t :: α₁, α₂, rfl, .keep t h1, h2⟩
    | drop t h' ih' =>
      obtain ⟨α₁, α₂, rfl, h1, h2⟩ := ih' b β₁ ih hβ
      exact ⟨.terminal t :: α₁, α₂, rfl, .drop t h1, h2⟩

private theorem dcCovers_terminals {a m : ℕ} {α : List (Symbol (Fin a) (Fin (m + 1)))}
    {u : List (Fin a)} (h : DCCovers a m α (u.map .terminal)) :
    ∃ w : List (Fin a), α = w.map .terminal ∧ List.Sublist u w := by
  generalize hu : u.map Symbol.terminal = β at h
  induction h generalizing u with
  | nil =>
    cases u with
    | nil => exact ⟨[], rfl, .slnil⟩
    | cons _ _ => simp at hu
  | nt _ _ _ =>
    cases u <;> simp at hu
  | wrap _ _ _ =>
    cases u <;> simp at hu
  | keep t h' ih =>
    cases u with
    | nil => simp at hu
    | cons c u' =>
      simp only [List.map_cons, List.cons.injEq, Symbol.terminal.injEq] at hu
      obtain ⟨rfl, hu'⟩ := hu
      obtain ⟨w, rfl, hsub⟩ := ih hu'
      exact ⟨c :: w, rfl, .cons_cons c hsub⟩
  | drop t h' ih =>
    obtain ⟨w, rfl, hsub⟩ := ih hu
    exact ⟨t :: w, rfl, .cons t hsub⟩

private theorem dcCovers_singleton_nt {a m : ℕ} {α : List (Symbol (Fin a) (Fin (m + 1)))}
    {B : Fin (m + a + 1)} (h : DCCovers a m α [.nonterminal B]) :
    (∃ (A : Fin (m + 1)) (p q : List (Fin a)),
      A.val = B.val ∧ α = p.map .terminal ++ [.nonterminal A] ++ q.map .terminal) ∨
    (∃ (t : Fin a) (p q : List (Fin a)),
      m + 1 + t.val = B.val ∧ α = p.map .terminal ++ [.terminal t] ++ q.map .terminal) := by
  generalize hβ : [Symbol.nonterminal B] = β at h
  induction h with
  | nil => cases hβ
  | nt A h' _ =>
    obtain ⟨hB, rfl⟩ := List.cons.inj hβ
    have hBv : A.val = B.val := by
      have := Symbol.nonterminal.inj hB
      exact (congrArg Fin.val this).symm
    obtain ⟨q, rfl, _⟩ := dcCovers_terminals (u := []) h'
    exact Or.inl ⟨A, [], q, hBv, by simp⟩
  | wrap t h' _ =>
    obtain ⟨hB, rfl⟩ := List.cons.inj hβ
    have hBv : m + 1 + t.val = B.val := by
      have := Symbol.nonterminal.inj hB
      exact (congrArg Fin.val this).symm
    obtain ⟨q, rfl, _⟩ := dcCovers_terminals (u := []) h'
    exact Or.inr ⟨t, [], q, hBv, by simp⟩
  | keep _ _ _ => cases hβ
  | drop t h' ih =>
    rcases ih hβ with ⟨A, p, q, hAv, rfl⟩ | ⟨t', p, q, htv, rfl⟩
    · exact Or.inl ⟨A, t :: p, q, hAv, by simp⟩
    · exact Or.inr ⟨t', t :: p, q, htv, by simp⟩

/-- `g.downwardClosure` recognizes the exact subsequence downward closure of `g.language`. -/
theorem CFGInstance.downwardClosure_language (g : CFGInstance) :
    g.downwardClosure.language = Papers.arxiv_1512_08168.downwardClosure g.language := by
  have hinit_dc : g.downwardClosure.toCFG.initial =
      ⟨g.initial % (g.numNT + 1), by
        have hlt := Nat.mod_lt g.initial (by omega : 0 < g.numNT + 1)
        simp only [CFGInstance.downwardClosure]
        omega⟩ := by
    rw [CFGInstance.toCFG_initial]
    apply Fin.ext
    simp only [CFGInstance.downwardClosure]
    have hlt := Nat.mod_lt g.initial (by omega : 0 < g.numNT + 1)
    exact Nat.mod_eq_of_lt (by omega)
  have hlifted_mem : ∀ (r : ContextFreeRule (Fin g.alphaSize) (Fin (g.numNT + 1))),
      r ∈ g.toCFG.rules →
      (⟨⟨r.input.val, by simp only [CFGInstance.downwardClosure]; omega⟩,
        r.output.map (dcLiftSym g.alphaSize g.numNT)⟩ :
        ContextFreeRule (Fin g.downwardClosure.alphaSize) g.downwardClosure.toCFG.NT) ∈
          g.downwardClosure.toCFG.rules := by
    intro r hr
    have hrm := (g.mem_toCFG_rules_iff).mp hr
    apply (g.downwardClosure.mem_toCFG_rules_iff).mpr
    simp only [CFGInstance.downwardClosure, List.mem_append]
    left
    simp only [List.mem_flatMap]
    refine ⟨(r.input.val, r.output.map CFGInstance.encodeSymbol), hrm, ?_⟩
    have hval : dcValidRuleBool g.alphaSize (g.numNT + 1)
        (r.input.val, r.output.map CFGInstance.encodeSymbol) = true := by
      rw [dcValidRuleBool_iff_decodeRule, CFGInstance.decodeRule_eq]
      simp [r.input.isLt, CFGInstance.decodeRHS_map_encodeSymbol]
    simp only [dcValidRuleBool, Bool.and_eq_true] at hval
    simp only [hval.1, hval.2, Bool.and_self, ↓reduceIte, List.mem_singleton, Prod.mk.injEq,
      true_and]
    refine (List.map_map ..).trans ((List.map_map ..).symm ▸ List.map_congr_left fun s _ => ?_)
    cases s with
    | terminal t =>
      simp only [Function.comp_apply, CFGInstance.encodeSymbol_terminal,
        CFGInstance.encodeSymbol_nonterminal, dcLiftSym, t.isLt, decide_true, ↓reduceIte,
        Bool.false_eq_true, Nat.min_eq_right (Nat.le_of_lt t.isLt)]
    | nonterminal nt =>
      simp only [Function.comp_apply, CFGInstance.encodeSymbol_nonterminal, dcLiftSym, ↓reduceIte]
  have hterm_keep : ∀ t : Fin g.alphaSize,
      (⟨⟨g.numNT + 1 + t.val, by simp only [CFGInstance.downwardClosure]; omega⟩,
        [.terminal t]⟩ :
        ContextFreeRule (Fin g.downwardClosure.alphaSize) g.downwardClosure.toCFG.NT) ∈
          g.downwardClosure.toCFG.rules := by
    intro t
    apply (g.downwardClosure.mem_toCFG_rules_iff).mpr
    simp only [CFGInstance.downwardClosure, List.mem_append]
    right
    simp only [List.mem_flatMap, List.mem_range]
    refine ⟨t.val, t.isLt, ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq, true_and]
    left
    exact congrArg (fun x => [x]) (CFGInstance.encodeSymbol_terminal t)
  have hterm_drop : ∀ t : Fin g.alphaSize,
      (⟨⟨g.numNT + 1 + t.val, by simp only [CFGInstance.downwardClosure]; omega⟩, []⟩ :
        ContextFreeRule (Fin g.downwardClosure.alphaSize) g.downwardClosure.toCFG.NT) ∈
          g.downwardClosure.toCFG.rules := by
    intro t
    apply (g.downwardClosure.mem_toCFG_rules_iff).mpr
    simp only [CFGInstance.downwardClosure, List.mem_append]
    right
    simp only [List.mem_flatMap, List.mem_range]
    refine ⟨t.val, t.isLt, ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq, true_and]
    right
    rfl
  refine Set.ext fun (u : List (Fin g.alphaSize)) => ?_
  have hu_dc : u ∈ g.downwardClosure.language ↔
      g.downwardClosure.toCFG.Derives [.nonterminal g.downwardClosure.toCFG.initial]
        (u.map .terminal) :=
    CFGInstance.mem_language_iff g.downwardClosure u
  refine hu_dc.trans (Iff.trans ?_ mem_downwardClosure_iff.symm)
  constructor
  · intro hu
    -- Forward invariant along derivation in `g.downwardClosure`: if `DCCovers α β` and
    -- `g_↓.Derives β (u.map .terminal)`, then `∃ w, g.Derives α (w.map .terminal) ∧ Sublist u w`.
    have hstep : ∀ {α β β'}, DCCovers g.alphaSize g.numNT α β →
        g.downwardClosure.toCFG.Produces β β' →
        ∃ α', g.toCFG.Derives α α' ∧ DCCovers g.alphaSize g.numNT α' β' := by
      intro α β β' hcov hprod
      obtain ⟨r, hr, hrw⟩ := hprod
      obtain ⟨p, q, rfl, rfl⟩ := hrw.exists_parts
      obtain ⟨α₁₂, α₃, rfl, h12, h3⟩ := dcCovers_split hcov
      obtain ⟨α₁, α₂, rfl, h1, h2⟩ := dcCovers_split h12
      have hr := (g.downwardClosure.mem_toCFG_rules_iff).mp hr
      simp only [CFGInstance.downwardClosure, List.mem_append, List.mem_flatMap] at hr
      rcases hr with ⟨orig, horig_in, horig_eq⟩ | ⟨t, ht_lt, ht_eq⟩
      · split_ifs at horig_eq with hcond
        · simp only [List.mem_singleton, Prod.mk.injEq] at horig_eq
          obtain ⟨hlhs_eq, hrhs_eq⟩ := horig_eq
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
          have hr_lt : r.input.val < g.numNT + 1 := hlhs_eq ▸ hcond.1
          rcases dcCovers_singleton_nt h2 with
            ⟨A, tp, tq, hAv, rfl⟩ | ⟨t, _, _, htv, _⟩
          · have hA_eq : A.val = orig.1 := hAv.trans hlhs_eq
            have hval : dcValidRuleBool g.alphaSize (g.numNT + 1) orig = true := by
              simp [dcValidRuleBool, hcond.1, hcond.2]
            obtain ⟨origRule, hdec⟩ :=
              Option.isSome_iff_exists.mp (dcValidRuleBool_iff_decodeRule.mp hval)
            rw [CFGInstance.decodeRule_eq] at hdec
            simp only [hcond.1, ↓reduceDIte] at hdec
            cases hrhs : CFGInstance.decodeRHS g.alphaSize g.numNT orig.2 with
            | none => simp [hrhs] at hdec
            | some syms =>
              simp only [hrhs, Option.some.injEq] at hdec
              subst hdec
              have horig2 := CFGInstance.decodeRHS_eq_some_iff.mp hrhs
              have hA_fin : A = ⟨orig.1, hcond.1⟩ := Fin.ext hA_eq
              have hrule_g : (⟨A, syms⟩ :
                  ContextFreeRule (Fin g.alphaSize) (Fin (g.numNT + 1))) ∈ g.toCFG.rules := by
                rw [g.mem_toCFG_rules_iff]
                have hpair : (A.val, syms.map CFGInstance.encodeSymbol) = orig :=
                  Prod.ext hA_eq horig2.symm
                exact hpair ▸ horig_in
              have hrout : r.output = syms.map (dcLiftSym g.alphaSize g.numNT) := by
                have hmap : r.output.map CFGInstance.encodeSymbol =
                    (syms.map (dcLiftSym g.alphaSize g.numNT)).map CFGInstance.encodeSymbol := by
                  refine hrhs_eq.trans (horig2 ▸ (List.map_map ..).trans
                    ((List.map_map ..).symm ▸ List.map_congr_left fun s _ => ?_))
                  cases s with
                  | terminal c =>
                    simp only [Function.comp_apply, CFGInstance.encodeSymbol_terminal,
                      CFGInstance.encodeSymbol_nonterminal, dcLiftSym, c.isLt, decide_true,
                      ↓reduceIte, Bool.false_eq_true, Nat.min_eq_right (Nat.le_of_lt c.isLt)]
                  | nonterminal nt =>
                    simp only [Function.comp_apply, CFGInstance.encodeSymbol_nonterminal,
                      dcLiftSym, ↓reduceIte]
                have hinj : Function.Injective
                    (CFGInstance.encodeSymbol (a := g.alphaSize)
                      (m := g.numNT + g.alphaSize)) := by
                  intro s1 s2 hs
                  cases s1 <;> cases s2
                  · simp only [CFGInstance.encodeSymbol_terminal, Prod.mk.injEq, true_and] at hs
                    exact congrArg Symbol.terminal (Fin.ext hs)
                  · simp only [CFGInstance.encodeSymbol_terminal,
                      CFGInstance.encodeSymbol_nonterminal, Prod.mk.injEq,
                      Bool.false_eq_true, false_and] at hs
                  · simp only [CFGInstance.encodeSymbol_terminal,
                      CFGInstance.encodeSymbol_nonterminal, Prod.mk.injEq,
                      Bool.true_eq_false, false_and] at hs
                  · simp only [CFGInstance.encodeSymbol_nonterminal, Prod.mk.injEq, true_and] at hs
                    exact congrArg Symbol.nonterminal (Fin.ext hs)
                exact (List.map_injective_iff.mpr hinj) hmap
              refine ⟨α₁ ++ (tp.map .terminal ++ syms ++ tq.map .terminal) ++ α₃, ?_, ?_⟩
              · have hrw_g : (⟨A, syms⟩ :
                    ContextFreeRule (Fin g.alphaSize) (Fin (g.numNT + 1))).Rewrites
                    (α₁ ++ (tp.map .terminal ++ [.nonterminal A] ++ tq.map .terminal) ++ α₃)
                    (α₁ ++ (tp.map .terminal ++ syms ++ tq.map .terminal) ++ α₃) := by
                  have h1' : α₁ ++ (tp.map .terminal ++ [.nonterminal A] ++ tq.map .terminal) ++
                      α₃ = (α₁ ++ tp.map .terminal) ++ [.nonterminal A] ++
                      (tq.map .terminal ++ α₃) := by simp [List.append_assoc]
                  have h2' : α₁ ++ (tp.map .terminal ++ syms ++ tq.map .terminal) ++ α₃ =
                      (α₁ ++ tp.map .terminal) ++ syms ++ (tq.map .terminal ++ α₃) := by
                    simp [List.append_assoc]
                  rw [h1', h2']
                  have hrew : ∀ (pref suf : List (Symbol (Fin g.alphaSize) (Fin (g.numNT + 1)))),
                      (⟨A, syms⟩ :
                        ContextFreeRule (Fin g.alphaSize) (Fin (g.numNT + 1))).Rewrites
                        (pref ++ [.nonterminal A] ++ suf) (pref ++ syms ++ suf) := by
                    intro pref suf
                    induction pref with
                    | nil => simpa using ContextFreeRule.Rewrites.head suf
                    | cons x xs ihp =>
                      simpa [List.cons_append] using ContextFreeRule.Rewrites.cons x ihp
                  exact hrew _ _
                exact Relation.ReflTransGen.single ⟨_, hrule_g, hrw_g⟩
              · have hdrop_list : ∀ l : List (Fin g.alphaSize),
                    DCCovers g.alphaSize g.numNT (l.map .terminal) [] := by
                  intro l
                  induction l with
                  | nil => exact .nil
                  | cons c cs ihc => exact .drop c ihc
                have hmid : DCCovers g.alphaSize g.numNT
                    (tp.map .terminal ++ syms ++ tq.map .terminal) r.output := by
                  rw [hrout]
                  have h12 := dcCovers_append (hdrop_list tp) (dcCovers_map_lift syms)
                  have h123 := dcCovers_append h12 (hdrop_list tq)
                  simpa using h123
                exact dcCovers_append (dcCovers_append h1 hmid) h3
          · omega
        · simp at horig_eq
      · simp only [List.mem_range] at ht_lt
        simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at ht_eq
        rcases ht_eq with ⟨hlhs_eq, hrhs_eq⟩ | ⟨hlhs_eq, hrhs_eq⟩
        · rcases dcCovers_singleton_nt h2 with
            ⟨A, _, _, hAv, _⟩ | ⟨t', tp, tq, htv, rfl⟩
          · omega
          · have ht_eq' : t' = ⟨t, ht_lt⟩ := Fin.ext (by dsimp; omega)
            subst ht_eq'
            have hrout : r.output = [.terminal ⟨t, ht_lt⟩] := by
              cases hr' : r.output with
              | nil => rw [hr'] at hrhs_eq; cases hrhs_eq
              | cons s rest =>
                rw [hr'] at hrhs_eq
                obtain ⟨hs_eq, hrest_eq⟩ := List.cons.inj hrhs_eq
                have hrest : rest = [] := List.map_eq_nil_iff.mp hrest_eq
                subst hrest
                cases s with
                | terminal c =>
                  have hs_eq' : (false, c.val) = (false, t) :=
                    (CFGInstance.encodeSymbol_terminal c).symm.trans hs_eq
                  exact congrArg (fun x => [Symbol.terminal x])
                    (Fin.ext (Prod.mk.inj hs_eq').2)
                | nonterminal nt =>
                  have hs_eq' : (true, nt.val) = (false, t) :=
                    (CFGInstance.encodeSymbol_nonterminal nt).symm.trans hs_eq
                  cases hs_eq'
            refine ⟨_, .refl _, dcCovers_append (dcCovers_append h1 ?_) h3⟩
            rw [hrout]
            have hdrop_list : ∀ l : List (Fin g.alphaSize),
                DCCovers g.alphaSize g.numNT (l.map .terminal) [] := by
              intro l; induction l with
              | nil => exact .nil
              | cons c cs ihc => exact .drop c ihc
            have hmid := dcCovers_append (dcCovers_append (hdrop_list tp)
              (.keep ⟨t, ht_lt⟩ .nil)) (hdrop_list tq)
            have hmid' : DCCovers g.alphaSize g.numNT
                (tp.map .terminal ++ [.terminal ⟨t, ht_lt⟩] ++ tq.map .terminal)
                [.terminal ⟨t, ht_lt⟩] := by
              simpa using hmid
            exact hmid'
        · rcases dcCovers_singleton_nt h2 with
            ⟨A, _, _, hAv, _⟩ | ⟨t', tp, tq, htv, rfl⟩
          · omega
          · have hrout : r.output = [] := List.map_eq_nil_iff.mp hrhs_eq
            refine ⟨_, .refl _, dcCovers_append (dcCovers_append h1 ?_) h3⟩
            rw [hrout]
            have hdrop_list : ∀ l : List (Fin g.alphaSize),
                DCCovers g.alphaSize g.numNT (l.map .terminal) [] := by
              intro l; induction l with
              | nil => exact .nil
              | cons c cs ihc => exact .drop c ihc
            have hmid := dcCovers_append (dcCovers_append (hdrop_list tp)
              (.drop t' .nil)) (hdrop_list tq)
            have hmid' : DCCovers g.alphaSize g.numNT
                (tp.map .terminal ++ [.terminal t'] ++ tq.map .terminal) [] := by
              simpa using hmid
            exact hmid'
    have hmain : ∀ {β}, g.downwardClosure.toCFG.Derives β (u.map .terminal) →
        ∀ {α}, DCCovers g.alphaSize g.numNT α β →
        ∃ w : List (Fin g.alphaSize), g.toCFG.Derives α (w.map .terminal) ∧ List.Sublist u w := by
      intro β hd
      induction hd using Relation.ReflTransGen.head_induction_on with
      | refl =>
        intro α hcov
        obtain ⟨w, rfl, hsub⟩ := dcCovers_terminals hcov
        exact ⟨w, .refl _, hsub⟩
      | head hprod _ ih =>
        intro α hcov
        obtain ⟨α', hder, hcov'⟩ := hstep hcov hprod
        obtain ⟨w, hder', hsub⟩ := ih hcov'
        exact ⟨w, hder.trans hder', hsub⟩
    have hcov0 : DCCovers g.alphaSize g.numNT [.nonterminal g.toCFG.initial]
        [.nonterminal g.downwardClosure.toCFG.initial] := by
      rw [hinit_dc]
      exact .nt g.toCFG.initial .nil
    obtain ⟨w, hw, hsub⟩ := hmain hu hcov0
    exact ⟨w, (CFGInstance.mem_language_iff g w).mpr hw, hsub⟩
  · rintro ⟨w, hw, huw⟩
    rw [CFGInstance.mem_language_iff] at hw
    -- Lift derivation `g.toCFG.Derives [.nonterminal init] (w.map .terminal)` to `g_↓`.
    have hlift : ∀ {α₁ α₂}, g.toCFG.Derives α₁ α₂ →
        g.downwardClosure.toCFG.Derives
          (α₁.map (dcLiftSym g.alphaSize g.numNT)) (α₂.map (dcLiftSym g.alphaSize g.numNT)) := by
      intro α₁ α₂ hd
      induction hd using Relation.ReflTransGen.head_induction_on with
      | refl => exact .refl _
      | head hprod _ ih =>
        obtain ⟨r, hr, hrw⟩ := hprod
        obtain ⟨p, q, rfl, rfl⟩ := hrw.exists_parts
        have hrule := hlifted_mem r hr
        have hrew : ∀ (pref suf :
              List (Symbol (Fin g.alphaSize) (Fin (g.numNT + g.alphaSize + 1)))),
            (⟨⟨r.input.val, by omega⟩, r.output.map (dcLiftSym g.alphaSize g.numNT)⟩ :
              ContextFreeRule (Fin g.alphaSize) (Fin (g.numNT + g.alphaSize + 1))).Rewrites
              (pref ++ [.nonterminal ⟨r.input.val, by omega⟩] ++ suf)
              (pref ++ r.output.map (dcLiftSym g.alphaSize g.numNT) ++ suf) := by
          intro pref suf
          induction pref with
          | nil => simpa using ContextFreeRule.Rewrites.head suf
          | cons x xs ihp => simpa [List.cons_append] using ContextFreeRule.Rewrites.cons x ihp
        have hstep1 : g.downwardClosure.toCFG.Produces
            ((p ++ [Symbol.nonterminal r.input] ++ q).map (dcLiftSym g.alphaSize g.numNT))
            ((p ++ r.output ++ q).map (dcLiftSym g.alphaSize g.numNT)) := by
          let p' : List (Symbol (Fin g.alphaSize) (Fin (g.numNT + 1))) := p
          let q' : List (Symbol (Fin g.alphaSize) (Fin (g.numNT + 1))) := q
          let ro' : List (Symbol (Fin g.alphaSize) (Fin (g.numNT + 1))) := r.output
          let ri' : Fin (g.numNT + 1) := r.input
          have hm1 : (p' ++ [Symbol.nonterminal ri'] ++ q').map (dcLiftSym g.alphaSize g.numNT) =
              p'.map (dcLiftSym g.alphaSize g.numNT) ++
                [.nonterminal ⟨ri'.val, by omega⟩] ++
                q'.map (dcLiftSym g.alphaSize g.numNT) := by
            rw [List.map_append, List.map_append, List.map_singleton, dcLiftSym]
          have hm2 : (p' ++ ro' ++ q').map (dcLiftSym g.alphaSize g.numNT) =
              p'.map (dcLiftSym g.alphaSize g.numNT) ++
                ro'.map (dcLiftSym g.alphaSize g.numNT) ++
                q'.map (dcLiftSym g.alphaSize g.numNT) := by
            rw [List.map_append, List.map_append]
          exact ⟨_, hrule, hm1.symm ▸ hm2.symm ▸ hrew _ _⟩
        exact Relation.ReflTransGen.head hstep1 ih
    have hsub_der : ∀ {u w : List (Fin g.alphaSize)}, List.Sublist u w →
        g.downwardClosure.toCFG.Derives
          ((w.map Symbol.terminal).map (dcLiftSym g.alphaSize g.numNT)) (u.map .terminal) := by
      intro u w hsub
      induction hsub with
      | slnil => exact .refl _
      | cons a _ ih =>
        have h1 : g.downwardClosure.toCFG.Derives
            [.nonterminal ⟨g.numNT + 1 + a.val, by simp only [CFGInstance.downwardClosure]; omega⟩]
            [] :=
          Relation.ReflTransGen.single ⟨_, hterm_drop a, ContextFreeRule.Rewrites.input_output⟩
        exact (h1.append_right _).trans (ih.append_left [])
      | cons_cons a _ ih =>
        have h1 : g.downwardClosure.toCFG.Derives
            [.nonterminal ⟨g.numNT + 1 + a.val, by simp only [CFGInstance.downwardClosure]; omega⟩]
            [.terminal a] :=
          Relation.ReflTransGen.single ⟨_, hterm_keep a, ContextFreeRule.Rewrites.input_output⟩
        exact (h1.append_right _).trans (ih.append_left [.terminal a])
    have h1 := hlift hw
    have h2 := hsub_der huw
    have hinit_eq : ([Symbol.nonterminal g.toCFG.initial].map (dcLiftSym g.alphaSize g.numNT) :
        List (Symbol (Fin g.downwardClosure.alphaSize) g.downwardClosure.toCFG.NT)) =
        [Symbol.nonterminal g.downwardClosure.toCFG.initial] :=
      congrArg (fun x => [Symbol.nonterminal x]) (Fin.ext (by
        have h := congrArg Fin.val hinit_dc
        simpa [CFGInstance.toCFG_initial] using h.symm))
    exact (hinit_eq ▸ h1).trans h2

private theorem computableInPolyTime_dcValidSymBool :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × (Bool × ℕ) => dcValidSymBool p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) (encPair encBool encNat)) encBool := by
  have h1 : ComputableInPolyTime (fun p : (ℕ × ℕ) × (Bool × ℕ) => p.2.1)
      (encPair (encPair encUnary encUnary) (encPair encBool encNat)) encBool := (snd _ _).fst'
  have ha : ComputableInPolyTime (fun p : (ℕ × ℕ) × (Bool × ℕ) => p.1.1)
      (encPair (encPair encUnary encUnary) (encPair encBool encNat)) encNat :=
    unary_to_binary.comp (fst _ _).fst'
  have hm : ComputableInPolyTime (fun p : (ℕ × ℕ) × (Bool × ℕ) => p.1.2)
      (encPair (encPair encUnary encUnary) (encPair encBool encNat)) encNat :=
    unary_to_binary.comp (fst _ _).snd'
  have hidx : ComputableInPolyTime (fun p : (ℕ × ℕ) × (Bool × ℕ) => p.2.2)
      (encPair (encPair encUnary encUnary) (encPair encBool encNat)) encNat := (snd _ _).snd'
  have hite := ComputableInPolyTime.ite' h1 (binary_lt' hidx hm) (binary_lt' hidx ha)
  exact hite.of_enc_eq fun p => by
    rcases p with ⟨⟨a, m⟩, ⟨b, idx⟩⟩
    cases b <;> rfl

private theorem computableInPolyTime_dcValidRuleBool :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ) × (ℕ × List (Bool × ℕ)) => dcValidRuleBool p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary)
        (encPair encNat (encList (encPair encBool encNat)))) encBool := by
  unfold dcValidRuleBool
  exact bool_and'
    (binary_lt' (snd _ _).fst' (unary_to_binary.comp (fst _ _).snd'))
    (allWith computableInPolyTime_dcValidSymBool (fst _ _) (snd _ _).snd')

/-- `CFGInstance.downwardClosure` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_cfg_downwardClosure :
    ComputableInPolyTime CFGInstance.downwardClosure encCFG encCFG := by
  unfold CFGInstance.downwardClosure
  have ha : ComputableInPolyTime CFGInstance.alphaSize encCFG encUnary := by fun_prop
  have hm : ComputableInPolyTime (fun g : CFGInstance => g.numNT + 1) encCFG encUnary :=
    unary_add' computableInPolyTime_cfg_numNT (const 1)
  have hnumNT : ComputableInPolyTime (fun g : CFGInstance => g.numNT + g.alphaSize)
      encCFG encUnary := unary_add' computableInPolyTime_cfg_numNT ha
  have hinit : ComputableInPolyTime (fun g : CFGInstance => g.initial % (g.numNT + 1))
      encCFG encNat :=
    binary_mod.comp (pairEnc computableInPolyTime_cfg_initial (unary_to_binary.comp hm))
  let encSym := encPair encBool encNat
  let encRule := encPair encNat (encList encSym)
  have hlifted : ComputableInPolyTime (fun g : CFGInstance =>
      g.rules.flatMap fun r =>
        if decide (r.1 < g.numNT + 1) && r.2.all (dcValidSymBool g.alphaSize (g.numNT + 1)) then
          [(r.1, r.2.map fun s =>
            if s.1 then s
            else if decide (s.2 < g.alphaSize) then
              (true, g.numNT + 1 + min g.alphaSize s.2) else s)]
        else []) encCFG (encList encRule) := by
    have hcond : ComputableInPolyTime
        (fun p : (ℕ × ℕ) × (ℕ × List (Bool × ℕ)) =>
          decide (p.2.1 < p.1.2) && p.2.2.all (dcValidSymBool p.1.1 p.1.2))
        (encPair (encPair encUnary encUnary) encRule) encBool :=
      computableInPolyTime_dcValidRuleBool
    have hliftSym : ComputableInPolyTime
        (fun q : (ℕ × ℕ) × (Bool × ℕ) =>
          if q.2.1 then q.2
          else if decide (q.2.2 < q.1.1) then (true, q.1.2 + min q.1.1 q.2.2) else q.2)
        (encPair (encPair encUnary encUnary) encSym) encSym :=
      ComputableInPolyTime.ite' (snd _ _).fst' (snd _ _)
        (ComputableInPolyTime.ite'
          (binary_lt' (snd _ _).snd' (unary_to_binary.comp (fst _ _).fst'))
          (pairEnc (const true)
            (unary_to_binary.comp
              (unary_add' (fst _ _).snd' (binary_min_unary' (fst _ _).fst' (snd _ _).snd'))))
          (snd _ _))
    have hmap : ComputableInPolyTime
        (fun p : (ℕ × ℕ) × (ℕ × List (Bool × ℕ)) =>
          [(p.2.1, p.2.2.map fun s =>
            if s.1 then s
            else if decide (s.2 < p.1.1) then (true, p.1.2 + min p.1.1 s.2) else s)])
        (encPair (encPair encUnary encUnary) encRule) (encList encRule) :=
      (pairEnc (snd _ _).fst' (mapWith hliftSym (fst _ _) (snd _ _).snd')).cons' (const [])
    exact flatMapWith (ComputableInPolyTime.ite' hcond hmap (const []))
      (pairEnc ha hm) computableInPolyTime_cfg_rules
  have htermRules : ComputableInPolyTime (fun g : CFGInstance =>
      (List.range g.alphaSize).flatMap fun t =>
        [(g.numNT + 1 + t, [(false, t)]), (g.numNT + 1 + t, [])])
      encCFG (encList encRule) := by
    have hlhs : ComputableInPolyTime (fun p : ℕ × ℕ => p.1 + p.2)
        (encPair encUnary encUnary) encNat := unary_to_binary.comp unary_add
    have ht : ComputableInPolyTime (fun p : ℕ × ℕ => p.2)
        (encPair encUnary encUnary) encNat := unary_to_binary.comp (snd _ _)
    have hr1 : ComputableInPolyTime (fun p : ℕ × ℕ => (p.1 + p.2, [(false, p.2)]))
        (encPair encUnary encUnary) encRule :=
      pairEnc hlhs ((pairEnc (const false) ht).cons' (const []))
    have hr2 : ComputableInPolyTime (fun p : ℕ × ℕ => (p.1 + p.2, ([] : List (Bool × ℕ))))
        (encPair encUnary encUnary) encRule := pairEnc hlhs (const [])
    exact flatMapWith (hr1.cons' (hr2.cons' (const []))) hm
      (ComputableInPolyTime.range.comp ha)
  exact computableInPolyTime_cfg_mk ha hnumNT hinit (hlifted.listAppend' htermRules)

/-- `CFGPangram` polynomial-time reduces to `CFGPerfectPangram` via `CFGInstance.downwardClosure`
(`main.tex:243-247`). -/
theorem polyTimeReducible_cfgPangram_cfgPerfectPangram :
    PolyTimeReducible encCFG encCFG CFGPangram CFGPerfectPangram := by
  refine ⟨CFGInstance.downwardClosure, computableInPolyTime_cfg_downwardClosure, fun g => ?_⟩
  rw [mem_cfgPangram_iff, mem_cfgPerfectPangram_iff]
  change (g.language ∩ pangramLanguage (Fin g.alphaSize)).Nonempty ↔
    ((g.downwardClosure.language : Set (List (Fin g.alphaSize))) ∩
      perfectPangramLanguage (Fin g.alphaSize)).Nonempty
  have hlang : (g.downwardClosure.language : Set (List (Fin g.alphaSize))) =
      downwardClosure g.language := g.downwardClosure_language
  rw [hlang]
  exact (downwardClosure_inter_perfectPangram_nonempty_iff g.language).symm

/-- **Theorem 3.6 (`thm:cfg-p-np`, `main.tex:239-248`)**: the pangram problem for `CFG` is in
`NP`. -/
theorem cfgPangram_mem_NP :
    CFGPangram ∈ NP encCFG :=
  PolyTimeReducible.mem_NP polyTimeReducible_cfgPangram_cfgPerfectPangram cfgPerfectPangram_mem_NP

end Papers.arxiv_1512_08168
