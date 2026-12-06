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
public import Papers.arxiv_1512_08168.AlwaysPangram
public import CslibFrontier.Computability.WordRAM.Time

import Mathlib.Data.List.GetD

/-!
# `O(|g|)`-Word CSR Incidence Encoding for Context-Free Grammars (Section 7)

Compressed sparse row (CSR) incidence encoding `encodeCFGWordRAM` of a `CFGInstance` used by the
`O(|Σ| · |g|)` Word-RAM algorithms for **Theorem 7.1** (`main.tex:482-493`) and **Corollary 7.2**
(`main.tex:495-506`) in `CFGAlwaysWordRAM.lean`.

## Main definitions

* `cfgSize`: textbook grammar size `|Σ| + |N| + |R| + ∑ |rhs|`.
* `cfgValidRules`: in-range rules of a `CFGInstance`.
* `encodeCFGWordRAM`: `O(|g|)`-word CSR incidence encoding storing `lhs`, `ntCnt`, `termCnt`,
  `occ[A]`, `termOcc[σ]`, `lhsRules[A]`, and `rhsNTs[r]`.
* `CFGMemLayout`: memory layout invariant for `encodeCFGWordRAM g`.

## Main results

* `length_encodeCFGWordRAM_le`: `|encodeCFGWordRAM g| ≤ 6 · cfgSize g + 10`.
* `fits_cfgWordBound_of_logWidth`, `inputFits_encodeCFGWordRAM`: logarithmic word-width fit
  certificates.
* `cfgMemLayout_init`: `Data.init (encodeCFGWordRAM g)` satisfies `CFGMemLayout g`.
* `cfgValidRule_toCFG_iff`: correspondence between `cfgValidRules g` and `g.toCFG.rules`.
-/

public section

namespace Papers.arxiv_1512_08168

open Cslib.WordRAM

/-! ### Grammar Size & CSR Incidence Encoding (`O(|g|)` Words) -/

/-- Textbook size `|Σ| + |N| + |R| + ∑_{r ∈ R} |rhs(r)|` of a `CFGInstance`
(`main.tex:95-96, 483-484`). Always positive since `g.numNT + 1 ≥ 1`. -/
@[expose] def cfgSize (g : CFGInstance) : ℕ :=
  g.alphaSize + (g.numNT + 1) + g.rules.length + (g.rules.map fun r => r.2.length).sum

/-- Valid rules of `g` (whose LHS is `< g.numNT + 1` and all RHS symbols are in range). -/
def cfgValidRules (g : CFGInstance) : List (ℕ × List (Bool × ℕ)) :=
  let a := g.alphaSize
  let m := g.numNT + 1
  g.rules.filter fun r =>
    decide (r.1 < m) && r.2.all fun s => if s.1 then decide (s.2 < m) else decide (s.2 < a)

/-- RHS nonterminal occurrences (with multiplicity) of a rule `r`. -/
def ruleRHSNTs (r : ℕ × List (Bool × ℕ)) : List ℕ :=
  (r.2.filter Prod.fst).map Prod.snd

/-- RHS terminal occurrences (with multiplicity) of a rule `r`. -/
def ruleRHSTerms (r : ℕ × List (Bool × ℕ)) : List ℕ :=
  (r.2.filter fun s => !s.1).map Prod.snd

/-- Rule indices in which nonterminal `A` occurs on the RHS (with multiplicity). -/
def cfgNTOccList (g : CFGInstance) (A : ℕ) : List ℕ :=
  let vr := cfgValidRules g
  (List.range vr.length).flatMap fun rIdx =>
    (ruleRHSNTs (vr.getD rIdx (0, []))).flatMap fun B => if B == A then [rIdx] else []

/-- Rule indices in which terminal `σ` occurs on the RHS (with multiplicity). -/
def cfgTermOccList (g : CFGInstance) (σ : ℕ) : List ℕ :=
  let vr := cfgValidRules g
  (List.range vr.length).flatMap fun rIdx =>
    (ruleRHSTerms (vr.getD rIdx (0, []))).flatMap fun t => if t == σ then [rIdx] else []

/-- Rule indices with LHS equal to `A`. -/
def cfgLHSRulesList (g : CFGInstance) (A : ℕ) : List ℕ :=
  let vr := cfgValidRules g
  (List.range vr.length).filter fun rIdx => (vr.getD rIdx (0, [])).1 == A

/-- Prefix sums `[0, f 0, f 0 + f 1, ..., ∑_{i < n} f i]`. -/
def cfgPrefixSums (f : ℕ → ℕ) (n : ℕ) : List ℕ :=
  (List.range (n + 1)).map fun k => ((List.range k).map f).sum

/-- Total nonterminal occurrences across all valid rules of `g`. -/
def cfgTotalNTOcc (g : CFGInstance) : ℕ :=
  ((cfgValidRules g).map fun r => (ruleRHSNTs r).length).sum

/-- Total terminal occurrences across all valid rules of `g`. -/
def cfgTotalTermOcc (g : CFGInstance) : ℕ :=
  ((cfgValidRules g).map fun r => (ruleRHSTerms r).length).sum

/-- `O(|g|)`-word CSR incidence encoding of a `CFGInstance` for linear-time Word-RAM traversal:
header `[a, m, init, R, S_nt, S_t]` followed by `lhs`, `ntCnt`, `termCnt`, `occOff`, `occRules`,
`termOccOff`, `termOccRules`, `lhsOff`, `lhsRules`, `rhsOff`, `rhsNTs`. -/
def encodeCFGWordRAM (g : CFGInstance) : List ℕ :=
  let a := g.alphaSize
  let m := g.numNT + 1
  let init := g.initial % m
  let vr := cfgValidRules g
  let R := vr.length
  let sNT := cfgTotalNTOcc g
  let sT := cfgTotalTermOcc g
  let lhsArr := vr.map Prod.fst
  let ntCntArr := vr.map fun r => (ruleRHSNTs r).length
  let termCntArr := vr.map fun r => (ruleRHSTerms r).length
  let occOff := cfgPrefixSums (fun A => (cfgNTOccList g A).length) m
  let occRules := (List.range m).flatMap (cfgNTOccList g)
  let termOccOff := cfgPrefixSums (fun σ => (cfgTermOccList g σ).length) a
  let termOccRules := (List.range a).flatMap (cfgTermOccList g)
  let lhsOff := cfgPrefixSums (fun A => (cfgLHSRulesList g A).length) m
  let lhsRules := (List.range m).flatMap (cfgLHSRulesList g)
  let rhsOff := cfgPrefixSums (fun rIdx => (ruleRHSNTs (vr.getD rIdx (0, []))).length) R
  let rhsNTs := (List.range R).flatMap fun rIdx => ruleRHSNTs (vr.getD rIdx (0, []))
  a :: m :: init :: R :: sNT :: sT ::
    (lhsArr ++ ntCntArr ++ termCntArr ++
     occOff ++ occRules ++ termOccOff ++ termOccRules ++
     lhsOff ++ lhsRules ++ rhsOff ++ rhsNTs)

/-- Word bound `16 * (cfgSize g + 1)` covering the CSR input and all scratch arrays. -/
@[expose] def cfgWordBound (g : CFGInstance) : ℕ :=
  16 * (cfgSize g + 1)

/-! ### CSR Base Addresses -/

/-- Base address of the LHS nonterminal array in `encodeCFGWordRAM`. -/
@[expose] def cfgLhsB (_ : CFGInstance) : ℕ := 7
/-- Base address of the RHS nonterminal-count array in `encodeCFGWordRAM`. -/
@[expose] def cfgNtCntB (g : CFGInstance) : ℕ := 7 + (cfgValidRules g).length
/-- Base address of the RHS terminal-count array in `encodeCFGWordRAM`. -/
@[expose] def cfgTermCntB (g : CFGInstance) : ℕ := 7 + 2 * (cfgValidRules g).length
/-- Base address of the RHS nonterminal-occurrence CSR offsets in `encodeCFGWordRAM`. -/
@[expose] def cfgOccOffB (g : CFGInstance) : ℕ := 7 + 3 * (cfgValidRules g).length
/-- Base address of the RHS nonterminal-occurrence CSR rule-index array. -/
@[expose] def cfgOccRuleB (g : CFGInstance) : ℕ :=
  7 + 3 * (cfgValidRules g).length + (g.numNT + 1) + 1
/-- Base address of the RHS terminal-occurrence CSR offsets in `encodeCFGWordRAM`. -/
@[expose] def cfgTermOffB (g : CFGInstance) : ℕ :=
  7 + 3 * (cfgValidRules g).length + (g.numNT + 1) + 1 + cfgTotalNTOcc g
/-- Base address of the RHS terminal-occurrence CSR rule-index array. -/
@[expose] def cfgTermRuleB (g : CFGInstance) : ℕ :=
  7 + 3 * (cfgValidRules g).length + (g.numNT + 1) + 1 + cfgTotalNTOcc g + g.alphaSize + 1
/-- Base address of the LHS-rule CSR offsets in `encodeCFGWordRAM`. -/
@[expose] def cfgLhsOffB (g : CFGInstance) : ℕ :=
  7 + 3 * (cfgValidRules g).length + (g.numNT + 1) + 1 +
    cfgTotalNTOcc g + g.alphaSize + 1 + cfgTotalTermOcc g
/-- Base address of the LHS-rule CSR rule-index array in `encodeCFGWordRAM`. -/
@[expose] def cfgLhsRuleB (g : CFGInstance) : ℕ :=
  7 + 3 * (cfgValidRules g).length + 2 * (g.numNT + 1) + 2 +
    cfgTotalNTOcc g + g.alphaSize + 1 + cfgTotalTermOcc g
/-- Base address of the RHS nonterminal-list CSR offsets in `encodeCFGWordRAM`. -/
@[expose] def cfgRhsOffB (g : CFGInstance) : ℕ :=
  7 + 4 * (cfgValidRules g).length + 2 * (g.numNT + 1) + 2 +
    cfgTotalNTOcc g + g.alphaSize + 1 + cfgTotalTermOcc g
/-- Base address of the RHS nonterminal-list CSR payload array in `encodeCFGWordRAM`. -/
@[expose] def cfgRhsNTB (g : CFGInstance) : ℕ :=
  7 + 5 * (cfgValidRules g).length + 2 * (g.numNT + 1) + 3 +
    cfgTotalNTOcc g + g.alphaSize + 1 + cfgTotalTermOcc g
/-- Start address of scratch workspace strictly above the encoded CFG input. -/
@[expose] def cfgWorkBase (g : CFGInstance) : ℕ := (encodeCFGWordRAM g).length + 1

/-! ### Semantic Size & CSR Base-Address Layout API -/

theorem cfgSize_eq_sum (g : CFGInstance) :
    cfgSize g =
      g.alphaSize + (g.numNT + 1) + g.rules.length + (g.rules.map fun r => r.2.length).sum := rfl

theorem cfgWordBound_eq_mul (g : CFGInstance) :
    cfgWordBound g = 16 * (cfgSize g + 1) := rfl

theorem cfgWorkBase_eq_succ (g : CFGInstance) :
    cfgWorkBase g = (encodeCFGWordRAM g).length + 1 := rfl

theorem cfgLhsB_eq_seven (g : CFGInstance) : cfgLhsB g = 7 := rfl

theorem cfgNtCntB_eq_add (g : CFGInstance) :
    cfgNtCntB g = 7 + (cfgValidRules g).length := rfl

theorem cfgTermCntB_eq_add (g : CFGInstance) :
    cfgTermCntB g = 7 + 2 * (cfgValidRules g).length := rfl

theorem cfgOccOffB_eq_add (g : CFGInstance) :
    cfgOccOffB g = 7 + 3 * (cfgValidRules g).length := rfl

theorem cfgOccRuleB_eq_add (g : CFGInstance) :
    cfgOccRuleB g = 7 + 3 * (cfgValidRules g).length + (g.numNT + 1) + 1 := rfl

theorem cfgTermOffB_eq_add (g : CFGInstance) :
    cfgTermOffB g =
      7 + 3 * (cfgValidRules g).length + (g.numNT + 1) + 1 + cfgTotalNTOcc g := rfl

theorem cfgTermRuleB_eq_add (g : CFGInstance) :
    cfgTermRuleB g =
      7 + 3 * (cfgValidRules g).length + (g.numNT + 1) + 1 +
        cfgTotalNTOcc g + g.alphaSize + 1 := rfl

theorem cfgLhsOffB_eq_add (g : CFGInstance) :
    cfgLhsOffB g =
      7 + 3 * (cfgValidRules g).length + (g.numNT + 1) + 1 +
        cfgTotalNTOcc g + g.alphaSize + 1 + cfgTotalTermOcc g := rfl

theorem cfgLhsRuleB_eq_add (g : CFGInstance) :
    cfgLhsRuleB g =
      7 + 3 * (cfgValidRules g).length + 2 * (g.numNT + 1) + 2 +
        cfgTotalNTOcc g + g.alphaSize + 1 + cfgTotalTermOcc g := rfl

theorem cfgRhsOffB_eq_add (g : CFGInstance) :
    cfgRhsOffB g =
      7 + 4 * (cfgValidRules g).length + 2 * (g.numNT + 1) + 2 +
        cfgTotalNTOcc g + g.alphaSize + 1 + cfgTotalTermOcc g := rfl

theorem cfgRhsNTB_eq_add (g : CFGInstance) :
    cfgRhsNTB g =
      7 + 5 * (cfgValidRules g).length + 2 * (g.numNT + 1) + 3 +
        cfgTotalNTOcc g + g.alphaSize + 1 + cfgTotalTermOcc g := rfl

/-! ### Size & Counting Bounds for `encodeCFGWordRAM` -/

private theorem sum_map_add {α : Type*} (l : List α) (f g : α → ℕ) :
    (l.map fun x => f x + g x).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; omega

theorem length_cfgValidRules_le (g : CFGInstance) :
    (cfgValidRules g).length ≤ g.rules.length :=
  List.length_filter_le _ g.rules

theorem ruleRHS_split_len (r : ℕ × List (Bool × ℕ)) :
    (ruleRHSNTs r).length + (ruleRHSTerms r).length = r.2.length := by
  simp only [ruleRHSNTs, ruleRHSTerms, List.length_map]
  induction r.2 with
  | nil => simp
  | cons s xs ih =>
    cases hb : s.1 <;>
      simp only [List.filter_cons, hb, Bool.not_false, Bool.not_true, Bool.false_eq_true,
        ↓reduceIte, List.length_cons] <;> omega

theorem cfgTotalOcc_le (g : CFGInstance) :
    cfgTotalNTOcc g + cfgTotalTermOcc g ≤ (g.rules.map fun r => r.2.length).sum := by
  have h1 : cfgTotalNTOcc g + cfgTotalTermOcc g =
      ((cfgValidRules g).map fun r => r.2.length).sum := by
    simp only [cfgTotalNTOcc, cfgTotalTermOcc]
    induction cfgValidRules g with
    | nil => simp
    | cons r rs ih =>
      simp only [List.map_cons, List.sum_cons]
      have := ruleRHS_split_len r
      omega
  rw [h1]
  have hfilt : ∀ (p : ℕ × List (Bool × ℕ) → Bool) (rs : List (ℕ × List (Bool × ℕ))),
      ((rs.filter p).map fun r => r.2.length).sum ≤ (rs.map fun r => r.2.length).sum := by
    intro p rs
    induction rs with
    | nil => simp
    | cons r rs ih =>
      simp only [List.filter_cons, List.map_cons, List.sum_cons]
      split_ifs
      · simp only [List.map_cons, List.sum_cons]; omega
      · omega
  exact hfilt _ g.rules

private theorem sum_range_beq_singleton (m : ℕ) (l : List ℕ) (hlt : ∀ x ∈ l, x < m) :
    ((List.range m).map fun A => (l.flatMap fun x => if x == A then [0] else []).length).sum =
      l.length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have hx : x < m := hlt x List.mem_cons_self
    have hxs : ∀ y ∈ xs, y < m := fun y hy => hlt y (List.mem_cons_of_mem _ hy)
    have hsplit : ((List.range m).map fun A =>
          ((x :: xs).flatMap fun B => if B == A then [0] else []).length).sum =
        ((List.range m).map fun A => (if x == A then [0] else []).length).sum +
        ((List.range m).map fun A =>
          (xs.flatMap fun B => if B == A then [0] else []).length).sum := by
      rw [← sum_map_add]
      congr 1; apply List.map_congr_left; intro A _
      simp [List.flatMap_cons]
    have hone : ((List.range m).map fun A => (if x == A then [0] else []).length).sum = 1 := by
      have haux : ∀ n, x < n →
          ((List.range n).map fun A => (if x == A then [0] else []).length).sum = 1 := by
        intro n
        induction n with
        | zero => intro h; omega
        | succ n ihn =>
          intro hxn
          rw [List.range_succ, List.map_append, List.sum_append]
          by_cases hxeq : x = n
          · subst hxeq
            have h0 : ((List.range x).map fun A =>
                (if x == A then [0] else []).length).sum = 0 := by
              apply List.sum_eq_zero
              intro v hv
              obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hv
              have hne : (x == A) = false := beq_false_of_ne (by simp at hA; omega)
              simp [hne]
            rw [h0]; simp
          · rw [ihn (by omega)]
            simp [hxeq]
      exact haux m hx
    rw [hsplit, hone, ih hxs, List.length_cons]; omega

theorem cfgValidRules_lhs_lt (g : CFGInstance) {r : ℕ × List (Bool × ℕ)}
    (hr : r ∈ cfgValidRules g) : r.1 < g.numNT + 1 := by
  have _ := g.numNT
  simp only [cfgValidRules, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at hr
  exact hr.2.1

theorem cfgValidRules_rhsNT_lt (g : CFGInstance) {r : ℕ × List (Bool × ℕ)}
    (hr : r ∈ cfgValidRules g) {B : ℕ} (hB : B ∈ ruleRHSNTs r) : B < g.numNT + 1 := by
  simp only [cfgValidRules, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true] at hr
  simp only [ruleRHSNTs, List.mem_map, List.mem_filter] at hB
  obtain ⟨s, ⟨hs, hs1⟩, rfl⟩ := hB
  have h := hr.2.2 s hs
  rw [hs1] at h
  simp only [ite_true, decide_eq_true_eq] at h
  exact h

theorem cfgValidRules_rhsTerm_lt (g : CFGInstance) {r : ℕ × List (Bool × ℕ)}
    (hr : r ∈ cfgValidRules g) {t : ℕ} (ht : t ∈ ruleRHSTerms r) : t < g.alphaSize := by
  simp only [cfgValidRules, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true] at hr
  simp only [ruleRHSTerms, List.mem_map, List.mem_filter, Bool.not_eq_true'] at ht
  obtain ⟨s, ⟨hs, hs1⟩, rfl⟩ := ht
  have h := hr.2.2 s hs
  rw [hs1] at h
  simp only [Bool.false_eq_true, ite_false, decide_eq_true_eq] at h
  exact h

theorem sum_length_cfgNTOccList (g : CFGInstance) :
    ((List.range (g.numNT + 1)).map fun A => (cfgNTOccList g A).length).sum = cfgTotalNTOcc g := by
  set m := g.numNT + 1
  set vr := cfgValidRules g
  have hper_rule : ∀ rIdx, rIdx < vr.length →
      ((List.range m).map fun A =>
        ((ruleRHSNTs (vr.getD rIdx (0, []))).flatMap fun B =>
          if B == A then [rIdx] else []).length).sum =
        (ruleRHSNTs (vr.getD rIdx (0, []))).length := by
    intro rIdx hrIdx
    have hlt : ∀ B ∈ ruleRHSNTs (vr.getD rIdx (0, [])), B < m := by
      rw [List.getD_eq_getElem _ _ hrIdx]
      exact fun B hB => cfgValidRules_rhsNT_lt g (List.getElem_mem hrIdx) hB
    have hcongr : ∀ A,
        ((ruleRHSNTs (vr.getD rIdx (0, []))).flatMap fun B =>
          if B == A then [rIdx] else []).length =
        ((ruleRHSNTs (vr.getD rIdx (0, []))).flatMap fun B =>
          if B == A then [0] else []).length := by
      intro A
      induction ruleRHSNTs (vr.getD rIdx (0, [])) with
      | nil => rfl
      | cons b bs ihb => simp only [List.flatMap_cons, List.length_append, ihb]; split_ifs <;> simp
    have hsum_congr :
        ((List.range m).map fun A =>
          ((ruleRHSNTs (vr.getD rIdx (0, []))).flatMap fun B =>
            if B == A then [rIdx] else []).length).sum =
        ((List.range m).map fun A =>
          ((ruleRHSNTs (vr.getD rIdx (0, []))).flatMap fun B =>
            if B == A then [0] else []).length).sum :=
      congrArg List.sum (List.map_congr_left fun A _ => hcongr A)
    rw [hsum_congr]
    exact sum_range_beq_singleton m _ hlt
  have htot : ∀ (idxs : List ℕ), (∀ i ∈ idxs, i < vr.length) →
      ((List.range m).map fun A =>
        (idxs.flatMap fun rIdx =>
          (ruleRHSNTs (vr.getD rIdx (0, []))).flatMap fun B =>
            if B == A then [rIdx] else []).length).sum =
      (idxs.map fun rIdx => (ruleRHSNTs (vr.getD rIdx (0, []))).length).sum := by
    intro idxs
    induction idxs with
    | nil => intro _; simp
    | cons i is ih =>
      intro hi
      have hsplit : ((List.range m).map fun A =>
            ((i :: is).flatMap fun rIdx =>
              (ruleRHSNTs (vr.getD rIdx (0, []))).flatMap fun B =>
                if B == A then [rIdx] else []).length).sum =
          ((List.range m).map fun A =>
            ((ruleRHSNTs (vr.getD i (0, []))).flatMap fun B =>
              if B == A then [i] else []).length).sum +
          ((List.range m).map fun A =>
            (is.flatMap fun rIdx =>
              (ruleRHSNTs (vr.getD rIdx (0, []))).flatMap fun B =>
                if B == A then [rIdx] else []).length).sum := by
        rw [← sum_map_add]
        congr 1; apply List.map_congr_left; intro A _
        simp [List.flatMap_cons]
      rw [hsplit, hper_rule i (hi i List.mem_cons_self),
        ih fun j hj => hi j (List.mem_cons_of_mem _ hj), List.map_cons, List.sum_cons]
  have hrange := htot (List.range vr.length) (fun i hi => List.mem_range.mp hi)
  change ((List.range m).map fun A => ((List.range vr.length).flatMap fun rIdx =>
    (ruleRHSNTs (vr.getD rIdx (0, []))).flatMap fun B =>
      if B == A then [rIdx] else []).length).sum = cfgTotalNTOcc g
  rw [hrange]
  unfold cfgTotalNTOcc
  congr 1
  apply List.ext_getElem
  · simp [vr]
  · intro i hi1 hi2
    simp only [List.getElem_map, List.getElem_range]
    rw [List.getD_eq_getElem _ _ (by simpa [vr] using hi1)]

theorem sum_length_cfgTermOccList (g : CFGInstance) :
    ((List.range g.alphaSize).map fun σ => (cfgTermOccList g σ).length).sum =
      cfgTotalTermOcc g := by
  set a := g.alphaSize
  set vr := cfgValidRules g
  have hper_rule : ∀ rIdx, rIdx < vr.length →
      ((List.range a).map fun σ =>
        ((ruleRHSTerms (vr.getD rIdx (0, []))).flatMap fun t =>
          if t == σ then [rIdx] else []).length).sum =
        (ruleRHSTerms (vr.getD rIdx (0, []))).length := by
    intro rIdx hrIdx
    have hlt : ∀ t ∈ ruleRHSTerms (vr.getD rIdx (0, [])), t < a := by
      rw [List.getD_eq_getElem _ _ hrIdx]
      exact fun t ht => cfgValidRules_rhsTerm_lt g (List.getElem_mem hrIdx) ht
    have hcongr : ∀ σ,
        ((ruleRHSTerms (vr.getD rIdx (0, []))).flatMap fun t =>
          if t == σ then [rIdx] else []).length =
        ((ruleRHSTerms (vr.getD rIdx (0, []))).flatMap fun t =>
          if t == σ then [0] else []).length := by
      intro σ
      induction ruleRHSTerms (vr.getD rIdx (0, [])) with
      | nil => rfl
      | cons b bs ihb => simp only [List.flatMap_cons, List.length_append, ihb]; split_ifs <;> simp
    have hsum_congr :
        ((List.range a).map fun σ =>
          ((ruleRHSTerms (vr.getD rIdx (0, []))).flatMap fun t =>
            if t == σ then [rIdx] else []).length).sum =
        ((List.range a).map fun σ =>
          ((ruleRHSTerms (vr.getD rIdx (0, []))).flatMap fun t =>
            if t == σ then [0] else []).length).sum :=
      congrArg List.sum (List.map_congr_left fun σ _ => hcongr σ)
    rw [hsum_congr]
    exact sum_range_beq_singleton a _ hlt
  have htot : ∀ (idxs : List ℕ), (∀ i ∈ idxs, i < vr.length) →
      ((List.range a).map fun σ =>
        (idxs.flatMap fun rIdx =>
          (ruleRHSTerms (vr.getD rIdx (0, []))).flatMap fun t =>
            if t == σ then [rIdx] else []).length).sum =
      (idxs.map fun rIdx => (ruleRHSTerms (vr.getD rIdx (0, []))).length).sum := by
    intro idxs
    induction idxs with
    | nil => intro _; simp
    | cons i is ih =>
      intro hi
      have hsplit : ((List.range a).map fun σ =>
            ((i :: is).flatMap fun rIdx =>
              (ruleRHSTerms (vr.getD rIdx (0, []))).flatMap fun t =>
                if t == σ then [rIdx] else []).length).sum =
          ((List.range a).map fun σ =>
            ((ruleRHSTerms (vr.getD i (0, []))).flatMap fun t =>
              if t == σ then [i] else []).length).sum +
          ((List.range a).map fun σ =>
            (is.flatMap fun rIdx =>
              (ruleRHSTerms (vr.getD rIdx (0, []))).flatMap fun t =>
                if t == σ then [rIdx] else []).length).sum := by
        rw [← sum_map_add]
        congr 1; apply List.map_congr_left; intro σ _
        simp [List.flatMap_cons]
      rw [hsplit, hper_rule i (hi i List.mem_cons_self),
        ih fun j hj => hi j (List.mem_cons_of_mem _ hj), List.map_cons, List.sum_cons]
  have hrange := htot (List.range vr.length) (fun i hi => List.mem_range.mp hi)
  change ((List.range a).map fun σ => ((List.range vr.length).flatMap fun rIdx =>
    (ruleRHSTerms (vr.getD rIdx (0, []))).flatMap fun t =>
      if t == σ then [rIdx] else []).length).sum = cfgTotalTermOcc g
  rw [hrange]
  unfold cfgTotalTermOcc
  congr 1
  apply List.ext_getElem
  · simp [vr]
  · intro i hi1 hi2
    simp only [List.getElem_map, List.getElem_range]
    rw [List.getD_eq_getElem _ _ (by simpa [vr] using hi1)]

theorem sum_length_cfgLHSRulesList (g : CFGInstance) :
    ((List.range (g.numNT + 1)).map fun A => (cfgLHSRulesList g A).length).sum =
      (cfgValidRules g).length := by
  set m := g.numNT + 1
  set vr := cfgValidRules g
  have hvr_lt : ∀ i < vr.length, (vr.getD i (0, [])).1 < m := by
    intro i hi
    rw [List.getD_eq_getElem _ _ hi]
    exact cfgValidRules_lhs_lt g (List.getElem_mem hi)
  have haux : ∀ (idxs : List ℕ), (∀ i ∈ idxs, (vr.getD i (0, [])).1 < m) →
      ((List.range m).map fun A =>
        (idxs.filter fun rIdx => (vr.getD rIdx (0, [])).1 == A).length).sum = idxs.length := by
    intro idxs
    induction idxs with
    | nil => intro _; simp
    | cons i is ih =>
      intro hi
      have hx : (vr.getD i (0, [])).1 < m := hi i List.mem_cons_self
      have hsplit : ((List.range m).map fun A =>
            ((i :: is).filter fun rIdx => (vr.getD rIdx (0, [])).1 == A).length).sum =
          ((List.range m).map fun A =>
            (if (vr.getD i (0, [])).1 == A then [0] else []).length).sum +
          ((List.range m).map fun A =>
            (is.filter fun rIdx => (vr.getD rIdx (0, [])).1 == A).length).sum := by
        rw [← sum_map_add]
        congr 1; apply List.map_congr_left; intro A _
        simp only [List.filter_cons]
        split_ifs
        · simp only [List.length_cons, List.length_nil]; omega
        · simp only [List.length_nil, Nat.zero_add]
      have hone := sum_range_beq_singleton m [(vr.getD i (0, [])).1] (by simpa using hx)
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.length_singleton] at hone
      rw [hsplit, hone, ih fun j hj => hi j (List.mem_cons_of_mem _ hj), List.length_cons]
      omega
  simpa [cfgLHSRulesList] using
    haux (List.range vr.length) (fun i hi => hvr_lt i (List.mem_range.mp hi))

theorem sum_length_rhsNTs (g : CFGInstance) :
    ((List.range (cfgValidRules g).length).map fun rIdx =>
      (ruleRHSNTs ((cfgValidRules g).getD rIdx (0, []))).length).sum = cfgTotalNTOcc g := by
  have _ := g.rules
  unfold cfgTotalNTOcc
  congr 1
  apply List.ext_getElem
  · simp
  · intro i hi1 _
    simp only [List.getElem_map, List.getElem_range]
    rw [List.getD_eq_getElem _ _ (by simpa using hi1)]

theorem length_encodeCFGWordRAM_eq (g : CFGInstance) :
    (encodeCFGWordRAM g).length =
      10 + 5 * (cfgValidRules g).length + 2 * (g.numNT + 1) + g.alphaSize +
        2 * cfgTotalNTOcc g + cfgTotalTermOcc g := by
  have h1 : ((List.range (g.numNT + 1)).flatMap (cfgNTOccList g)).length = cfgTotalNTOcc g := by
    rw [List.length_flatMap, sum_length_cfgNTOccList]
  have h2 : ((List.range g.alphaSize).flatMap (cfgTermOccList g)).length = cfgTotalTermOcc g := by
    rw [List.length_flatMap, sum_length_cfgTermOccList]
  have h3 : ((List.range (g.numNT + 1)).flatMap (cfgLHSRulesList g)).length =
      (cfgValidRules g).length := by
    rw [List.length_flatMap, sum_length_cfgLHSRulesList]
  have h4 : ((List.range (cfgValidRules g).length).flatMap fun rIdx =>
      ruleRHSNTs ((cfgValidRules g).getD rIdx (0, []))).length = cfgTotalNTOcc g := by
    rw [List.length_flatMap, sum_length_rhsNTs]
  simp only [encodeCFGWordRAM, cfgPrefixSums, List.length_cons, List.length_append,
    List.length_map, List.length_range, h1, h2, h3, h4]
  omega

theorem length_encodeCFGWordRAM_le (g : CFGInstance) :
    (encodeCFGWordRAM g).length ≤ 6 * cfgSize g + 10 := by
  have hR := length_cfgValidRules_le g
  have hS := cfgTotalOcc_le g
  rw [length_encodeCFGWordRAM_eq]
  unfold cfgSize
  omega

theorem fits_cfgWordBound_of_logWidth (g : CFGInstance) {w : ℕ}
    (hw : logWidth 6 (cfgSize g) ≤ w) : Fits w (cfgWordBound g) := by
  rw [fits_iff]
  unfold cfgWordBound
  have hmono : 2 ^ logWidth 6 (cfgSize g) ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw
  have hpos : 1 ≤ cfgSize g := by unfold cfgSize; omega
  have hpow := fits_of_lt_pow (k := 6) (n := cfgSize g) (v := 16 * (cfgSize g + 1)) ?_
  · rw [fits_iff] at hpow
    exact lt_of_lt_of_le hpow hmono
  · have h2 : 2 ≤ cfgSize g + 1 := by omega
    have h32 : 32 ≤ (cfgSize g + 1) ^ 5 := by
      calc 32 = 2 ^ 5 := by decide
        _ ≤ (cfgSize g + 1) ^ 5 := Nat.pow_le_pow_left h2 5
    calc 16 * (cfgSize g + 1) < 32 * (cfgSize g + 1) := by omega
      _ ≤ (cfgSize g + 1) ^ 5 * (cfgSize g + 1) := Nat.mul_le_mul_right _ h32
      _ = (cfgSize g + 1) ^ 6 := by ring

theorem inputFits_encodeCFGWordRAM (g : CFGInstance) {w : ℕ}
    (hfit : Fits w (cfgWordBound g)) : InputFits w (encodeCFGWordRAM g) := by
  have hlen := length_encodeCFGWordRAM_le g
  have hR := length_cfgValidRules_le g
  have hS := cfgTotalOcc_le g
  have hvr_nt : ∀ r ∈ cfgValidRules g, (ruleRHSNTs r).length ≤ cfgTotalNTOcc g := fun r hr =>
    List.le_sum_of_mem (List.mem_map_of_mem hr)
  have hvr_t : ∀ r ∈ cfgValidRules g, (ruleRHSTerms r).length ≤ cfgTotalTermOcc g := fun r hr =>
    List.le_sum_of_mem (List.mem_map_of_mem hr)
  have hpref_le : ∀ (f : ℕ → ℕ) (n B : ℕ), ((List.range n).map f).sum ≤ B →
      ∀ v ∈ cfgPrefixSums f n, v ≤ B := by
    intro f n B hB v hv
    simp only [cfgPrefixSums, List.mem_map, List.mem_range] at hv
    obtain ⟨k, hk, rfl⟩ := hv
    have hle : ((List.range k).map f).sum ≤ ((List.range n).map f).sum := by
      have htake : List.range k = (List.range n).take k := by
        apply List.ext_getElem <;> simp [Nat.min_eq_left (by omega : k ≤ n)]
      conv_rhs => rw [← List.take_append_drop k (List.range n), List.map_append, List.sum_append]
      rw [htake]
      exact Nat.le_add_right _ _
    exact hle.trans hB
  refine ⟨hfit.of_le (by unfold cfgWordBound; omega), fun v hv => hfit.of_le ?_⟩
  simp only [encodeCFGWordRAM, List.mem_cons, List.mem_append, List.mem_map, List.mem_flatMap,
    List.mem_range] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl |
      ((((((((((hv | hv) | hv) | hv) | hv) | hv) | hv) | hv) | hv) | hv) | hv)
  · unfold cfgWordBound cfgSize; omega
  · unfold cfgWordBound cfgSize; omega
  · have : g.initial % (g.numNT + 1) < g.numNT + 1 := Nat.mod_lt g.initial (Nat.succ_pos g.numNT)
    unfold cfgWordBound cfgSize; omega
  · unfold cfgWordBound cfgSize; omega
  · unfold cfgWordBound cfgSize; omega
  · unfold cfgWordBound cfgSize; omega
  · obtain ⟨r, hr, rfl⟩ := hv; have := cfgValidRules_lhs_lt g hr; unfold cfgWordBound cfgSize; omega
  · obtain ⟨r, hr, rfl⟩ := hv; have := hvr_nt r hr; unfold cfgWordBound cfgSize; omega
  · obtain ⟨r, hr, rfl⟩ := hv; have := hvr_t r hr; unfold cfgWordBound cfgSize; omega
  · have := hpref_le _ _ _ (sum_length_cfgNTOccList g).le v hv; unfold cfgWordBound cfgSize; omega
  · obtain ⟨A, _, hmem⟩ := hv
    simp only [cfgNTOccList, List.mem_flatMap, List.mem_range] at hmem
    obtain ⟨rIdx, hrIdx, _, _, h1⟩ := hmem
    split_ifs at h1
    · simp only [List.mem_singleton] at h1; subst h1; unfold cfgWordBound cfgSize; omega
    · cases h1
  · have := hpref_le _ _ _ (sum_length_cfgTermOccList g).le v hv; unfold cfgWordBound cfgSize; omega
  · obtain ⟨σ, _, hmem⟩ := hv
    simp only [cfgTermOccList, List.mem_flatMap, List.mem_range] at hmem
    obtain ⟨rIdx, hrIdx, _, _, h1⟩ := hmem
    split_ifs at h1
    · simp only [List.mem_singleton] at h1; subst h1; unfold cfgWordBound cfgSize; omega
    · cases h1
  · have := hpref_le _ _ _ (sum_length_cfgLHSRulesList g).le v hv
    unfold cfgWordBound cfgSize; omega
  · obtain ⟨A, _, hmem⟩ := hv
    simp only [cfgLHSRulesList, List.mem_filter, List.mem_range] at hmem
    unfold cfgWordBound cfgSize; omega
  · have := hpref_le _ _ _ (sum_length_rhsNTs g).le v hv; unfold cfgWordBound cfgSize; omega
  · obtain ⟨rIdx, hrIdx, hmem⟩ := hv
    rw [List.getD_eq_getElem _ _ hrIdx] at hmem
    have := cfgValidRules_rhsNT_lt g (List.getElem_mem hrIdx) hmem
    unfold cfgWordBound cfgSize; omega

/-! ### CSR Memory Layout Invariant & Initialization -/

/-- Exact structural invariants of `encodeCFGWordRAM g` loaded into memory below `cfgWorkBase g`. -/
structure CFGMemLayout (g : CFGInstance) (mem : ℕ → ℕ) : Prop where
  mem_len : mem 0 = (encodeCFGWordRAM g).length
  mem_alpha : mem 1 = g.alphaSize
  mem_numNT : mem 2 = g.numNT + 1
  mem_init : mem 3 = g.initial % (g.numNT + 1)
  mem_numR : mem 4 = (cfgValidRules g).length
  mem_sNT : mem 5 = cfgTotalNTOcc g
  mem_sT : mem 6 = cfgTotalTermOcc g
  mem_lhs : ∀ r < (cfgValidRules g).length,
    mem (cfgLhsB g + r) = ((cfgValidRules g).getD r (0, [])).1
  mem_ntCnt : ∀ r < (cfgValidRules g).length,
    mem (cfgNtCntB g + r) = (ruleRHSNTs ((cfgValidRules g).getD r (0, []))).length
  mem_termCnt : ∀ r < (cfgValidRules g).length,
    mem (cfgTermCntB g + r) = (ruleRHSTerms ((cfgValidRules g).getD r (0, []))).length
  mem_occOff : ∀ k ≤ g.numNT + 1,
    mem (cfgOccOffB g + k) = ((List.range k).map fun A => (cfgNTOccList g A).length).sum
  mem_occRule : ∀ A < g.numNT + 1, ∀ j < (cfgNTOccList g A).length,
    mem (cfgOccRuleB g + ((List.range A).map fun B => (cfgNTOccList g B).length).sum + j) =
      (cfgNTOccList g A).getD j 0
  mem_termOff : ∀ k ≤ g.alphaSize,
    mem (cfgTermOffB g + k) = ((List.range k).map fun σ => (cfgTermOccList g σ).length).sum
  mem_termRule : ∀ σ < g.alphaSize, ∀ j < (cfgTermOccList g σ).length,
    mem (cfgTermRuleB g + ((List.range σ).map fun t => (cfgTermOccList g t).length).sum + j) =
      (cfgTermOccList g σ).getD j 0
  mem_lhsOff : ∀ k ≤ g.numNT + 1,
    mem (cfgLhsOffB g + k) = ((List.range k).map fun A => (cfgLHSRulesList g A).length).sum
  mem_lhsRule : ∀ A < g.numNT + 1, ∀ j < (cfgLHSRulesList g A).length,
    mem (cfgLhsRuleB g + ((List.range A).map fun B => (cfgLHSRulesList g B).length).sum + j) =
      (cfgLHSRulesList g A).getD j 0
  mem_rhsOff : ∀ k ≤ (cfgValidRules g).length,
    mem (cfgRhsOffB g + k) =
      ((List.range k).map fun rIdx => (ruleRHSNTs ((cfgValidRules g).getD rIdx (0, []))).length).sum
  mem_rhsNT : ∀ r < (cfgValidRules g).length,
    ∀ j < (ruleRHSNTs ((cfgValidRules g).getD r (0, []))).length,
    mem (cfgRhsNTB g + ((List.range r).map fun rIdx =>
        (ruleRHSNTs ((cfgValidRules g).getD rIdx (0, []))).length).sum + j) =
      (ruleRHSNTs ((cfgValidRules g).getD r (0, []))).getD j 0

private theorem sum_range_le_of_le (f : ℕ → ℕ) {k n : ℕ} (h : k ≤ n) :
    ((List.range k).map f).sum ≤ ((List.range n).map f).sum := by
  have htake : List.range k = (List.range n).take k := by
    apply List.ext_getElem <;> simp [Nat.min_eq_left h]
  conv_rhs => rw [← List.take_append_drop k (List.range n), List.map_append, List.sum_append]
  rw [htake]
  exact Nat.le_add_right _ _

/-- Any memory agreeing with `mem` below `cfgWorkBase g` inherits `CFGMemLayout g`. -/
theorem CFGMemLayout.of_eq_below {g : CFGInstance} {mem mem' : ℕ → ℕ}
    (hL : CFGMemLayout g mem) (heq : ∀ a < cfgWorkBase g, mem' a = mem a) :
    CFGMemLayout g mem' := by
  have hwb : cfgWorkBase g =
      11 + 5 * (cfgValidRules g).length + 2 * (g.numNT + 1) + g.alphaSize +
        2 * cfgTotalNTOcc g + cfgTotalTermOcc g := by
    simp only [cfgWorkBase, length_encodeCFGWordRAM_eq]; omega
  refine
    { mem_len := (heq 0 (by omega)).trans hL.mem_len
      mem_alpha := (heq 1 (by omega)).trans hL.mem_alpha
      mem_numNT := (heq 2 (by omega)).trans hL.mem_numNT
      mem_init := (heq 3 (by omega)).trans hL.mem_init
      mem_numR := (heq 4 (by omega)).trans hL.mem_numR
      mem_sNT := (heq 5 (by omega)).trans hL.mem_sNT
      mem_sT := (heq 6 (by omega)).trans hL.mem_sT
      mem_lhs := fun r hr =>
        (heq _ (by simp only [cfgLhsB]; omega)).trans (hL.mem_lhs r hr)
      mem_ntCnt := fun r hr =>
        (heq _ (by simp only [cfgNtCntB]; omega)).trans (hL.mem_ntCnt r hr)
      mem_termCnt := fun r hr =>
        (heq _ (by simp only [cfgTermCntB]; omega)).trans (hL.mem_termCnt r hr)
      mem_occOff := fun k hk =>
        (heq _ (by simp only [cfgOccOffB]; omega)).trans (hL.mem_occOff k hk)
      mem_occRule := fun A hA j hj => by
        have hsum : ((List.range A).map fun B => (cfgNTOccList g B).length).sum + j <
            cfgTotalNTOcc g := by
          have h1 : ((List.range (A + 1)).map fun B => (cfgNTOccList g B).length).sum ≤
              cfgTotalNTOcc g := by
            rw [← sum_length_cfgNTOccList g]
            exact sum_range_le_of_le _ (by omega)
          rw [List.range_succ, List.map_append, List.sum_append] at h1
          simp only [List.map_singleton, List.sum_singleton] at h1; omega
        exact (heq _ (by simp only [cfgOccRuleB]; omega)).trans (hL.mem_occRule A hA j hj)
      mem_termOff := fun k hk =>
        (heq _ (by simp only [cfgTermOffB]; omega)).trans (hL.mem_termOff k hk)
      mem_termRule := fun σ hσ j hj => by
        have hsum : ((List.range σ).map fun t => (cfgTermOccList g t).length).sum + j <
            cfgTotalTermOcc g := by
          have h1 : ((List.range (σ + 1)).map fun t => (cfgTermOccList g t).length).sum ≤
              cfgTotalTermOcc g := by
            rw [← sum_length_cfgTermOccList g]
            exact sum_range_le_of_le _ (by omega)
          rw [List.range_succ, List.map_append, List.sum_append] at h1
          simp only [List.map_singleton, List.sum_singleton] at h1; omega
        exact (heq _ (by simp only [cfgTermRuleB]; omega)).trans (hL.mem_termRule σ hσ j hj)
      mem_lhsOff := fun k hk =>
        (heq _ (by simp only [cfgLhsOffB]; omega)).trans (hL.mem_lhsOff k hk)
      mem_lhsRule := fun A hA j hj => by
        have hsum : ((List.range A).map fun B => (cfgLHSRulesList g B).length).sum + j <
            (cfgValidRules g).length := by
          have h1 : ((List.range (A + 1)).map fun B => (cfgLHSRulesList g B).length).sum ≤
              (cfgValidRules g).length := by
            rw [← sum_length_cfgLHSRulesList g]
            exact sum_range_le_of_le _ (by omega)
          rw [List.range_succ, List.map_append, List.sum_append] at h1
          simp only [List.map_singleton, List.sum_singleton] at h1; omega
        exact (heq _ (by simp only [cfgLhsRuleB]; omega)).trans (hL.mem_lhsRule A hA j hj)
      mem_rhsOff := fun k hk =>
        (heq _ (by simp only [cfgRhsOffB]; omega)).trans (hL.mem_rhsOff k hk)
      mem_rhsNT := fun r hr j hj => by
        have hsum : ((List.range r).map fun rIdx =>
              (ruleRHSNTs ((cfgValidRules g).getD rIdx (0, []))).length).sum + j <
            cfgTotalNTOcc g := by
          have h1 : ((List.range (r + 1)).map fun rIdx =>
              (ruleRHSNTs ((cfgValidRules g).getD rIdx (0, []))).length).sum ≤
              cfgTotalNTOcc g := by
            rw [← sum_length_rhsNTs g]
            exact sum_range_le_of_le _ (by omega)
          rw [List.range_succ, List.map_append, List.sum_append] at h1
          simp only [List.map_singleton, List.sum_singleton] at h1; omega
        exact (heq _ (by simp only [cfgRhsNTB]; omega)).trans (hL.mem_rhsNT r hr j hj) }

private theorem getD_append_slice {α : Type*} (d : α) (p q r : List α) {i : ℕ}
    (hi : i < q.length) :
    (p ++ q ++ r).getD (p.length + i) d = q.getD i d := by
  rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ hi]
  rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by omega)]
  simp

private theorem flatMap_range_getD (f : ℕ → List ℕ) :
    ∀ (n A j : ℕ), A < n → j < (f A).length →
      ((List.range n).flatMap f).getD (((List.range A).map fun B => (f B).length).sum + j) 0 =
        (f A).getD j 0
  | 0, _, _, hA, _ => absurd hA (Nat.not_lt_zero _)
  | n + 1, A, j, hA, hj => by
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    have hlen : ((List.range n).flatMap f).length =
        ((List.range n).map fun B => (f B).length).sum := List.length_flatMap
    rcases Nat.lt_succ_iff_lt_or_eq.mp hA with hlt | rfl
    · have hidx : ((List.range A).map fun B => (f B).length).sum + j <
          ((List.range n).flatMap f).length := by
        rw [hlen]
        have h1 := sum_range_le_of_le (fun B => (f B).length) (show A + 1 ≤ n by omega)
        rw [List.range_succ, List.map_append, List.sum_append] at h1
        simp only [List.map_singleton, List.sum_singleton] at h1; omega
      rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left hidx,
        ← List.getD_eq_getElem _ _ hidx]
      exact flatMap_range_getD f n A j hlt hj
    · rw [List.getD_eq_getElem _ _ (by simp [hlen]; omega),
        List.getElem_append_right (by omega), List.getD_eq_getElem _ _ hj]
      simp [hlen]

/-- `Data.init (encodeCFGWordRAM g)` satisfies `CFGMemLayout g`. -/
theorem cfgMemLayout_init (g : CFGInstance) {r : ℕ} :
    CFGMemLayout g (Data.init (r := r) (encodeCFGWordRAM g)).mem := by
  let a := g.alphaSize
  let m := g.numNT + 1
  let vr := cfgValidRules g
  let R := (cfgValidRules g).length
  let sNT := cfgTotalNTOcc g
  let sT := cfgTotalTermOcc g
  let lhsArr := vr.map Prod.fst
  let ntCntArr := vr.map fun r => (ruleRHSNTs r).length
  let termCntArr := vr.map fun r => (ruleRHSTerms r).length
  let occOff := cfgPrefixSums (fun A => (cfgNTOccList g A).length) m
  let occRules := (List.range m).flatMap (cfgNTOccList g)
  let termOccOff := cfgPrefixSums (fun σ => (cfgTermOccList g σ).length) a
  let termOccRules := (List.range a).flatMap (cfgTermOccList g)
  let lhsOff := cfgPrefixSums (fun A => (cfgLHSRulesList g A).length) m
  let lhsRules := (List.range m).flatMap (cfgLHSRulesList g)
  let rhsOff := cfgPrefixSums (fun rIdx => (ruleRHSNTs (vr.getD rIdx (0, []))).length) R
  let rhsNTs := (List.range R).flatMap fun rIdx => ruleRHSNTs (vr.getD rIdx (0, []))
  have h1 : occRules.length = sNT := by rw [List.length_flatMap, sum_length_cfgNTOccList]
  have h2 : termOccRules.length = sT := by rw [List.length_flatMap, sum_length_cfgTermOccList]
  have h3 : lhsRules.length = R := by rw [List.length_flatMap, sum_length_cfgLHSRulesList]
  have h4 : rhsNTs.length = sNT := by rw [List.length_flatMap, sum_length_rhsNTs]
  have hmem : ∀ i, (Data.init (r := r) (encodeCFGWordRAM g)).mem (i + 1) =
      (encodeCFGWordRAM g).getD i 0 := fun i => by
    simp only [Data.init, List.getD_eq_getElem?_getD]
    rfl
  have hbody : encodeCFGWordRAM g =
      [a, m, g.initial % m, R, sNT, sT] ++
      lhsArr ++ ntCntArr ++ termCntArr ++
      occOff ++ occRules ++ termOccOff ++ termOccRules ++
      lhsOff ++ lhsRules ++ rhsOff ++ rhsNTs := by
    simp only [encodeCFGWordRAM, List.cons_append, List.nil_append, List.append_assoc,
      a, m, vr, R, sNT, sT, lhsArr, ntCntArr, termCntArr, occOff, occRules,
      termOccOff, termOccRules, lhsOff, lhsRules, rhsOff, rhsNTs]
  have hslice : ∀ (p q rest : List ℕ) (k : ℕ),
      encodeCFGWordRAM g = p ++ q ++ rest → k < q.length →
      (Data.init (r := r) (encodeCFGWordRAM g)).mem (p.length + 1 + k) = q.getD k 0 := by
    intro p q rest k heq hk
    rw [show p.length + 1 + k = (p.length + k) + 1 by omega, hmem, heq]
    exact getD_append_slice 0 p q rest hk
  refine
    { mem_len := rfl
      mem_alpha := by simp [encodeCFGWordRAM]
      mem_numNT := by simp [encodeCFGWordRAM]
      mem_init := by simp [encodeCFGWordRAM]
      mem_numR := by simp [encodeCFGWordRAM]
      mem_sNT := by simp [encodeCFGWordRAM]
      mem_sT := by simp [encodeCFGWordRAM]
      mem_lhs := fun idx hidx => by
        have hs := hslice [a, m, g.initial % m, R, sNT, sT] lhsArr
          (ntCntArr ++ termCntArr ++ occOff ++ occRules ++ termOccOff ++ termOccRules ++
           lhsOff ++ lhsRules ++ rhsOff ++ rhsNTs) idx (by simp [hbody, List.append_assoc])
          (by simpa [lhsArr] using hidx)
        simp only [List.length_cons, List.length_nil] at hs
        rw [cfgLhsB, hs, List.getD_eq_getElem _ _ (by simpa [lhsArr] using hidx),
          List.getD_eq_getElem _ _ hidx]
        simp [lhsArr, vr]
      mem_ntCnt := fun idx hidx => by
        have hs := hslice ([a, m, g.initial % m, R, sNT, sT] ++ lhsArr) ntCntArr
          (termCntArr ++ occOff ++ occRules ++ termOccOff ++ termOccRules ++
           lhsOff ++ lhsRules ++ rhsOff ++ rhsNTs) idx (by simp [hbody, List.append_assoc])
          (by simpa [ntCntArr] using hidx)
        simp only [List.length_append, List.length_cons, List.length_nil, List.length_map,
          lhsArr] at hs
        rw [cfgNtCntB, show 7 + R + idx = 6 + R + 1 + idx by omega, hs,
          List.getD_eq_getElem _ _ (by simpa [ntCntArr] using hidx),
          List.getD_eq_getElem _ _ hidx]
        simp [ntCntArr, vr]
      mem_termCnt := fun idx hidx => by
        have hs := hslice ([a, m, g.initial % m, R, sNT, sT] ++ lhsArr ++ ntCntArr) termCntArr
          (occOff ++ occRules ++ termOccOff ++ termOccRules ++
           lhsOff ++ lhsRules ++ rhsOff ++ rhsNTs) idx (by simp [hbody, List.append_assoc])
          (by simpa [termCntArr] using hidx)
        simp only [List.length_append, List.length_cons, List.length_nil, List.length_map,
          lhsArr, ntCntArr] at hs
        rw [cfgTermCntB, show 7 + 2 * R + idx = 6 + R + R + 1 + idx by omega, hs,
          List.getD_eq_getElem _ _ (by simpa [termCntArr] using hidx),
          List.getD_eq_getElem _ _ hidx]
        simp [termCntArr, vr]
      mem_occOff := fun k hk => by
        have hs := hslice ([a, m, g.initial % m, R, sNT, sT] ++ lhsArr ++ ntCntArr ++ termCntArr)
          occOff (occRules ++ termOccOff ++ termOccRules ++
           lhsOff ++ lhsRules ++ rhsOff ++ rhsNTs) k (by simp [hbody, List.append_assoc])
          (by simp [occOff, cfgPrefixSums]; omega)
        simp only [List.length_append, List.length_cons, List.length_nil, List.length_map,
          lhsArr, ntCntArr, termCntArr] at hs
        rw [cfgOccOffB, show 7 + 3 * R + k = 6 + R + R + R + 1 + k by omega, hs,
          List.getD_eq_getElem _ _ (by simp [occOff, cfgPrefixSums]; omega)]
        simp [occOff, cfgPrefixSums]
      mem_occRule := fun A hA j hj => by
        have hidx : ((List.range A).map fun B => (cfgNTOccList g B).length).sum + j <
            occRules.length := by
          rw [h1]
          have hle := sum_range_le_of_le (fun B => (cfgNTOccList g B).length)
            (show A + 1 ≤ m by omega)
          rw [sum_length_cfgNTOccList g] at hle
          rw [List.range_succ, List.map_append, List.sum_append] at hle
          simp only [List.map_singleton, List.sum_singleton] at hle; omega
        have hs := hslice
          ([a, m, g.initial % m, R, sNT, sT] ++ lhsArr ++ ntCntArr ++ termCntArr ++ occOff)
          occRules (termOccOff ++ termOccRules ++ lhsOff ++ lhsRules ++ rhsOff ++ rhsNTs)
          (((List.range A).map fun B => (cfgNTOccList g B).length).sum + j)
          (by simp [hbody, List.append_assoc]) hidx
        simp only [List.length_append, List.length_cons, List.length_nil, List.length_map,
          List.length_range, lhsArr, ntCntArr, termCntArr, occOff, cfgPrefixSums] at hs
        rw [cfgOccRuleB, show 7 + 3 * R + m + 1 +
            ((List.range A).map fun B => (cfgNTOccList g B).length).sum + j =
            6 + R + R + R + (m + 1) + 1 +
            (((List.range A).map fun B => (cfgNTOccList g B).length).sum + j) by omega, hs]
        exact flatMap_range_getD (cfgNTOccList g) m A j hA hj
      mem_termOff := fun k hk => by
        have hs := hslice
          ([a, m, g.initial % m, R, sNT, sT] ++ lhsArr ++ ntCntArr ++ termCntArr ++
            occOff ++ occRules)
          termOccOff (termOccRules ++ lhsOff ++ lhsRules ++ rhsOff ++ rhsNTs) k
          (by simp [hbody, List.append_assoc]) (by simp [termOccOff, cfgPrefixSums]; omega)
        simp only [List.length_append, List.length_cons, List.length_nil, List.length_map,
          List.length_range, lhsArr, ntCntArr, termCntArr, occOff, cfgPrefixSums, h1] at hs
        rw [cfgTermOffB, show 7 + 3 * R + m + 1 + sNT + k =
            6 + R + R + R + (m + 1) + sNT + 1 + k by omega, hs,
          List.getD_eq_getElem _ _ (by simp [termOccOff, cfgPrefixSums]; omega)]
        simp [termOccOff, cfgPrefixSums]
      mem_termRule := fun σ hσ j hj => by
        have hidx : ((List.range σ).map fun t => (cfgTermOccList g t).length).sum + j <
            termOccRules.length := by
          rw [h2]
          have hle := sum_range_le_of_le (fun t => (cfgTermOccList g t).length)
            (show σ + 1 ≤ a by omega)
          rw [sum_length_cfgTermOccList g] at hle
          rw [List.range_succ, List.map_append, List.sum_append] at hle
          simp only [List.map_singleton, List.sum_singleton] at hle; omega
        have hs := hslice
          ([a, m, g.initial % m, R, sNT, sT] ++ lhsArr ++ ntCntArr ++ termCntArr ++
            occOff ++ occRules ++ termOccOff)
          termOccRules (lhsOff ++ lhsRules ++ rhsOff ++ rhsNTs)
          (((List.range σ).map fun t => (cfgTermOccList g t).length).sum + j)
          (by simp [hbody, List.append_assoc]) hidx
        simp only [List.length_append, List.length_cons, List.length_nil, List.length_map,
          List.length_range, lhsArr, ntCntArr, termCntArr, occOff, termOccOff, cfgPrefixSums,
          h1] at hs
        rw [cfgTermRuleB, show 7 + 3 * R + m + 1 + sNT + a + 1 +
            ((List.range σ).map fun t => (cfgTermOccList g t).length).sum + j =
            6 + R + R + R + (m + 1) + sNT + (a + 1) + 1 +
            (((List.range σ).map fun t => (cfgTermOccList g t).length).sum + j) by omega, hs]
        exact flatMap_range_getD (cfgTermOccList g) a σ j hσ hj
      mem_lhsOff := fun k hk => by
        have hs := hslice
          ([a, m, g.initial % m, R, sNT, sT] ++ lhsArr ++ ntCntArr ++ termCntArr ++
            occOff ++ occRules ++ termOccOff ++ termOccRules)
          lhsOff (lhsRules ++ rhsOff ++ rhsNTs) k
          (by simp [hbody, List.append_assoc]) (by simp [lhsOff, cfgPrefixSums]; omega)
        simp only [List.length_append, List.length_cons, List.length_nil, List.length_map,
          List.length_range, lhsArr, ntCntArr, termCntArr, occOff, termOccOff, cfgPrefixSums,
          h1, h2] at hs
        rw [cfgLhsOffB, show 7 + 3 * R + m + 1 + sNT + a + 1 + sT + k =
            6 + R + R + R + (m + 1) + sNT + (a + 1) + sT + 1 + k by omega, hs,
          List.getD_eq_getElem _ _ (by simp [lhsOff, cfgPrefixSums]; omega)]
        simp [lhsOff, cfgPrefixSums]
      mem_lhsRule := fun A hA j hj => by
        have hidx : ((List.range A).map fun B => (cfgLHSRulesList g B).length).sum + j <
            lhsRules.length := by
          rw [h3]
          have hle := sum_range_le_of_le (fun B => (cfgLHSRulesList g B).length)
            (show A + 1 ≤ m by omega)
          rw [sum_length_cfgLHSRulesList g] at hle
          rw [List.range_succ, List.map_append, List.sum_append] at hle
          simp only [List.map_singleton, List.sum_singleton] at hle; omega
        have hs := hslice
          ([a, m, g.initial % m, R, sNT, sT] ++ lhsArr ++ ntCntArr ++ termCntArr ++
            occOff ++ occRules ++ termOccOff ++ termOccRules ++ lhsOff)
          lhsRules (rhsOff ++ rhsNTs)
          (((List.range A).map fun B => (cfgLHSRulesList g B).length).sum + j)
          (by simp [hbody, List.append_assoc]) hidx
        simp only [List.length_append, List.length_cons, List.length_nil, List.length_map,
          List.length_range, lhsArr, ntCntArr, termCntArr, occOff, termOccOff, lhsOff,
          cfgPrefixSums, h1, h2] at hs
        rw [cfgLhsRuleB, show 7 + 3 * R + 2 * m + 2 + sNT + a + 1 + sT +
            ((List.range A).map fun B => (cfgLHSRulesList g B).length).sum + j =
            6 + R + R + R + (m + 1) + sNT + (a + 1) + sT + (m + 1) + 1 +
            (((List.range A).map fun B => (cfgLHSRulesList g B).length).sum + j) by omega, hs]
        exact flatMap_range_getD (cfgLHSRulesList g) m A j hA hj
      mem_rhsOff := fun k hk => by
        have hs := hslice
          ([a, m, g.initial % m, R, sNT, sT] ++ lhsArr ++ ntCntArr ++ termCntArr ++
            occOff ++ occRules ++ termOccOff ++ termOccRules ++ lhsOff ++ lhsRules)
          rhsOff rhsNTs k
          (by simp [hbody, List.append_assoc]) (by simp [rhsOff, cfgPrefixSums]; omega)
        simp only [List.length_append, List.length_cons, List.length_nil, List.length_map,
          List.length_range, lhsArr, ntCntArr, termCntArr, occOff, termOccOff, lhsOff,
          cfgPrefixSums, h1, h2, h3] at hs
        rw [cfgRhsOffB, show 7 + 4 * R + 2 * m + 2 + sNT + a + 1 + sT + k =
            6 + R + R + R + (m + 1) + sNT + (a + 1) + sT + (m + 1) + R + 1 + k by omega, hs,
          List.getD_eq_getElem _ _ (by simp [rhsOff, cfgPrefixSums]; omega)]
        simp [rhsOff, cfgPrefixSums, vr]
      mem_rhsNT := fun rIdx hrIdx j hj => by
        have hidx : ((List.range rIdx).map fun i =>
              (ruleRHSNTs (vr.getD i (0, []))).length).sum + j < rhsNTs.length := by
          rw [h4]
          have hle := sum_range_le_of_le
            (fun i => (ruleRHSNTs (vr.getD i (0, []))).length) (show rIdx + 1 ≤ R by omega)
          rw [sum_length_rhsNTs g] at hle
          rw [List.range_succ, List.map_append, List.sum_append] at hle
          simp only [List.map_singleton, List.sum_singleton, vr] at hle ⊢; omega
        have hs := hslice
          ([a, m, g.initial % m, R, sNT, sT] ++ lhsArr ++ ntCntArr ++ termCntArr ++
            occOff ++ occRules ++ termOccOff ++ termOccRules ++ lhsOff ++ lhsRules ++ rhsOff)
          rhsNTs []
          (((List.range rIdx).map fun i => (ruleRHSNTs (vr.getD i (0, []))).length).sum + j)
          (by simp [hbody, List.append_assoc]) hidx
        simp only [List.length_append, List.length_cons, List.length_nil, List.length_map,
          List.length_range, lhsArr, ntCntArr, termCntArr, occOff, termOccOff, lhsOff, rhsOff,
          cfgPrefixSums, h1, h2, h3] at hs
        rw [cfgRhsNTB, show 7 + 5 * R + 2 * m + 3 + sNT + a + 1 + sT +
            ((List.range rIdx).map fun i => (ruleRHSNTs (vr.getD i (0, []))).length).sum + j =
            6 + R + R + R + (m + 1) + sNT + (a + 1) + sT + (m + 1) + R + (R + 1) + 1 +
            (((List.range rIdx).map fun i => (ruleRHSNTs (vr.getD i (0, []))).length).sum + j) by
              omega, hs]
        exact flatMap_range_getD (fun i => ruleRHSNTs (vr.getD i (0, []))) R rIdx j hrIdx hj }

/-! ### Correspondence Between `cfgValidRules g` and `g.toCFG.rules` -/

/-- Decode a valid encoded rule `r ∈ cfgValidRules g` to a `ContextFreeRule`. -/
def decodeValidRule (g : CFGInstance) (r : ℕ × List (Bool × ℕ)) (hr : r ∈ cfgValidRules g) :
    ContextFreeRule (Fin g.alphaSize) (Fin (g.numNT + 1)) :=
  have hsym : ∀ s ∈ r.2,
      (s.1 = true → s.2 < g.numNT + 1) ∧ (s.1 = false → s.2 < g.alphaSize) := by
    intro s hs
    simp only [cfgValidRules, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq,
      List.all_eq_true] at hr
    have h := hr.2.2 s hs
    cases hb : s.1
    · rw [hb] at h
      simp only [Bool.false_eq_true, ite_false, decide_eq_true_eq] at h
      exact ⟨fun ht => absurd ht (by decide), fun _ => h⟩
    · rw [hb] at h
      simp only [ite_true, decide_eq_true_eq] at h
      exact ⟨fun _ => h, fun hf => absurd hf (by decide)⟩
  { input := ⟨r.1, cfgValidRules_lhs_lt g hr⟩
    output := r.2.pmap (fun s hs =>
      if h1 : s.1 = true then .nonterminal ⟨s.2, hs.1 h1⟩
      else .terminal ⟨s.2, hs.2 (Bool.eq_false_iff.mpr h1)⟩) hsym }

theorem decodeValidRule_mem_toCFG (g : CFGInstance) (r : ℕ × List (Bool × ℕ))
    (hr : r ∈ cfgValidRules g) :
    decodeValidRule g r hr ∈ g.toCFG.rules := by
  rw [g.mem_toCFG_rules_iff]
  have hr_mem : r ∈ g.rules := (List.mem_filter.mp hr).1
  have henc : (decodeValidRule g r hr).output.map CFGInstance.encodeSymbol = r.2 := by
    unfold decodeValidRule
    have haux : ∀ (l : List (Bool × ℕ))
        (hl : ∀ s ∈ l, (s.1 = true → s.2 < g.numNT + 1) ∧ (s.1 = false → s.2 < g.alphaSize)),
        (l.pmap (fun s hs =>
          if h1 : s.1 = true then .nonterminal ⟨s.2, hs.1 h1⟩
          else .terminal ⟨s.2, hs.2 (Bool.eq_false_iff.mpr h1)⟩) hl).map
          CFGInstance.encodeSymbol = l := by
      intro l
      induction l with
      | nil => intro _; rfl
      | cons s xs ih =>
        intro hl
        simp only [List.pmap, List.map_cons]
        congr 1
        · rcases s with ⟨b, n⟩
          cases b <;> simp [CFGInstance.encodeSymbol_terminal, CFGInstance.encodeSymbol_nonterminal]
        · exact ih fun s' hs' => hl s' (List.mem_cons_of_mem _ hs')
    exact haux r.2 _
  rw [henc]
  exact hr_mem

theorem exists_validRule_of_mem_toCFG (g : CFGInstance)
    {cr : ContextFreeRule (Fin g.alphaSize) (Fin (g.numNT + 1))} (hcr : cr ∈ g.toCFG.rules) :
    ∃ (rIdx : ℕ) (hIdx : rIdx < (cfgValidRules g).length),
      decodeValidRule g ((cfgValidRules g)[rIdx]) (List.getElem_mem hIdx) = cr := by
  have hmem_raw := g.mem_toCFG_rules_iff.mp hcr
  have hmem_vr : (cr.input.val, cr.output.map CFGInstance.encodeSymbol) ∈ cfgValidRules g := by
    simp only [cfgValidRules, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq,
      List.all_eq_true, List.mem_map]
    refine ⟨hmem_raw, cr.input.isLt, ?_⟩
    rintro _ ⟨sym, -, rfl⟩
    cases sym with
    | nonterminal B => simp [CFGInstance.encodeSymbol_nonterminal, B.isLt]
    | terminal t => simp [CFGInstance.encodeSymbol_terminal, t.isLt]
  obtain ⟨rIdx, hIdx, hrEq⟩ := List.getElem_of_mem hmem_vr
  refine ⟨rIdx, hIdx, ?_⟩
  cases cr with | mk inp out =>
  unfold decodeValidRule
  dsimp only
  congr 1
  · exact Fin.ext (by simpa using congrArg Prod.fst hrEq)
  · have haux : ∀ (l : List (Symbol (Fin g.alphaSize) (Fin (g.numNT + 1))))
        (hl : ∀ s ∈ l.map CFGInstance.encodeSymbol,
          (s.1 = true → s.2 < g.numNT + 1) ∧ (s.1 = false → s.2 < g.alphaSize)),
        (l.map CFGInstance.encodeSymbol).pmap (fun s hs =>
          if h1 : s.1 = true then .nonterminal ⟨s.2, hs.1 h1⟩
          else .terminal ⟨s.2, hs.2 (Bool.eq_false_iff.mpr h1)⟩) hl = l := by
      intro l
      induction l with
      | nil => intro _; rfl
      | cons s xs ih =>
        intro hl
        simp only [List.map_cons, List.pmap]
        congr 1
        · cases s <;> simp [CFGInstance.encodeSymbol_terminal, CFGInstance.encodeSymbol_nonterminal]
        · exact ih fun s' hs' => hl s' (List.mem_cons_of_mem _ hs')
    have hout : ((cfgValidRules g)[rIdx]).2 = out.map CFGInstance.encodeSymbol :=
      congrArg Prod.snd hrEq
    have hpmap : ∀ (l₁ l₂ : List (Bool × ℕ)) (heq : l₁ = l₂)
        (h₁ : ∀ s ∈ l₁, (s.1 = true → s.2 < g.numNT + 1) ∧ (s.1 = false → s.2 < g.alphaSize))
        (h₂ : ∀ s ∈ l₂, (s.1 = true → s.2 < g.numNT + 1) ∧ (s.1 = false → s.2 < g.alphaSize)),
        l₁.pmap (fun s hs =>
          if h : s.1 = true then
            (Symbol.nonterminal ⟨s.2, hs.1 h⟩ : Symbol (Fin g.alphaSize) (Fin (g.numNT + 1)))
          else Symbol.terminal ⟨s.2, hs.2 (Bool.eq_false_iff.mpr h)⟩) h₁ =
        l₂.pmap (fun s hs =>
          if h : s.1 = true then
            (Symbol.nonterminal ⟨s.2, hs.1 h⟩ : Symbol (Fin g.alphaSize) (Fin (g.numNT + 1)))
          else Symbol.terminal ⟨s.2, hs.2 (Bool.eq_false_iff.mpr h)⟩) h₂ := by
      rintro l _ rfl _ _; rfl
    have hout_valid : ∀ s ∈ out.map CFGInstance.encodeSymbol,
        (s.1 = true → s.2 < g.numNT + 1) ∧ (s.1 = false → s.2 < g.alphaSize) := by
      intro s hs
      obtain ⟨sym, -, rfl⟩ := List.mem_map.mp hs
      cases sym with
      | nonterminal B => simp [CFGInstance.encodeSymbol_nonterminal, B.isLt]
      | terminal t => simp [CFGInstance.encodeSymbol_terminal, t.isLt]
    exact (hpmap _ _ hout _ hout_valid).trans (haux out hout_valid)

theorem decodeValidRule_rhsNT_mem_iff (g : CFGInstance) {r : ℕ × List (Bool × ℕ)}
    (hr : r ∈ cfgValidRules g) (B : Fin (g.numNT + 1)) :
    Symbol.nonterminal B ∈ (decodeValidRule g r hr).output ↔ B.val ∈ ruleRHSNTs r := by
  unfold decodeValidRule ruleRHSNTs
  simp only [List.mem_pmap, List.mem_map, List.mem_filter]
  constructor
  · rintro ⟨s, hs, hEq⟩
    by_cases h1 : s.1 = true
    · simp only [h1, ↓reduceDIte, Symbol.nonterminal.injEq] at hEq
      exact ⟨s, ⟨hs, h1⟩, congrArg Fin.val hEq⟩
    · simp only [h1, ↓reduceDIte, reduceCtorEq] at hEq
  · rintro ⟨s, ⟨hs, h1⟩, hEq⟩
    refine ⟨s, hs, ?_⟩
    simp only [h1, ↓reduceDIte, Symbol.nonterminal.injEq]
    exact Fin.ext hEq

theorem decodeValidRule_rhsTerm_mem_iff (g : CFGInstance) {r : ℕ × List (Bool × ℕ)}
    (hr : r ∈ cfgValidRules g) (σ : Fin g.alphaSize) :
    Symbol.terminal σ ∈ (decodeValidRule g r hr).output ↔ σ.val ∈ ruleRHSTerms r := by
  unfold decodeValidRule ruleRHSTerms
  simp only [List.mem_pmap, List.mem_map, List.mem_filter, Bool.not_eq_true']
  constructor
  · rintro ⟨s, hs, hEq⟩
    by_cases h1 : s.1 = true
    · simp only [h1, ↓reduceDIte, reduceCtorEq] at hEq
    · have hf : s.1 = false := Bool.eq_false_iff.mpr h1
      simp only [hf, Bool.false_eq_true, ↓reduceDIte, Symbol.terminal.injEq] at hEq
      exact ⟨s, ⟨hs, hf⟩, congrArg Fin.val hEq⟩
  · rintro ⟨s, ⟨hs, h1⟩, hEq⟩
    refine ⟨s, hs, ?_⟩
    simp only [h1, Bool.false_eq_true, ↓reduceDIte, Symbol.terminal.injEq]
    exact Fin.ext hEq

theorem decodeValidRule_sum_len (g : CFGInstance) {r : ℕ × List (Bool × ℕ)}
    (hr : r ∈ cfgValidRules g) (f : ℕ → ℕ) :
    ((decodeValidRule g r hr).output.map fun s =>
      match s with | .terminal _ => 1 | .nonterminal B => f B.val).sum =
    (ruleRHSTerms r).length + ((ruleRHSNTs r).map f).sum := by
  unfold decodeValidRule ruleRHSTerms ruleRHSNTs
  have haux : ∀ (l : List (Bool × ℕ))
      (hl : ∀ s ∈ l, (s.1 = true → s.2 < g.numNT + 1) ∧ (s.1 = false → s.2 < g.alphaSize)),
      ((l.pmap (fun s hs =>
          if h1 : s.1 = true then
            (Symbol.nonterminal ⟨s.2, hs.1 h1⟩ : Symbol (Fin g.alphaSize) (Fin (g.numNT + 1)))
          else Symbol.terminal ⟨s.2, hs.2 (Bool.eq_false_iff.mpr h1)⟩) hl).map fun s =>
        match s with | .terminal _ => 1 | .nonterminal B => f B.val).sum =
      ((l.filter fun s => !s.1).map Prod.snd).length +
        (((l.filter Prod.fst).map Prod.snd).map f).sum := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons s xs ih =>
      intro hl
      rcases s with ⟨b, n⟩
      simp only [List.pmap, List.map_cons, List.sum_cons, List.filter_cons]
      have ih' := ih fun x hx => hl x (List.mem_cons_of_mem _ hx)
      cases b with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceDIte, Bool.not_false, ↓reduceIte, List.map_cons,
          List.length_cons, ih']
        omega
      | true =>
        simp only [↓reduceDIte, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.map_cons,
          List.sum_cons, ih']
        omega
  exact haux r.2 _

theorem mem_cfgNTOccList_iff (g : CFGInstance) {A rIdx : ℕ} :
    rIdx ∈ cfgNTOccList g A ↔
      rIdx < (cfgValidRules g).length ∧ A ∈ ruleRHSNTs ((cfgValidRules g).getD rIdx (0, [])) := by
  simp only [cfgNTOccList, List.mem_flatMap, List.mem_range]
  constructor
  · rintro ⟨i, hi, B, hB, hmem⟩
    split_ifs at hmem with heq
    · simp only [List.mem_singleton] at hmem
      simp only [beq_iff_eq] at heq
      subst hmem; subst heq; exact ⟨hi, hB⟩
    · simp at hmem
  · rintro ⟨hr, hA⟩
    exact ⟨rIdx, hr, A, hA, by simp⟩

theorem count_cfgNTOccList_eq (g : CFGInstance) (A : ℕ) {rIdx : ℕ}
    (hrIdx : rIdx < (cfgValidRules g).length) :
    (cfgNTOccList g A).count rIdx =
      (ruleRHSNTs ((cfgValidRules g).getD rIdx (0, []))).count A := by
  unfold cfgNTOccList
  have hper : ∀ i,
      ((ruleRHSNTs ((cfgValidRules g).getD i (0, []))).flatMap fun B =>
        if B == A then [i] else []).count rIdx =
      if i = rIdx then (ruleRHSNTs ((cfgValidRules g).getD i (0, []))).count A else 0 := by
    intro i
    induction ruleRHSNTs ((cfgValidRules g).getD i (0, [])) with
    | nil => simp
    | cons B Bs ih =>
      simp only [List.flatMap_cons, List.count_append, ih, List.count_cons]
      by_cases hBA : B = A <;> by_cases hir : i = rIdx <;> simp [hBA, hir]
      omega
  have hsum : ∀ (idxs : List ℕ),
      (idxs.flatMap fun i => (ruleRHSNTs ((cfgValidRules g).getD i (0, []))).flatMap fun B =>
        if B == A then [i] else []).count rIdx =
      (idxs.map fun i => if i = rIdx then
        (ruleRHSNTs ((cfgValidRules g).getD i (0, []))).count A else 0).sum := by
    intro idxs
    induction idxs with
    | nil => simp
    | cons i is ih =>
      simp only [List.flatMap_cons, List.count_append, ih, hper i, List.map_cons, List.sum_cons]
  rw [hsum]
  have hrange : ∀ n, rIdx < n →
      ((List.range n).map fun i => if i = rIdx then
        (ruleRHSNTs ((cfgValidRules g).getD i (0, []))).count A else 0).sum =
      (ruleRHSNTs ((cfgValidRules g).getD rIdx (0, []))).count A := by
    intro n
    induction n with
    | zero => intro h; omega
    | succ n ih =>
      intro hn
      rw [List.range_succ, List.map_append, List.sum_append]
      simp only [List.map_singleton, List.sum_singleton]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hn with hlt | rfl
      · rw [ih hlt, ite_eq_right_iff.mpr (fun h => by omega)]; omega
      · have h0 : ((List.range rIdx).map fun i => if i = rIdx then
            (ruleRHSNTs ((cfgValidRules g).getD i (0, []))).count A else 0).sum = 0 := by
          apply List.sum_eq_zero
          intro v hv; obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hv
          simp [show i ≠ rIdx by simp at hi; omega]
        rw [h0]; simp
  exact hrange _ hrIdx

theorem mem_cfgTermOccList_iff (g : CFGInstance) {σ rIdx : ℕ} :
    rIdx ∈ cfgTermOccList g σ ↔
      rIdx < (cfgValidRules g).length ∧ σ ∈ ruleRHSTerms ((cfgValidRules g).getD rIdx (0, [])) := by
  simp only [cfgTermOccList, List.mem_flatMap, List.mem_range]
  constructor
  · rintro ⟨i, hi, t, ht, hmem⟩
    split_ifs at hmem with heq
    · simp only [List.mem_singleton] at hmem
      simp only [beq_iff_eq] at heq
      subst hmem; subst heq; exact ⟨hi, ht⟩
    · simp at hmem
  · rintro ⟨hr, hσ⟩
    exact ⟨rIdx, hr, σ, hσ, by simp⟩

theorem mem_cfgLHSRulesList_iff (g : CFGInstance) {A rIdx : ℕ} :
    rIdx ∈ cfgLHSRulesList g A ↔
      rIdx < (cfgValidRules g).length ∧ ((cfgValidRules g).getD rIdx (0, [])).1 = A := by
  have _ := g.rules
  simp [cfgLHSRulesList]

theorem nodup_cfgLHSRulesList (g : CFGInstance) (A : ℕ) :
    (cfgLHSRulesList g A).Nodup := by
  have _ := g.rules
  exact List.Nodup.filter _ List.nodup_range

theorem decodeValidRule_input (g : CFGInstance) (r : ℕ × List (Bool × ℕ))
    (hr : r ∈ cfgValidRules g) :
    (decodeValidRule g r hr).input.val = r.1 := by
  have _ := g.numNT
  unfold decodeValidRule; rfl

theorem ruleRHSNTs_length_le_cfgTotalNTOcc (g : CFGInstance) {rIdx : ℕ}
    (hrIdx : rIdx < (cfgValidRules g).length) :
    (ruleRHSNTs ((cfgValidRules g).getD rIdx (0, []))).length ≤ cfgTotalNTOcc g := by
  rw [List.getD_eq_getElem _ _ hrIdx, cfgTotalNTOcc]
  exact List.single_le_sum (fun _ _ => Nat.zero_le _) _
    (List.mem_map.mpr ⟨(cfgValidRules g)[rIdx], List.getElem_mem hrIdx, rfl⟩)

end Papers.arxiv_1512_08168
