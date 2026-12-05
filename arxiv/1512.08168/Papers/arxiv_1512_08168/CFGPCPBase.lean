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
public import CslibFrontier.Computability.PostCorrespondence.Undecidable
public import Mathlib.Computability.Primrec.List

import Mathlib.Data.List.GetD

/-!
# Primitive-Recursive PCP-to-CFG Reduction Construction (`pcpToUnivCFG`)

Defines `instPrimcodableCFGInstance`, the primitive-recursive reduction `pcpToUnivCFG` from
binary Post Correspondence Problem to `CFGUniversality`, primitive-recursive list helpers
(`primrec_list_range`, `primrec_list_take`), and CFG derivation helper lemmas.
-/

public section

namespace Papers.arxiv_1512_08168

open Cslib.PostCorrespondence

/-! ### Theorem 4.2 (`CFG` Case): Undecidability of `CFGUniversality` and `CFGPangramCover` -/

/-- Canonical `Primcodable` equivalence for `CFGInstance`. -/
def cfgPrimEquiv :
    CFGInstance ≃ ℕ × ℕ × ℕ × List (ℕ × List (Bool × ℕ)) where
  toFun g := (g.alphaSize, g.numNT, g.initial, g.rules)
  invFun t := ⟨t.1, t.2.1, t.2.2.1, t.2.2.2⟩
  left_inv g := by cases g; rfl
  right_inv t := by rcases t with ⟨a, b, c, d⟩; rfl

/-- Canonical `Primcodable` instance on `CFGInstance`. -/
instance instPrimcodableCFGInstance : Primcodable CFGInstance :=
  Primcodable.ofEquiv _ cfgPrimEquiv

theorem primrec_cfg_mk :
    Primrec (fun t : ℕ × ℕ × ℕ × List (ℕ × List (Bool × ℕ)) =>
      CFGInstance.mk t.1 t.2.1 t.2.2.1 t.2.2.2) := by
  have h : Primrec cfgPrimEquiv.symm := Primrec.of_equiv_symm
  exact h

theorem primrec_cfg_alphaSize : Primrec CFGInstance.alphaSize :=
  Primrec.fst.comp Primrec.of_equiv

theorem primrec_cfg_numNT : Primrec CFGInstance.numNT :=
  Primrec.fst.comp (Primrec.snd.comp Primrec.of_equiv)

theorem primrec_cfg_initial : Primrec CFGInstance.initial :=
  Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.of_equiv))

theorem primrec_cfg_rules : Primrec CFGInstance.rules :=
  Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.of_equiv))

/-- Helper: primitive recursiveness of `List.range`. -/
theorem primrec_list_range : Primrec List.range :=
  Primrec.list_range

/-- Helper: primitive recursiveness of `List.take`. -/
theorem primrec_list_take {α : Type*} [Primcodable α] :
    Primrec₂ (List.take : ℕ → List α → List α) := by
  have h : Primrec fun p : ℕ × List α =>
      (List.range (min p.1 p.2.length)).flatMap fun i =>
        match p.2[i]? with
        | some x => [x]
        | none => [] := by
    have hmin : Primrec fun p : ℕ × List α => min p.1 p.2.length :=
      Primrec.ite (Primrec.nat_le.comp Primrec.fst (Primrec.list_length.comp Primrec.snd))
        Primrec.fst (Primrec.list_length.comp Primrec.snd)
    refine Primrec.list_flatMap (primrec_list_range.comp hmin) ?_
    have hget : Primrec (fun q : (ℕ × List α) × ℕ => q.1.2[q.2]?) :=
      Primrec.list_getElem?.comp (Primrec.snd.comp Primrec.fst) Primrec.snd
    exact ((Primrec.option_casesOn hget (Primrec.const ([] : List α))
      (Primrec.list_cons.comp Primrec.snd (Primrec.const [])).to₂).to₂).of_eq fun p i => by
        cases p.2[i]? <;> rfl
  refine h.to₂.of_eq fun n l => ?_
  have haux : ∀ (m : ℕ) (hm : m ≤ l.length),
      ((List.range m).flatMap fun j =>
        match l[j]? with | some x => [x] | none => []) = l.take m := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, ih (by omega),
        List.getElem?_eq_getElem (by omega), List.take_succ_eq_append_getElem (by omega)]
  rw [haux (min n l.length) (Nat.min_le_right _ _), List.take_eq_take_iff]
  simp

/-- Helper: encode a `Bool` as terminal `0` (`false`) or `1` (`true`). -/
@[expose] def boolToTerm (b : Bool) : Bool × ℕ := (false, if b then 1 else 0)

@[simp] theorem boolToTerm_false : boolToTerm false = (false, 0) := rfl

@[simp] theorem boolToTerm_true : boolToTerm true = (false, 1) := rfl

/-- Non-matching linear-CFG rules for one side (`top` or `bottom`) of a binary PCP instance `P`
(`nt = 9` for top mismatch, `nt = 10` for bottom mismatch). -/
@[expose] def pcpSideMismatchRules (nt : ℕ) (isTop : Bool) (P : List (Domino Bool)) :
    List (ℕ × List (Bool × ℕ)) :=
  let base1 : List (ℕ × List (Bool × ℕ)) :=
    [(nt, [(false, 0), (true, 7), (false, 2)]),
     (nt, [(false, 1), (true, 7), (false, 2)])]
  let perDom : List (ℕ × List (Bool × ℕ)) :=
    (List.range P.length).flatMap fun i =>
      match P[i]? with
      | none => []
      | some d =>
        let w := if isTop then d.top else d.bottom
        let peel := (nt, w.map boolToTerm ++ [(true, nt), (false, 3 + i)])
        let short := (List.range w.length).map fun j =>
          (nt, (w.take j).map boolToTerm ++ [(false, 2), (true, 8), (false, 3 + i)])
        let mis := (List.range w.length).map fun j =>
          let flip := !(w[j]?.getD false)
          (nt, (w.take j).map boolToTerm ++
            [boolToTerm flip, (true, 7), (false, 2), (true, 8), (false, 3 + i)])
        peel :: (short ++ mis)
  base1 ++ perDom

/-- Exact membership characterization of `pcpSideMismatchRules nt isTop P`. -/
theorem mem_pcpSideMismatchRules_iff {nt : ℕ} {isTop : Bool} {P : List (Domino Bool)}
    {r : ℕ × List (Bool × ℕ)} :
    r ∈ pcpSideMismatchRules nt isTop P ↔
      (r = (nt, [(false, 0), (true, 7), (false, 2)]) ∨
        r = (nt, [(false, 1), (true, 7), (false, 2)])) ∨
      ∃ i < P.length, r ∈ match P[i]? with
        | none => []
        | some d =>
          let w := if isTop then d.top else d.bottom
          (nt, w.map boolToTerm ++ [(true, nt), (false, 3 + i)]) ::
            (((List.range w.length).map fun j =>
                (nt, (w.take j).map boolToTerm ++ [(false, 2), (true, 8), (false, 3 + i)])) ++
              ((List.range w.length).map fun j =>
                let flip := !(w[j]?.getD false)
                (nt, (w.take j).map boolToTerm ++
                  [boolToTerm flip, (true, 7), (false, 2), (true, 8), (false, 3 + i)]))) := by
  simp only [pcpSideMismatchRules, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_flatMap, List.mem_range]

/-- Every rule in `pcpSideMismatchRules nt isTop P` has LHS nonterminal `nt`. -/
theorem fst_eq_of_mem_pcpSideMismatchRules {nt : ℕ} {isTop : Bool}
    {P : List (Domino Bool)} {r : ℕ × List (Bool × ℕ)}
    (h : r ∈ pcpSideMismatchRules nt isTop P) : r.1 = nt := by
  rw [mem_pcpSideMismatchRules_iff] at h
  rcases h with (rfl | rfl) | ⟨i, _, hi⟩
  · rfl
  · rfl
  · cases hget : P[i]? with
    | none => rw [hget] at hi; simp at hi
    | some d =>
      rw [hget] at hi
      simp only [List.mem_cons, List.mem_append, List.mem_map, List.mem_range] at hi
      rcases hi with rfl | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl

/-- Textbook reduction from binary Post's Correspondence Problem `P` to `CFGUniversality`:
`L(pcpToUnivCFG P) = Σ*` iff `¬ P.Solvable`. -/
@[expose] def pcpToUnivCFG (P : List (Domino Bool)) : CFGInstance :=
  let k := P.length
  let a := k + 3
  let startRules : List (ℕ × List (Bool × ℕ)) :=
    [(0, [(true, 1)]), (0, [(true, 2)]), (0, [(true, 3)]),
     (0, [(true, 4)]), (0, [(true, 5)]), (0, [(true, 9)]), (0, [(true, 10)])]
  let noHashRules : List (ℕ × List (Bool × ℕ)) :=
    (1, []) :: (List.range a).flatMap fun c =>
      if c == 2 then [] else [(1, [(false, c), (true, 1)])]
  let twoHashRules : List (ℕ × List (Bool × ℕ)) :=
    [(2, [(true, 6), (false, 2), (true, 6), (false, 2), (true, 6)])]
  let badLeftRules : List (ℕ × List (Bool × ℕ)) :=
    (List.range k).map fun i =>
      (3, [(true, 6), (false, 3 + i), (true, 6), (false, 2), (true, 6)])
  let badRightRules : List (ℕ × List (Bool × ℕ)) :=
    [(4, [(true, 6), (false, 2), (true, 6), (false, 0), (true, 6)]),
     (4, [(true, 6), (false, 2), (true, 6), (false, 1), (true, 6)])]
  let emptyRightRules : List (ℕ × List (Bool × ℕ)) :=
    [(5, [(true, 6), (false, 2)])]
  let anyAllRules : List (ℕ × List (Bool × ℕ)) :=
    (6, []) :: (List.range a).map fun c => (6, [(false, c), (true, 6)])
  let anyBitsRules : List (ℕ × List (Bool × ℕ)) :=
    [(7, []), (7, [(false, 0), (true, 7)]), (7, [(false, 1), (true, 7)])]
  let anyIdxRules : List (ℕ × List (Bool × ℕ)) :=
    (8, []) :: (List.range k).map fun i => (8, [(false, 3 + i), (true, 8)])
  { alphaSize := a
    numNT := 10
    initial := 0
    rules :=
      startRules ++ noHashRules ++ twoHashRules ++ badLeftRules ++ badRightRules ++
      emptyRightRules ++ anyAllRules ++ anyBitsRules ++ anyIdxRules ++
      pcpSideMismatchRules 9 true P ++ pcpSideMismatchRules 10 false P }

/-- Alphabet size projection of `pcpToUnivCFG P`. -/
@[simp] theorem pcpToUnivCFG_alphaSize (P : List (Domino Bool)) :
    (pcpToUnivCFG P).alphaSize = P.length + 3 := rfl

/-- Nonterminal count projection of `pcpToUnivCFG P`. -/
@[simp] theorem pcpToUnivCFG_numNT (P : List (Domino Bool)) :
    (pcpToUnivCFG P).numNT = 10 := rfl

/-- Start nonterminal index projection of `pcpToUnivCFG P`. -/
@[simp] theorem pcpToUnivCFG_initial (P : List (Domino Bool)) :
    (pcpToUnivCFG P).initial = 0 := rfl

/-- Production list projection of `pcpToUnivCFG P`. -/
theorem pcpToUnivCFG_rules (P : List (Domino Bool)) :
    (pcpToUnivCFG P).rules =
      [(0, [(true, 1)]), (0, [(true, 2)]), (0, [(true, 3)]),
       (0, [(true, 4)]), (0, [(true, 5)]), (0, [(true, 9)]), (0, [(true, 10)])] ++
      ((1, []) :: (List.range (P.length + 3)).flatMap fun c =>
        if c == 2 then [] else [(1, [(false, c), (true, 1)])]) ++
      [(2, [(true, 6), (false, 2), (true, 6), (false, 2), (true, 6)])] ++
      ((List.range P.length).map fun i =>
        (3, [(true, 6), (false, 3 + i), (true, 6), (false, 2), (true, 6)])) ++
      [(4, [(true, 6), (false, 2), (true, 6), (false, 0), (true, 6)]),
       (4, [(true, 6), (false, 2), (true, 6), (false, 1), (true, 6)])] ++
      [(5, [(true, 6), (false, 2)])] ++
      ((6, []) :: (List.range (P.length + 3)).map fun c => (6, [(false, c), (true, 6)])) ++
      [(7, []), (7, [(false, 0), (true, 7)]), (7, [(false, 1), (true, 7)])] ++
      ((8, []) :: (List.range P.length).map fun i => (8, [(false, 3 + i), (true, 8)])) ++
      pcpSideMismatchRules 9 true P ++ pcpSideMismatchRules 10 false P := rfl

theorem primrec_pcpSideMismatchRules (nt : ℕ) (isTop : Bool) :
    Primrec (pcpSideMismatchRules nt isTop) := by
  unfold pcpSideMismatchRules
  refine Primrec.list_append.comp (Primrec.const _) ?_
  refine Primrec.list_flatMap (primrec_list_range.comp Primrec.list_length) ?_
  have hget : Primrec (fun p : List (Domino Bool) × ℕ => p.1[p.2]?) :=
    Primrec.list_getElem?.comp Primrec.fst Primrec.snd
  refine ((Primrec.option_casesOn hget
    (Primrec.const ([] : List (ℕ × List (Bool × ℕ))))
    (g := fun (q : List (Domino Bool) × ℕ) (d : Domino Bool) =>
      let w := if isTop then d.top else d.bottom
      let peel := (nt, w.map boolToTerm ++ [(true, nt), (false, 3 + q.2)])
      let short := (List.range w.length).map fun j =>
        (nt, (w.take j).map boolToTerm ++ [(false, 2), (true, 8), (false, 3 + q.2)])
      let mis := (List.range w.length).map fun j =>
        let flip := !(w[j]?.getD false)
        (nt, (w.take j).map boolToTerm ++
          [boolToTerm flip, (true, 7), (false, 2), (true, 8), (false, 3 + q.2)])
      peel :: (short ++ mis)) ?_).to₂).of_eq fun P i => by cases P[i]? <;> rfl
  -- Parameter is `((P, i), d)`
  have hi : Primrec (fun q : (List (Domino Bool) × ℕ) × Domino Bool => q.1.2) :=
    Primrec.snd.comp Primrec.fst
  have hw : Primrec (fun q : (List (Domino Bool) × ℕ) × Domino Bool =>
      if isTop then q.2.top else q.2.bottom) := by
    cases isTop
    · exact Domino.primrec_bottom.comp Primrec.snd
    · exact Domino.primrec_top.comp Primrec.snd
  have hb2t : Primrec boolToTerm := Primrec.dom_finite _
  have hmapW : Primrec (fun l : List Bool => l.map boolToTerm) :=
    Primrec.list_map Primrec.id (hb2t.comp Primrec.snd).to₂
  have hidxSym : Primrec (fun q : (List (Domino Bool) × ℕ) × Domino Bool =>
      (false, 3 + q.1.2)) :=
    Primrec.pair (Primrec.const false) (Primrec.nat_add.comp (Primrec.const 3) hi)
  have hpeel : Primrec (fun q : (List (Domino Bool) × ℕ) × Domino Bool =>
      (nt, (if isTop then q.2.top else q.2.bottom).map boolToTerm ++
        [(true, nt), (false, 3 + q.1.2)])) :=
    Primrec.pair (Primrec.const nt)
      (Primrec.list_append.comp (hmapW.comp hw)
        (Primrec.list_cons.comp (Primrec.const (true, nt))
          (Primrec.list_cons.comp hidxSym (Primrec.const []))))
  have hshort : Primrec (fun q : (List (Domino Bool) × ℕ) × Domino Bool =>
      (List.range (if isTop then q.2.top else q.2.bottom).length).map fun j =>
        (nt, ((if isTop then q.2.top else q.2.bottom).take j).map boolToTerm ++
          [(false, 2), (true, 8), (false, 3 + q.1.2)])) := by
    refine Primrec.list_map (primrec_list_range.comp (Primrec.list_length.comp hw)) ?_
    have htake : Primrec (fun r : ((List (Domino Bool) × ℕ) × Domino Bool) × ℕ =>
        ((if isTop then r.1.2.top else r.1.2.bottom).take r.2).map boolToTerm) :=
      hmapW.comp (primrec_list_take.comp Primrec.snd (hw.comp Primrec.fst))
    have htail : Primrec (fun r : ((List (Domino Bool) × ℕ) × Domino Bool) × ℕ =>
        [(false, 2), (true, 8), (false, 3 + r.1.1.2)]) :=
      Primrec.list_cons.comp (Primrec.const (false, 2))
        (Primrec.list_cons.comp (Primrec.const (true, 8))
          (Primrec.list_cons.comp (hidxSym.comp Primrec.fst) (Primrec.const [])))
    exact (Primrec.pair (Primrec.const nt) (Primrec.list_append.comp htake htail)).to₂
  have hmis : Primrec (fun q : (List (Domino Bool) × ℕ) × Domino Bool =>
      (List.range (if isTop then q.2.top else q.2.bottom).length).map fun j =>
        (nt, ((if isTop then q.2.top else q.2.bottom).take j).map boolToTerm ++
          [boolToTerm !((if isTop then q.2.top else q.2.bottom)[j]?.getD false),
           (true, 7), (false, 2), (true, 8), (false, 3 + q.1.2)])) := by
    refine Primrec.list_map (primrec_list_range.comp (Primrec.list_length.comp hw)) ?_
    have htake : Primrec (fun r : ((List (Domino Bool) × ℕ) × Domino Bool) × ℕ =>
        ((if isTop then r.1.2.top else r.1.2.bottom).take r.2).map boolToTerm) :=
      hmapW.comp (primrec_list_take.comp Primrec.snd (hw.comp Primrec.fst))
    have hbit : Primrec (fun r : ((List (Domino Bool) × ℕ) × Domino Bool) × ℕ =>
        boolToTerm !((if isTop then r.1.2.top else r.1.2.bottom)[r.2]?.getD false)) := by
      have hopt : Primrec (fun r : ((List (Domino Bool) × ℕ) × Domino Bool) × ℕ =>
          (if isTop then r.1.2.top else r.1.2.bottom)[r.2]?) :=
        Primrec.list_getElem?.comp (hw.comp Primrec.fst) Primrec.snd
      have hgetD : Primrec (fun o : Option Bool => boolToTerm !(o.getD false)) :=
        Primrec.dom_finite _
      exact hgetD.comp hopt
    have htail : Primrec (fun r : ((List (Domino Bool) × ℕ) × Domino Bool) × ℕ =>
        [boolToTerm !((if isTop then r.1.2.top else r.1.2.bottom)[r.2]?.getD false),
         (true, 7), (false, 2), (true, 8), (false, 3 + r.1.1.2)]) :=
      Primrec.list_cons.comp hbit
        (Primrec.list_cons.comp (Primrec.const (true, 7))
          (Primrec.list_cons.comp (Primrec.const (false, 2))
            (Primrec.list_cons.comp (Primrec.const (true, 8))
              (Primrec.list_cons.comp (hidxSym.comp Primrec.fst) (Primrec.const [])))))
    exact (Primrec.pair (Primrec.const nt) (Primrec.list_append.comp htake htail)).to₂
  exact (Primrec.list_cons.comp hpeel (Primrec.list_append.comp hshort hmis)).to₂

theorem primrec_pcpToUnivCFG : Primrec pcpToUnivCFG := by
  unfold pcpToUnivCFG
  have hk : Primrec (fun P : List (Domino Bool) => P.length) := Primrec.list_length
  have ha : Primrec (fun P : List (Domino Bool) => P.length + 3) :=
    Primrec.nat_add.comp hk (Primrec.const 3)
  have hnoHash : Primrec (fun P : List (Domino Bool) =>
      (1, ([] : List (Bool × ℕ))) :: (List.range (P.length + 3)).flatMap fun c =>
        if c == 2 then [] else [(1, [(false, c), (true, 1)])]) := by
    refine Primrec.list_cons.comp (Primrec.const _) ?_
    refine Primrec.list_flatMap (primrec_list_range.comp ha) ?_
    have hbody : Primrec (fun p : List (Domino Bool) × ℕ =>
        if p.2 = 2 then ([] : List (ℕ × List (Bool × ℕ)))
        else [(1, [(false, p.2), (true, 1)])]) :=
      Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const 2)) (Primrec.const [])
        (Primrec.list_cons.comp
          (Primrec.pair (Primrec.const 1)
            (Primrec.list_cons.comp (Primrec.pair (Primrec.const false) Primrec.snd)
              (Primrec.const [(true, 1)])))
          (Primrec.const []))
    exact hbody.to₂.of_eq fun _ c => by simp [beq_iff_eq]
  have hbadLeft : Primrec (fun P : List (Domino Bool) =>
      (List.range P.length).map fun i =>
        (3, [(true, 6), (false, 3 + i), (true, 6), (false, 2), (true, 6)])) := by
    refine Primrec.list_map (primrec_list_range.comp hk) ?_
    exact Primrec.pair (Primrec.const 3)
      (Primrec.list_cons.comp (Primrec.const (true, 6))
        (Primrec.list_cons.comp
          (Primrec.pair (Primrec.const false) (Primrec.nat_add.comp (Primrec.const 3) Primrec.snd))
          (Primrec.const [(true, 6), (false, 2), (true, 6)])))
  have hanyAll : Primrec (fun P : List (Domino Bool) =>
      (6, ([] : List (Bool × ℕ))) :: (List.range (P.length + 3)).map fun c =>
        (6, [(false, c), (true, 6)])) := by
    refine Primrec.list_cons.comp (Primrec.const _) ?_
    refine Primrec.list_map (primrec_list_range.comp ha) ?_
    exact Primrec.pair (Primrec.const 6)
      (Primrec.list_cons.comp (Primrec.pair (Primrec.const false) Primrec.snd)
        (Primrec.const [(true, 6)]))
  have hanyIdx : Primrec (fun P : List (Domino Bool) =>
      (8, ([] : List (Bool × ℕ))) :: (List.range P.length).map fun i =>
        (8, [(false, 3 + i), (true, 8)])) := by
    refine Primrec.list_cons.comp (Primrec.const _) ?_
    refine Primrec.list_map (primrec_list_range.comp hk) ?_
    exact Primrec.pair (Primrec.const 8)
      (Primrec.list_cons.comp
        (Primrec.pair (Primrec.const false) (Primrec.nat_add.comp (Primrec.const 3) Primrec.snd))
        (Primrec.const [(true, 8)]))
  have hrules : Primrec (fun P : List (Domino Bool) => (pcpToUnivCFG P).rules) := by
    unfold pcpToUnivCFG
    exact Primrec.list_append.comp
      (Primrec.list_append.comp
        (Primrec.list_append.comp
          (Primrec.list_append.comp
            (Primrec.list_append.comp
              (Primrec.list_append.comp
                (Primrec.list_append.comp
                  (Primrec.list_append.comp
                    (Primrec.list_append.comp
                      (Primrec.list_append.comp (Primrec.const _) hnoHash)
                      (Primrec.const _))
                    hbadLeft)
                  (Primrec.const _))
                (Primrec.const _))
              hanyAll)
            (Primrec.const _))
          hanyIdx)
        (primrec_pcpSideMismatchRules 9 true))
      (primrec_pcpSideMismatchRules 10 false)
  exact primrec_cfg_mk.comp (Primrec.pair ha
    (Primrec.pair (Primrec.const 10) (Primrec.pair (Primrec.const 0) hrules)))

/-- First mismatch lemma for non-prefix lists over `Bool`. -/
theorem exists_first_mismatch_of_not_prefix :
    ∀ {p u : List Bool}, ¬ (p <+: u) →
      (∃ j < p.length, u = p.take j) ∨
      (∃ (j : ℕ) (hj : j < p.length) (rest : List Bool),
        u = p.take j ++ [!p[j]] ++ rest)
  | [], u, h => absurd (List.nil_prefix) h
  | a :: p, [], _ => Or.inl ⟨0, Nat.succ_pos _, rfl⟩
  | a :: p, b :: u, h => by
    by_cases hab : a = b
    · subst hab
      have hnp : ¬ (p <+: u) := fun hp => h (List.cons_prefix_cons.mpr ⟨rfl, hp⟩)
      rcases exists_first_mismatch_of_not_prefix hnp with ⟨j, hj, hu⟩ | ⟨j, hj, rest, hu⟩
      · exact Or.inl ⟨j + 1, Nat.succ_lt_succ hj, by simp [hu]⟩
      · exact Or.inr ⟨j + 1, Nat.succ_lt_succ hj, rest, by simp [hu]⟩
    · have hb : b = !a := by cases a <;> cases b <;> simp_all
      exact Or.inr ⟨0, Nat.succ_pos _, u, by simp [hb]⟩

/-- Helper: map `Bool` to `Fin (k + 3)`. -/
@[expose] def boolToFin (k : ℕ) (b : Bool) : Fin (k + 3) :=
  ⟨if b then 1 else 0, by split_ifs <;> omega⟩

/-- Helper: convert `List (Fin k)` to reversed index terminals over `Fin (k + 3)`. -/
@[expose] def idxToRevFin (k : ℕ) (is : List (Fin k)) : List (Fin (k + 3)) :=
  is.reverse.map fun i => ⟨3 + i.val, by omega⟩

@[simp] theorem idxToRevFin_nil (k : ℕ) : idxToRevFin k [] = [] := rfl

@[simp] theorem idxToRevFin_cons (k : ℕ) (i : Fin k) (is : List (Fin k)) :
    idxToRevFin k (i :: is) = idxToRevFin k is ++ [⟨3 + i.val, by omega⟩] := by
  simp [idxToRevFin]

@[simp] theorem idxToRevFin_append (k : ℕ) (is js : List (Fin k)) :
    idxToRevFin k (is ++ js) = idxToRevFin k js ++ idxToRevFin k is := by
  simp [idxToRevFin]

theorem idxToRevFin_reverse (k : ℕ) (is : List (Fin k)) :
    idxToRevFin k is.reverse = is.map fun i => ⟨3 + i.val, by omega⟩ := by
  simp [idxToRevFin]

theorem boolToFin_injective (k : ℕ) : Function.Injective (boolToFin k) := by
  intro a b h
  cases a <;> cases b <;> simp [boolToFin] at h ⊢

theorem idxToRevFin_injective (k : ℕ) : Function.Injective (idxToRevFin k) := by
  intro is js h
  have hinj : Function.Injective (fun i : Fin k => (⟨3 + i.val, by omega⟩ : Fin (k + 3))) := by
    intro i j hij
    exact Fin.ext (by have := congrArg Fin.val hij; dsimp at this; omega)
  exact List.reverse_injective (List.map_injective_iff.mpr hinj h)

/-- Every terminal string `z` generated from a valid sentential form decomposes via rules of
`g.toCFG`. Helper: single rule derivation step. -/
theorem cfg_single_derives {a m : ℕ} {g : CFGInstance} (_ha : g.alphaSize = a)
    (_hm : g.numNT = m) (r : ContextFreeRule (Fin g.alphaSize) (Fin (g.numNT + 1)))
    (hr : r ∈ g.toCFG.rules) :
    g.toCFG.Derives [.nonterminal r.input] r.output :=
  Relation.ReflTransGen.single ⟨r, hr, ContextFreeRule.Rewrites.input_output⟩

/-- Helper: any derivation from `α ++ β` splits into derivations from `α` and `β`. -/
private theorem cfg_derives_append_split {T : Type*} {G : ContextFreeGrammar T}
    {α β z : List (Symbol T G.NT)} (hd : G.Derives (α ++ β) z) :
    ∃ u v, G.Derives α u ∧ G.Derives β v ∧ z = u ++ v := by
  have hgen : ∀ s, G.Derives s z → ∀ α β, s = α ++ β →
      ∃ u v, G.Derives α u ∧ G.Derives β v ∧ z = u ++ v := by
    intro s h
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl =>
      intro α β hs
      exact ⟨α, β, .refl _, .refl _, hs⟩
    | @head s₁ s₂ hprod _ ih =>
      intro α β hs
      obtain ⟨r, hr, hrew⟩ := hprod
      obtain ⟨p, q, hpq, hs2⟩ := hrew.exists_parts
      rw [hs] at hpq
      rcases List.append_eq_append_iff.mp (by simpa [List.append_assoc] using hpq) with
        ⟨t, ht1, ht2⟩ | ⟨t, ht1, ht2⟩
      · have hrew' : r.Rewrites β (t ++ r.output ++ q) := by
          rw [ht2]
          simpa [List.append_assoc] using ContextFreeRule.rewrites_of_exists_parts r t q
        obtain ⟨u, v, hu, hv, hz⟩ := ih α (t ++ r.output ++ q)
          (by rw [hs2, ht1]; simp [List.append_assoc])
        exact ⟨u, v, hu, ContextFreeGrammar.Produces.trans_derives ⟨r, hr, hrew'⟩ hv, hz⟩
      · cases t with
        | nil =>
          simp only [List.append_nil] at ht1
          simp only [List.nil_append] at ht2
          have hrew' : r.Rewrites β (r.output ++ q) := by
            rw [← ht2]
            simpa using ContextFreeRule.rewrites_of_exists_parts r [] q
          obtain ⟨u, v, hu, hv, hz⟩ := ih α (r.output ++ q) (by simp [hs2, ht1, List.append_assoc])
          exact ⟨u, v, hu, ContextFreeGrammar.Produces.trans_derives ⟨r, hr, hrew'⟩ hv, hz⟩
        | cons x xs =>
          have hx : x = Symbol.nonterminal r.input ∧ xs ++ β = q := by
            simpa [List.cons_append] using ht2.symm
          have hrew' : r.Rewrites α (p ++ r.output ++ xs) := by
            rw [ht1, hx.1]
            simpa [List.append_assoc] using ContextFreeRule.rewrites_of_exists_parts r p xs
          obtain ⟨u, v, hu, hv, hz⟩ := ih (p ++ r.output ++ xs) β
            (by rw [hs2, ← hx.2]; simp [List.append_assoc])
          exact ⟨u, v, ContextFreeGrammar.Produces.trans_derives ⟨r, hr, hrew'⟩ hu, hv, hz⟩
  exact hgen (α ++ β) hd α β rfl

/-- Helper: any derivation from `u ++ v` to terminals splits into derivations from `u` and `v`. -/
theorem cfg_derives_append_terminals {T : Type*} {G : ContextFreeGrammar T}
    {α β : List (Symbol T G.NT)} {w : List T}
    (hd : G.Derives (α ++ β) (w.map .terminal)) :
    ∃ w₁ w₂ : List T, w = w₁ ++ w₂ ∧ G.Derives α (w₁.map .terminal) ∧
      G.Derives β (w₂.map .terminal) := by
  obtain ⟨u, v, hu, hv, hEq⟩ := cfg_derives_append_split hd
  have hu_t : ∀ s ∈ u, ∃ t, s = .terminal t := by
    intro s hs
    have hmem : s ∈ w.map Symbol.terminal := hEq ▸ List.mem_append_left v hs
    obtain ⟨t, -, rfl⟩ := List.mem_map.mp hmem
    exact ⟨t, rfl⟩
  have hv_t : ∀ s ∈ v, ∃ t, s = .terminal t := by
    intro s hs
    have hmem : s ∈ w.map Symbol.terminal := hEq ▸ List.mem_append_right u hs
    obtain ⟨t, -, rfl⟩ := List.mem_map.mp hmem
    exact ⟨t, rfl⟩
  have extract : ∀ l : List (Symbol T G.NT), (∀ s ∈ l, ∃ t, s = .terminal t) →
      ∃ wl : List T, l = wl.map .terminal := by
    intro l
    induction l with
    | nil => intro _; exact ⟨[], rfl⟩
    | cons s l ih =>
      intro hl
      obtain ⟨t, rfl⟩ := hl s List.mem_cons_self
      obtain ⟨wl, rfl⟩ := ih fun s' hs' => hl s' (List.mem_cons_of_mem _ hs')
      exact ⟨t :: wl, rfl⟩
  obtain ⟨w₁, rfl⟩ := extract u hu_t
  obtain ⟨w₂, rfl⟩ := extract v hv_t
  rw [← List.map_append] at hEq
  have hw_eq : w = w₁ ++ w₂ :=
    List.map_injective_iff.mpr (fun _ _ h => Symbol.terminal.inj h) hEq
  exact ⟨w₁, w₂, hw_eq, hu, hv⟩

/-- Helper: terminal symbol derives only itself. -/
theorem cfg_derives_terminal_singleton {T : Type*} {G : ContextFreeGrammar T}
    {t : T} {w : List T} (hd : G.Derives [.terminal t] (w.map .terminal)) : w = [t] := by
  rcases hd.eq_or_head with h | ⟨v, hprod, _⟩
  · cases w with
    | nil => simp at h
    | cons a l =>
      simp only [List.map_cons, List.cons.injEq, Symbol.terminal.injEq, List.nil_eq,
        List.map_eq_nil_iff] at h
      exact by rw [h.1, h.2]
  · obtain ⟨r, _, hmem⟩ := hprod.exists_nonterminal_input_mem
    simp at hmem

/-- Helper: a derivation from `[.nonterminal A]` to terminals must apply some rule with LHS `A`. -/
theorem cfg_derives_nonterminal_elim {T : Type*} {G : ContextFreeGrammar T}
    {A : G.NT} {w : List T} (hd : G.Derives [.nonterminal A] (w.map .terminal)) :
    ∃ r ∈ G.rules, r.input = A ∧ G.Derives r.output (w.map .terminal) := by
  rcases hd.eq_or_head with h | ⟨v, ⟨r, hr, hrew⟩, hrest⟩
  · cases w <;> simp at h
  · obtain ⟨p, q, hpq, hv⟩ := hrew.exists_parts
    cases p with
    | nil =>
      cases q with
      | nil =>
        simp only [List.nil_append, List.append_nil, List.cons.injEq,
          Symbol.nonterminal.injEq, and_true] at hpq
        simp only [List.nil_append, List.append_nil] at hv
        exact ⟨r, hr, hpq.symm, hv ▸ hrest⟩
      | cons _ _ =>
        have hlen := congrArg List.length hpq
        simp at hlen
    | cons _ _ =>
      have hlen := congrArg List.length hpq
      simp at hlen

end Papers.arxiv_1512_08168
