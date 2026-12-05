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
public import Papers.arxiv_1512_08168.CFGMembership
public import Papers.arxiv_1512_08168.SPT2LinearTime
public import CslibFrontier.Computability.Complexity.Problems.NAEThreeSAT
public import CslibFrontier.Computability.Complexity.Problems.SAT
public import CslibFrontier.Computability.Complexity.Reduction
public import CslibFrontier.Logics.Propositional.CNF

import CslibFrontier.Computability.Complexity.Classes.NP.Witness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Sort
import Mathlib.Tactic.Linarith

/-!
# Strictly Piecewise Testable Languages: `Betweenness` and `3-SPT` (Section 6)

Formalization of Section 6 of Kazuhiro Inaba, *Quick Brown Fox in Formal Languages*
(`arXiv:1512.08168`, `main.tex:409-472`):

* **Proposition 6.1 (`main.tex:425-445`)**: proved in `SPT2LinearTime.lean`
  (`spt2PerfectPangram_uniformLinearTime`, `spt2Pangram_uniformLinearTime`,
  `spt2PerfectPangram_mem_P`, `spt2Pangram_mem_P`).
* **Theorem 6.2 (`main.tex:450-467`)**: both `SPTPerfectPangram 3` and `SPTPangram 3` are
  `NP`-complete. We prove `NP`-hardness of Opatrný's **Betweenness** problem [Opatrny79]
  directly from `Cslib.Complexity.NAEEUThreeSAT_npHard` (with an explicit modular spacing rank
  assignment) and then apply Inaba's four-forbidden-subsequence reduction
  `[a, c, b], [c, a, b], [b, a, c], [b, c, a]` to `3-SPT`.

## Main definitions

* `BetweennessInstance`, `encBetweenness`, `Betweenness`: total-ordering betweenness problem.
* `naeToBetweenness`: polynomial-time reduction from `NAEEUThreeSAT` to `Betweenness`.
* `betweennessToSPT3`: Inaba's reduction from `Betweenness` to `3-SPT`.

## Main results

* `betweenness_npHard`, `betweenness_npComplete`: Opatrný's `NP`-completeness of `Betweenness`.
* `spt3PerfectPangram_mem_NP`, `spt3PerfectPangram_npHard`, `spt3PerfectPangram_npComplete`,
  `spt3Pangram_npComplete`: **Theorem 6.2** and **Table 1**.
-/

public section

namespace Papers.arxiv_1512_08168

open Turing.MultiTapeTM ComputableInPolyTime Cslib.Complexity Cslib.Logic.PL

/-! ### The Betweenness Problem (`Opatrny79`, `main.tex:457-460`) -/

/-- An instance of the Betweenness problem: a finite ground set `Fin numElems` together with a
list of ordering triples `(a, b, c)` requiring `b` to lie strictly between `a` and `c` in a
total ordering (`main.tex:457-460`). -/
@[ext]
structure BetweennessInstance where
  /-- Number of elements `|Σ|`. -/
  numElems : ℕ
  /-- Betweenness constraints `(a, b, c)` requiring `a < b < c ∨ c < b < a`. -/
  triples : List (ℕ × ℕ × ℕ)
  deriving DecidableEq, Repr, Inhabited

/-- A total ordering `rank : Fin b.numElems → ℕ` (injective) satisfies every betweenness
constraint `(a, b, c)` in `b.triples`. -/
def Betweenness : Set BetweennessInstance :=
  {b | ∃ rank : Fin b.numElems → ℕ, Function.Injective rank ∧
    ∀ t ∈ b.triples, ∃ (ha : t.1 < b.numElems) (hb : t.2.1 < b.numElems) (hc : t.2.2 < b.numElems),
      (rank ⟨t.1, ha⟩ < rank ⟨t.2.1, hb⟩ ∧ rank ⟨t.2.1, hb⟩ < rank ⟨t.2.2, hc⟩) ∨
      (rank ⟨t.2.2, hc⟩ < rank ⟨t.2.1, hb⟩ ∧ rank ⟨t.2.1, hb⟩ < rank ⟨t.1, ha⟩)}

theorem mem_betweenness_iff {b : BetweennessInstance} :
    b ∈ Betweenness ↔
      ∃ rank : Fin b.numElems → ℕ, Function.Injective rank ∧
        ∀ t ∈ b.triples,
          ∃ (ha : t.1 < b.numElems) (hb : t.2.1 < b.numElems) (hc : t.2.2 < b.numElems),
            (rank ⟨t.1, ha⟩ < rank ⟨t.2.1, hb⟩ ∧ rank ⟨t.2.1, hb⟩ < rank ⟨t.2.2, hc⟩) ∨
            (rank ⟨t.2.2, hc⟩ < rank ⟨t.2.1, hb⟩ ∧ rank ⟨t.2.1, hb⟩ < rank ⟨t.1, ha⟩) := by
  rfl

private abbrev betwFieldsEnc : (ℕ × List (ℕ × ℕ × ℕ)) ↪ List Bool :=
  encPair encUnary (encList (encPair encNat (encPair encNat encNat)))

private def betwToTuple (b : BetweennessInstance) : ℕ × List (ℕ × ℕ × ℕ) :=
  (b.numElems, b.triples)

private theorem betwToTuple_injective : Function.Injective betwToTuple := by
  intro a b h
  rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩
  simp only [betwToTuple, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl⟩; rfl

/-- Canonical binary encoding of `BetweennessInstance` (with `numElems` in unary). -/
def encBetweenness : BetweennessInstance ↪ List Bool :=
  ⟨fun b => betwFieldsEnc (betwToTuple b), betwFieldsEnc.injective.comp betwToTuple_injective⟩

@[fun_prop]
private theorem computableInPolyTime_betw_numElems :
    ComputableInPolyTime BetweennessInstance.numElems encBetweenness encUnary :=
  (ComputableInPolyTime.of_eq (f := betwToTuple) (fun _ => rfl)).fst'

@[fun_prop]
private theorem computableInPolyTime_betw_triples :
    ComputableInPolyTime BetweennessInstance.triples encBetweenness
      (encList (encPair encNat (encPair encNat encNat))) :=
  (ComputableInPolyTime.of_eq (f := betwToTuple) (fun _ => rfl)).snd'

@[fun_prop]
private theorem computableInPolyTime_betw_mk {γ : Type} {encIn : γ ↪ List Bool}
    {n : γ → ℕ} {ts : γ → List (ℕ × ℕ × ℕ)}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hts : ComputableInPolyTime ts encIn (encList (encPair encNat (encPair encNat encNat)))) :
    ComputableInPolyTime (fun x => BetweennessInstance.mk (n x) (ts x)) encIn encBetweenness :=
  (ComputableInPolyTime.of_eq
    (f := fun t : ℕ × List (ℕ × ℕ × ℕ) => BetweennessInstance.mk t.1 t.2) (fun _ => rfl)).comp
    (hn.prod hts)

/-! ### `NP`-Hardness of `Betweenness` from `NAEEUThreeSAT` -/

/-- Duplicate-free list of variables occurring in `φ : CNF ℕ`. -/
private def cnfDistinctVars (φ : CNF ℕ) : List ℕ :=
  let vs := φ.flatMap (List.map Prod.fst)
  selectDistinct vs (List.replicate vs.length true)

private theorem nodup_cnfDistinctVars (φ : CNF ℕ) : (cnfDistinctVars φ).Nodup := by
  unfold cnfDistinctVars
  exact nodup_selectDistinct _ _

private theorem mem_cnfDistinctVars_iff (φ : CNF ℕ) (v : ℕ) :
    v ∈ cnfDistinctVars φ ↔ ∃ c ∈ φ, ∃ b : Bool, (v, b) ∈ c := by
  unfold cnfDistinctVars
  rw [mem_selectDistinct_replicate]
  simp only [List.mem_flatMap, List.mem_map, Prod.exists]
  constructor
  · rintro ⟨c, hc, x, b, hmem, rfl⟩
    exact ⟨c, hc, b, hmem⟩
  · rintro ⟨c, hc, b, hmem⟩
    exact ⟨c, hc, v, b, hmem, rfl⟩

/-- First index of `x` in `l`, or `l.length` if absent (polynomial-time helper). -/
private def idxOfRaw (l : List ℕ) (x : ℕ) : ℕ :=
  ((List.range l.length).filter fun i => l.getD i 0 == x).getD 0 l.length

private theorem idxOfRaw_eq_idxOf (l : List ℕ) (x : ℕ) :
    idxOfRaw l x = l.idxOf x := by
  unfold idxOfRaw
  by_cases hx : x ∈ l
  · set idx := l.idxOf x
    have hidx_lt : idx < l.length := List.idxOf_lt_length_iff.mpr hx
    have hidx_mem : idx ∈ (List.range l.length).filter fun i => l.getD i 0 == x := by
      rw [List.mem_filter, List.mem_range, beq_iff_eq, List.getD_eq_getElem _ 0 hidx_lt]
      exact ⟨hidx_lt, List.getElem_idxOf hidx_lt⟩
    have hne : ((List.range l.length).filter fun i => l.getD i 0 == x) ≠ [] :=
      List.ne_nil_of_mem hidx_mem
    have hpos : 0 < ((List.range l.length).filter fun i => l.getD i 0 == x).length :=
      List.length_pos_of_ne_nil hne
    rw [List.getD_eq_getElem _ _ hpos]
    set j := ((List.range l.length).filter fun i => l.getD i 0 == x)[0]'hpos
    have hj_mem : j ∈ (List.range l.length).filter fun i => l.getD i 0 == x := List.getElem_mem hpos
    rw [List.mem_filter, List.mem_range, beq_iff_eq] at hj_mem
    have hj_get : l[j]'hj_mem.1 = x := by
      have h2 := hj_mem.2
      rwa [List.getD_eq_getElem _ 0 hj_mem.1] at h2
    have hle1 : idx ≤ j := by
      have haux : ∀ (xs : List ℕ) (k : ℕ) (hk : k < xs.length),
          xs.idxOf (xs[k]'hk) ≤ k := by
        intro xs
        induction xs with
        | nil => intro k hk; simp at hk
        | cons a as ih =>
          intro k hk
          cases k with
          | zero => simp
          | succ k' =>
            simp only [List.getElem_cons_succ]
            by_cases hax : a = as[k']'(Nat.lt_of_succ_lt_succ hk)
            · rw [← hax, List.idxOf_cons_self]; exact Nat.zero_le _
            · rw [List.idxOf_cons_ne _ hax]
              exact Nat.succ_le_succ (ih k' (Nat.lt_of_succ_lt_succ hk))
      simpa [idx, hj_get] using haux l j hj_mem.1
    have hsorted : ((List.range l.length).filter fun i => l.getD i 0 == x).Pairwise (· < ·) :=
      List.Pairwise.filter _ List.pairwise_lt_range
    have hle2 : j ≤ idx := by
      obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.mp hidx_mem
      cases k with
      | zero => exact le_of_eq hkeq
      | succ k' =>
        have := List.pairwise_iff_getElem.mp hsorted 0 (k' + 1) hpos hk (Nat.zero_lt_succ k')
        rw [hkeq] at this
        exact le_of_lt this
    omega
  · have hemp : ((List.range l.length).filter fun i => l.getD i 0 == x) = [] := by
      rw [List.filter_eq_nil_iff]
      intro i hi
      have hilt : i < l.length := List.mem_range.mp hi
      rw [List.getD_eq_getElem _ 0 hilt, beq_iff_eq]
      intro heq
      exact hx (heq ▸ List.getElem_mem hilt)
    have hlen : l.idxOf x = l.length := by
      have hle := List.idxOf_le_length (l := l) (a := x)
      have hge : l.length ≤ l.idxOf x := by
        by_contra hlt
        exact hx (List.idxOf_lt_length_iff.mp (by omega))
      omega
    rw [hemp, List.getD_nil, hlen]

/-- Map a literal `(v, b)` to its element index (`1 + 2 * i` for `true`, `1 + 2 * i + 1` for
`false`) given the variable list `vars`. -/
private def litToBetwElem (vars : List ℕ) (l : Literal ℕ) : ℕ :=
  let idx := idxOfRaw vars l.1
  if l.2 then 1 + 2 * idx else 1 + 2 * idx + 1

/-- Polynomial-time reduction from `NAEEUThreeSAT` to `Betweenness` (`Opatrny79`):
pivot `0`, literal pair `(1 + 2*i, 1 + 2*i + 1)` per variable `i`, and auxiliary `1 + 2*V + j`
per clause `j`. -/
def naeToBetweenness (φ : CNF ℕ) : BetweennessInstance :=
  if EUThreeSAT.syntaxCheck φ then
    let vars := cnfDistinctVars φ
    let V := vars.length
    let C := φ.length
    let varTriples := (List.range V).map fun i => (1 + 2 * i, 0, 1 + 2 * i + 1)
    let clauseTriples := (List.range C).flatMap fun j =>
      let c := φ.getD j []
      let l₁ := litToBetwElem vars (c.getD 0 (0, false))
      let l₂ := litToBetwElem vars (c.getD 1 (0, false))
      let l₃ := litToBetwElem vars (c.getD 2 (0, false))
      let u := 1 + 2 * V + j
      [(l₁, u, l₂), (u, 0, l₃)]
    { numElems := 1 + 2 * V + C
      triples := varTriples ++ clauseTriples }
  else
    { numElems := 1, triples := [(0, 0, 0)] }

/-- Exact correctness of `naeToBetweenness`:
`naeToBetweenness φ ∈ Betweenness ↔ φ ∈ NAEEUThreeSAT`. -/
theorem naeToBetweenness_mem_iff (φ : CNF ℕ) :
    naeToBetweenness φ ∈ Betweenness ↔ φ ∈ NAEEUThreeSAT := by
  unfold naeToBetweenness
  by_cases hsyn : EUThreeSAT.syntaxCheck φ = true
  · simp only [hsyn, ↓reduceIte]
    have h3d : φ.IsExactThreeDistinct := (EUThreeSAT.syntaxCheck_iff φ).mp hsyn
    set vars := cnfDistinctVars φ
    set V := vars.length
    set C := φ.length
    have hnd_vars : vars.Nodup := nodup_cnfDistinctVars φ
    have hlit_lt : ∀ c ∈ φ, ∀ l ∈ c, litToBetwElem vars l < 1 + 2 * V := by
      intro c hc l hl
      have hv_mem : l.1 ∈ vars := (mem_cnfDistinctVars_iff φ l.1).mpr ⟨c, hc, l.2, hl⟩
      have hidx : idxOfRaw vars l.1 < V := by
        rw [idxOfRaw_eq_idxOf]; exact List.idxOf_lt_length_iff.mpr hv_mem
      simp only [litToBetwElem]; split_ifs <;> omega
    have hlit_ne : ∀ c ∈ φ, ∀ l₁ l₂ : Literal ℕ, l₁ ∈ c → l₂ ∈ c → l₁.1 ≠ l₂.1 →
        litToBetwElem vars l₁ ≠ litToBetwElem vars l₂ := by
      intro c hc l₁ l₂ hl₁ hl₂ hne
      have hv₁ : l₁.1 ∈ vars := (mem_cnfDistinctVars_iff φ l₁.1).mpr ⟨c, hc, l₁.2, hl₁⟩
      have hv₂ : l₂.1 ∈ vars := (mem_cnfDistinctVars_iff φ l₂.1).mpr ⟨c, hc, l₂.2, hl₂⟩
      have hidx_ne : idxOfRaw vars l₁.1 ≠ idxOfRaw vars l₂.1 := by
        rw [idxOfRaw_eq_idxOf, idxOfRaw_eq_idxOf]
        intro heq
        have h1 := List.idxOf_lt_length_iff.mpr hv₁
        have h2 := List.idxOf_lt_length_iff.mpr hv₂
        have g1 := List.getElem_idxOf h1
        have g2 := List.getElem_idxOf h2
        exact hne (by rw [← g1, ← g2]; congr 1)
      simp only [litToBetwElem]; split_ifs <;> omega
    simp only [NAEEUThreeSAT, Set.mem_ofPred_eq, h3d, true_and, Betweenness]
    constructor
    · rintro ⟨rank, hinj, hsat⟩
      let σ : ℕ → Bool := fun v =>
        if hv : vars.idxOf v < V then
          decide (rank ⟨0, by omega⟩ < rank ⟨1 + 2 * vars.idxOf v, by omega⟩)
        else false
      -- Every variable's positive and negative literals lie on opposite sides of pivot `0`.
      have hlit_gt : ∀ c ∈ φ, ∀ l ∈ c, ∀ hl_lt : litToBetwElem vars l < 1 + 2 * V + C,
          Literal.eval σ l = true ↔ rank ⟨0, by omega⟩ < rank ⟨litToBetwElem vars l, hl_lt⟩ := by
        intro c hc l hl hl_lt
        have hv_mem : l.1 ∈ vars := (mem_cnfDistinctVars_iff φ l.1).mpr ⟨c, hc, l.2, hl⟩
        have hidx : vars.idxOf l.1 < V := List.idxOf_lt_length_iff.mpr hv_mem
        obtain ⟨ha, hb, hc', hor⟩ := hsat (1 + 2 * vars.idxOf l.1, 0, 1 + 2 * vars.idxOf l.1 + 1)
          (List.mem_append_left _ (List.mem_map.mpr
            ⟨vars.idxOf l.1, List.mem_range.mpr hidx, rfl⟩))
        rcases l with ⟨v, b⟩
        dsimp only at hidx ha hb hc' hor
        cases b with
        | true =>
          have heq : litToBetwElem vars (v, true) = 1 + 2 * vars.idxOf v := by
            simp [litToBetwElem, idxOfRaw_eq_idxOf]
          have hfin : (⟨litToBetwElem vars (v, true), hl_lt⟩ : Fin (1 + 2 * V + C)) =
              ⟨1 + 2 * vars.idxOf v, ha⟩ := Fin.ext heq
          rw [hfin]
          simp only [Literal.eval, σ, hidx, ↓reduceDIte, beq_true, decide_eq_true_eq]
        | false =>
          have heq : litToBetwElem vars (v, false) = 1 + 2 * vars.idxOf v + 1 := by
            simp [litToBetwElem, idxOfRaw_eq_idxOf]
          have hfin : (⟨litToBetwElem vars (v, false), hl_lt⟩ : Fin (1 + 2 * V + C)) =
              ⟨1 + 2 * vars.idxOf v + 1, hc'⟩ := Fin.ext heq
          rw [hfin]
          simp only [Literal.eval, σ, hidx, ↓reduceDIte, beq_false, Bool.not_eq_true',
            decide_eq_false_iff_not]
          rcases hor with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · constructor <;> intro <;> omega
          · constructor <;> intro <;> omega
      have hlit_lt_piv : ∀ c ∈ φ, ∀ l ∈ c, ∀ hl_lt : litToBetwElem vars l < 1 + 2 * V + C,
          Literal.eval σ l = false ↔ rank ⟨litToBetwElem vars l, hl_lt⟩ < rank ⟨0, by omega⟩ := by
        intro c hc l hl hl_lt
        have hne : rank ⟨litToBetwElem vars l, hl_lt⟩ ≠ rank ⟨0, by omega⟩ := fun h => by
          have := congrArg Fin.val (hinj h)
          cases hb : l.2 <;> simp [litToBetwElem, hb] at this
        have hgt := hlit_gt c hc l hl hl_lt
        cases hval : Literal.eval σ l
        · simp only [true_iff]
          have hnot : ¬ (rank ⟨0, by omega⟩ < rank ⟨litToBetwElem vars l, hl_lt⟩) := by
            rw [← hgt, hval]; decide
          omega
        · simp only [Bool.true_eq_false, false_iff]
          have := hgt.mp hval; omega
      refine ⟨σ, ?_⟩
      simp only [CNF.evalNAE, Bool.and_eq_true, CNF.eval_eq_true_iff]
      have hclause : ∀ j (hj : j < C),
          (φ[j]'hj).eval σ = true ∧ (φ[j]'hj).eval (fun v => !σ v) = true := by
        intro j hj
        have hcj_mem : φ[j]'hj ∈ φ := List.getElem_mem hj
        obtain ⟨l₁, l₂, l₃, hcj_eq, _, _, _⟩ := Clause.isExactThreeDistinct_iff.mp (h3d _ hcj_mem)
        have hget : φ.getD j [] = [l₁, l₂, l₃] := by
          rw [List.getD_eq_getElem _ [] hj, hcj_eq]
        obtain ⟨h1a, hua, h2a, horA⟩ := hsat
          (litToBetwElem vars l₁, 1 + 2 * V + j, litToBetwElem vars l₂)
          (List.mem_append_right _ (List.mem_flatMap.mpr ⟨j, List.mem_range.mpr hj, by
            rw [hget]; simp⟩))
        obtain ⟨hub, h0b, h3b, horB⟩ := hsat
          (1 + 2 * V + j, 0, litToBetwElem vars l₃)
          (List.mem_append_right _ (List.mem_flatMap.mpr ⟨j, List.mem_range.mpr hj, by
            rw [hget]; simp⟩))
        dsimp only at h1a hua h2a horA hub h0b h3b horB
        have hm₁ : l₁ ∈ φ[j]'hj := by rw [hcj_eq]; simp
        have hm₂ : l₂ ∈ φ[j]'hj := by rw [hcj_eq]; simp
        have hm₃ : l₃ ∈ φ[j]'hj := by rw [hcj_eq]; simp
        have hgt₁ := hlit_gt _ hcj_mem l₁ hm₁ h1a
        have hgt₂ := hlit_gt _ hcj_mem l₂ hm₂ h2a
        have hgt₃ := hlit_gt _ hcj_mem l₃ hm₃ h3b
        have hlt₁ := hlit_lt_piv _ hcj_mem l₁ hm₁ h1a
        have hlt₂ := hlit_lt_piv _ hcj_mem l₂ hm₂ h2a
        have hlt₃ := hlit_lt_piv _ hcj_mem l₃ hm₃ h3b
        rw [hcj_eq]
        simp only [Clause.eval, List.any_cons, List.any_nil, Bool.or_false, Literal.eval_complement]
        cases e₁ : Literal.eval σ l₁ <;>
          cases e₂ : Literal.eval σ l₂ <;> cases e₃ : Literal.eval σ l₃
        · exfalso
          have r1 := hlt₁.mp e₁; have r2 := hlt₂.mp e₂; have r3 := hlt₃.mp e₃
          rcases horA with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases horB with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
        · simp
        · simp
        · simp
        · simp
        · simp
        · simp
        · exfalso
          have r1 := hgt₁.mp e₁; have r2 := hgt₂.mp e₂; have r3 := hgt₃.mp e₃
          rcases horA with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases horB with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
      constructor
      · intro c hc
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hc
        exact (hclause j hj).1
      · intro c hc
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hc
        exact (hclause j hj).2
    · -- Completeness via modular spacing `M = C + 2`!
      rintro ⟨σ, hσ⟩
      let M : ℕ := C + 2
      have hM_pos : 0 < M := by omega
      -- Base rank (multiples of `M`) for pivot `0` and all `2 * V` literal elements.
      let baseRank : ℕ → ℕ := fun x =>
        if x = 0 then M * (2 * V + 1)
        else
          let i := (x - 1) / 2
          let isPos := decide ((x - 1) % 2 = 0)
          let val := if isPos then σ (vars.getD i 0) else !σ (vars.getD i 0)
          if val then M * (2 * V + 1 + x) else M * x
      have hbase_lit : ∀ c ∈ φ, ∀ l ∈ c,
          baseRank (litToBetwElem vars l) =
            if Literal.eval σ l then M * (2 * V + 1 + litToBetwElem vars l)
            else M * litToBetwElem vars l := by
        intro c hc l hl
        have hv_mem : l.1 ∈ vars := (mem_cnfDistinctVars_iff φ l.1).mpr ⟨c, hc, l.2, hl⟩
        have hidx : vars.idxOf l.1 < V := List.idxOf_lt_length_iff.mpr hv_mem
        have hget : vars.getD (vars.idxOf l.1) 0 = l.1 := by
          rw [List.getD_eq_getElem _ 0 hidx, List.getElem_idxOf hidx]
        rcases l with ⟨v, b⟩
        cases b with
        | true =>
          have hne0 : 1 + 2 * vars.idxOf v ≠ 0 := by omega
          have hdiv : (1 + 2 * vars.idxOf v - 1) / 2 = vars.idxOf v := by omega
          have hmod : (1 + 2 * vars.idxOf v - 1) % 2 = 0 := by omega
          simp only [baseRank, litToBetwElem, idxOfRaw_eq_idxOf, Literal.eval, ↓reduceIte,
            hne0, hdiv, hmod, decide_true, beq_true]
          rw [hget]
        | false =>
          have hne0 : 1 + 2 * vars.idxOf v + 1 ≠ 0 := by omega
          have hdiv : (1 + 2 * vars.idxOf v + 1 - 1) / 2 = vars.idxOf v := by omega
          have hmod : (1 + 2 * vars.idxOf v + 1 - 1) % 2 = 1 := by omega
          simp only [baseRank, litToBetwElem, idxOfRaw_eq_idxOf, Literal.eval, Bool.false_eq_true,
            ↓reduceIte, hne0, hdiv, hmod, show (1 = 0) = False from by decide, decide_false,
            beq_false]
          rw [hget]
      -- Full rank function including clause auxiliaries `u_j = 1 + 2 * V + j`.
      let rank : Fin (1 + 2 * V + C) → ℕ := fun e =>
        if e.val < 1 + 2 * V then baseRank e.val
        else
          let j := e.val - (1 + 2 * V)
          let c := φ.getD j []
          let r₁ := baseRank (litToBetwElem vars (c.getD 0 (0, false)))
          let r₂ := baseRank (litToBetwElem vars (c.getD 1 (0, false)))
          let r₃ := baseRank (litToBetwElem vars (c.getD 2 (0, false)))
          if M * (2 * V + 1) < r₃ then
            min r₁ r₂ + (j + 1)
          else
            (max r₁ r₂ - M) + (j + 1)
      -- Every `baseRank x` is a multiple of `M`, and strictly injective on `x < 1 + 2 * V`.
      have hbase_mod : ∀ x, baseRank x % M = 0 := fun x => by
        simp only [baseRank]; split_ifs <;> simp [Nat.mul_mod_right]
      have hbase_inj : ∀ x y, x < 1 + 2 * V → y < 1 + 2 * V → baseRank x = baseRank y → x = y := by
        intro x y hx hy heq
        have hmul : ∀ a b : ℕ, M * a = M * b → a = b :=
          fun a b h => Nat.eq_of_mul_eq_mul_left hM_pos h
        simp only [baseRank] at heq
        split_ifs at heq <;> have h1 := hmul _ _ heq <;> omega
      -- Every clause auxiliary `u_j` has `rank u_j % M = j + 1`.
      have haux_mod : ∀ j (hj : j < C), rank ⟨1 + 2 * V + j, by omega⟩ % M = j + 1 := by
        intro j hj
        have hnot : ¬ (1 + 2 * V + j < 1 + 2 * V) := by omega
        have hsub : 1 + 2 * V + j - (1 + 2 * V) = j := by omega
        simp only [rank, hnot, ↓reduceIte, hsub]
        set c := φ.getD j []
        set r₁ := baseRank (litToBetwElem vars (c.getD 0 (0, false)))
        set r₂ := baseRank (litToBetwElem vars (c.getD 1 (0, false)))
        have hd₁ : M ∣ r₁ := Nat.dvd_of_mod_eq_zero (hbase_mod _)
        have hd₂ : M ∣ r₂ := Nat.dvd_of_mod_eq_zero (hbase_mod _)
        have hmin_dvd : M ∣ min r₁ r₂ := by rcases le_total r₁ r₂ with h | h <;> simp [h, hd₁, hd₂]
        have hmax_dvd : M ∣ max r₁ r₂ := by rcases le_total r₁ r₂ with h | h <;> simp [h, hd₁, hd₂]
        have hmod_add : ∀ k, M ∣ k → (k + (j + 1)) % M = j + 1 := by
          intro k ⟨t, ht⟩
          rw [ht, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
        have hsub_dvd : M ∣ max r₁ r₂ - M := by
          obtain ⟨q, hq⟩ := hmax_dvd
          cases q with
          | zero => simp [hq]
          | succ q' =>
            refine ⟨q', ?_⟩
            rw [hq, Nat.mul_succ]; omega
        split_ifs
        · exact hmod_add _ hmin_dvd
        · exact hmod_add _ hsub_dvd
      refine ⟨rank, ?_, ?_⟩
      · -- Injectivity of `rank`: literals/pivot have `% M = 0`, while `u_j` has `% M = j + 1`.
        intro e₁ e₂ heq
        by_cases h1 : e₁.val < 1 + 2 * V <;> by_cases h2 : e₂.val < 1 + 2 * V
        · simp only [rank, h1, h2, ↓reduceIte] at heq
          exact Fin.ext (hbase_inj e₁.val e₂.val h1 h2 heq)
        · exfalso
          have hm1 : rank e₁ % M = 0 := by simp only [rank, h1, ↓reduceIte]; exact hbase_mod _
          have hj2 : e₂.val - (1 + 2 * V) < C := by omega
          have he2_eq : e₂ = ⟨1 + 2 * V + (e₂.val - (1 + 2 * V)), by omega⟩ :=
            Fin.ext (by dsimp only; omega)
          have hm2 : rank e₂ % M = e₂.val - (1 + 2 * V) + 1 := by
            rw [he2_eq]; simpa using haux_mod (e₂.val - (1 + 2 * V)) hj2
          rw [heq] at hm1; omega
        · exfalso
          have hm2 : rank e₂ % M = 0 := by simp only [rank, h2, ↓reduceIte]; exact hbase_mod _
          have hj1 : e₁.val - (1 + 2 * V) < C := by omega
          have he1_eq : e₁ = ⟨1 + 2 * V + (e₁.val - (1 + 2 * V)), by omega⟩ :=
            Fin.ext (by dsimp only; omega)
          have hm1 : rank e₁ % M = e₁.val - (1 + 2 * V) + 1 := by
            rw [he1_eq]; simpa using haux_mod (e₁.val - (1 + 2 * V)) hj1
          rw [← heq] at hm2; omega
        · have hj1 : e₁.val - (1 + 2 * V) < C := by omega
          have hj2 : e₂.val - (1 + 2 * V) < C := by omega
          have he1_eq : e₁ = ⟨1 + 2 * V + (e₁.val - (1 + 2 * V)), by omega⟩ :=
            Fin.ext (by dsimp only; omega)
          have he2_eq : e₂ = ⟨1 + 2 * V + (e₂.val - (1 + 2 * V)), by omega⟩ :=
            Fin.ext (by dsimp only; omega)
          have hm1 : rank e₁ % M = e₁.val - (1 + 2 * V) + 1 := by
            rw [he1_eq]; simpa using haux_mod (e₁.val - (1 + 2 * V)) hj1
          have hm2 : rank e₂ % M = e₂.val - (1 + 2 * V) + 1 := by
            rw [he2_eq]; simpa using haux_mod (e₂.val - (1 + 2 * V)) hj2
          rw [heq] at hm1
          exact Fin.ext (by omega)
      · -- Satisfaction of all variable and clause triples.
        intro t ht
        simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_flatMap] at ht
        rcases ht with ⟨i, hi, rfl⟩ | ⟨j, hj, hmem⟩
        · -- Variable triple `(1 + 2*i, 0, 1 + 2*i + 1)`
          refine ⟨by dsimp; omega, by dsimp; omega, by dsimp; omega, ?_⟩
          have h1 : 1 + 2 * i < 1 + 2 * V := by omega
          have h0 : 0 < 1 + 2 * V := by omega
          have h2 : 1 + 2 * i + 1 < 1 + 2 * V := by omega
          simp only [rank, h1, h0, h2, ↓reduceIte, baseRank]
          have hne1 : 1 + 2 * i ≠ 0 := by omega
          have hne2 : 1 + 2 * i + 1 ≠ 0 := by omega
          have hd1 : (1 + 2 * i - 1) / 2 = i := by omega
          have hm1 : (1 + 2 * i - 1) % 2 = 0 := by omega
          have hd2 : (1 + 2 * i + 1 - 1) / 2 = i := by omega
          have hm2 : (1 + 2 * i + 1 - 1) % 2 = 1 := by omega
          simp only [hne1, hne2, hd1, hm1, hd2, hm2, ↓reduceIte, decide_true,
            show (1 = 0) = False from by decide, decide_false, Bool.false_eq_true]
          cases hval : σ (vars.getD i 0)
          · left; simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false]
            exact ⟨Nat.mul_lt_mul_of_pos_left (by omega) hM_pos,
              Nat.mul_lt_mul_of_pos_left (by omega) hM_pos⟩
          · right; simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
            exact ⟨Nat.mul_lt_mul_of_pos_left (by omega) hM_pos,
              Nat.mul_lt_mul_of_pos_left (by omega) hM_pos⟩
        · -- Clause triples for clause `j < C`
          have hcj_mem : φ[j]'hj ∈ φ := List.getElem_mem hj
          obtain ⟨l₁, l₂, l₃, hcj_eq, hne12, hne13, hne23⟩ :=
            Clause.isExactThreeDistinct_iff.mp (h3d _ hcj_mem)
          have hget : φ.getD j [] = [l₁, l₂, l₃] := by rw [List.getD_eq_getElem _ [] hj, hcj_eq]
          have hm₁ : l₁ ∈ φ[j]'hj := by rw [hcj_eq]; simp
          have hm₂ : l₂ ∈ φ[j]'hj := by rw [hcj_eq]; simp
          have hm₃ : l₃ ∈ φ[j]'hj := by rw [hcj_eq]; simp
          let e₁ := litToBetwElem vars l₁
          let e₂ := litToBetwElem vars l₂
          let e₃ := litToBetwElem vars l₃
          have he₁ : e₁ < 1 + 2 * V := hlit_lt _ hcj_mem l₁ hm₁
          have he₂ : e₂ < 1 + 2 * V := hlit_lt _ hcj_mem l₂ hm₂
          have he₃ : e₃ < 1 + 2 * V := hlit_lt _ hcj_mem l₃ hm₃
          have he₁_pos : 0 < e₁ := by simp only [e₁, litToBetwElem]; split_ifs <;> omega
          have he₂_pos : 0 < e₂ := by simp only [e₂, litToBetwElem]; split_ifs <;> omega
          have he₃_pos : 0 < e₃ := by simp only [e₃, litToBetwElem]; split_ifs <;> omega
          have hne_e : e₁ ≠ e₂ := hlit_ne _ hcj_mem l₁ l₂ hm₁ hm₂ hne12
          have hr₁ : baseRank e₁ =
              if Literal.eval σ l₁ then M * (2 * V + 1 + e₁) else M * e₁ :=
            hbase_lit _ hcj_mem l₁ hm₁
          have hr₂ : baseRank e₂ =
              if Literal.eval σ l₂ then M * (2 * V + 1 + e₂) else M * e₂ :=
            hbase_lit _ hcj_mem l₂ hm₂
          have hr₃ : baseRank e₃ =
              if Literal.eval σ l₃ then M * (2 * V + 1 + e₃) else M * e₃ :=
            hbase_lit _ hcj_mem l₃ hm₃
          have hr_ne : baseRank e₁ ≠ baseRank e₂ := fun h => hne_e (hbase_inj e₁ e₂ he₁ he₂ h)
          -- Extract NAE constraint on `(l₁, l₂, l₃)`.
          simp only [CNF.evalNAE, Bool.and_eq_true, CNF.eval_eq_true_iff] at hσ
          have hsat1 := hσ.1 _ hcj_mem
          have hsat2 := hσ.2 _ hcj_mem
          rw [hcj_eq] at hsat1 hsat2
          simp only [Clause.eval, List.any_cons, List.any_nil, Bool.or_false,
            Literal.eval_complement] at hsat1 hsat2
          have hdiv1 : M ∣ baseRank e₁ := Nat.dvd_of_mod_eq_zero (hbase_mod e₁)
          have hdiv2 : M ∣ baseRank e₂ := Nat.dvd_of_mod_eq_zero (hbase_mod e₂)
          have hgap : min (baseRank e₁) (baseRank e₂) + M ≤ max (baseRank e₁) (baseRank e₂) := by
            obtain ⟨q₁, hq₁⟩ := hdiv1; obtain ⟨q₂, hq₂⟩ := hdiv2
            have hqne : q₁ ≠ q₂ := fun h => hr_ne (by rw [hq₁, hq₂, h])
            rcases lt_or_gt_of_ne hqne with hlt | hgt
            · have hle : M * q₁ ≤ M * q₂ := Nat.mul_le_mul_left M (le_of_lt hlt)
              rw [hq₁, hq₂, min_eq_left hle, max_eq_right hle]
              have : q₁ + 1 ≤ q₂ := hlt
              calc M * q₁ + M = M * (q₁ + 1) := by ring
                _ ≤ M * q₂ := Nat.mul_le_mul_left M this
            · have hle : M * q₂ ≤ M * q₁ := Nat.mul_le_mul_left M (le_of_lt hgt)
              rw [hq₁, hq₂, min_eq_right hle, max_eq_left hle]
              have : q₂ + 1 ≤ q₁ := hgt
              calc M * q₂ + M = M * (q₂ + 1) := by ring
                _ ≤ M * q₁ := Nat.mul_le_mul_left M this
          have hu_rank : rank ⟨1 + 2 * V + j, by omega⟩ =
              if M * (2 * V + 1) < baseRank e₃ then min (baseRank e₁) (baseRank e₂) + (j + 1)
              else (max (baseRank e₁) (baseRank e₂) - M) + (j + 1) := by
            have hnot : ¬ (1 + 2 * V + j < 1 + 2 * V) := by omega
            have hsub : 1 + 2 * V + j - (1 + 2 * V) = j := by omega
            simp only [rank, hnot, hsub, ↓reduceIte]
            rw [hget]; simp [e₁, e₂, e₃]
          simp only [hget, List.getD_cons_zero, List.getD_cons_succ, List.mem_cons,
            List.not_mem_nil, or_false] at hmem
          rcases hmem with rfl | rfl
          · -- Triple A: `(e₁, 1 + 2 * V + j, e₂)`
            refine ⟨by dsimp; omega, by dsimp; omega, by dsimp; omega, ?_⟩
            dsimp only
            have hrk1 : rank ⟨e₁, by omega⟩ = baseRank e₁ := by simp only [rank, he₁, ↓reduceIte]
            have hrk2 : rank ⟨e₂, by omega⟩ = baseRank e₂ := by simp only [rank, he₂, ↓reduceIte]
            rw [hu_rank, hrk1, hrk2]
            have hM_le_max : M ≤ max (baseRank e₁) (baseRank e₂) := by omega
            have hbetw : min (baseRank e₁) (baseRank e₂) <
                (if M * (2 * V + 1) < baseRank e₃ then min (baseRank e₁) (baseRank e₂) + (j + 1)
                 else (max (baseRank e₁) (baseRank e₂) - M) + (j + 1)) ∧
                (if M * (2 * V + 1) < baseRank e₃ then min (baseRank e₁) (baseRank e₂) + (j + 1)
                 else (max (baseRank e₁) (baseRank e₂) - M) + (j + 1)) <
                max (baseRank e₁) (baseRank e₂) := by
              split_ifs <;> omega
            rcases lt_or_gt_of_ne hr_ne with hlt | hgt
            · left
              rw [min_eq_left (le_of_lt hlt), max_eq_right (le_of_lt hlt)] at hbetw ⊢
              exact hbetw
            · right
              rw [min_eq_right (le_of_lt hgt), max_eq_left (le_of_lt hgt)] at hbetw ⊢
              exact hbetw
          · -- Triple B: `(1 + 2 * V + j, 0, e₃)`
            refine ⟨by dsimp; omega, by dsimp; omega, by dsimp; omega, ?_⟩
            dsimp only
            have h0lt : 0 < 1 + 2 * V := by omega
            have hrk0 : rank ⟨0, by omega⟩ = baseRank 0 := by simp only [rank, h0lt, ↓reduceIte]
            have hrk3 : rank ⟨e₃, by omega⟩ = baseRank e₃ := by simp only [rank, he₃, ↓reduceIte]
            have hpiv : baseRank 0 = M * (2 * V + 1) := by simp [baseRank]
            rw [hu_rank, hrk0, hrk3, hpiv]
            cases hv₃ : Literal.eval σ l₃
            · -- `l₃` is false → `baseRank e₃ < M*(2V+1)`, and at least one of `l₁, l₂` is true
              rw [hv₃] at hr₃ hsat1
              simp only [Bool.false_eq_true, ↓reduceIte] at hr₃
              have hlt3 : baseRank e₃ < M * (2 * V + 1) := by
                rw [hr₃]; exact Nat.mul_lt_mul_of_pos_left (by omega) hM_pos
              have hnot3 : ¬ (M * (2 * V + 1) < baseRank e₃) := by omega
              simp only [hnot3, ↓reduceIte]
              have honeT : Literal.eval σ l₁ = true ∨ Literal.eval σ l₂ = true := by
                cases hv₁ : Literal.eval σ l₁ <;> cases hv₂ : Literal.eval σ l₂ <;>
                  simp [hv₁, hv₂] at hsat1 ⊢
              have hmax_ge : M * (2 * V + 2) ≤ max (baseRank e₁) (baseRank e₂) := by
                rcases honeT with h1 | h2
                · rw [h1] at hr₁; simp only [↓reduceIte] at hr₁
                  have hge : M * (2 * V + 2) ≤ baseRank e₁ := by
                    rw [hr₁]; exact Nat.mul_le_mul_left M (by omega)
                  exact le_trans hge (le_max_left _ _)
                · rw [h2] at hr₂; simp only [↓reduceIte] at hr₂
                  have hge : M * (2 * V + 2) ≤ baseRank e₂ := by
                    rw [hr₂]; exact Nat.mul_le_mul_left M (by omega)
                  exact le_trans hge (le_max_right _ _)
              have hsub_ge : M * (2 * V + 1) ≤ max (baseRank e₁) (baseRank e₂) - M := by
                have : M * (2 * V + 1) + M = M * (2 * V + 2) := by ring
                omega
              right; exact ⟨hlt3, by omega⟩
            · -- `l₃` is true → `M*(2V+1) < baseRank e₃`, and at least one of `l₁, l₂` is false
              rw [hv₃] at hr₃ hsat2
              simp only [↓reduceIte] at hr₃
              have hgt3 : M * (2 * V + 1) < baseRank e₃ := by
                rw [hr₃]; exact Nat.mul_lt_mul_of_pos_left (by omega) hM_pos
              simp only [hgt3, ↓reduceIte]
              have honeF : Literal.eval σ l₁ = false ∨ Literal.eval σ l₂ = false := by
                cases hv₁ : Literal.eval σ l₁ <;> cases hv₂ : Literal.eval σ l₂ <;>
                  simp [hv₁, hv₂] at hsat2 ⊢
              have hmin_le : min (baseRank e₁) (baseRank e₂) ≤ M * (2 * V) := by
                rcases honeF with h1 | h2
                · rw [h1] at hr₁; simp only [Bool.false_eq_true, ↓reduceIte] at hr₁
                  have hle : baseRank e₁ ≤ M * (2 * V) := by
                    rw [hr₁]; exact Nat.mul_le_mul_left M (by omega)
                  exact le_trans (min_le_left _ _) hle
                · rw [h2] at hr₂; simp only [Bool.false_eq_true, ↓reduceIte] at hr₂
                  have hle : baseRank e₂ ≤ M * (2 * V) := by
                    rw [hr₂]; exact Nat.mul_le_mul_left M (by omega)
                  exact le_trans (min_le_right _ _) hle
              have hadd_lt : min (baseRank e₁) (baseRank e₂) + (j + 1) < M * (2 * V + 1) := by
                have : M * (2 * V) + M = M * (2 * V + 1) := by ring
                omega
              left; exact ⟨hadd_lt, trivial⟩
  · simp only [hsyn, Bool.false_eq_true, ↓reduceIte]
    have hnot : ¬ φ.IsExactThreeDistinct := fun h => hsyn ((EUThreeSAT.syntaxCheck_iff φ).mpr h)
    simp only [NAEEUThreeSAT, Set.mem_ofPred_eq, hnot, false_and, iff_false, Betweenness]
    rintro ⟨rank, -, hsat⟩
    obtain ⟨_, _, _, hor⟩ := hsat (0, 0, 0) (by simp)
    rcases hor with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact lt_irrefl _ h1

private theorem computableInPolyTime_idxOfRaw :
    ComputableInPolyTime (fun p : List ℕ × ℕ => idxOfRaw p.1 p.2)
      (encPair (encList encNat) encNat) encNat := by
  let encIn := encPair (encList encNat) encNat
  have hlen : ComputableInPolyTime (fun p : List ℕ × ℕ => p.1.length) encIn encUnary :=
    (length (enc := encNat) (encL := encList encNat)).comp (fst _ _)
  have hfilt : ComputableInPolyTime
      (fun p : List ℕ × ℕ => (List.range p.1.length).filter fun i => p.1.getD i 0 == p.2)
      encIn (encList encNat) := by
    have hstep : ComputableInPolyTime
        (fun q : (List ℕ × ℕ) × ℕ => q.1.1.getD q.2 0 == q.1.2)
        (encPair encIn encUnary) encBool := by
      have hget := listGetDWithInput (fst encIn encUnary).fst' (snd encIn encUnary) 0
      exact ComputableInPolyTime.beq hget (fst encIn encUnary).snd'
    have h1 : ComputableInPolyTime
        (fun p : List ℕ × ℕ => (List.range p.1.length).filter fun i => p.1.getD i 0 == p.2)
        encIn (encList encUnary) :=
      (filterWith hstep id' (ComputableInPolyTime.range.comp hlen)).of_enc_eq fun _ => rfl
    exact ((map unary_to_binary).comp h1).of_enc_eq fun p => congrArg (encList encNat) (by simp)
  have hfLen : ComputableInPolyTime
      (fun p : List ℕ × ℕ => ((List.range p.1.length).filter fun i => p.1.getD i 0 == p.2).length)
      encIn encUnary :=
    (length (enc := encNat) (encL := encList encNat)).comp hfilt
  have hhead : ComputableInPolyTime
      (fun p : List ℕ × ℕ =>
        ((List.range p.1.length).filter fun i => p.1.getD i 0 == p.2).getD 0 0)
      encIn encNat :=
    listGetDWithInput hfilt (const (encOut := encUnary) 0) 0
  have hite := ComputableInPolyTime.ite'
    (unary_beq hfLen (const (encOut := encUnary) 0)) (unary_to_binary.comp hlen) hhead
  exact hite.of_enc_eq fun p => congrArg encNat <| by
    unfold idxOfRaw
    cases h : (List.range p.1.length).filter (fun i => p.1.getD i 0 == p.2) <;> simp

private theorem computableInPolyTime_litToBetwElem :
    ComputableInPolyTime (fun p : List ℕ × Literal ℕ => litToBetwElem p.1 p.2)
      (encPair (encList encNat) (encPair encNat encBool)) encNat := by
  let encL := encPair encNat encBool
  have hidx := computableInPolyTime_idxOfRaw.comp
    ((fst (encList encNat) encL).prod (snd (encList encNat) encL).fst')
  have h2idx := binary_add' (const (encOut := encNat) 1) (binary_add' hidx hidx)
  have hite := ComputableInPolyTime.ite'
    (snd (encList encNat) encL).snd' h2idx (binary_add' h2idx (const (encOut := encNat) 1))
  exact hite.of_enc_eq fun p => congrArg encNat <| by
    simp [litToBetwElem, two_mul]

/-- `naeToBetweenness` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_naeToBetweenness :
    ComputableInPolyTime naeToBetweenness encCNF encBetweenness := by
  let encLit := encPair encNat encBool
  let encCl := encList encLit
  have hvars : ComputableInPolyTime cnfDistinctVars encCNF (encList encNat) := by
    have hall : ComputableInPolyTime (fun φ : CNF ℕ => φ.flatMap (List.map Prod.fst))
        encCNF (encList encNat) := by
      have hinner : ComputableInPolyTime (fun p : Bool × Clause ℕ => p.2.map Prod.fst)
          (encPair encBool encCl) (encList encNat) :=
        (mapWith (snd encBool encLit).fst' (const (encOut := encBool) false)
          (snd encBool encCl)).of_enc_eq fun _ => rfl
      unfold encCNF
      exact (flatMapWith hinner (const (encOut := encBool) false)
        (id' (encIn := encList encCl))).of_enc_eq fun _ => rfl
    have hlen := (length (enc := encNat) (encL := encList encNat)).comp hall
    exact ((computableInPolyTime_selectDistinct encNat).comp
      (hall.prod ((bitsReplicate true).comp hlen))).of_enc_eq fun _ => rfl
  have hV : ComputableInPolyTime (fun φ : CNF ℕ => (cnfDistinctVars φ).length) encCNF encUnary :=
    (length (enc := encNat) (encL := encList encNat)).comp hvars
  have hC : ComputableInPolyTime (fun φ : CNF ℕ => φ.length) encCNF encUnary := by
    unfold encCNF
    exact length (enc := encCl) (encL := encList encCl)
  have h2V : ComputableInPolyTime
      (fun φ : CNF ℕ => 1 + 2 * (cnfDistinctVars φ).length) encCNF encUnary :=
    (unary_add' (const (encOut := encUnary) 1) (unary_add' hV hV)).of_enc_eq fun φ =>
      congrArg encUnary (by omega)
  have hnum : ComputableInPolyTime
      (fun φ : CNF ℕ => 1 + 2 * (cnfDistinctVars φ).length + φ.length) encCNF encUnary :=
    unary_add' h2V hC
  let encTri := encPair encNat (encPair encNat encNat)
  have hvarT : ComputableInPolyTime
      (fun φ : CNF ℕ =>
        (List.range (cnfDistinctVars φ).length).map fun i => (1 + 2 * i, 0, 1 + 2 * i + 1))
      encCNF (encList encTri) := by
    have h12i : ComputableInPolyTime (fun p : Bool × ℕ => 1 + 2 * p.2)
        (encPair encBool encUnary) encUnary :=
      (unary_add' (const (encOut := encUnary) 1)
        (unary_add' (snd encBool encUnary) (snd encBool encUnary))).of_enc_eq fun p =>
        congrArg encUnary (by omega)
    have hstep : ComputableInPolyTime (fun p : Bool × ℕ => (1 + 2 * p.2, 0, 1 + 2 * p.2 + 1))
        (encPair encBool encUnary) encTri :=
      (unary_to_binary.comp h12i).prod
        ((const (encOut := encNat) 0).prod
          (unary_to_binary.comp (unary_add' h12i (const (encOut := encUnary) 1))))
    exact (mapWith hstep (const (encOut := encBool) false)
      (ComputableInPolyTime.range.comp hV)).of_enc_eq fun _ => rfl
  have hclT : ComputableInPolyTime
      (fun φ : CNF ℕ =>
        (List.range φ.length).flatMap fun j =>
          let c := φ.getD j []
          let l₁ := litToBetwElem (cnfDistinctVars φ) (c.getD 0 (0, false))
          let l₂ := litToBetwElem (cnfDistinctVars φ) (c.getD 1 (0, false))
          let l₃ := litToBetwElem (cnfDistinctVars φ) (c.getD 2 (0, false))
          let u := 1 + 2 * (cnfDistinctVars φ).length + j
          [(l₁, u, l₂), (u, 0, l₃)])
      encCNF (encList encTri) := by
    let encPar := encPair (encPair encCNF (encPair (encList encNat) encUnary)) encUnary
    have hφ : ComputableInPolyTime (fun p : (CNF ℕ × List ℕ × ℕ) × ℕ => p.1.1) encPar encCNF :=
      (fst _ _).fst'
    have hvs : ComputableInPolyTime (fun p : (CNF ℕ × List ℕ × ℕ) × ℕ => p.1.2.1)
        encPar (encList encNat) := (fst _ _).snd'.fst'
    have hbase : ComputableInPolyTime (fun p : (CNF ℕ × List ℕ × ℕ) × ℕ => p.1.2.2)
        encPar encUnary := (fst _ _).snd'.snd'
    have hj : ComputableInPolyTime (fun p : (CNF ℕ × List ℕ × ℕ) × ℕ => p.2) encPar encUnary :=
      snd _ _
    have hc : ComputableInPolyTime (fun p : (CNF ℕ × List ℕ × ℕ) × ℕ => p.1.1.getD p.2 [])
        encPar encCl := by
      have hφ' : ComputableInPolyTime (fun p : (CNF ℕ × List ℕ × ℕ) × ℕ => p.1.1)
          encPar (encList encCl) := hφ
      exact listGetDWithInput hφ' hj []
    have hl₁ := computableInPolyTime_litToBetwElem.comp
      (hvs.prod (listGetDWithInput hc (const (encOut := encUnary) 0) (0, false)))
    have hl₂ := computableInPolyTime_litToBetwElem.comp
      (hvs.prod (listGetDWithInput hc (const (encOut := encUnary) 1) (0, false)))
    have hl₃ := computableInPolyTime_litToBetwElem.comp
      (hvs.prod (listGetDWithInput hc (const (encOut := encUnary) 2) (0, false)))
    have hu := unary_to_binary.comp (unary_add' hbase hj)
    have hstep : ComputableInPolyTime
        (fun p : (CNF ℕ × List ℕ × ℕ) × ℕ =>
          let c := p.1.1.getD p.2 []
          let l₁ := litToBetwElem p.1.2.1 (c.getD 0 (0, false))
          let l₂ := litToBetwElem p.1.2.1 (c.getD 1 (0, false))
          let l₃ := litToBetwElem p.1.2.1 (c.getD 2 (0, false))
          let u := p.1.2.2 + p.2
          [(l₁, u, l₂), (u, 0, l₃)])
        encPar (encList encTri) :=
      ((cons encTri).comp ((hl₁.prod (hu.prod hl₂)).prod
        ((cons encTri).comp ((hu.prod ((const (encOut := encNat) 0).prod hl₃)).prod
          (const (encOut := encList encTri) []))))).of_enc_eq fun _ => rfl
    exact (flatMapWith hstep (id'.prod (hvars.prod h2V))
      (ComputableInPolyTime.range.comp hC)).of_enc_eq fun _ => rfl
  have hbody := computableInPolyTime_betw_mk hnum ((listAppend encTri).comp (hvarT.prod hclT))
  exact (ComputableInPolyTime.ite' EUThreeSAT.computableInPolyTime_syntaxCheck hbody
    (const (encOut := encBetweenness)
      ({ numElems := 1, triples := [(0, 0, 0)] } : BetweennessInstance))).of_enc_eq fun _ => rfl

/-- **Opatrný's Theorem (`Opatrny79`, `main.tex:457`)**: `Betweenness` is `NP`-hard. -/
theorem betweenness_npHard :
    NPHard encBetweenness Betweenness :=
  NAEEUThreeSAT_npHard.trans
    ⟨naeToBetweenness, computableInPolyTime_naeToBetweenness,
      fun φ => (naeToBetweenness_mem_iff φ).symm⟩

/-! ### Theorem 6.2: `3-SPT` Perfect Pangram and Pangram Problems are `NP`-Complete -/

/-- Inaba's reduction (`main.tex:462-466`) from `Betweenness` to `3-SPT`:
for each valid triple `(a, b, c)` with distinct elements `< |Σ|`, forbid `[a, c, b]`,
`[c, a, b]`, `[b, a, c]`, and `[b, c, a]`; for any malformed or repeated triple, emit `[]` so
both instances are unsatisfiable. -/
@[expose] def betweennessToSPT3 (b : BetweennessInstance) : SPTInstance :=
  let n := b.numElems
  let forb := b.triples.flatMap fun t =>
    let a := t.1
    let m := t.2.1
    let c := t.2.2
    if decide (a < n) && decide (m < n) && decide (c < n) &&
        decide (a ≠ m) && decide (m ≠ c) && decide (a ≠ c) then
      [[a, c, m], [c, a, m], [m, a, c], [m, c, a]]
    else [[]]
  { alphaSize := n, forbidden := forb }

/-- Helper: in any duplicate-free list `w`, `[x, y, z] <+ w` iff `x, y, z ∈ w` and
`w.idxOf x < w.idxOf y < w.idxOf z`. -/
private theorem sublist_triple_iff_idxOf_lt {α : Type*} [DecidableEq α] {w : List α}
    (hnd : w.Nodup) {x y z : α} (hx : x ∈ w) (hy : y ∈ w) (hz : z ∈ w) :
    List.Sublist [x, y, z] w ↔ w.idxOf x < w.idxOf y ∧ w.idxOf y < w.idxOf z := by
  induction w with
  | nil => simp at hx
  | cons a xs ih =>
    rw [List.nodup_cons] at hnd
    by_cases hax : a = x
    · subst hax
      by_cases hay : a = y
      · subst hay
        simp only [List.idxOf_cons_self, lt_self_iff_false, false_and, iff_false]
        intro hsub
        rcases List.sublist_cons_iff.mp hsub with h | ⟨r, hr, hrl⟩
        · exact hnd.1 (h.subset List.mem_cons_self)
        · obtain ⟨-, rfl⟩ : a = a ∧ r = [a, z] := by simpa using hr.symm
          exact hnd.1 (hrl.subset List.mem_cons_self)
      · have hy' : y ∈ xs := (List.mem_cons.mp hy).resolve_left (Ne.symm hay)
        by_cases haz : a = z
        · subst haz
          simp only [List.idxOf_cons_self, List.idxOf_cons_ne _ hay, Nat.not_lt_zero, and_false,
            iff_false]
          intro hsub
          rcases List.sublist_cons_iff.mp hsub with h | ⟨r, hr, hrl⟩
          · exact hnd.1 (h.subset List.mem_cons_self)
          · obtain ⟨-, rfl⟩ : a = a ∧ r = [y, a] := by simpa using hr.symm
            exact hnd.1 (hrl.subset (by simp))
        · have hz' : z ∈ xs := (List.mem_cons.mp hz).resolve_left (Ne.symm haz)
          rw [List.idxOf_cons_self, List.idxOf_cons_ne _ hay, List.idxOf_cons_ne _ haz]
          simp only [Nat.succ_pos, true_and, Nat.succ_lt_succ_iff]
          constructor
          · intro hsub
            rcases List.sublist_cons_iff.mp hsub with h | ⟨r, hr, hrl⟩
            · exact absurd (h.subset List.mem_cons_self) hnd.1
            · obtain ⟨-, rfl⟩ : a = a ∧ r = [y, z] := by simpa using hr.symm
              -- Use `sublist_pair_iff_idxOf_lt` style argument
              have hpair : ∀ {l : List α}, l.Nodup → y ∈ l → z ∈ l → List.Sublist [y, z] l →
                  l.idxOf y < l.idxOf z := by
                intro l hl hy'' hz'' hp
                induction l with
                | nil => simp at hy''
                | cons b bs ihb =>
                  rw [List.nodup_cons] at hl
                  rcases List.sublist_cons_iff.mp hp with hp' | ⟨r', hr', hrl'⟩
                  · have hby : b ≠ y := fun h => hl.1 (h ▸ hp'.subset List.mem_cons_self)
                    have hbz : b ≠ z := fun h => hl.1 (h ▸ hp'.subset (by simp))
                    rw [List.idxOf_cons_ne _ hby, List.idxOf_cons_ne _ hbz]
                    exact Nat.succ_lt_succ (ihb hl.2 (hp'.subset List.mem_cons_self)
                      (hp'.subset (by simp)) hp')
                  · obtain ⟨rfl, rfl⟩ : b = y ∧ r' = [z] := by simpa using hr'.symm
                    have hbz : b ≠ z := fun h => hl.1 (h ▸ List.singleton_sublist.mp hrl')
                    rw [List.idxOf_cons_self, List.idxOf_cons_ne _ hbz]
                    exact Nat.succ_pos _
              exact hpair hnd.2 hy' hz' hrl
          · intro hlt
            apply List.Sublist.cons_cons a
            have hpair : ∀ {l : List α}, l.Nodup → y ∈ l → z ∈ l → l.idxOf y < l.idxOf z →
                List.Sublist [y, z] l := by
              intro l hl hy'' hz'' hlt'
              induction l with
              | nil => simp at hy''
              | cons b bs ihb =>
                rw [List.nodup_cons] at hl
                by_cases hby : b = y
                · subst hby
                  have hbz : b ≠ z := by
                    intro h; subst h; simp at hlt'
                  exact List.Sublist.cons_cons b (List.singleton_sublist.mpr
                    ((List.mem_cons.mp hz'').resolve_left (Ne.symm hbz)))
                · have hbz : b ≠ z := by
                    intro h; subst h; simp [List.idxOf_cons_ne _ hby] at hlt'
                  rw [List.idxOf_cons_ne _ hby, List.idxOf_cons_ne _ hbz,
                    Nat.succ_lt_succ_iff] at hlt'
                  exact List.Sublist.cons b (ihb hl.2
                    ((List.mem_cons.mp hy'').resolve_left (Ne.symm hby))
                    ((List.mem_cons.mp hz'').resolve_left (Ne.symm hbz)) hlt')
            exact hpair hnd.2 hy' hz' hlt
    · have hx' : x ∈ xs := (List.mem_cons.mp hx).resolve_left (Ne.symm hax)
      by_cases hay : a = y
      · subst hay
        simp only [List.idxOf_cons_self, List.idxOf_cons_ne _ hax, Nat.not_lt_zero, false_and,
          iff_false]
        intro hsub
        rcases List.sublist_cons_iff.mp hsub with h | ⟨r, hr, _⟩
        · exact hnd.1 (h.subset (by simp))
        · exact hax (by simpa using (List.cons.inj hr.symm).1)
      · have hy' : y ∈ xs := (List.mem_cons.mp hy).resolve_left (Ne.symm hay)
        by_cases haz : a = z
        · subst haz
          simp only [List.idxOf_cons_self, List.idxOf_cons_ne _ hay, Nat.not_lt_zero, and_false,
            iff_false]
          intro hsub
          rcases List.sublist_cons_iff.mp hsub with h | ⟨r, hr, _⟩
          · exact hnd.1 (h.subset (by simp))
          · exact hax (by simpa using (List.cons.inj hr.symm).1)
        · have hz' : z ∈ xs := (List.mem_cons.mp hz).resolve_left (Ne.symm haz)
          rw [List.idxOf_cons_ne _ hax, List.idxOf_cons_ne _ hay, List.idxOf_cons_ne _ haz,
            Nat.succ_lt_succ_iff, Nat.succ_lt_succ_iff, ← ih hnd.2 hx' hy' hz']
          constructor
          · intro hsub
            rcases List.sublist_cons_iff.mp hsub with h | ⟨r, hr, _⟩
            · exact h
            · exact absurd (by simpa using (List.cons.inj hr.symm).1) hax
          · exact List.Sublist.cons a

/-- Correctness of Inaba's reduction `betweennessToSPT3` (`main.tex:462-466`). -/
theorem betweennessToSPT3_mem_iff (b : BetweennessInstance) :
    betweennessToSPT3 b ∈ SPTPerfectPangram 3 ↔ b ∈ Betweenness := by
  rw [mem_sptPerfectPangram_iff]
  constructor
  · rintro ⟨w, hwL, hwE⟩
    rw [SPTInstance.mem_language_iff] at hwL
    rw [mem_perfectPangramLanguage_iff] at hwE
    refine ⟨fun x => w.idxOf x, ?_, fun t ht => ?_⟩
    · intro x y hxy
      have hx := List.idxOf_lt_length_iff.mpr (hwE.2 x)
      have hy := List.idxOf_lt_length_iff.mpr (hwE.2 y)
      rw [← List.getElem_idxOf hx, ← List.getElem_idxOf hy]
      congr 1
    · by_cases hok : (decide (t.1 < b.numElems) && decide (t.2.1 < b.numElems) &&
          decide (t.2.2 < b.numElems) && decide (t.1 ≠ t.2.1) &&
          decide (t.2.1 ≠ t.2.2) && decide (t.1 ≠ t.2.2)) = true
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
        obtain ⟨⟨⟨⟨⟨ha, hm⟩, hc⟩, ham⟩, hmc⟩, hac⟩ := hok
        refine ⟨ha, hm, hc, ?_⟩
        let fa : Fin (betweennessToSPT3 b).alphaSize := ⟨t.1, ha⟩
        let fm : Fin (betweennessToSPT3 b).alphaSize := ⟨t.2.1, hm⟩
        let fc : Fin (betweennessToSPT3 b).alphaSize := ⟨t.2.2, hc⟩
        have hforb : ∀ f ∈ ([[t.1, t.2.2, t.2.1], [t.2.2, t.1, t.2.1], [t.2.1, t.1, t.2.2],
            [t.2.1, t.2.2, t.1]] : List (List ℕ)), ¬ List.Sublist f (w.map Fin.val) := by
          intro f hf
          have hmem : f ∈ (betweennessToSPT3 b).forbidden := by
            simp only [betweennessToSPT3, List.mem_flatMap]
            refine ⟨t, ht, ?_⟩
            have hcond : (decide (t.1 < b.numElems) && decide (t.2.1 < b.numElems) &&
                decide (t.2.2 < b.numElems) && decide (t.1 ≠ t.2.1) &&
                decide (t.2.1 ≠ t.2.2) && decide (t.1 ≠ t.2.2)) = true := by
              simp [ha, hm, hc, ham, hmc, hac]
            simp only [hcond, ↓reduceIte]; exact hf
          have hlen : f.length ≤ 3 := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
            rcases hf with rfl | rfl | rfl | rfl <;> simp
          exact hwL f hmem hlen
        have hnot_tri : ∀ x y z : Fin (betweennessToSPT3 b).alphaSize, [x.val, y.val, z.val] ∈
            ([[t.1, t.2.2, t.2.1], [t.2.2, t.1, t.2.1], [t.2.1, t.1, t.2.2],
              [t.2.1, t.2.2, t.1]] : List (List ℕ)) →
            ¬ (w.idxOf x < w.idxOf y ∧ w.idxOf y < w.idxOf z) := by
          intro x y z hmem hord
          have hsub : List.Sublist [x, y, z] w :=
            (sublist_triple_iff_idxOf_lt hwE.1 (hwE.2 x) (hwE.2 y) (hwE.2 z)).mpr hord
          exact hforb [x.val, y.val, z.val] hmem (by simpa using hsub.map Fin.val)
        have h1 := hnot_tri fa fc fm (by simp [fa, fm, fc])
        have h2 := hnot_tri fc fa fm (by simp [fa, fm, fc])
        have h3 := hnot_tri fm fa fc (by simp [fa, fm, fc])
        have h4 := hnot_tri fm fc fa (by simp [fa, fm, fc])
        have hne1 : w.idxOf fa ≠ w.idxOf fm := fun h => ham (by
          have h1 := List.idxOf_lt_length_iff.mpr (hwE.2 fa)
          have h2 := List.idxOf_lt_length_iff.mpr (hwE.2 fm)
          have heq : fa = fm := by rw [← List.getElem_idxOf h1, ← List.getElem_idxOf h2]; congr 1
          exact congrArg Fin.val heq)
        have hne2 : w.idxOf fm ≠ w.idxOf fc := fun h => hmc (by
          have h1 := List.idxOf_lt_length_iff.mpr (hwE.2 fm)
          have h2 := List.idxOf_lt_length_iff.mpr (hwE.2 fc)
          have heq : fm = fc := by rw [← List.getElem_idxOf h1, ← List.getElem_idxOf h2]; congr 1
          exact congrArg Fin.val heq)
        have hne3 : w.idxOf fa ≠ w.idxOf fc := fun h => hac (by
          have h1 := List.idxOf_lt_length_iff.mpr (hwE.2 fa)
          have h2 := List.idxOf_lt_length_iff.mpr (hwE.2 fc)
          have heq : fa = fc := by rw [← List.getElem_idxOf h1, ← List.getElem_idxOf h2]; congr 1
          exact congrArg Fin.val heq)
        change (w.idxOf fa < w.idxOf fm ∧ w.idxOf fm < w.idxOf fc) ∨
          (w.idxOf fc < w.idxOf fm ∧ w.idxOf fm < w.idxOf fa)
        omega
      · exfalso
        have hnil : [] ∈ (betweennessToSPT3 b).forbidden := by
          simp only [betweennessToSPT3, List.mem_flatMap]
          refine ⟨t, ht, ?_⟩
          simp only [Bool.eq_false_iff.mpr hok, Bool.false_eq_true, ↓reduceIte, List.mem_singleton]
        exact hwL [] hnil (by simp) (List.nil_sublist _)
  · rintro ⟨rank, hinj, hsat⟩
    -- Sort `List.finRange (betweennessToSPT3 b).alphaSize` by `rank` to produce `w`.
    let rk : Fin (betweennessToSPT3 b).alphaSize → ℕ := fun x => rank ⟨x.val, x.isLt⟩
    have hrk_inj : Function.Injective rk := fun x y h =>
      Fin.ext (congrArg Fin.val (hinj h))
    let w : List (Fin (betweennessToSPT3 b).alphaSize) :=
      (List.finRange (betweennessToSPT3 b).alphaSize).mergeSort (fun x y => decide (rk x ≤ rk y))
    have hperm : w.Perm (List.finRange (betweennessToSPT3 b).alphaSize) := List.mergeSort_perm _ _
    have hw_nd : w.Nodup := hperm.nodup_iff.mpr (List.nodup_finRange _)
    have hw_cov : ∀ x : Fin (betweennessToSPT3 b).alphaSize, x ∈ w := fun x =>
      hperm.mem_iff.mpr (List.mem_finRange x)
    have hsorted : w.Pairwise fun x y => rk x ≤ rk y := by
      have hp := List.pairwise_mergeSort (l := List.finRange (betweennessToSPT3 b).alphaSize)
        (le := fun x y => decide (rk x ≤ rk y))
        (by intro a b c hab hbc; simp only [decide_eq_true_eq] at hab hbc ⊢; omega)
        (by intro a b; simp only [Bool.or_eq_true, decide_eq_true_eq]; omega)
      exact hp.imp fun h => by simpa using h
    have hidx_mono : ∀ x y : Fin (betweennessToSPT3 b).alphaSize,
        w.idxOf x < w.idxOf y → rk x < rk y := by
      intro x y hlt
      have hx := List.idxOf_lt_length_iff.mpr (hw_cov x)
      have hy := List.idxOf_lt_length_iff.mpr (hw_cov y)
      have hle := List.pairwise_iff_getElem.mp hsorted (w.idxOf x) (w.idxOf y) hx hy hlt
      rw [List.getElem_idxOf hx, List.getElem_idxOf hy] at hle
      have hne : x ≠ y := fun h => by subst h; exact lt_irrefl _ hlt
      exact lt_of_le_of_ne hle (fun heq => hne (hrk_inj heq))
    refine ⟨w, ?_, (mem_perfectPangramLanguage_iff).mpr ⟨hw_nd, hw_cov⟩⟩
    rw [SPTInstance.mem_language_iff]
    intro f hf _ hsub
    simp only [betweennessToSPT3, List.mem_flatMap] at hf
    obtain ⟨t, ht, hmem⟩ := hf
    obtain ⟨ha, hm, hc, hor⟩ := hsat t ht
    have hne1 : t.1 ≠ t.2.1 := fun h => by
      have : (⟨t.1, ha⟩ : Fin b.numElems) = ⟨t.2.1, hm⟩ := Fin.ext h
      rw [this] at hor; rcases hor with ⟨h1, _⟩ | ⟨_, h2⟩ <;> omega
    have hne2 : t.2.1 ≠ t.2.2 := fun h => by
      have : (⟨t.2.1, hm⟩ : Fin b.numElems) = ⟨t.2.2, hc⟩ := Fin.ext h
      rw [this] at hor; rcases hor with ⟨_, h2⟩ | ⟨h1, _⟩ <;> omega
    have hne3 : t.1 ≠ t.2.2 := fun h => by
      have : (⟨t.1, ha⟩ : Fin b.numElems) = ⟨t.2.2, hc⟩ := Fin.ext h
      rw [this] at hor; rcases hor with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
    have hcond : (decide (t.1 < b.numElems) && decide (t.2.1 < b.numElems) &&
        decide (t.2.2 < b.numElems) && decide (t.1 ≠ t.2.1) &&
        decide (t.2.1 ≠ t.2.2) && decide (t.1 ≠ t.2.2)) = true := by
      simp [ha, hm, hc, hne1, hne2, hne3]
    simp only [hcond, ↓reduceIte] at hmem
    let fa : Fin (betweennessToSPT3 b).alphaSize := ⟨t.1, ha⟩
    let fm : Fin (betweennessToSPT3 b).alphaSize := ⟨t.2.1, hm⟩
    let fc : Fin (betweennessToSPT3 b).alphaSize := ⟨t.2.2, hc⟩
    have hsub_rank : ∀ x y z : Fin (betweennessToSPT3 b).alphaSize,
        List.Sublist [x.val, y.val, z.val] (w.map Fin.val) →
        rk x < rk y ∧ rk y < rk z := by
      intro x y z hs
      have hs' : List.Sublist [x, y, z] w := by
        have hinjF : Function.Injective (Fin.val : Fin (betweennessToSPT3 b).alphaSize → ℕ) :=
          Fin.val_injective
        have hmap_sub : ∀ {l₁ l₂ : List (Fin (betweennessToSPT3 b).alphaSize)},
            List.Sublist (l₁.map Fin.val) (l₂.map Fin.val) → List.Sublist l₁ l₂ := by
          intro l₁ l₂ h
          induction l₂ generalizing l₁ with
          | nil =>
            cases l₁ with
            | nil => exact .slnil
            | cons _ _ => simp at h
          | cons b' bs ih =>
            cases l₁ with
            | nil => exact List.nil_sublist _
            | cons a as =>
              simp only [List.map_cons] at h
              rcases List.sublist_cons_iff.mp h with h1 | ⟨r, hr, hrl⟩
              · exact List.Sublist.cons b' (ih h1)
              · obtain ⟨hab, hr_eq⟩ := List.cons.inj hr.symm
                have hab' : a = b' := hinjF hab.symm
                subst hab'
                exact List.Sublist.cons_cons a (ih (hr_eq ▸ hrl))
        exact hmap_sub (by simpa using hs)
      have ⟨h1, h2⟩ := (sublist_triple_iff_idxOf_lt hw_nd (hw_cov x) (hw_cov y) (hw_cov z)).mp hs'
      exact ⟨hidx_mono x y h1, hidx_mono y z h2⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl
    · have ⟨h1, h2⟩ := hsub_rank fa fc fm hsub
      dsimp only [rk, fa, fm, fc] at h1 h2
      rcases hor with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
    · have ⟨h1, h2⟩ := hsub_rank fc fa fm hsub
      dsimp only [rk, fa, fm, fc] at h1 h2
      rcases hor with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
    · have ⟨h1, h2⟩ := hsub_rank fm fa fc hsub
      dsimp only [rk, fa, fm, fc] at h1 h2
      rcases hor with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
    · have ⟨h1, h2⟩ := hsub_rank fm fc fa hsub
      dsimp only [rk, fa, fm, fc] at h1 h2
      rcases hor with ⟨_, _⟩ | ⟨_, _⟩ <;> omega

/-- `betweennessToSPT3` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_betweennessToSPT3 :
    ComputableInPolyTime betweennessToSPT3 encBetweenness encSPT := by
  have hn := computableInPolyTime_betw_numElems
  have hforb : ComputableInPolyTime
      (fun b : BetweennessInstance =>
        b.triples.flatMap fun t =>
          if decide (t.1 < b.numElems) && decide (t.2.1 < b.numElems) &&
              decide (t.2.2 < b.numElems) && decide (t.1 ≠ t.2.1) &&
              decide (t.2.1 ≠ t.2.2) && decide (t.1 ≠ t.2.2) then
            [[t.1, t.2.2, t.2.1], [t.2.2, t.1, t.2.1], [t.2.1, t.1, t.2.2], [t.2.1, t.2.2, t.1]]
          else [[]])
      encBetweenness (encList (encList encNat)) := by
    let encP := encPair encUnary (encPair encNat (encPair encNat encNat))
    have hnb : ComputableInPolyTime (fun p : ℕ × ℕ × ℕ × ℕ => p.1) encP encNat :=
      unary_to_binary.comp (fst _ _)
    have ha : ComputableInPolyTime (fun p : ℕ × ℕ × ℕ × ℕ => p.2.1) encP encNat := (snd _ _).fst'
    have hm : ComputableInPolyTime (fun p : ℕ × ℕ × ℕ × ℕ => p.2.2.1) encP encNat :=
      (snd _ _).snd'.fst'
    have hc : ComputableInPolyTime (fun p : ℕ × ℕ × ℕ × ℕ => p.2.2.2) encP encNat :=
      (snd _ _).snd'.snd'
    have hcond := bool_and'
      (bool_and'
        (bool_and'
          (bool_and' (bool_and' (binary_lt' ha hnb) (binary_lt' hm hnb)) (binary_lt' hc hnb))
          (bool_not.comp (ComputableInPolyTime.beq ha hm)))
        (bool_not.comp (ComputableInPolyTime.beq hm hc)))
      (bool_not.comp (ComputableInPolyTime.beq ha hc))
    let mk3 {f1 f2 f3 : ℕ × ℕ × ℕ × ℕ → ℕ}
        (x : ComputableInPolyTime f1 encP encNat)
        (y : ComputableInPolyTime f2 encP encNat)
        (z : ComputableInPolyTime f3 encP encNat) :=
      (cons encNat).comp
        (x.prod ((cons encNat).comp (y.prod ((cons encNat).comp
          (z.prod (const (encOut := encList encNat) []))))))
    have h4 := (cons (encList encNat)).comp ((mk3 ha hc hm).prod
      ((cons (encList encNat)).comp ((mk3 hc ha hm).prod
        ((cons (encList encNat)).comp ((mk3 hm ha hc).prod
          ((cons (encList encNat)).comp ((mk3 hm hc ha).prod
            (const (encOut := encList (encList encNat)) []))))))))
    have hstep : ComputableInPolyTime
        (fun p : ℕ × ℕ × ℕ × ℕ =>
          if decide (p.2.1 < p.1) && decide (p.2.2.1 < p.1) && decide (p.2.2.2 < p.1) &&
              decide (p.2.1 ≠ p.2.2.1) && decide (p.2.2.1 ≠ p.2.2.2) &&
              decide (p.2.1 ≠ p.2.2.2) then
            [[p.2.1, p.2.2.2, p.2.2.1], [p.2.2.2, p.2.1, p.2.2.1],
             [p.2.2.1, p.2.1, p.2.2.2], [p.2.2.1, p.2.2.2, p.2.1]]
          else [[]])
        encP (encList (encList encNat)) :=
      (ComputableInPolyTime.ite' hcond h4
        (const (encOut := encList (encList encNat)) [[]])).of_enc_eq fun p =>
        congrArg (encList (encList encNat)) (by simp)
    exact (flatMapWith hstep hn computableInPolyTime_betw_triples).of_enc_eq fun _ => rfl
  exact (computableInPolyTime_spt_mk hn hforb).of_enc_eq fun _ => rfl

/-- Polynomial-time check whether a forbidden word `f` (`|f| ≤ 3`) occurs as a subsequence of a
duplicate-free list `w` of letters `< a`. -/
private def spt3ForbOccursOnPerm (w f : List ℕ) : Bool :=
  match f with
  | [] => true
  | [x] => decide (idxOfRaw w x < w.length)
  | [x, y] =>
    let ix := idxOfRaw w x
    let iy := idxOfRaw w y
    decide (ix < w.length) && decide (iy < w.length) && decide (ix < iy)
  | [x, y, z] =>
    let ix := idxOfRaw w x
    let iy := idxOfRaw w y
    let iz := idxOfRaw w z
    decide (ix < w.length) && decide (iy < w.length) && decide (iz < w.length) &&
      decide (ix < iy) && decide (iy < iz)
  | _ => false

private theorem spt3ForbOccursOnPerm_eq_true_iff {a : ℕ} {w : List (Fin a)}
    (hwE : w ∈ perfectPangramLanguage (Fin a)) {f : List ℕ} (hlen : f.length ≤ 3) :
    spt3ForbOccursOnPerm (w.map Fin.val) f = true ↔ List.Sublist f (w.map Fin.val) := by
  rw [mem_perfectPangramLanguage_iff] at hwE
  have hnd : (w.map Fin.val).Nodup :=
    (List.nodup_map_iff_inj_on hwE.1).mpr fun _ _ _ _ h => Fin.ext h
  cases f with
  | nil => simp [spt3ForbOccursOnPerm]
  | cons x r1 =>
    cases r1 with
    | nil =>
      simp only [spt3ForbOccursOnPerm, idxOfRaw_eq_idxOf, decide_eq_true_eq,
        List.idxOf_lt_length_iff, List.singleton_sublist]
    | cons y r2 =>
      cases r2 with
      | nil =>
        simp only [spt3ForbOccursOnPerm, idxOfRaw_eq_idxOf, Bool.and_eq_true, decide_eq_true_eq,
          List.idxOf_lt_length_iff]
        constructor
        · rintro ⟨⟨hx, hy⟩, hlt⟩
          have hpair : ∀ {l : List ℕ}, l.Nodup → x ∈ l → y ∈ l → l.idxOf x < l.idxOf y →
              List.Sublist [x, y] l := by
            intro l hl hx' hy' hlt'
            induction l with
            | nil => simp at hx'
            | cons b bs ihb =>
              rw [List.nodup_cons] at hl
              by_cases hbx : b = x
              · subst hbx
                have hby : b ≠ y := fun h => by subst h; simp at hlt'
                exact List.Sublist.cons_cons b (List.singleton_sublist.mpr
                  ((List.mem_cons.mp hy').resolve_left (Ne.symm hby)))
              · have hby : b ≠ y := fun h => by subst h; simp [List.idxOf_cons_ne _ hbx] at hlt'
                rw [List.idxOf_cons_ne _ hbx, List.idxOf_cons_ne _ hby,
                  Nat.succ_lt_succ_iff] at hlt'
                exact List.Sublist.cons b (ihb hl.2
                  ((List.mem_cons.mp hx').resolve_left (Ne.symm hbx))
                  ((List.mem_cons.mp hy').resolve_left (Ne.symm hby)) hlt')
          exact hpair hnd hx hy hlt
        · intro hsub
          have hx : x ∈ w.map Fin.val := hsub.subset List.mem_cons_self
          have hy : y ∈ w.map Fin.val := hsub.subset (by simp)
          refine ⟨⟨hx, hy⟩, ?_⟩
          have hpair : ∀ {l : List ℕ}, l.Nodup → List.Sublist [x, y] l →
              l.idxOf x < l.idxOf y := by
            intro l hl hp
            induction l with
            | nil => simp at hp
            | cons b bs ihb =>
              rw [List.nodup_cons] at hl
              rcases List.sublist_cons_iff.mp hp with hp' | ⟨r, hr, hrl⟩
              · have hbx : b ≠ x := fun h => hl.1 (h ▸ hp'.subset List.mem_cons_self)
                have hby : b ≠ y := fun h => hl.1 (h ▸ hp'.subset (by simp))
                rw [List.idxOf_cons_ne _ hbx, List.idxOf_cons_ne _ hby]
                exact Nat.succ_lt_succ (ihb hl.2 hp')
              · obtain ⟨rfl, rfl⟩ : b = x ∧ r = [y] := by simpa using hr.symm
                have hby : b ≠ y := fun h => hl.1 (h ▸ List.singleton_sublist.mp hrl)
                rw [List.idxOf_cons_self, List.idxOf_cons_ne _ hby]; exact Nat.succ_pos _
          exact hpair hnd hsub
      | cons z r3 =>
        cases r3 with
        | nil =>
          simp only [spt3ForbOccursOnPerm, idxOfRaw_eq_idxOf, Bool.and_eq_true, decide_eq_true_eq,
            List.idxOf_lt_length_iff]
          constructor
          · rintro ⟨⟨⟨⟨hx, hy⟩, hz⟩, h1⟩, h2⟩
            exact (sublist_triple_iff_idxOf_lt hnd hx hy hz).mpr ⟨h1, h2⟩
          · intro hsub
            have hx : x ∈ w.map Fin.val := hsub.subset List.mem_cons_self
            have hy : y ∈ w.map Fin.val := hsub.subset (by simp)
            have hz : z ∈ w.map Fin.val := hsub.subset (by simp)
            have ⟨h1, h2⟩ := (sublist_triple_iff_idxOf_lt hnd hx hy hz).mp hsub
            exact ⟨⟨⟨⟨hx, hy⟩, hz⟩, h1⟩, h2⟩
        | cons _ _ => simp only [List.length_cons] at hlen; omega

private theorem computableInPolyTime_spt3ForbOccursOnPerm :
    ComputableInPolyTime (fun p : List ℕ × List ℕ => spt3ForbOccursOnPerm p.1 p.2)
      (encPair (encList encNat) (encList encNat)) encBool := by
  let encP := encPair (encList encNat) (encList encNat)
  have hwLen : ComputableInPolyTime (fun p : List ℕ × List ℕ => p.1.length) encP encNat :=
    unary_to_binary.comp ((length (enc := encNat) (encL := encList encNat)).comp (fst _ _))
  have hfLen : ComputableInPolyTime (fun p : List ℕ × List ℕ => p.2.length) encP encUnary :=
    (length (enc := encNat) (encL := encList encNat)).comp (snd _ _)
  have h0 : ComputableInPolyTime (fun p : List ℕ × List ℕ => p.2.getD 0 0) encP encNat :=
    listGetDWithInput (snd _ _) (const (encOut := encUnary) 0) 0
  have h1 : ComputableInPolyTime (fun p : List ℕ × List ℕ => p.2.getD 1 0) encP encNat :=
    listGetDWithInput (snd _ _) (const (encOut := encUnary) 1) 0
  have h2 : ComputableInPolyTime (fun p : List ℕ × List ℕ => p.2.getD 2 0) encP encNat :=
    listGetDWithInput (snd _ _) (const (encOut := encUnary) 2) 0
  have ix := computableInPolyTime_idxOfRaw.comp ((fst _ _).prod h0)
  have iy := computableInPolyTime_idxOfRaw.comp ((fst _ _).prod h1)
  have iz := computableInPolyTime_idxOfRaw.comp ((fst _ _).prod h2)
  have hc0 := unary_beq hfLen (const (encOut := encUnary) 0)
  have hc1 := bool_and' (unary_beq hfLen (const (encOut := encUnary) 1)) (binary_lt' ix hwLen)
  have hc2 := bool_and' (unary_beq hfLen (const (encOut := encUnary) 2))
    (bool_and' (bool_and' (binary_lt' ix hwLen) (binary_lt' iy hwLen)) (binary_lt' ix iy))
  have hc3 := bool_and' (unary_beq hfLen (const (encOut := encUnary) 3))
    (bool_and' (bool_and' (bool_and' (bool_and' (binary_lt' ix hwLen) (binary_lt' iy hwLen))
      (binary_lt' iz hwLen)) (binary_lt' ix iy)) (binary_lt' iy iz))
  refine (bool_or' hc0 (bool_or' hc1 (bool_or' hc2 hc3))).of_enc_eq fun p => congrArg encBool ?_
  rcases p with ⟨w, f⟩
  cases f with
  | nil => simp [spt3ForbOccursOnPerm]
  | cons x r1 =>
    cases r1 with
    | nil => simp [spt3ForbOccursOnPerm]
    | cons y r2 =>
      cases r2 with
      | nil => simp [spt3ForbOccursOnPerm]
      | cons z r3 =>
        cases r3 with
        | nil => simp [spt3ForbOccursOnPerm]
        | cons _ _ => simp [spt3ForbOccursOnPerm]

/-- `SPTPerfectPangram 3 ∈ NP encSPT` (`main.tex:455`). -/
theorem spt3PerfectPangram_mem_NP :
    SPTPerfectPangram 3 ∈ NP encSPT := by
  let check : SPTInstance × List ℕ → Bool := fun p =>
    isPerfectPangramRaw p.1.alphaSize p.2 &&
      p.1.forbidden.all fun f => !spt3ForbOccursOnPerm p.2 f
  have hcheck : ComputableInPolyTime check (encPair encSPT (encList encUnary)) encBool := by
    have hwBin : ComputableInPolyTime (fun p : SPTInstance × List ℕ => p.2)
        (encPair encSPT (encList encUnary)) (encList encNat) :=
      ((map unary_to_binary).comp (snd _ _)).of_enc_eq fun _ => congrArg (encList encNat) (by simp)
    have hall : ComputableInPolyTime
        (fun p : SPTInstance × List ℕ => p.1.forbidden.all fun f => !spt3ForbOccursOnPerm p.2 f)
        (encPair encSPT (encList encUnary)) encBool :=
      allWith (bool_not.comp computableInPolyTime_spt3ForbOccursOnPerm) hwBin
        (computableInPolyTime_spt_forbidden.comp (fst _ _))
    exact bool_and'
      (computableInPolyTime_isPerfectPangramRaw.comp
        ((computableInPolyTime_spt_alphaSize.comp (fst _ _)).prod (snd _ _))) hall
  let p : Polynomial ℕ := 2 * Polynomial.X ^ 2 + 2 * Polynomial.X
  refine mem_NP_of_check (p := p) (Decoder.list Decoder.unary) hcheck ?_ ?_
  · intro s w h
    rw [mem_sptPerfectPangram_iff]
    simp only [check, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at h
    obtain ⟨w', rfl, hw'E⟩ := isPerfectPangramRaw_eq_true_iff.mp h.1
    refine ⟨w', ?_, hw'E⟩
    rw [SPTInstance.mem_language_iff]
    intro f hf hlen hsub
    have := (spt3ForbOccursOnPerm_eq_true_iff hw'E hlen).mpr hsub
    rw [h.2 f hf] at this; cases this
  · intro s hs
    rw [mem_sptPerfectPangram_iff] at hs
    obtain ⟨w', hw'L, hw'E⟩ := hs
    rw [SPTInstance.mem_language_iff] at hw'L
    refine ⟨w'.map Fin.val, ?_, ?_⟩
    · simp only [check, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true']
      refine ⟨isPerfectPangramRaw_eq_true_iff.mpr ⟨w', rfl, hw'E⟩, fun f hf => ?_⟩
      by_cases hlen : f.length ≤ 3
      · cases hb : spt3ForbOccursOnPerm (w'.map Fin.val) f with
        | false => rfl
        | true => exact absurd ((spt3ForbOccursOnPerm_eq_true_iff hw'E hlen).mp hb) (hw'L f hf hlen)
      · cases f with
        | nil => simp at hlen
        | cons _ r1 =>
          cases r1 with
          | nil => simp at hlen
          | cons _ r2 =>
            cases r2 with
            | nil => simp at hlen
            | cons _ r3 =>
              cases r3 with
              | nil => simp at hlen
              | cons _ _ => rfl
    · have hlen_w' : w'.length = s.alphaSize := by
        simpa using length_eq_card_of_mem_perfectPangramLanguage hw'E
      have hlist_len : ∀ l : List ℕ, (∀ x ∈ l, (encUnary x).length ≤ s.alphaSize) →
          (encList encUnary l).length ≤ l.length * (2 * s.alphaSize + 1) := by
        intro l
        induction l with
        | nil => intro _; simp [encList_nil]
        | cons x xs ih =>
          intro hb
          rw [encList_cons, List.length_append, length_frame, List.length_cons]
          have hx := hb x List.mem_cons_self
          have hxs := ih fun y hy => hb y (List.mem_cons_of_mem _ hy)
          rw [Nat.add_mul, Nat.one_mul]; omega
      have hle1 := hlist_len (w'.map Fin.val) fun x hx => by
        obtain ⟨c, _, rfl⟩ := List.mem_map.mp hx
        simp only [encUnary_apply, List.length_replicate]; exact Nat.le_of_lt c.isLt
      rw [List.length_map, hlen_w'] at hle1
      have ha := s.alphaSize_le_encSPT
      simp only [p, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_ofNat, Polynomial.eval_X]
      nlinarith

/-- `Betweenness` is `NP`-complete (`Opatrny79`, `main.tex:457`). -/
theorem betweenness_npComplete :
    NPComplete encBetweenness Betweenness :=
  ⟨PolyTimeReducible.mem_NP
      ⟨betweennessToSPT3, computableInPolyTime_betweennessToSPT3,
        fun b => (betweennessToSPT3_mem_iff b).symm⟩ spt3PerfectPangram_mem_NP,
    betweenness_npHard⟩

/-- **Theorem 6.2 (`main.tex:450-467`)**: `SPTPerfectPangram 3` is `NP`-hard. -/
theorem spt3PerfectPangram_npHard :
    NPHard encSPT (SPTPerfectPangram 3) :=
  betweenness_npHard.trans
    ⟨betweennessToSPT3, computableInPolyTime_betweennessToSPT3,
      fun b => (betweennessToSPT3_mem_iff b).symm⟩

/-- **Theorem 6.2 / Table 1 (`main.tex:450, 541`)**: `SPTPerfectPangram 3` is `NP`-complete. -/
theorem spt3PerfectPangram_npComplete :
    NPComplete encSPT (SPTPerfectPangram 3) :=
  ⟨spt3PerfectPangram_mem_NP, spt3PerfectPangram_npHard⟩

/-- **Theorem 6.2 / Table 1 (`main.tex:450, 541`)**: `SPTPangram 3` is `NP`-complete. -/
theorem spt3Pangram_npComplete :
    NPComplete encSPT (SPTPangram 3) := by
  rw [sptPangram_eq_sptPerfectPangram 3]
  exact spt3PerfectPangram_npComplete

end Papers.arxiv_1512_08168
