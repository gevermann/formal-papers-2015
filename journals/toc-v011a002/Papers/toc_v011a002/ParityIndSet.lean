module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Faben and Mark Jerrum, "The Complexity
   of Parity Graph Homomorphism: An Initial Investigation", toc-v011a002, DOI:
   https://doi.org/10.4086/toc.2015.v011a002. Original paper copyright (c) the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Problems.CountingSAT
public import CslibFrontier.Computability.Complexity.Reduction.Turing
public import Papers.toc_v011a002.Defs
import CslibFrontier.Computability.Complexity.Classes.SharpP.Closure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Logics.Propositional.CNF.ModelCount
import CslibFrontier.Logics.Propositional.CNF.PolyTime
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.ZMod.Basic

/-!
# Parity Independent Set (`⊕IndSet`) is `⊕P`-Complete

This module proves under standard Lean axioms that `⊕IndSet` (computing the parity of the number
of independent sets of a finite undirected graph, Section 5.2 of Faben–Jerrum 2015; originally
Valiant 2006 / Faben 2008) is `⊕P`-complete under polynomial-time many-one reductions (hence also
under polynomial-time Turing reductions).

## Construction

Given a CNF formula `φ` over `ℕ`, `cnfToParityIndSetGraph φ` creates:
* three vertices `4 * v` (`pos`), `4 * v + 1` (`neg`), and `4 * v + 2` (`aux`) forming a triangle
  for each distinct variable `v ∈ φ.distinctVars`;
* one vertex `4 * i + 3` for each clause index `i < φ.length`, adjacent to `pos l.1` for each
  positive literal `(l.1, true) ∈ φ[i]` and to `neg l.1` for each negative literal
  `(l.1, false) ∈ φ[i]`.

For any independent choice of `(pos, neg)` per variable, each `aux v` has `2` extensions when
`pos v = neg v = false` and `1` otherwise, and each clause vertex `i` has `2` extensions when no
literal of `φ[i]` is chosen and `1` otherwise. Over `ZMod 2`, only consistent truth assignments
satisfying every clause contribute `1`, giving `SharpIndSet (cnfToParityIndSetGraph φ) ≡
SharpSAT φ [MOD 2]`.

## Main results

* `SharpIndSet_mem_SharpP`: `SharpIndSet ∈ SharpP encGraph`.
* `ParityIndSet_mem_ParityP`: `ParityIndSet ∈ ParityP encGraph`.
* `odd_sharpIndSet_cnfToParityIndSetGraph_iff`: the parity-preserving reduction from `ParitySAT`.
* `ParityIndSet_parityPComplete`: `PolyTimeComplete ParityP encGraph ParityIndSet`.
* `ParityIndSet_parityPTuringComplete`: `ParityPTuringComplete encGraph ParityIndSet`.
-/

public section

namespace Papers.toc_v011a002

open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM
open scoped BigOperators

/-! ### Membership of `#IndSet` in `#P` and `⊕IndSet` in `⊕P` -/

/-- Executable verifier checking whether a bitmask `w` of length `G.distinctVertices.length`
selects an independent set of `G.induced`. -/
def indSetMaskVerifier (x : Cslib.Complexity.Graph × List Bool) : Bool :=
  let n := x.1.distinctVertices.length
  (List.range n).all fun i =>
    !(x.2.getD i false) ||
      (List.range n).all fun j =>
        !(x.2.getD j false) ||
          !(x.1.adjBool (x.1.distinctVertices.getD i 0) (x.1.distinctVertices.getD j 0))

/-- Polynomial-time certificate for `indSetMaskVerifier`. -/
@[fun_prop]
theorem computableInPolyTime_indSetMaskVerifier :
    ComputableInPolyTime indSetMaskVerifier (encPair encGraph encBits) encBool := by
  unfold indSetMaskVerifier
  fun_prop

theorem acceptCount_indSetMaskVerifier (G : Cslib.Complexity.Graph) :
    acceptCount indSetMaskVerifier G G.distinctVertices.length = SharpIndSet G := by
  classical
  let n := G.distinctVertices.length
  let eFin : (Fin n → Bool) ≃ Finset {v // v ∈ G.vertices} :=
    { toFun := fun w => Finset.univ.filter fun v => w (G.vertexEquiv.symm v) = true
      invFun := fun S i => decide (G.vertexEquiv i ∈ S)
      left_inv := fun w => by
        funext i
        simp [Equiv.symm_apply_apply]
      right_inv := fun S => by
        ext v
        simp [Equiv.apply_symm_apply] }
  have hpred : ∀ w : Fin n → Bool,
      indSetMaskVerifier (G, List.ofFn w) = true ↔ G.induced.IsIndepSet (eFin w : Set _) := by
    intro w
    simp only [indSetMaskVerifier, List.all_eq_true, List.mem_range, Bool.or_eq_true,
      Bool.not_eq_true', SimpleGraph.IsIndepSet, Set.Pairwise, Finset.mem_coe, eFin,
      Equiv.coe_fn_mk, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h u hu v hv _ huv
      have hi := (G.vertexEquiv.symm u).isLt
      have hj := (G.vertexEquiv.symm v).isLt
      have h' := h (G.vertexEquiv.symm u).1 hi
      rw [List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact hi), List.getElem_ofFn] at h'
      rcases h' with hfalse | hinner
      · exact Bool.noConfusion (hu.symm.trans hfalse)
      · have h'' := hinner (G.vertexEquiv.symm v).1 hj
        rw [List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact hj), List.getElem_ofFn] at h''
        rcases h'' with hfalse | hnotadj
        · exact Bool.noConfusion (hv.symm.trans hfalse)
        · rw [Cslib.Complexity.Graph.adjBool_eq_false_iff] at hnotadj
          have hu' : G.distinctVertices.getD (G.vertexEquiv.symm u).1 0 = u.1 := by
            rw [← Cslib.Complexity.Graph.vertexEquiv_apply, Equiv.apply_symm_apply]
          have hv' : G.distinctVertices.getD (G.vertexEquiv.symm v).1 0 = v.1 := by
            rw [← Cslib.Complexity.Graph.vertexEquiv_apply, Equiv.apply_symm_apply]
          rw [hu', hv'] at hnotadj
          exact hnotadj huv
    · intro h i hi
      rw [List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact hi), List.getElem_ofFn]
      by_cases hwi : w ⟨i, hi⟩ = true
      · right
        intro j hj
        rw [List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact hj), List.getElem_ofFn]
        by_cases hwj : w ⟨j, hj⟩ = true
        · right
          rw [Cslib.Complexity.Graph.adjBool_eq_false_iff]
          intro hadj
          have hne : G.vertexEquiv ⟨i, hi⟩ ≠ G.vertexEquiv ⟨j, hj⟩ := by
            intro heq
            have hval := congrArg Subtype.val heq
            rw [Cslib.Complexity.Graph.vertexEquiv_apply,
              Cslib.Complexity.Graph.vertexEquiv_apply] at hval
            exact hadj.ne hval
          have hu' : w (G.vertexEquiv.symm (G.vertexEquiv ⟨i, hi⟩)) = true := by
            simpa only [Equiv.symm_apply_apply] using hwi
          have hv' : w (G.vertexEquiv.symm (G.vertexEquiv ⟨j, hj⟩)) = true := by
            simpa only [Equiv.symm_apply_apply] using hwj
          have hna := h hu' hv' hne
          rw [Cslib.Complexity.Graph.induced_adj, Cslib.Complexity.Graph.vertexEquiv_apply,
            Cslib.Complexity.Graph.vertexEquiv_apply] at hna
          exact hna hadj
        · left
          exact Bool.eq_false_iff.mpr hwj
      · left
        exact Bool.eq_false_iff.mpr hwi
  rw [sharpIndSet_eq, Nat.card_eq_fintype_card, acceptCount]
  rw [← Fintype.card_coe]
  refine Fintype.card_congr
    { toFun := fun ⟨w, hw⟩ => ⟨eFin w, (hpred w).mp (Finset.mem_filter.mp hw).2⟩
      invFun := fun ⟨S, hS⟩ => ⟨eFin.symm S, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (hpred (eFin.symm S)).mpr (by simpa only [Equiv.apply_symm_apply] using hS)⟩⟩
      left_inv := fun ⟨w, _⟩ => Subtype.ext (eFin.symm_apply_apply w)
      right_inv := fun ⟨S, _⟩ => Subtype.ext (eFin.apply_symm_apply S) }

/-- `#IndSet` belongs to `#P`. -/
theorem SharpIndSet_mem_SharpP : SharpIndSet ∈ SharpP encGraph := by
  have hlen : ComputableInPolyTime (fun G : Cslib.Complexity.Graph => G.distinctVertices.length)
      encGraph encUnary := by
    fun_prop
  have h := mem_SharpP_of_polyTime_length computableInPolyTime_indSetMaskVerifier hlen
  convert h using 1
  funext G
  exact (acceptCount_indSetMaskVerifier G).symm

/-- `⊕IndSet` belongs to `⊕P`. -/
theorem ParityIndSet_mem_ParityP : ParityIndSet ∈ ParityP encGraph :=
  mem_ParityP_iff_exists_SharpP.mpr ⟨SharpIndSet, SharpIndSet_mem_SharpP, mem_parityIndSet_iff⟩

/-! ### Many-one reduction from `⊕SAT` to `⊕IndSet` -/

/-- Positive-literal vertex ID `4 * v` for variable `v`. -/
def posVert (v : ℕ) : ℕ := 4 * v

/-- Negative-literal vertex ID `4 * v + 1` for variable `v`. -/
def negVert (v : ℕ) : ℕ := 4 * v + 1

/-- Auxiliary triangle vertex ID `4 * v + 2` for variable `v`. -/
def auxVert (v : ℕ) : ℕ := 4 * v + 2

/-- Clause vertex ID `4 * i + 3` for clause index `i`. -/
def clVert (i : ℕ) : ℕ := 4 * i + 3

/-- The graph `G_φ` whose number of independent sets has the same parity as `SharpSAT φ`. -/
def cnfToParityIndSetGraph (φ : CNF ℕ) : Cslib.Complexity.Graph :=
  let vs := φ.distinctVars
  let verts := vs.flatMap (fun v => [posVert v, negVert v, auxVert v]) ++
    (List.range φ.length).map clVert
  let triEdges := vs.flatMap fun v =>
    [(posVert v, negVert v), (posVert v, auxVert v), (negVert v, auxVert v)]
  let clEdges := (occurrences φ).map fun o =>
    (clVert o.clause, if o.lit.2 then posVert o.lit.1 else negVert o.lit.1)
  ⟨verts, triEdges ++ clEdges⟩

/-- Polynomial-time certificate for `cnfToParityIndSetGraph`. -/
@[fun_prop]
theorem computableInPolyTime_cnfToParityIndSetGraph :
    ComputableInPolyTime cnfToParityIndSetGraph encCNF encGraph := by
  have hpos : ComputableInPolyTime posVert encNat encNat := by
    unfold posVert
    fun_prop
  have hneg : ComputableInPolyTime negVert encNat encNat := by
    unfold negVert
    fun_prop
  have haux : ComputableInPolyTime auxVert encNat encNat := by
    unfold auxVert
    fun_prop
  have hcl : ComputableInPolyTime clVert encUnary encNat := by
    unfold clVert
    exact ComputableInPolyTime.binary_add.comp
      ((ComputableInPolyTime.binary_mul.comp
        ((ComputableInPolyTime.const 4).prod ComputableInPolyTime.unary_to_binary)).prod
        (ComputableInPolyTime.const 3))
  have hvs : ComputableInPolyTime (CNF.distinctVars (V := ℕ)) encCNF (encList encNat) :=
    CNF.computableInPolyTime_distinctVars encNat
  have hlen : ComputableInPolyTime (fun φ : CNF ℕ => φ.length) encCNF encUnary :=
    CNF.computableInPolyTime_length (encV := encNat) .id'
  have hverts1 : ComputableInPolyTime
      (fun φ : CNF ℕ => φ.distinctVars.flatMap fun v => [posVert v, negVert v, auxVert v])
      encCNF (encList encNat) := by
    refine ComputableInPolyTime.flatMapWithInput (encA := encNat) (encB := encNat) hvs ?_
    have hitem : ComputableInPolyTime (fun v : ℕ => [posVert v, negVert v, auxVert v])
        encNat (encList encNat) :=
      ComputableInPolyTime.cons' hpos (ComputableInPolyTime.cons' hneg
        (ComputableInPolyTime.cons' haux (.const [])))
    exact hitem.comp (.snd encCNF encNat)
  have hverts2 : ComputableInPolyTime
      (fun φ : CNF ℕ => (List.range φ.length).map clVert) encCNF (encList encNat) :=
    (ComputableInPolyTime.map hcl).comp (ComputableInPolyTime.range.comp hlen)
  have hverts : ComputableInPolyTime (fun φ : CNF ℕ => (cnfToParityIndSetGraph φ).vertices)
      encCNF (encList encNat) :=
    ComputableInPolyTime.listAppend' hverts1 hverts2
  have htri : ComputableInPolyTime
      (fun φ : CNF ℕ => φ.distinctVars.flatMap fun v =>
        [(posVert v, negVert v), (posVert v, auxVert v), (negVert v, auxVert v)])
      encCNF (encList (encPair encNat encNat)) := by
    refine ComputableInPolyTime.flatMapWithInput (encA := encNat)
      (encB := encPair encNat encNat) hvs ?_
    have hitem : ComputableInPolyTime
        (fun v : ℕ => [(posVert v, negVert v), (posVert v, auxVert v), (negVert v, auxVert v)])
        encNat (encList (encPair encNat encNat)) :=
      ComputableInPolyTime.cons' (hpos.prod hneg)
        (ComputableInPolyTime.cons' (hpos.prod haux)
          (ComputableInPolyTime.cons' (hneg.prod haux) (.const [])))
    exact hitem.comp (.snd encCNF encNat)
  have hocc : ComputableInPolyTime (occurrences (V := ℕ)) encCNF
      (encList (encOccurrence encNat)) :=
    computableInPolyTime_occurrences encNat
  have hclEdgeItem : ComputableInPolyTime
      (fun o : Occurrence ℕ =>
        (clVert o.clause, if o.lit.2 then posVert o.lit.1 else negVert o.lit.1))
      (encOccurrence encNat) (encPair encNat encNat) := by
    have hclause : ComputableInPolyTime (fun o : Occurrence ℕ => o.clause)
        (encOccurrence encNat) encUnary := encOccurrence_clause_polyTime encNat .id'
    have hlit : ComputableInPolyTime (fun o : Occurrence ℕ => o.lit)
        (encOccurrence encNat) (encPair encNat encBool) := encOccurrence_lit_polyTime encNat .id'
    have hvar : ComputableInPolyTime (fun o : Occurrence ℕ => o.lit.1)
        (encOccurrence encNat) encNat := (ComputableInPolyTime.fst encNat encBool).comp hlit
    have hpol : ComputableInPolyTime (fun o : Occurrence ℕ => o.lit.2)
        (encOccurrence encNat) encBool := (ComputableInPolyTime.snd encNat encBool).comp hlit
    exact (hcl.comp hclause).prod (ComputableInPolyTime.ite hpol (hpos.comp hvar) (hneg.comp hvar))
  have hclEdges : ComputableInPolyTime
      (fun φ : CNF ℕ => (occurrences φ).map fun o =>
        (clVert o.clause, if o.lit.2 then posVert o.lit.1 else negVert o.lit.1))
      encCNF (encList (encPair encNat encNat)) :=
    (ComputableInPolyTime.map hclEdgeItem).comp hocc
  have hedges : ComputableInPolyTime (fun φ : CNF ℕ => (cnfToParityIndSetGraph φ).edges)
      encCNF (encList (encPair encNat encNat)) :=
    ComputableInPolyTime.listAppend' htri hclEdges
  exact encGraph_mk_polyTime hverts hedges

/-! ### Vertex and adjacency characterization of `cnfToParityIndSetGraph` -/

private theorem mem_vertices_cnfToParityIndSetGraph (φ : CNF ℕ) (x : ℕ) :
    x ∈ (cnfToParityIndSetGraph φ).vertices ↔
      (∃ v ∈ φ.vars, x = posVert v ∨ x = negVert v ∨ x = auxVert v) ∨
        ∃ i < φ.length, x = clVert i := by
  simp only [cnfToParityIndSetGraph, List.mem_append, List.mem_flatMap, List.mem_cons,
    List.not_mem_nil, or_false, CNF.mem_distinctVars, List.mem_map, List.mem_range,
    @eq_comm _ x (clVert _)]

private theorem mem_edges_cnfToParityIndSetGraph (φ : CNF ℕ) (a b : ℕ) :
    (a, b) ∈ (cnfToParityIndSetGraph φ).edges ↔
      (∃ v ∈ φ.vars, (a = posVert v ∧ b = negVert v) ∨ (a = posVert v ∧ b = auxVert v) ∨
        (a = negVert v ∧ b = auxVert v)) ∨
      ∃ (i : ℕ) (hi : i < φ.length) (l : Literal ℕ),
        l ∈ φ[i] ∧ a = clVert i ∧ b = (if l.2 then posVert l.1 else negVert l.1) := by
  simp only [cnfToParityIndSetGraph, List.mem_append, List.mem_flatMap, List.mem_cons,
    List.not_mem_nil, or_false, Prod.mk.injEq, CNF.mem_distinctVars, List.mem_map]
  refine or_congr Iff.rfl ⟨?_, ?_⟩
  · rintro ⟨o, ho, ha, hb⟩
    obtain ⟨hi, hj, hlit⟩ := mem_occurrences.mp ho
    exact ⟨o.clause, hi, o.lit, hlit ▸ List.getElem_mem hj, ha.symm, hb.symm⟩
  · rintro ⟨i, hi, l, hl, rfl, rfl⟩
    obtain ⟨j, hj, hlj⟩ := List.mem_iff_getElem.mp hl
    exact ⟨⟨i, j, l⟩, mem_occurrences.mpr ⟨hi, hj, hlj.symm⟩, rfl, rfl⟩

private def parityIndSetSplitEquiv (φ : CNF ℕ) :
    ({x // x ∈ (cnfToParityIndSetGraph φ).vertices} → Bool) ≃
      (φ.vars.toFinset → Bool × Bool) × (φ.vars.toFinset → Bool) × (Fin φ.length → Bool) where
  toFun f :=
    (fun v =>
        (f ⟨posVert v.1, (mem_vertices_cnfToParityIndSetGraph φ _).mpr
            (Or.inl ⟨v.1, List.mem_toFinset.mp v.2, Or.inl rfl⟩)⟩,
         f ⟨negVert v.1, (mem_vertices_cnfToParityIndSetGraph φ _).mpr
            (Or.inl ⟨v.1, List.mem_toFinset.mp v.2, Or.inr (Or.inl rfl)⟩)⟩),
     fun v =>
        f ⟨auxVert v.1, (mem_vertices_cnfToParityIndSetGraph φ _).mpr
          (Or.inl ⟨v.1, List.mem_toFinset.mp v.2, Or.inr (Or.inr rfl)⟩)⟩,
     fun i =>
        f ⟨clVert i.1, (mem_vertices_cnfToParityIndSetGraph φ _).mpr
          (Or.inr ⟨i.1, i.2, rfl⟩)⟩)
  invFun p x :=
    let q := x.1 / 4
    let r := x.1 % 4
    if hr0 : r = 0 then
      have hq : q ∈ φ.vars.toFinset := by
        have hx := (mem_vertices_cnfToParityIndSetGraph φ x.1).mp x.2
        rcases hx with ⟨v, hv, h | h | h⟩ | ⟨i, _, h⟩ <;>
          simp only [posVert, negVert, auxVert, clVert] at h <;>
          [exact (show q = v by omega) ▸ List.mem_toFinset.mpr hv; omega; omega; omega]
      (p.1 ⟨q, hq⟩).1
    else if hr1 : r = 1 then
      have hq : q ∈ φ.vars.toFinset := by
        have hx := (mem_vertices_cnfToParityIndSetGraph φ x.1).mp x.2
        rcases hx with ⟨v, hv, h | h | h⟩ | ⟨i, _, h⟩ <;>
          simp only [posVert, negVert, auxVert, clVert] at h <;>
          [omega; exact (show q = v by omega) ▸ List.mem_toFinset.mpr hv; omega; omega]
      (p.1 ⟨q, hq⟩).2
    else if hr2 : r = 2 then
      have hq : q ∈ φ.vars.toFinset := by
        have hx := (mem_vertices_cnfToParityIndSetGraph φ x.1).mp x.2
        rcases hx with ⟨v, hv, h | h | h⟩ | ⟨i, _, h⟩ <;>
          simp only [posVert, negVert, auxVert, clVert] at h <;>
          [omega; omega; exact (show q = v by omega) ▸ List.mem_toFinset.mpr hv; omega]
      p.2.1 ⟨q, hq⟩
    else
      have hq : q < φ.length := by
        have hx := (mem_vertices_cnfToParityIndSetGraph φ x.1).mp x.2
        rcases hx with ⟨v, _, h | h | h⟩ | ⟨i, hi, h⟩ <;>
          simp only [posVert, negVert, auxVert, clVert] at h <;>
          [omega; omega; omega; exact (show q = i by omega) ▸ hi]
      p.2.2 ⟨q, hq⟩
  left_inv f := by
    funext ⟨x, hx⟩
    have hx' := (mem_vertices_cnfToParityIndSetGraph φ x).mp hx
    rcases hx' with ⟨v, hv, rfl | rfl | rfl⟩ | ⟨i, hi, rfl⟩
    · have h0 : posVert v % 4 = 0 := by unfold posVert; omega
      have hq : posVert v / 4 = v := by unfold posVert; omega
      simp only [h0, ↓reduceDIte]
      exact congrArg f (Subtype.ext (by dsimp only [posVert]; omega))
    · have h1 : negVert v % 4 = 1 := by unfold negVert; omega
      have hq : negVert v / 4 = v := by unfold negVert; omega
      simp only [h1, ↓reduceDIte]
      exact congrArg f (Subtype.ext (by dsimp only [negVert]; omega))
    · have h2 : auxVert v % 4 = 2 := by unfold auxVert; omega
      have hq : auxVert v / 4 = v := by unfold auxVert; omega
      simp only [h2, ↓reduceDIte]
      exact congrArg f (Subtype.ext (by dsimp only [auxVert]; omega))
    · have h3 : clVert i % 4 = 3 := by unfold clVert; omega
      have hq : clVert i / 4 = i := by unfold clVert; omega
      simp only [show clVert i % 4 ≠ 0 by omega, show clVert i % 4 ≠ 1 by omega,
        show clVert i % 4 ≠ 2 by omega, ↓reduceDIte]
      exact congrArg f (Subtype.ext (by dsimp only [clVert]; omega))
  right_inv p := by
    rcases p with ⟨base, aux, cl⟩
    refine Prod.ext (funext fun v => Prod.ext ?_ ?_)
      (Prod.ext (funext fun v => ?_) (funext fun i => ?_))
    · dsimp only
      have h0 : posVert v.1 % 4 = 0 := by unfold posVert; omega
      have hq : posVert v.1 / 4 = v.1 := by unfold posVert; omega
      simp only [h0, ↓reduceDIte]
      exact congrArg (fun u => (base u).1) (Subtype.ext hq)
    · dsimp only
      have h1 : negVert v.1 % 4 = 1 := by unfold negVert; omega
      have hq : negVert v.1 / 4 = v.1 := by unfold negVert; omega
      simp only [h1, ↓reduceDIte]
      exact congrArg (fun u => (base u).2) (Subtype.ext hq)
    · dsimp only
      have h2 : auxVert v.1 % 4 = 2 := by unfold auxVert; omega
      have hq : auxVert v.1 / 4 = v.1 := by unfold auxVert; omega
      simp only [h2, ↓reduceDIte]
      exact congrArg aux (Subtype.ext hq)
    · dsimp only
      have h3 : clVert i.1 % 4 = 3 := by unfold clVert; omega
      have hq : clVert i.1 / 4 = i.1 := by unfold clVert; omega
      simp only [show clVert i.1 % 4 ≠ 0 by omega, show clVert i.1 % 4 ≠ 1 by omega,
        show clVert i.1 % 4 ≠ 2 by omega, ↓reduceDIte]
      exact congrArg cl (Fin.ext hq)

private theorem isIndepSet_cnfToParityIndSetGraph_iff (φ : CNF ℕ)
    (f : {x // x ∈ (cnfToParityIndSetGraph φ).vertices} → Bool) :
    (cnfToParityIndSetGraph φ).induced.IsIndepSet
        ((Finset.univ.filter fun x => f x = true : Finset _) : Set _) ↔
      let p := parityIndSetSplitEquiv φ f
      (∀ v : φ.vars.toFinset, ¬((p.1 v).1 = true ∧ (p.1 v).2 = true)) ∧
      (∀ v : φ.vars.toFinset, p.2.1 v = true → (p.1 v).1 = false ∧ (p.1 v).2 = false) ∧
      (∀ i : Fin φ.length, p.2.2 i = true →
        ∀ l (hl : l ∈ φ[i]),
          (if l.2 then
              (p.1 ⟨l.1, List.mem_toFinset.mpr (CNF.mem_vars.mpr
                ⟨φ[i], List.getElem_mem i.2, l.2, hl⟩)⟩).1
            else
              (p.1 ⟨l.1, List.mem_toFinset.mpr (CNF.mem_vars.mpr
                ⟨φ[i], List.getElem_mem i.2, l.2, hl⟩)⟩).2) = false) := by
  let G := cnfToParityIndSetGraph φ
  have hmem_pos (v : φ.vars.toFinset) : posVert v.1 ∈ G.vertices :=
    (mem_vertices_cnfToParityIndSetGraph φ _).mpr
      (Or.inl ⟨v.1, List.mem_toFinset.mp v.2, Or.inl rfl⟩)
  have hmem_neg (v : φ.vars.toFinset) : negVert v.1 ∈ G.vertices :=
    (mem_vertices_cnfToParityIndSetGraph φ _).mpr
      (Or.inl ⟨v.1, List.mem_toFinset.mp v.2, Or.inr (Or.inl rfl)⟩)
  have hmem_aux (v : φ.vars.toFinset) : auxVert v.1 ∈ G.vertices :=
    (mem_vertices_cnfToParityIndSetGraph φ _).mpr
      (Or.inl ⟨v.1, List.mem_toFinset.mp v.2, Or.inr (Or.inr rfl)⟩)
  have hmem_cl (i : Fin φ.length) : clVert i.1 ∈ G.vertices :=
    (mem_vertices_cnfToParityIndSetGraph φ _).mpr (Or.inr ⟨i.1, i.2, rfl⟩)
  have hindep : G.induced.IsIndepSet
        ((Finset.univ.filter fun x => f x = true : Finset _) : Set _) ↔
      ∀ u v : {x // x ∈ G.vertices}, f u = true → f v = true →
        (u.1, v.1) ∈ G.edges → u = v := by
    simp only [SimpleGraph.IsIndepSet, Set.Pairwise, Finset.mem_coe, Finset.mem_filter,
      Finset.mem_univ, true_and, Cslib.Complexity.Graph.induced_adj,
      Cslib.Complexity.Graph.toSimpleGraph_adj]
    constructor
    · intro h u v hu hv hedge
      by_contra hne
      exact h hu hv hne ⟨fun hval => hne (Subtype.ext hval), Or.inl hedge⟩
    · intro h u hu v hv hne ⟨_, hedge⟩
      rcases hedge with hedge | hedge
      · exact hne (h u v hu hv hedge)
      · exact hne (h v u hv hu hedge).symm
  rw [hindep]
  dsimp only [parityIndSetSplitEquiv, Equiv.coe_fn_mk]
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · rintro v ⟨hp, hn⟩
      have heq := h ⟨posVert v.1, hmem_pos v⟩ ⟨negVert v.1, hmem_neg v⟩ hp hn
        ((mem_edges_cnfToParityIndSetGraph φ _ _).mpr
          (Or.inl ⟨v.1, List.mem_toFinset.mp v.2, Or.inl ⟨rfl, rfl⟩⟩))
      have hval := congrArg Subtype.val heq
      dsimp only [posVert, negVert] at hval
      omega
    · intro v ha
      constructor
      · by_contra hp
        have hpt : f ⟨posVert v.1, hmem_pos v⟩ = true := Bool.eq_true_of_not_eq_false hp
        have heq := h ⟨posVert v.1, hmem_pos v⟩ ⟨auxVert v.1, hmem_aux v⟩ hpt ha
          ((mem_edges_cnfToParityIndSetGraph φ _ _).mpr
            (Or.inl ⟨v.1, List.mem_toFinset.mp v.2, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩))
        have hval := congrArg Subtype.val heq
        dsimp only [posVert, auxVert] at hval
        omega
      · by_contra hn
        have hnt : f ⟨negVert v.1, hmem_neg v⟩ = true := Bool.eq_true_of_not_eq_false hn
        have heq := h ⟨negVert v.1, hmem_neg v⟩ ⟨auxVert v.1, hmem_aux v⟩ hnt ha
          ((mem_edges_cnfToParityIndSetGraph φ _ _).mpr
            (Or.inl ⟨v.1, List.mem_toFinset.mp v.2, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩))
        have hval := congrArg Subtype.val heq
        dsimp only [negVert, auxVert] at hval
        omega
    · intro i hci l hl
      rcases l with ⟨w, pol⟩
      have hvmem : w ∈ φ.vars.toFinset :=
        List.mem_toFinset.mpr (CNF.mem_vars.mpr ⟨φ[i], List.getElem_mem i.2, pol, hl⟩)
      cases pol
      · simp only [Bool.false_eq_true, ↓reduceIte]
        by_contra hn
        have hnt : f ⟨negVert w, hmem_neg ⟨w, hvmem⟩⟩ = true :=
          Bool.eq_true_of_not_eq_false hn
        have heq := h ⟨clVert i.1, hmem_cl i⟩ ⟨negVert w, hmem_neg ⟨w, hvmem⟩⟩ hci hnt
          ((mem_edges_cnfToParityIndSetGraph φ _ _).mpr
            (Or.inr ⟨i.1, i.2, (w, false), hl, rfl, rfl⟩))
        have hval := congrArg Subtype.val heq
        dsimp only [clVert, negVert] at hval
        omega
      · simp only [↓reduceIte]
        by_contra hp
        have hpt : f ⟨posVert w, hmem_pos ⟨w, hvmem⟩⟩ = true :=
          Bool.eq_true_of_not_eq_false hp
        have heq := h ⟨clVert i.1, hmem_cl i⟩ ⟨posVert w, hmem_pos ⟨w, hvmem⟩⟩ hci hpt
          ((mem_edges_cnfToParityIndSetGraph φ _ _).mpr
            (Or.inr ⟨i.1, i.2, (w, true), hl, rfl, rfl⟩))
        have hval := congrArg Subtype.val heq
        dsimp only [clVert, posVert] at hval
        omega
  · rintro ⟨hpn, haux, hcl⟩ u v hu hv hedge
    rw [mem_edges_cnfToParityIndSetGraph] at hedge
    rcases hedge with ⟨w, hw, ⟨huw, hvw⟩ | ⟨huw, hvw⟩ | ⟨huw, hvw⟩⟩ | ⟨i, hi, l, hl, hui, hvl⟩
    · have hw' : w ∈ φ.vars.toFinset := List.mem_toFinset.mpr hw
      have hu' : u = ⟨posVert w, hmem_pos ⟨w, hw'⟩⟩ := Subtype.ext huw
      have hv' : v = ⟨negVert w, hmem_neg ⟨w, hw'⟩⟩ := Subtype.ext hvw
      rw [hu'] at hu; rw [hv'] at hv
      exact (hpn ⟨w, hw'⟩ ⟨hu, hv⟩).elim
    · have hw' : w ∈ φ.vars.toFinset := List.mem_toFinset.mpr hw
      have hu' : u = ⟨posVert w, hmem_pos ⟨w, hw'⟩⟩ := Subtype.ext huw
      have hv' : v = ⟨auxVert w, hmem_aux ⟨w, hw'⟩⟩ := Subtype.ext hvw
      rw [hu'] at hu; rw [hv'] at hv
      exact Bool.noConfusion (hu.symm.trans (haux ⟨w, hw'⟩ hv).1)
    · have hw' : w ∈ φ.vars.toFinset := List.mem_toFinset.mpr hw
      have hu' : u = ⟨negVert w, hmem_neg ⟨w, hw'⟩⟩ := Subtype.ext huw
      have hv' : v = ⟨auxVert w, hmem_aux ⟨w, hw'⟩⟩ := Subtype.ext hvw
      rw [hu'] at hu; rw [hv'] at hv
      exact Bool.noConfusion (hu.symm.trans (haux ⟨w, hw'⟩ hv).2)
    · rcases l with ⟨w, pol⟩
      have hvmem : w ∈ φ.vars.toFinset :=
        List.mem_toFinset.mpr (CNF.mem_vars.mpr ⟨φ[i], List.getElem_mem hi, pol, hl⟩)
      have hu' : u = ⟨clVert i, hmem_cl ⟨i, hi⟩⟩ := Subtype.ext hui
      rw [hu'] at hu
      have hbad := hcl ⟨i, hi⟩ hu (w, pol) hl
      cases pol
      · simp only [Bool.false_eq_true, ↓reduceIte] at hbad hvl
        have hv' : v = ⟨negVert w, hmem_neg ⟨w, hvmem⟩⟩ := Subtype.ext hvl
        rw [hv'] at hv
        exact Bool.noConfusion (hv.symm.trans hbad)
      · simp only [↓reduceIte] at hbad hvl
        have hv' : v = ⟨posVert w, hmem_pos ⟨w, hvmem⟩⟩ := Subtype.ext hvl
        rw [hv'] at hv
        exact Bool.noConfusion (hv.symm.trans hbad)

/-- **Parity preservation of `cnfToParityIndSetGraph`**: the number of independent sets of
`cnfToParityIndSetGraph φ` is congruent modulo `2` to `SharpSAT φ`. -/
theorem sharpIndSet_cnfToParityIndSetGraph_mod_two (φ : CNF ℕ) :
    (SharpIndSet (cnfToParityIndSetGraph φ) : ZMod 2) = (SharpSAT φ : ZMod 2) := by
  classical
  let G := cnfToParityIndSetGraph φ
  let Base := φ.vars.toFinset → Bool × Bool
  let validBase (b : Base) : Prop := ∀ v, ¬((b v).1 = true ∧ (b v).2 = true)
  let auxOk (b : Base) (v : φ.vars.toFinset) (a : Bool) : Prop :=
    a = true → (b v).1 = false ∧ (b v).2 = false
  let clOk (b : Base) (i : Fin φ.length) (c : Bool) : Prop :=
    c = true → ∀ l (hl : l ∈ φ[i]),
      (if l.2 then
          (b ⟨l.1, List.mem_toFinset.mpr (CNF.mem_vars.mpr
            ⟨φ[i], List.getElem_mem i.2, l.2, hl⟩)⟩).1
        else
          (b ⟨l.1, List.mem_toFinset.mpr (CNF.mem_vars.mpr
            ⟨φ[i], List.getElem_mem i.2, l.2, hl⟩)⟩).2) = false
  let eIndep : {S : Finset {x // x ∈ G.vertices} // G.induced.IsIndepSet (S : Set _)} ≃
      Σ b : {b : Base // validBase b},
        (∀ v : φ.vars.toFinset, {a : Bool // auxOk b.1 v a}) ×
        (∀ i : Fin φ.length, {c : Bool // clOk b.1 i c}) :=
    { toFun := fun ⟨S, hS⟩ =>
        let f : {x // x ∈ G.vertices} → Bool := fun x => decide (x ∈ S)
        have hfS : Finset.univ.filter (fun x => f x = true) = S := by
          ext x; simp [f]
        have hcond := (isIndepSet_cnfToParityIndSetGraph_iff φ f).mp (hfS.symm ▸ hS)
        ⟨⟨(parityIndSetSplitEquiv φ f).1, hcond.1⟩,
          (fun v => ⟨(parityIndSetSplitEquiv φ f).2.1 v, hcond.2.1 v⟩,
           fun i => ⟨(parityIndSetSplitEquiv φ f).2.2 i, hcond.2.2 i⟩)⟩
      invFun := fun ⟨⟨b, hb⟩, ⟨a, c⟩⟩ =>
        let f := (parityIndSetSplitEquiv φ).symm (b, fun v => (a v).1, fun i => (c i).1)
        have hcond : G.induced.IsIndepSet
            ((Finset.univ.filter fun x => f x = true : Finset _) : Set _) := by
          rw [isIndepSet_cnfToParityIndSetGraph_iff]
          have hsp : parityIndSetSplitEquiv φ f = (b, fun v => (a v).1, fun i => (c i).1) :=
            (parityIndSetSplitEquiv φ).apply_symm_apply _
          rw [hsp]
          exact ⟨hb, fun v => (a v).2, fun i => (c i).2⟩
        ⟨Finset.univ.filter fun x => f x = true, hcond⟩
      left_inv := fun ⟨S, _⟩ => by
        refine Subtype.ext ?_
        have h1 : (parityIndSetSplitEquiv φ).symm
            (parityIndSetSplitEquiv φ (fun x => decide (x ∈ S))) = fun x => decide (x ∈ S) :=
          (parityIndSetSplitEquiv φ).symm_apply_apply _
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [congrFun h1 x, decide_eq_true_iff]
      right_inv := fun ⟨⟨b, hb⟩, ⟨a, c⟩⟩ => by
        dsimp only
        let f := (parityIndSetSplitEquiv φ).symm (b, fun v => (a v).1, fun i => (c i).1)
        have hf : (fun x => decide (x ∈ Finset.univ.filter fun y => f y = true)) = f := by
          funext x; simp
        have hsp : parityIndSetSplitEquiv φ f = (b, fun v => (a v).1, fun i => (c i).1) :=
          (parityIndSetSplitEquiv φ).apply_symm_apply _
        have hsplit : parityIndSetSplitEquiv φ
            (fun x => decide (x ∈ Finset.univ.filter fun y => f y = true)) =
            (b, fun v => (a v).1, fun i => (c i).1) := by
          rw [hf, hsp]
        have hheq : ∀ {b₁ b₂ : {b : Base // validBase b}} (heq : b₁ = b₂)
            (p₁ : (∀ v : φ.vars.toFinset, {a : Bool // auxOk b₁.1 v a}) ×
              (∀ i : Fin φ.length, {c : Bool // clOk b₁.1 i c}))
            (p₂ : (∀ v : φ.vars.toFinset, {a : Bool // auxOk b₂.1 v a}) ×
              (∀ i : Fin φ.length, {c : Bool // clOk b₂.1 i c})),
            (∀ v, (p₁.1 v).1 = (p₂.1 v).1) → (∀ i, (p₁.2 i).1 = (p₂.2 i).1) → HEq p₁ p₂ := by
          rintro b₁ _ rfl p₁ p₂ h1 h2
          exact heq_of_eq (Prod.ext (funext fun v => Subtype.ext (h1 v))
            (funext fun i => Subtype.ext (h2 i)))
        refine Sigma.ext (Subtype.ext (congrArg Prod.fst hsplit))
          (hheq (Subtype.ext (congrArg Prod.fst hsplit)) _ _ ?_ ?_)
        · intro v; exact congrFun (congrArg (fun p => p.2.1) hsplit) v
        · intro i; exact congrFun (congrArg (fun p => p.2.2) hsplit) i }
  have hcard : SharpIndSet G =
      ∑ b : {b : Base // validBase b},
        (∏ v : φ.vars.toFinset, Fintype.card {a : Bool // auxOk b.1 v a}) *
        (∏ i : Fin φ.length, Fintype.card {c : Bool // clOk b.1 i c}) := by
    rw [sharpIndSet_eq, Nat.card_eq_fintype_card, Fintype.card_congr eIndep, Fintype.card_sigma]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Fintype.card_prod, Fintype.card_pi, Fintype.card_pi]
  have haux_card (b : Base) (v : φ.vars.toFinset) :
      (Fintype.card {a : Bool // auxOk b v a} : ZMod 2) =
        if (b v).1 = false ∧ (b v).2 = false then 0 else 1 := by
    by_cases h : (b v).1 = false ∧ (b v).2 = false
    · have hcard2 : Fintype.card {a : Bool // auxOk b v a} = 2 := by
        have e : {a : Bool // auxOk b v a} ≃ Bool :=
          { toFun := Subtype.val
            invFun := fun a => ⟨a, fun _ => h⟩
            left_inv := fun _ => Subtype.ext rfl
            right_inv := fun _ => rfl }
        rw [Fintype.card_congr e, Fintype.card_bool]
      rw [ite_eq_left_of_eq_true _ _ (eq_true h), hcard2]; decide
    · have hcard1 : Fintype.card {a : Bool // auxOk b v a} = 1 := by
        have e : {a : Bool // auxOk b v a} ≃ Unit :=
          { toFun := fun _ => ()
            invFun := fun _ => ⟨false, fun h' => Bool.noConfusion h'⟩
            left_inv := fun ⟨a, ha⟩ => by
              cases a
              · rfl
              · exact (h (ha rfl)).elim
            right_inv := fun _ => rfl }
        rw [Fintype.card_congr e, Fintype.card_unit]
      rw [ite_eq_right_of_eq_false _ _ (eq_false h), hcard1]; decide
  have hcl_card (b : Base) (i : Fin φ.length) :
      (Fintype.card {c : Bool // clOk b i c} : ZMod 2) =
        if ∀ l (hl : l ∈ φ[i]),
            (if l.2 then
                (b ⟨l.1, List.mem_toFinset.mpr (CNF.mem_vars.mpr
                  ⟨φ[i], List.getElem_mem i.2, l.2, hl⟩)⟩).1
              else
                (b ⟨l.1, List.mem_toFinset.mpr (CNF.mem_vars.mpr
                  ⟨φ[i], List.getElem_mem i.2, l.2, hl⟩)⟩).2) = false
        then 0 else 1 := by
    by_cases h : ∀ l (hl : l ∈ φ[i]),
        (if l.2 then
            (b ⟨l.1, List.mem_toFinset.mpr (CNF.mem_vars.mpr
              ⟨φ[i], List.getElem_mem i.2, l.2, hl⟩)⟩).1
          else
            (b ⟨l.1, List.mem_toFinset.mpr (CNF.mem_vars.mpr
              ⟨φ[i], List.getElem_mem i.2, l.2, hl⟩)⟩).2) = false
    · have hcard2 : Fintype.card {c : Bool // clOk b i c} = 2 := by
        have e : {c : Bool // clOk b i c} ≃ Bool :=
          { toFun := Subtype.val
            invFun := fun c => ⟨c, fun _ => h⟩
            left_inv := fun _ => Subtype.ext rfl
            right_inv := fun _ => rfl }
        rw [Fintype.card_congr e, Fintype.card_bool]
      rw [ite_eq_left_of_eq_true _ _ (eq_true h), hcard2]; decide
    · have hcard1 : Fintype.card {c : Bool // clOk b i c} = 1 := by
        have e : {c : Bool // clOk b i c} ≃ Unit :=
          { toFun := fun _ => ()
            invFun := fun _ => ⟨false, fun h' => Bool.noConfusion h'⟩
            left_inv := fun ⟨c, hc⟩ => by
              cases c
              · rfl
              · exact (h (hc rfl)).elim
            right_inv := fun _ => rfl }
        rw [Fintype.card_congr e, Fintype.card_unit]
      rw [ite_eq_right_of_eq_false _ _ (eq_false h), hcard1]; decide
  rw [hcard]
  push_cast
  have hprod_aux (b : {b : Base // validBase b}) :
      (∏ v : φ.vars.toFinset, (Fintype.card {a : Bool // auxOk b.1 v a} : ZMod 2)) =
        if ∀ v, (b.1 v).2 = !(b.1 v).1 then 1 else 0 := by
    have hrew : (∏ v : φ.vars.toFinset, (Fintype.card {a : Bool // auxOk b.1 v a} : ZMod 2)) =
        ∏ v : φ.vars.toFinset,
          (if (b.1 v).1 = false ∧ (b.1 v).2 = false then (0 : ZMod 2) else 1) :=
      Finset.prod_congr rfl fun v _ => haux_card b.1 v
    rw [hrew]
    by_cases hcons : ∀ v, (b.1 v).2 = !(b.1 v).1
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hcons)]
      refine Finset.prod_eq_one fun v _ => ?_
      have hnb : ¬((b.1 v).1 = false ∧ (b.1 v).2 = false) := by
        rintro ⟨h1, h2⟩
        have := hcons v
        rw [h1, h2] at this
        exact Bool.noConfusion this
      rw [ite_eq_right_of_eq_false _ _ (eq_false hnb)]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hcons)]
      push Not at hcons
      obtain ⟨v, hv⟩ := hcons
      have hboth : (b.1 v).1 = false ∧ (b.1 v).2 = false := by
        have hnv := b.2 v
        cases h1 : (b.1 v).1 <;> cases h2 : (b.1 v).2 <;> simp_all
      refine Finset.prod_eq_zero (Finset.mem_univ v) ?_
      rw [ite_eq_left_of_eq_true _ _ (eq_true hboth)]
  have hsum_eq :
      (∑ b : {b : Base // validBase b},
        (∏ v : φ.vars.toFinset, (Fintype.card {a : Bool // auxOk b.1 v a} : ZMod 2)) *
        (∏ i : Fin φ.length, (Fintype.card {c : Bool // clOk b.1 i c} : ZMod 2))) =
      ∑ τ : φ.vars.toFinset → Bool,
        if φ.eval (φ.extendAssignment τ) = true then (1 : ZMod 2) else 0 := by
    have hstep1 :
        (∑ b : {b : Base // validBase b},
          (∏ v : φ.vars.toFinset, (Fintype.card {a : Bool // auxOk b.1 v a} : ZMod 2)) *
          (∏ i : Fin φ.length, (Fintype.card {c : Bool // clOk b.1 i c} : ZMod 2))) =
        ∑ b ∈ Finset.univ.filter (fun b : {b : Base // validBase b} =>
            ∀ v, (b.1 v).2 = !(b.1 v).1),
          ∏ i : Fin φ.length, (Fintype.card {c : Bool // clOk b.1 i c} : ZMod 2) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [hprod_aux b]
      split_ifs <;> simp
    rw [hstep1]
    refine Finset.sum_bij
      (fun b _ => fun v => (b.1 v).1)
      (fun _ _ => Finset.mem_univ _)
      (fun b₁ hb₁ b₂ hb₂ h => by
        have h₁ := (Finset.mem_filter.mp hb₁).2
        have h₂ := (Finset.mem_filter.mp hb₂).2
        refine Subtype.ext (funext fun v => Prod.ext (congrFun h v) ?_)
        rw [h₁ v, h₂ v, congrFun h v])
      (fun τ _ => ⟨⟨fun v => (τ v, !τ v), fun v ⟨h1, h2⟩ => by
        dsimp only at h1 h2; rw [h1] at h2; exact Bool.noConfusion h2⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ => rfl⟩, rfl⟩)
      fun b hb => ?_
    have hcons := (Finset.mem_filter.mp hb).2
    let τ : φ.vars.toFinset → Bool := fun v => (b.1 v).1
    have heval_i (i : Fin φ.length) :
        (Fintype.card {c : Bool // clOk b.1 i c} : ZMod 2) =
          if φ[i].eval (φ.extendAssignment τ) = true then 1 else 0 := by
      rw [hcl_card b.1 i]
      have hiff :
          (∀ l (hl : l ∈ φ[i]),
            (if l.2 then
                (b.1 ⟨l.1, List.mem_toFinset.mpr (CNF.mem_vars.mpr
                  ⟨φ[i], List.getElem_mem i.2, l.2, hl⟩)⟩).1
              else
                (b.1 ⟨l.1, List.mem_toFinset.mpr (CNF.mem_vars.mpr
                  ⟨φ[i], List.getElem_mem i.2, l.2, hl⟩)⟩).2) = false) ↔
          φ[i].eval (φ.extendAssignment τ) ≠ true := by
        rw [ne_eq, Clause.eval_eq_true_iff]
        push Not
        refine forall₂_congr fun l hl => ?_
        rcases l with ⟨w, pol⟩
        have hlv : w ∈ φ.vars := CNF.mem_vars.mpr ⟨φ[i], List.getElem_mem i.2, pol, hl⟩
        have hext : φ.extendAssignment τ w = τ ⟨w, List.mem_toFinset.mpr hlv⟩ :=
          CNF.extendAssignment_of_mem τ hlv
        rw [hext]
        have hc := hcons ⟨w, List.mem_toFinset.mpr hlv⟩
        cases pol
        · simp only [Bool.false_eq_true, ↓reduceIte, hc, τ]
          cases (b.1 ⟨w, List.mem_toFinset.mpr hlv⟩).1 <;> decide
        · simp only [↓reduceIte, τ]
          cases (b.1 ⟨w, List.mem_toFinset.mpr hlv⟩).1 <;> decide
      by_cases hs : φ[i].eval (φ.extendAssignment τ) = true
      · have hnot : ¬(∀ l (hl : l ∈ φ[i]), _) := fun h => hiff.mp h hs
        rw [ite_eq_left_of_eq_true _ _ (eq_true hs), ite_eq_right_of_eq_false _ _ (eq_false hnot)]
      · have hyes : ∀ l (hl : l ∈ φ[i]), _ := hiff.mpr hs
        rw [ite_eq_right_of_eq_false _ _ (eq_false hs), ite_eq_left_of_eq_true _ _ (eq_true hyes)]
    rw [Finset.prod_congr rfl fun i _ => heval_i i]
    by_cases hφ : φ.eval (φ.extendAssignment τ) = true
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hφ)]
      refine Finset.prod_eq_one fun i _ => ?_
      have hi_sat : φ[i].eval (φ.extendAssignment τ) = true :=
        (CNF.eval_eq_true_iff _ _).mp hφ _ (List.getElem_mem i.2)
      rw [ite_eq_left_of_eq_true _ _ (eq_true hi_sat)]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hφ)]
      have hne : ∃ i : Fin φ.length, φ[i].eval (φ.extendAssignment τ) ≠ true := by
        by_contra hall
        push Not at hall
        apply hφ
        rw [CNF.eval_eq_true_iff]
        intro c hc
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
        exact hall ⟨i, hi⟩
      obtain ⟨i, hi⟩ := hne
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      rw [ite_eq_right_of_eq_false _ _ (eq_false hi)]
  rw [hsum_eq, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, SharpSAT,
    CNF.modelCount]

/-- `cnfToParityIndSetGraph` preserves oddness of solution counts:
`cnfToParityIndSetGraph φ ∈ ParityIndSet ↔ φ ∈ ParitySAT`. -/
theorem odd_sharpIndSet_cnfToParityIndSetGraph_iff (φ : CNF ℕ) :
    cnfToParityIndSetGraph φ ∈ ParityIndSet ↔ φ ∈ ParitySAT := by
  rw [mem_parityIndSet_iff, ParitySAT, Set.mem_ofPred_eq, Nat.odd_iff, Nat.odd_iff]
  have hodd_zmod (n : ℕ) : (n : ZMod 2) = 1 ↔ n % 2 = 1 := by
    constructor
    · intro h'
      have hv := congrArg ZMod.val h'
      simpa only [ZMod.val_natCast, ZMod.val_one] using hv
    · intro h'
      have h2 : (2 : ZMod 2) = 0 := rfl
      rw [← Nat.mod_add_div n 2, h']
      push_cast
      rw [h2, zero_mul, add_zero]
  rw [← hodd_zmod, ← hodd_zmod, sharpIndSet_cnfToParityIndSetGraph_mod_two φ]

/-- `ParitySAT` many-one reduces in polynomial time to `ParityIndSet`. -/
theorem polyTimeReducible_ParitySAT_ParityIndSet :
    PolyTimeReducible encCNF encGraph ParitySAT ParityIndSet :=
  ⟨cnfToParityIndSetGraph, computableInPolyTime_cnfToParityIndSetGraph,
    fun φ => (odd_sharpIndSet_cnfToParityIndSetGraph_iff φ).symm⟩

/-- `⊕IndSet` is `⊕P`-hard under polynomial-time many-one reductions. -/
theorem ParityIndSet_parityPHard : PolyTimeHard ParityP encGraph ParityIndSet :=
  ParitySAT_parityPComplete.2.trans polyTimeReducible_ParitySAT_ParityIndSet

/-- **`⊕IndSet` is `⊕P`-complete** under polynomial-time many-one reductions (Valiant 2006,
Faben 2008, Section 5.2). -/
theorem ParityIndSet_parityPComplete : PolyTimeComplete ParityP encGraph ParityIndSet :=
  ⟨ParityIndSet_mem_ParityP, ParityIndSet_parityPHard⟩

/-- **`⊕IndSet` is `⊕P`-complete** under polynomial-time Turing reductions. -/
theorem ParityIndSet_parityPTuringComplete : ParityPTuringComplete encGraph ParityIndSet :=
  ⟨ParityIndSet_mem_ParityP, ParityIndSet_parityPHard.polyTimeTuringHard⟩

end Papers.toc_v011a002
