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
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Papers.toc_v011a002.Defs
import CslibFrontier.Computability.Complexity.Classes.Oracle.Closure
import CslibFrontier.Computability.Complexity.Classes.SharpP.Closure
import CslibFrontier.Computability.Complexity.Classes.SharpP.PolyTime
import CslibFrontier.Computability.Complexity.CookLevin.Counting
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.ModEq
import Mathlib.GroupTheory.Perm.Cycle.Type

/-!
# Examples, Modular Counting Classes, Automorphism Reduction & Lovász Vectors

This module formalizes:
* **Example 1.2**: homomorphisms to `K_n` are proper `n`-colourings.
* **Example 1.3**: homomorphisms to `H_1` (an edge with a loop at one endpoint) are independent
  sets.
* **Section 2**: membership of `#H-Colouring` in `#P` and `#_k H-Colouring` in `#_k P`,
  `#_k P`-completeness of `#_k SAT` for all `k ≥ 2`, and the exact equivalence between the
  function-view class `#_2 P` (`SharpModP 2`) and the language-view class `⊕P` (`ParityP`).
* **Lemma 3.3 & Theorem 3.4**: automorphism reduction modulo a prime `p`, together with the
  `K_5` counterexample for the composite modulus `6`.
* **Lemma 3.10**: finite graphs without order-`p` automorphisms are determined up to isomorphism
  by their mod-`p` Lovász vectors.
* **Theorem 3.7**: existence and uniqueness up to isomorphism of reduced forms under `→_p^*`.
-/

public section

namespace Papers.toc_v011a002

open Cslib.Complexity Turing.MultiTapeTM LoopedGraph
open scoped BigOperators

universe u

/-! ### Section 1 examples -/

/-- **Example 1.2**: homomorphisms from a simple graph `G` to the complete loopless graph `K_n`
are in natural bijection with proper `n`-colourings of `G`. -/
def homCompleteEquivColoring {V : Type*} (G : SimpleGraph V) (n : ℕ) :
    Hom (ofSimpleGraph G) (ofSimpleGraph (⊤ : SimpleGraph (Fin n))) ≃ G.Coloring (Fin n) where
  toFun f := SimpleGraph.Coloring.mk f fun h => f.map_adj h
  invFun c := ⟨c, fun h => c.valid h⟩
  left_inv _ := by ext v; rfl
  right_inv _ := by ext v; rfl

/-- The target graph `H_1` of Example 1.3 on `{true, false}` (`a = true` unlooped, `b = false`
looped, edge between `a` and `b`). -/
@[expose]
def indSetTargetGraph : LoopedGraph Bool where
  Adj a b := ¬(a = true ∧ b = true)
  symm := fun h h' => h ⟨h'.2, h'.1⟩

/-- **Example 1.3**: homomorphisms from a simple graph `G` to `H_1` are in natural bijection with
independent sets of `G`. -/
noncomputable def homIndSetTargetEquivIndepSet {V : Type*} (G : SimpleGraph V) :
    Hom (ofSimpleGraph G) indSetTargetGraph ≃ {S : Set V // G.IsIndepSet S} where
  toFun f := ⟨{v | f v = true}, fun u hu v hv _ hadj => f.map_adj hadj ⟨hu, hv⟩⟩
  invFun S :=
    { toFun := fun v => by
        classical
        exact decide (v ∈ S.1)
      map_adj' := by
        classical
        intro u v huv ⟨hu, hv⟩
        exact S.2 (of_decide_eq_true hu) (of_decide_eq_true hv) huv.ne huv }
  left_inv f := by
    apply Hom.ext
    intro v
    change @decide (v ∈ {w | f w = true}) (Classical.propDecidable _) = f v
    cases h : f v <;> simp [h]
  right_inv S := by
    classical
    ext v
    change decide (v ∈ S.1) = true ↔ v ∈ S.1
    exact decide_eq_true_iff

/-! ### Section 2: `#H-Colouring ∈ #P`, `#_k SAT` completeness, and `#_2 P` vs `⊕P` -/

/-- One-hot verifier for `#H-Colouring` on a fixed target graph `H : LoopedGraph (Fin m)`
(with `m ≥ 1`): each distinct vertex `i < G.distinctVertices.length` receives a block of `m`
bits containing a single `true` bit indicating its colour in `Fin m`, and every looped edge
preserves adjacency in `H`. -/
def homOneHotVerifier {m : ℕ} (adjH : Fin m → Fin m → Bool)
    (x : Cslib.Complexity.Graph × List Bool) : Bool :=
  let n := x.1.distinctVertices.length
  (List.range n).all (fun i =>
    decide (((List.range m).countP fun c => x.2.getD (m * i + c) false) = 1)) &&
  (List.range n).all (fun i =>
    (List.range n).all fun j =>
      !(loopedAdjIndex x.1 i j) ||
        (List.range m).any fun ci =>
          x.2.getD (m * i + ci) false &&
            (List.range m).any fun cj =>
              x.2.getD (m * j + cj) false &&
                (if hci : ci < m then if hcj : cj < m then adjH ⟨ci, hci⟩ ⟨cj, hcj⟩ else false
                 else false))

/-- Polynomial-time certificate for `homOneHotVerifier` for any fixed `m` and Boolean adjacency
matrix `adjH`. -/
theorem computableInPolyTime_homOneHotVerifier {m : ℕ} (adjH : Fin m → Fin m → Bool) :
    ComputableInPolyTime (homOneHotVerifier adjH) (encPair encGraph encBits) encBool := by
  let lookup (p : ℕ × ℕ) : Bool :=
    if h1 : p.1 < m then if h2 : p.2 < m then adjH ⟨p.1, h1⟩ ⟨p.2, h2⟩ else false else false
  have hlookup : ComputableInPolyTime lookup (encPair encUnary encUnary) encBool := by
    -- `lookup` depends only on `min p.1 m` and `min p.2 m` in `Fin (m + 1) × Fin (m + 1)`.
    let clamp : ℕ → Fin (m + 1) := fun k => if h : k < m then ⟨k, by omega⟩ else ⟨m, by omega⟩
    let table : Fin (m + 1) × Fin (m + 1) → Bool := fun p =>
      if h1 : p.1.1 < m then if h2 : p.2.1 < m then adjH ⟨p.1.1, h1⟩ ⟨p.2.1, h2⟩ else false
      else false
    have hclamp : ComputableInPolyTime clamp encUnary (encFinite (Fin (m + 1))) := by
      have hbd : ∀ k, (clamp k).1 ≤ m := fun k => by
        dsimp only [clamp]; split_ifs <;> omega
      -- Build `clamp` by bounding `k` with `min k m` and casting into `Fin (m + 1)` via `of_eq`
      -- or directly by case recursion on `m`.
      induction m with
      | zero =>
        refine (ComputableInPolyTime.const (encOut := encFinite (Fin 1)) (0 : Fin 1)).of_enc_eq
          fun k => ?_
        congr 1
      | succ m' _ =>
        have hrec : ∀ s : ℕ, (hs : s ≤ m' + 1) →
            ComputableInPolyTime (fun k : ℕ =>
              if h : k < s then (⟨k, by omega⟩ : Fin (m' + 2)) else ⟨m' + 1, by omega⟩)
              encUnary (encFinite (Fin (m' + 2))) := by
          intro s hs
          induction s with
          | zero =>
            refine (ComputableInPolyTime.const (encOut := encFinite (Fin (m' + 2)))
              (⟨m' + 1, by omega⟩ : Fin (m' + 2))).of_enc_eq fun k => ?_
            simp
          | succ s ih =>
            have hstep : ComputableInPolyTime (fun k : ℕ =>
                if decide (k = s) then (⟨s, by omega⟩ : Fin (m' + 2))
                else if h : k < s then ⟨k, by omega⟩ else ⟨m' + 1, by omega⟩)
                encUnary (encFinite (Fin (m' + 2))) := by
              refine ComputableInPolyTime.ite (encC := encBool) ?_
                (ComputableInPolyTime.const (encOut := encFinite (Fin (m' + 2))) _) (ih (by omega))
              fun_prop
            refine hstep.of_enc_eq fun k => ?_
            congr 1
            by_cases hks : k = s
            · subst hks; simp
            · by_cases hlt : k < s
              · simp [hks, hlt, Nat.lt_succ_of_lt hlt]
              · simp [hks, hlt, show ¬ k < s + 1 by omega]
        exact hrec (m' + 1) le_rfl
    have htable : ComputableInPolyTime table
        (encPair (encFinite (Fin (m + 1))) (encFinite (Fin (m + 1)))) encBool :=
      ComputableInPolyTime.of_finite table
    refine (htable.comp ((hclamp.comp (.fst _ _)).prod (hclamp.comp (.snd _ _)))).of_enc_eq
      fun p => ?_
    congr 1
    dsimp only [Function.comp_apply, table, clamp, lookup]
    by_cases h1 : p.1 < m <;> by_cases h2 : p.2 < m <;> simp [h1, h2]
  have h1 : ComputableInPolyTime (fun x : Cslib.Complexity.Graph × List Bool =>
      (List.range x.1.distinctVertices.length).all fun i =>
        decide (((List.range m).countP fun c => x.2.getD (m * i + c) false) = 1))
      (encPair encGraph encBits) encBool := by
    refine ComputableInPolyTime.allWithInput (encA := encUnary) (by fun_prop) ?_
    have hcnt : ComputableInPolyTime
        (fun p : (Cslib.Complexity.Graph × List Bool) × ℕ =>
          (List.range m).countP fun c => p.1.2.getD (m * p.2 + c) false)
        (encPair (encPair encGraph encBits) encUnary) encUnary := by
      refine ComputableInPolyTime.countPWithInput (encA := encUnary) (.const (List.range m)) ?_
      refine ComputableInPolyTime.bitsGetDWithInput ?_ ?_ false
      · exact (ComputableInPolyTime.snd encGraph encBits).comp
          ((ComputableInPolyTime.fst _ _).comp (.fst _ _))
      · exact ComputableInPolyTime.unary_add.comp
          ((ComputableInPolyTime.unary_mul.comp
            ((ComputableInPolyTime.const m).prod
              ((ComputableInPolyTime.snd _ _).comp (.fst _ _)))).prod (.snd _ _))
    exact hcnt.decide_eq' (.const 1)
  have h2 : ComputableInPolyTime (fun x : Cslib.Complexity.Graph × List Bool =>
      (List.range x.1.distinctVertices.length).all fun i =>
        (List.range x.1.distinctVertices.length).all fun j =>
          !(loopedAdjIndex x.1 i j) ||
            (List.range m).any fun ci =>
              x.2.getD (m * i + ci) false &&
                (List.range m).any fun cj =>
                  x.2.getD (m * j + cj) false && lookup (ci, cj))
      (encPair encGraph encBits) encBool := by
    refine ComputableInPolyTime.allWithInput (encA := encUnary) (by fun_prop) ?_
    refine ComputableInPolyTime.allWithInput (encA := encUnary) (by fun_prop) ?_
    have hnotadj : ComputableInPolyTime
        (fun p : ((Cslib.Complexity.Graph × List Bool) × ℕ) × ℕ =>
          !(loopedAdjIndex p.1.1.1 p.1.2 p.2))
        (encPair (encPair (encPair encGraph encBits) encUnary) encUnary) encBool := by
      fun_prop
    have hany : ComputableInPolyTime
        (fun p : ((Cslib.Complexity.Graph × List Bool) × ℕ) × ℕ =>
          (List.range m).any fun ci =>
            p.1.1.2.getD (m * p.1.2 + ci) false &&
              (List.range m).any fun cj =>
                p.1.1.2.getD (m * p.2 + cj) false && lookup (ci, cj))
        (encPair (encPair (encPair encGraph encBits) encUnary) encUnary) encBool := by
      refine ComputableInPolyTime.anyWithInput (encA := encUnary) (.const (List.range m)) ?_
      have hbi : ComputableInPolyTime
          (fun q : (((Cslib.Complexity.Graph × List Bool) × ℕ) × ℕ) × ℕ =>
            q.1.1.1.2.getD (m * q.1.1.2 + q.2) false)
          (encPair (encPair (encPair (encPair encGraph encBits) encUnary) encUnary) encUnary)
          encBool := by
        refine ComputableInPolyTime.bitsGetDWithInput ?_ ?_ false
        · exact (ComputableInPolyTime.snd encGraph encBits).comp
            ((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp (.fst _ _)))
        · exact ComputableInPolyTime.unary_add.comp
            ((ComputableInPolyTime.unary_mul.comp
              ((ComputableInPolyTime.const m).prod ((ComputableInPolyTime.snd _ _).comp
                ((ComputableInPolyTime.fst _ _).comp (.fst _ _))))).prod (.snd _ _))
      refine ComputableInPolyTime.bool_and' hbi ?_
      refine ComputableInPolyTime.anyWithInput (encA := encUnary) (.const (List.range m)) ?_
      have hbj : ComputableInPolyTime
          (fun q : ((((Cslib.Complexity.Graph × List Bool) × ℕ) × ℕ) × ℕ) × ℕ =>
            q.1.1.1.1.2.getD (m * q.1.1.2 + q.2) false)
          (encPair (encPair (encPair (encPair (encPair encGraph encBits) encUnary) encUnary)
            encUnary) encUnary) encBool := by
        refine ComputableInPolyTime.bitsGetDWithInput ?_ ?_ false
        · exact (ComputableInPolyTime.snd encGraph encBits).comp
            ((ComputableInPolyTime.fst _ _).comp
              ((ComputableInPolyTime.fst _ _).comp
                ((ComputableInPolyTime.fst _ _).comp (.fst _ _))))
        · exact ComputableInPolyTime.unary_add.comp
            ((ComputableInPolyTime.unary_mul.comp
              ((ComputableInPolyTime.const m).prod ((ComputableInPolyTime.snd _ _).comp
                ((ComputableInPolyTime.fst _ _).comp (.fst _ _))))).prod (.snd _ _))
      refine ComputableInPolyTime.bool_and' hbj ?_
      exact hlookup.comp
        (((ComputableInPolyTime.snd _ _).comp (.fst _ _)).prod (.snd _ _))
    exact ComputableInPolyTime.bool_or' hnotadj hany
  exact (ComputableInPolyTime.bool_and' h1 h2).of_enc_eq fun x => by
    congr 1

private theorem acceptCount_homOneHotVerifier {m : ℕ} (H : LoopedGraph (Fin m))
    [DecidableRel H.Adj] (G : Cslib.Complexity.Graph) :
    acceptCount (homOneHotVerifier fun a b => decide (H.Adj a b)) G
      (m * G.distinctVertices.length) = SharpHColoring H G := by
  classical
  let adjH : Fin m → Fin m → Bool := fun a b => decide (H.Adj a b)
  let n := G.distinctVertices.length
  let encode (φ : Hom (toLoopedGraph G) H) : Fin (m * n) → Bool := fun k =>
    if hm : m = 0 then false
    else
      let i : Fin n := ⟨k.1 / m, Nat.div_lt_of_lt_mul k.2⟩
      decide (k.1 % m = (φ (G.vertexEquiv i)).1)
  have hcount_one (c : Fin m) (i : Fin n) (w : Fin (m * n) → Bool)
      (hw : ∀ t : Fin m, w ⟨m * i.1 + t.1, by
        calc m * i.1 + t.1 < m * i.1 + m := Nat.add_lt_add_left t.2 _
          _ = m * (i.1 + 1) := (Nat.mul_succ m i.1).symm
          _ ≤ m * n := Nat.mul_le_mul_left m i.2⟩ = decide (t = c)) :
      ((List.range m).countP fun t => (List.ofFn w).getD (m * i.1 + t) false) = 1 := by
    have hcongr : ((List.range m).countP fun t => (List.ofFn w).getD (m * i.1 + t) false) =
        (List.range m).countP (fun t => decide (t = c.1)) := by
      refine List.countP_congr fun t ht => ?_
      have htm : t < m := List.mem_range.mp ht
      have hlt : m * i.1 + t < m * n := by
        calc m * i.1 + t < m * i.1 + m := Nat.add_lt_add_left htm _
          _ = m * (i.1 + 1) := (Nat.mul_succ m i.1).symm
          _ ≤ m * n := Nat.mul_le_mul_left m i.2
      rw [List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact hlt), List.getElem_ofFn,
        hw ⟨t, htm⟩]
      simp [Fin.ext_iff]
    rw [hcongr, List.countP_eq_length_filter]
    have hfilt : (List.range m).filter (fun t => decide (t = c.1)) = [c.1] := by
      have hnd : (List.range m).Nodup := List.nodup_range
      have hsub := hnd.filter (fun t => decide (t = c.1))
      have hmem : ∀ x, x ∈ (List.range m).filter (fun t => decide (t = c.1)) ↔ x = c.1 := by
        intro x
        simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]
        exact ⟨And.right, fun hx => ⟨hx ▸ c.2, hx⟩⟩
      cases hL : (List.range m).filter (fun t => decide (t = c.1)) with
      | nil =>
        have := (hmem c.1).mpr rfl
        rw [hL] at this
        simp at this
      | cons a rest =>
        have ha : a = c.1 := (hmem a).mp (by rw [hL]; simp)
        subst ha
        cases rest with
        | nil => rfl
        | cons b rest' =>
          have hb : b = c.1 := (hmem b).mp (by rw [hL]; simp)
          subst hb
          rw [hL] at hsub
          exact absurd (List.mem_cons_self) (List.nodup_cons.mp hsub).1
    rw [hfilt]
    rfl
  have hencode_acc (φ : Hom (toLoopedGraph G) H) :
      homOneHotVerifier adjH (G, List.ofFn (encode φ)) = true := by
    simp only [homOneHotVerifier, Bool.and_eq_true, List.all_eq_true, List.mem_range,
      decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true', List.any_eq_true]
    constructor
    · intro i hi
      have hm0 : m ≠ 0 := fun h => Fin.elim0 (h ▸ φ (G.vertexEquiv ⟨i, hi⟩))
      have hmpos : 0 < m := Nat.pos_of_ne_zero hm0
      exact hcount_one (φ (G.vertexEquiv ⟨i, hi⟩)) ⟨i, hi⟩ (encode φ) fun t => by
        simp only [encode, hm0, ↓reduceDIte, Nat.mul_add_div hmpos, Nat.div_eq_of_lt t.2,
          Nat.add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt t.2, Fin.ext_iff]
    · intro i hi j hj
      by_cases hadj : loopedAdjIndex G i j = true
      · right
        have hm0 : m ≠ 0 := fun h => Fin.elim0 (h ▸ φ (G.vertexEquiv ⟨i, hi⟩))
        have hmpos : 0 < m := Nat.pos_of_ne_zero hm0
        let ci := φ (G.vertexEquiv ⟨i, hi⟩)
        let cj := φ (G.vertexEquiv ⟨j, hj⟩)
        have hli : m * i + ci.1 < m * n := by
          calc m * i + ci.1 < m * i + m := Nat.add_lt_add_left ci.2 _
            _ = m * (i + 1) := (Nat.mul_succ m i).symm
            _ ≤ m * n := Nat.mul_le_mul_left m hi
        have hlj : m * j + cj.1 < m * n := by
          calc m * j + cj.1 < m * j + m := Nat.add_lt_add_left cj.2 _
            _ = m * (j + 1) := (Nat.mul_succ m j).symm
            _ ≤ m * n := Nat.mul_le_mul_left m hj
        refine ⟨ci.1, ci.2, ?_, cj.1, cj.2, ?_, ?_⟩
        · rw [List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact hli), List.getElem_ofFn]
          simp only [encode, hm0, ↓reduceDIte, Nat.mul_add_div hmpos, Nat.div_eq_of_lt ci.2,
            Nat.add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt ci.2, decide_eq_true_eq, ci]
        · rw [List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact hlj), List.getElem_ofFn]
          simp only [encode, hm0, ↓reduceDIte, Nat.mul_add_div hmpos, Nat.div_eq_of_lt cj.2,
            Nat.add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt cj.2, decide_eq_true_eq, cj]
        · simp only [ci.2, cj.2, ↓reduceDIte, adjH, decide_eq_true_eq]
          exact φ.map_adj ((toLoopedGraph_adj_vertexEquiv G ⟨i, hi⟩ ⟨j, hj⟩).mpr hadj)
      · left
        exact Bool.eq_false_iff.mpr hadj
  have hm_pos (w : Fin (m * n) → Bool) (hacc : homOneHotVerifier adjH (G, List.ofFn w) = true)
      (i : Fin n) : ∃ c : Fin m,
      (List.ofFn w).getD (m * i.1 + c.1) false = true ∧
      ∀ c' : Fin m, (List.ofFn w).getD (m * i.1 + c'.1) false = true → c' = c := by
    simp only [homOneHotVerifier, Bool.and_eq_true, List.all_eq_true, List.mem_range,
      decide_eq_true_eq] at hacc
    have h1 := hacc.1 i.1 i.2
    rw [List.countP_eq_length_filter] at h1
    cases hL : (List.range m).filter (fun c => (List.ofFn w).getD (m * i.1 + c) false) with
    | nil => rw [hL] at h1; simp at h1
    | cons c rest =>
      have hrest : rest = [] := by
        rw [hL, List.length_cons] at h1
        exact List.eq_nil_of_length_eq_zero (by omega)
      subst hrest
      have hcmem : c ∈ (List.range m).filter
          (fun c => (List.ofFn w).getD (m * i.1 + c) false) := by rw [hL]; simp
      obtain ⟨hcm, hctrue⟩ := List.mem_filter.mp hcmem
      refine ⟨⟨c, List.mem_range.mp hcm⟩, hctrue, fun c' hc' => ?_⟩
      have hc'mem : c'.1 ∈ (List.range m).filter
          (fun t => (List.ofFn w).getD (m * i.1 + t) false) :=
        List.mem_filter.mpr ⟨List.mem_range.mpr c'.2, hc'⟩
      rw [hL, List.mem_singleton] at hc'mem
      exact Fin.ext hc'mem
  have : Fintype (Hom (toLoopedGraph G) H) := Fintype.ofFinite _
  rw [sharpHColoring_eq, homCount_eq_card, Nat.card_eq_fintype_card, acceptCount,
    ← Fintype.card_coe]
  symm
  exact Fintype.card_congr
    { toFun := fun φ => ⟨encode φ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hencode_acc φ⟩⟩
      invFun := fun ⟨w, hw⟩ =>
        have hacc := (Finset.mem_filter.mp hw).2
        { toFun := fun v => (hm_pos w hacc (G.vertexEquiv.symm v)).choose
          map_adj' := fun {u v} huv => by
            let i := G.vertexEquiv.symm u
            let j := G.vertexEquiv.symm v
            have hadj : loopedAdjIndex G i.1 j.1 = true := by
              rw [← toLoopedGraph_adj_vertexEquiv G i j]
              simpa only [i, j, Equiv.apply_symm_apply] using huv
            simp only [homOneHotVerifier, Bool.and_eq_true, List.all_eq_true, List.mem_range,
              Bool.or_eq_true, Bool.not_eq_true', List.any_eq_true] at hacc
            have h2 := (hacc.2 i.1 i.2 j.1 j.2).resolve_left (by simp [hadj])
            obtain ⟨ci, hci_lt, hci_w, cj, hcj_lt, hcj_w, hadjH⟩ := h2
            have hci_eq : ⟨ci, hci_lt⟩ = (hm_pos w (Finset.mem_filter.mp hw).2 i).choose :=
              (hm_pos w (Finset.mem_filter.mp hw).2 i).choose_spec.2 ⟨ci, hci_lt⟩ hci_w
            have hcj_eq : ⟨cj, hcj_lt⟩ = (hm_pos w (Finset.mem_filter.mp hw).2 j).choose :=
              (hm_pos w (Finset.mem_filter.mp hw).2 j).choose_spec.2 ⟨cj, hcj_lt⟩ hcj_w
            simp only [hci_lt, hcj_lt, ↓reduceDIte, decide_eq_true_eq] at hadjH
            rwa [← hci_eq, ← hcj_eq] }
      left_inv := fun φ => by
        apply Hom.ext
        intro v
        change (hm_pos (encode φ) (hencode_acc φ) (G.vertexEquiv.symm v)).choose = φ v
        let i := G.vertexEquiv.symm v
        have hm0 : m ≠ 0 := fun h => Fin.elim0 (h ▸ φ v)
        have hlt : m * i.1 + (φ v).1 < m * n := by
          calc m * i.1 + (φ v).1 < m * i.1 + m := Nat.add_lt_add_left (φ v).2 _
            _ = m * (i.1 + 1) := (Nat.mul_succ m i.1).symm
            _ ≤ m * n := Nat.mul_le_mul_left m i.2
        have htrue : (List.ofFn (encode φ)).getD (m * i.1 + (φ v).1) false = true := by
          rw [List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact hlt), List.getElem_ofFn]
          simp only [encode, hm0, ↓reduceDIte,
            Nat.mul_add_div (Nat.pos_of_ne_zero hm0), Nat.div_eq_of_lt (φ v).2, Nat.add_zero,
            Nat.mul_add_mod, Nat.mod_eq_of_lt (φ v).2, decide_eq_true_eq]
          exact congrArg (fun x => (φ x).1) (G.vertexEquiv.apply_symm_apply v).symm
        exact ((hm_pos (encode φ) (hencode_acc φ) i).choose_spec.2 (φ v) htrue).symm
      right_inv := fun ⟨w, hw⟩ => by
        refine Subtype.ext (funext fun k => ?_)
        dsimp only [encode]
        by_cases hm0 : m = 0
        · exact (Nat.not_lt_zero k.1 (by simpa [hm0] using k.2)).elim
        · simp only [hm0, ↓reduceDIte]
          have hmpos : 0 < m := Nat.pos_of_ne_zero hm0
          let i : Fin n := ⟨k.1 / m, Nat.div_lt_of_lt_mul k.2⟩
          let r : Fin m := ⟨k.1 % m, Nat.mod_lt k.1 hmpos⟩
          have hk_eq : m * i.1 + r.1 = k.1 := Nat.div_add_mod k.1 m
          have hacc := (Finset.mem_filter.mp hw).2
          have hch : (hm_pos w hacc (G.vertexEquiv.symm (G.vertexEquiv i))).choose =
              (hm_pos w hacc i).choose := by
            rw [G.vertexEquiv.symm_apply_apply]
          have hspec := (hm_pos w hacc i).choose_spec
          change decide (k.1 % m =
            ((hm_pos w hacc (G.vertexEquiv.symm (G.vertexEquiv i))).choose).1) = w k
          rw [hch]
          cases hwk : w k
          · simp only [decide_eq_false_iff_not]
            intro hrc
            have hget := hspec.1
            rw [← hrc, hk_eq, List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact k.2),
              List.getElem_ofFn] at hget
            exact Bool.noConfusion (hwk.symm.trans hget)
          · simp only [decide_eq_true_eq]
            have hget : (List.ofFn w).getD (m * i.1 + r.1) false = true := by
              rw [hk_eq, List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact k.2),
                List.getElem_ofFn]
              exact hwk
            exact congrArg Fin.val (hspec.2 r hget) }

/-- For any finite target graph `H`, exact counting `#H-Colouring` belongs to `#P`. -/
theorem SharpHColoring_mem_SharpP {W : Type*} [Finite W] (H : LoopedGraph W) :
    SharpHColoring H ∈ SharpP encGraph := by
  classical
  have : Fintype W := Fintype.ofFinite W
  let e : W ≃ Fin (Fintype.card W) := Fintype.equivFin W
  let H' : LoopedGraph (Fin (Fintype.card W)) := H.comap e.symm
  let eIso : Iso H H' :=
    { toEquiv := e
      map_adj_iff' := fun {u v} => by simp [H', e.symm_apply_apply] }
  have heq : SharpHColoring H = SharpHColoring H' := by
    funext G
    rw [sharpHColoring_eq, sharpHColoring_eq]
    exact homCount_congr (Iso.refl _) eIso
  rw [heq]
  have hlen : ComputableInPolyTime
      (fun G : Cslib.Complexity.Graph => Fintype.card W * G.distinctVertices.length)
      encGraph encUnary := by
    exact ComputableInPolyTime.unary_mul.comp
      ((ComputableInPolyTime.const (Fintype.card W)).prod (by fun_prop))
  have h := mem_SharpP_of_polyTime_length
    (computableInPolyTime_homOneHotVerifier fun a b => decide (H'.Adj a b)) hlen
  convert h using 1
  funext G
  exact (acceptCount_homOneHotVerifier H' G).symm

/-- For any finite target graph `H` and modulus `k`, `#_k H-Colouring` belongs to `#_k P`. -/
theorem SharpModHColoring_mem_SharpModP (k : ℕ) {W : Type*} [Finite W] (H : LoopedGraph W) :
    SharpModHColoring k H ∈ SharpModP k encGraph :=
  mem_SharpModP_iff.mpr ⟨SharpHColoring H, SharpHColoring_mem_SharpP H,
    fun G => sharpModHColoring_eq k H G⟩

/-- For any finite target graph `H`, `⊕H-Colouring` belongs to `⊕P`. -/
theorem ParityHColoring_mem_ParityP {W : Type*} [Finite W] (H : LoopedGraph W) :
    ParityHColoring H ∈ ParityP encGraph :=
  mem_ParityP_iff_exists_SharpP.mpr
    ⟨SharpHColoring H, SharpHColoring_mem_SharpP H, mem_parityHColoring_iff H⟩

/-- **Section 2.2**: `#_k SAT` is `#_k P`-complete for every `k ≥ 2`, via the parsimonious
Cook–Levin theorem. -/
theorem SharpModSAT_complete {k : ℕ} (hk : 2 ≤ k) :
    SharpModPComplete k encCNF (SharpModSAT k) := by
  rw [sharpModPComplete_iff, mem_SharpModP_iff, sharpModPHard_iff]
  refine ⟨⟨SharpSAT, SharpSAT.mem_SharpP, fun φ => sharpModSAT_eq k φ⟩, fun α encA f hf => ?_⟩
  obtain ⟨g, hg, hfg⟩ := mem_SharpModP_iff.mp hf
  obtain ⟨r, hr, hgr⟩ := CookLevin.SharpSAT_sharpPHard encA g hg
  refine PolyTimeOracleProgram.of_batchNatBits
    (queries := fun a => [r a]) (bound := fun _ => k.size) (combine := fun p => p.2.headD 0)
    (ComputableInPolyTime.cons' hr (.const [])) (ComputableInPolyTime.const k.size) ?_ ?_ ?_
  · exact (ComputableInPolyTime.listGetDWithInput (encA := encNat)
      (ComputableInPolyTime.snd encA (encList encNat)) (.const 0) 0).of_enc_eq fun p => by
      congr 1; cases p.2 <;> rfl
  · intro a b hb
    rw [List.mem_singleton] at hb
    subst hb
    rw [sharpModSAT_eq]
    exact Nat.size_le_size (Nat.mod_lt _ (by omega)).le
  · intro a
    simp only [List.map_cons, List.map_nil, List.headD_cons, sharpModSAT_eq, ← hgr a, hfg a]

/-! ### Exact equivalence between `#_2 P` (function view) and `⊕P` (language view) -/

/-- A function `f : α → ℕ` lies in `SharpModP 2 enc` iff it is `{0, 1}`-valued and its support
`{a | f a = 1}` belongs to `ParityP enc`. -/
theorem mem_SharpModP_two_iff {α : Type} {enc : α ↪ List Bool} {f : α → ℕ} :
    f ∈ SharpModP 2 enc ↔ (∀ a, f a ≤ 1) ∧ {a | f a = 1} ∈ ParityP enc := by
  rw [mem_SharpModP_iff]
  constructor
  · rintro ⟨g, hg, hfg⟩
    refine ⟨fun a => by rw [hfg a]; omega, mem_ParityP_iff_exists_SharpP.mpr ⟨g, hg, fun a => ?_⟩⟩
    simp only [Set.mem_ofPred_eq, hfg a, Nat.odd_iff]
  · rintro ⟨hle, hP⟩
    obtain ⟨g, hg, hgf⟩ := mem_ParityP_iff_exists_SharpP.mp hP
    refine ⟨g, hg, fun a => ?_⟩
    have h1 := hgf a
    simp only [Set.mem_ofPred_eq, Nat.odd_iff] at h1
    have := hle a
    omega

/-- A polynomial-time truth-table reduction between indicator languages of `{0, 1}`-valued
functions gives a `CountingTuringReducible` reduction between those functions. -/
theorem countingTuringReducible_of_truthTable_zeroOne {α β : Type}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool} {f : α → ℕ} {g : β → ℕ}
    (hf : ∀ a, f a ≤ 1) (hg : ∀ b, g b ≤ 1)
    (htt : PolyTimeTruthTableReducible encA encB {a | f a = 1} {b | g b = 1}) :
    CountingTuringReducible encA encB f g := by
  classical
  obtain ⟨r, q, d, ⟨hr, hq, hd⟩, hspec⟩ := htt
  let queries : α → List β := fun a => (List.range (r a)).map fun i => q (a, i)
  let combine : α × List ℕ → ℕ := fun p =>
    (d (p.1, p.2.map fun n => decide (n = 1))).toNat
  have hqueries : ComputableInPolyTime queries encA (encList encB) :=
    ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hr) hq
  have hmap : ComputableInPolyTime (fun l : List ℕ => l.map fun n => decide (n = 1))
      (encList encNat) encBits :=
    ComputableInPolyTime.listToBits.comp
      (ComputableInPolyTime.map (ComputableInPolyTime.id'.decide_eq' (.const 1)))
  have hcombine : ComputableInPolyTime combine (encPair encA (encList encNat)) encNat := by
    have hd' : ComputableInPolyTime
        (fun p : α × List ℕ => d (p.1, p.2.map fun n => decide (n = 1)))
        (encPair encA (encList encNat)) encBool :=
      hd.comp ((ComputableInPolyTime.fst _ _).prod (hmap.comp (.snd _ _)))
    exact (ComputableInPolyTime.of_finite Bool.toNat).comp hd'
  refine PolyTimeOracleProgram.of_batchNatBits queries (fun _ => 1) combine hqueries
    (ComputableInPolyTime.const 1) hcombine ?_ ?_
  · intro a b _
    have := hg b
    interval_cases hgb : g b <;> decide
  · intro a
    have hmap_eq : ((queries a).map g).map (fun n => decide (n = 1)) =
        truthTableAnswers (q ⁻¹' {b | g b = 1}) r a := by
      rw [truthTableAnswers_eq_map_range]
      simp only [queries, List.map_map]
      refine List.map_congr_left fun i _ => ?_
      simp
    dsimp only [combine]
    rw [hmap_eq]
    have hs := hspec a
    simp only [Set.mem_ofPred_eq] at hs
    have hfa := hf a
    cases hdval : d (a, truthTableAnswers (q ⁻¹' {b | g b = 1}) r a) <;>
      simp only [hdval, Bool.false_eq_true, iff_false, iff_true] at hs <;>
      simp only [Bool.toNat_false, Bool.toNat_true] <;> omega

/-- If `{b | g b = 1}` is `⊕P`-hard under polynomial-time truth-table reductions (in particular,
via a truth-table reduction from `ParitySAT`) and `g` is `{0, 1}`-valued, then `g` is
`#_2 P`-hard in the function view of Definitions 2.1–2.3. -/
theorem sharpModPHard_two_of_truthTable_from_ParitySAT {β : Type} {encB : β ↪ List Bool}
    {g : β → ℕ} (hg : ∀ b, g b ≤ 1)
    (htt : PolyTimeTruthTableReducible encCNF encB ParitySAT {b | g b = 1}) :
    SharpModPHard 2 encB g := by
  classical
  rw [sharpModPHard_iff]
  intro α encA f hf
  obtain ⟨hf01, hfP⟩ := mem_SharpModP_two_iff.mp hf
  obtain ⟨r, hr, hrf⟩ := ParitySAT_parityPComplete.2 encA {a | f a = 1} hfP
  obtain ⟨rc, q, d, ⟨hrc, hq, hd⟩, hspec⟩ := htt
  have htt' : PolyTimeTruthTableReducible encA encB {a | f a = 1} {b | g b = 1} :=
    ⟨fun a => rc (r a), fun p => q (r p.1, p.2), fun p => d (r p.1, p.2),
      ⟨hrc.comp hr, hq.comp ((hr.comp (.fst _ _)).prod (.snd _ _)),
       hd.comp ((hr.comp (.fst _ _)).prod (.snd _ _))⟩,
      fun a => by
        rw [hrf a, hspec (r a), truthTableAnswers_eq_map_range, truthTableAnswers_eq_map_range]
        rfl⟩
  exact countingTuringReducible_of_truthTable_zeroOne hf01 hg htt'

/-! ### Section 3.1: Automorphism reduction modulo a prime `p` (Lemma 3.3 & Theorem 3.4) -/

/-- **Theorem 3.4**: for any prime `p`, finite looped graphs `G` and `H`, and automorphism `σ`
of `H` of order `p`, `hom(G, H) ≡ hom(G, H^σ) (mod p)`. -/
theorem homCount_modeq_fixedSubgraph_of_orderOf {V W : Type*} [Finite V] [Finite W]
    (G : LoopedGraph V) (H : LoopedGraph W) {p : ℕ} (hp : p.Prime)
    (σ : Aut H) (hσ : orderOf σ = p) :
    homCount G H ≡ homCount G (H.fixedSubgraph σ) [MOD p] := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have : Fintype (Hom G H) := Fintype.ofFinite _
  have : Fintype (Hom G (H.fixedSubgraph σ)) := Fintype.ofFinite _
  let act : Hom G H → Hom G H := fun φ => σ.toHom.comp φ
  have hiter : ∀ k (φ : Hom G H) (v : V), (act^[k] φ) v = (σ ^ k) (φ v) := by
    intro k
    induction k with
    | zero => intro φ v; rfl
    | succ k ih =>
      intro φ v
      rw [Function.iterate_succ_apply', pow_succ']
      exact congrArg σ (ih φ v)
  have hpow : act^[p ^ 1] = id := by
    funext φ
    ext v
    rw [pow_one, hiter p φ v, ← hσ, pow_orderOf_eq_one]
    rfl
  have hmod := Equiv.Perm.card_fixedPoints_modEq (f := act) (p := p) (n := 1) hpow
  have hfix : Fintype.card act.fixedPoints = homCount G (H.fixedSubgraph σ) := by
    rw [homCount_eq_card, Nat.card_eq_fintype_card]
    refine Fintype.card_congr
      { toFun := fun ⟨φ, hφ⟩ =>
          { toFun := fun v => ⟨φ v, DFunLike.congr_fun hφ v⟩
            map_adj' := fun h => φ.map_adj h }
        invFun := fun ψ =>
          ⟨{ toFun := fun v => (ψ v).1
             map_adj' := fun h => ψ.map_adj h },
           by ext v; exact (ψ v).2⟩
        left_inv := fun ⟨φ, _⟩ => Subtype.ext (by ext v; rfl)
        right_inv := fun ψ => by ext v; rfl }
  rw [homCount_eq_card, Nat.card_eq_fintype_card, ← hfix]
  exact hmod

/-- **Lemma 3.3**: if `σ` is an involution of a finite graph `H`, then for every finite graph `G`,
`hom(G, H) ≡ hom(G, H^σ) (mod 2)`. -/
theorem homCount_modeq_fixedSubgraph_of_involution {V W : Type*} [Finite V] [Finite W]
    (G : LoopedGraph V) (H : LoopedGraph W) (σ : Aut H) (hσ : IsInvolution σ) :
    homCount G H ≡ homCount G (H.fixedSubgraph σ) [MOD 2] :=
  homCount_modeq_fixedSubgraph_of_orderOf G H Nat.prime_two σ
    ((isInvolution_iff_orderOf_eq_two σ).mp hσ)

/-- Reduction `H →_p^* K` for a prime `p` preserves the homomorphism count modulo `p` from every
finite graph `G`. -/
theorem homCount_modeq_of_reducesStar {V : Type*} {W U : Type u} [Finite V] [Finite W] [Finite U]
    {p : ℕ} (hp : p.Prime) {H : LoopedGraph W} {K : LoopedGraph U}
    (hred : ReducesStar p H K) (G : LoopedGraph V) :
    homCount G H ≡ homCount G K [MOD p] := by
  suffices h : ∀ {W U : Type u} {H : LoopedGraph W} {K : LoopedGraph U},
      ReducesStar p H K → Finite W → Finite U → homCount G H ≡ homCount G K [MOD p] from
    h hred inferInstance inferInstance
  intro W U H K hred
  induction hred with
  | iso e =>
    intro _ _
    exact (homCount_congr (Iso.refl G) e).symm ▸ Nat.ModEq.refl _
  | step σ hσ e _ ih =>
    intro hW hU
    have : Finite {v // σ v = v} := inferInstance
    have hW' : Finite _ := Finite.of_equiv _ e.toEquiv
    have h1 := homCount_modeq_fixedSubgraph_of_orderOf G _ hp σ hσ
    have h2 : homCount G (fixedSubgraph _ σ) = homCount G _ :=
      homCount_congr (Iso.refl G) e
    exact (h2 ▸ h1).trans (ih hW' hU)

/-- **Remark after Theorem 3.4 (composite modulus `k = 6`)**: the complete graph `K_5` has an
automorphism `σ` of order `6` with no fixed points, yet `hom(K_1, K_5) = 5 ≢ 0 = hom(K_1, K_5^σ)
(mod 6)`. -/
theorem composite_modulus_six_counterexample :
    ∃ (σ : Aut (ofSimpleGraph (⊤ : SimpleGraph (Fin 5)))),
      orderOf σ = 6 ∧
      ¬ (homCount singleLoopless (ofSimpleGraph (⊤ : SimpleGraph (Fin 5))) ≡
          homCount singleLoopless ((ofSimpleGraph (⊤ : SimpleGraph (Fin 5))).fixedSubgraph σ)
          [MOD 6]) := by
  let perm : Equiv.Perm (Fin 5) :=
    { toFun := fun i =>
        match i.1 with
        | 0 => ⟨1, by omega⟩
        | 1 => ⟨0, by omega⟩
        | 2 => ⟨3, by omega⟩
        | 3 => ⟨4, by omega⟩
        | _ => ⟨2, by omega⟩
      invFun := fun i =>
        match i.1 with
        | 0 => ⟨1, by omega⟩
        | 1 => ⟨0, by omega⟩
        | 2 => ⟨4, by omega⟩
        | 3 => ⟨2, by omega⟩
        | _ => ⟨3, by omega⟩
      left_inv := by intro i; fin_cases i <;> rfl
      right_inv := by intro i; fin_cases i <;> rfl }
  let σ : Aut (ofSimpleGraph (⊤ : SimpleGraph (Fin 5))) :=
    { toEquiv := perm
      map_adj_iff' := fun {u v} => by
        simp [ofSimpleGraph, perm.injective.ne_iff] }
  have hord : orderOf σ = 6 := by
    have hpow6 : σ ^ 6 = 1 := by
      ext i; fin_cases i <;> rfl
    have hdvd : orderOf σ ∣ 6 := orderOf_dvd_of_pow_eq_one hpow6
    have hpos : 0 < orderOf σ :=
      (isOfFinOrder_iff_pow_eq_one.mpr ⟨6, by omega, hpow6⟩).orderOf_pos
    have hle : orderOf σ ≤ 6 := Nat.le_of_dvd (by omega) hdvd
    have hne1 : σ ^ 1 ≠ 1 := fun h => by
      have h0 : (σ ^ 1) (0 : Fin 5) = (1 : Aut _) 0 := DFunLike.congr_fun h 0
      exact absurd h0 (by decide)
    have hne2 : σ ^ 2 ≠ 1 := fun h => by
      have h0 : (σ ^ 2) (2 : Fin 5) = (1 : Aut _) 2 := DFunLike.congr_fun h 2
      exact absurd h0 (by decide)
    have hne3 : σ ^ 3 ≠ 1 := fun h => by
      have h0 : (σ ^ 3) (0 : Fin 5) = (1 : Aut _) 0 := DFunLike.congr_fun h 0
      exact absurd h0 (by decide)
    have h1 : orderOf σ ≠ 1 := fun h => hne1 (h ▸ pow_orderOf_eq_one σ)
    have h2 : orderOf σ ≠ 2 := fun h => hne2 (h ▸ pow_orderOf_eq_one σ)
    have h3 : orderOf σ ≠ 3 := fun h => hne3 (h ▸ pow_orderOf_eq_one σ)
    interval_cases ho : orderOf σ
    · exact absurd rfl h1
    · exact absurd rfl h2
    · exact absurd rfl h3
    · exact absurd hdvd (by decide)
    · exact absurd hdvd (by decide)
    · rfl
  refine ⟨σ, hord, ?_⟩
  have hno_fix : IsEmpty {v : Fin 5 // σ v = v} := ⟨fun ⟨v, hv⟩ => by
    fin_cases v <;> exact absurd hv (by decide)⟩
  have hK5 : homCount singleLoopless (ofSimpleGraph (⊤ : SimpleGraph (Fin 5))) = 5 := by
    have : Fintype (Hom singleLoopless (ofSimpleGraph (⊤ : SimpleGraph (Fin 5)))) :=
      Fintype.ofFinite _
    rw [homCount_eq_card, Nat.card_eq_fintype_card]
    have e : Hom singleLoopless (ofSimpleGraph (⊤ : SimpleGraph (Fin 5))) ≃ Fin 5 :=
      { toFun := fun f => f ()
        invFun := fun i => ⟨fun _ => i, fun h => h.elim⟩
        left_inv := fun f => by ext u; cases u; rfl
        right_inv := fun _ => rfl }
    rw [Fintype.card_congr e, Fintype.card_fin]
  have hFix : homCount singleLoopless ((ofSimpleGraph (⊤ : SimpleGraph (Fin 5))).fixedSubgraph σ) =
      0 := by
    rw [homCount_eq_card]
    have : IsEmpty
        (Hom singleLoopless ((ofSimpleGraph (⊤ : SimpleGraph (Fin 5))).fixedSubgraph σ)) :=
      ⟨fun f => hno_fix.false (f ())⟩
    exact Nat.card_eq_zero.mpr (Or.inl inferInstance)
  rw [hK5, hFix]
  decide

/-! ### Section 3.2: Quotient graphs, mod-`p` Lovász vector & uniqueness (Theorem 3.7) -/

/-- The quotient graph `G / Θ` induced by an equivalence relation `Θ` on `V(G)` (Section 3.2):
two equivalence classes are adjacent iff some representatives are adjacent in `G`. -/
@[expose]
def quotientGraph {V : Type*} (G : LoopedGraph V) (c : Setoid V) : LoopedGraph (Quotient c) where
  Adj x y := ∃ u v : V, Quotient.mk c u = x ∧ Quotient.mk c v = y ∧ G.Adj u v
  symm := fun ⟨u, v, hu, hv, h⟩ => ⟨v, u, hv, hu, G.symm h⟩

/-- The canonical projection homomorphism `G → G / Θ`. -/
def quotientHom {V : Type*} (G : LoopedGraph V) (c : Setoid V) : Hom G (quotientGraph G c) where
  toFun := Quotient.mk c
  map_adj' {u v} h := ⟨u, v, rfl, rfl, h⟩

/-- The quotient of `G` by the discrete equivalence relation `⊥` is isomorphic to `G`. -/
def quotientBotIso {V : Type*} (G : LoopedGraph V) : Iso (quotientGraph G ⊥) G where
  toEquiv :=
    { toFun := Quotient.lift id (fun _ _ h => h)
      invFun := Quotient.mk ⊥
      left_inv := Quotient.ind fun _ => rfl
      right_inv := fun _ => rfl }
  map_adj_iff' := by
    intro x y
    refine Quotient.inductionOn₂ x y fun u v => ?_
    constructor
    · intro h; exact ⟨u, v, rfl, rfl, h⟩
    · rintro ⟨u', v', hu', hv', h⟩
      have hu : u' = u := Quotient.exact hu'
      have hv : v' = v := Quotient.exact hv'
      rwa [← hu, ← hv]

/-- Partition factorization of homomorphisms: every homomorphism `G → H` factors uniquely through
the quotient `G / ker(f)` as an injective homomorphism `G / ker(f) ↪ H`. -/
def homEquivSigmaQuotientInjHom {V W : Type*} (G : LoopedGraph V) (H : LoopedGraph W) :
    Hom G H ≃ Σ c : Setoid V, InjHom (quotientGraph G c) H where
  toFun f :=
    ⟨Setoid.ker f,
      ⟨{ toFun := Quotient.lift f fun _ _ h => h
         map_adj' := by
           intro x y ⟨u, v, hu, hv, huv⟩
           rw [← hu, ← hv]
           exact f.map_adj huv },
       by
         intro x y hxy
         refine Quotient.inductionOn₂ x y (fun u v h => ?_) hxy
         exact Quotient.sound h⟩⟩
  invFun p := p.2.1.comp (quotientHom G p.1)
  left_inv f := by ext v; rfl
  right_inv := by
    rintro ⟨c, ⟨g, hg⟩⟩
    dsimp only
    have hc : Setoid.ker (g.comp (quotientHom G c)) = c := by
      ext u v
      change g (Quotient.mk c u) = g (Quotient.mk c v) ↔ c.r u v
      rw [hg.eq_iff]
      exact Quotient.eq
    have hheq : ∀ {c₁ c₂ : Setoid V} (heq : c₁ = c₂)
        (f₁ : InjHom (quotientGraph G c₁) H) (f₂ : InjHom (quotientGraph G c₂) H),
        (∀ u : V, f₁.1 (Quotient.mk c₁ u) = f₂.1 (Quotient.mk c₂ u)) → HEq f₁ f₂ := by
      rintro c₁ _ rfl f₁ f₂ h
      exact heq_of_eq (Subtype.ext (Hom.ext fun x => Quotient.inductionOn x h))
    exact Sigma.ext hc (hheq hc _ _ fun _ => rfl)

/-- Finite sum congruence modulo `p`. -/
theorem nat_modEq_sum {ι : Type*} (s : Finset ι) {f g : ι → ℕ} {p : ℕ}
    (h : ∀ i ∈ s, f i ≡ g i [MOD p]) :
    (∑ i ∈ s, f i) ≡ (∑ i ∈ s, g i) [MOD p] := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Nat.ModEq.refl]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- `Setoid V` is finite whenever `V` is finite. -/
private theorem finite_setoid {V : Type*} [Finite V] : Finite (Setoid V) :=
  Finite.of_injective (fun c : Setoid V => c.r) fun _ _ h =>
    Setoid.ext fun u v => by simpa using congrFun (congrFun h u) v

/-- Partition sum formula (Section 3.2):
`hom(G, H) = inj(G, H) + ∑_{Θ ≠ ⊥} inj(G / Θ, H)`. -/
theorem homCount_eq_injCount_add_sum_quotient {V W : Type*} [Finite V] [Finite W]
    (G : LoopedGraph V) (H : LoopedGraph W)
    [Fintype (Setoid V)] [DecidableEq (Setoid V)] :
    homCount G H = injCount G H +
      ∑ c ∈ (Finset.univ : Finset (Setoid V)).erase ⊥, injCount (quotientGraph G c) H := by
  classical
  have : Fintype (Hom G H) := Fintype.ofFinite _
  have (c : Setoid V) : Finite (Quotient c) := Finite.of_surjective _ Quotient.mk_surjective
  have (c : Setoid V) : Fintype (InjHom (quotientGraph G c) H) := Fintype.ofFinite _
  rw [homCount_eq_card, Nat.card_eq_fintype_card,
    Fintype.card_congr (homEquivSigmaQuotientInjHom G H), Fintype.card_sigma]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⊥ : Setoid V))]
  congr 1
  · rw [← Nat.card_eq_fintype_card, ← injCount_eq_card]
    exact injCount_congr (quotientBotIso G) (Iso.refl H)
  · refine Finset.sum_congr rfl fun c _ => ?_
    rw [injCount_eq_card, Nat.card_eq_fintype_card]

private theorem card_quotient_lt_of_ne_bot {V : Type*} [Fintype V] (c : Setoid V)
    [Fintype (Quotient c)] (hc : c ≠ ⊥) :
    Fintype.card (Quotient c) < Fintype.card V := by
  have hnotinj : ¬ Function.Injective (Quotient.mk c) := by
    intro hinj
    apply hc
    ext u v
    constructor
    · intro h; exact hinj (Quotient.sound h)
    · rintro rfl; exact c.refl u
  have hle : Fintype.card (Quotient c) ≤ Fintype.card V :=
    Fintype.card_le_of_surjective _ Quotient.mk_surjective
  refine lt_of_le_of_ne hle fun heq => hnotinj ?_
  exact (Fintype.bijective_iff_surjective_and_card (Quotient.mk c)).mpr
    ⟨Quotient.mk_surjective, heq.symm⟩ |>.1

/-- Inductive step of Lemma 3.10: congruence of `homCount` up to size `n` implies congruence of
`injCount` up to size `n`. -/
theorem injCount_modeq_of_homCount_modeq {W W' : Type*} [Finite W] [Finite W']
    (H : LoopedGraph W) (H' : LoopedGraph W') (p n : ℕ)
    (hhom : ∀ (m : ℕ), m ≤ n → ∀ (G : LoopedGraph (Fin m)),
      homCount G H ≡ homCount G H' [MOD p]) :
    ∀ (m : ℕ), m ≤ n → ∀ (G : LoopedGraph (Fin m)),
      injCount G H ≡ injCount G H' [MOD p] := by
  classical
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro hm G
    have : Finite (Setoid (Fin m)) := finite_setoid
    have : Fintype (Setoid (Fin m)) := Fintype.ofFinite _
    have hG := hhom m hm G
    rw [homCount_eq_injCount_add_sum_quotient G H,
      homCount_eq_injCount_add_sum_quotient G H'] at hG
    have hsum : (∑ c ∈ (Finset.univ : Finset (Setoid (Fin m))).erase ⊥,
          injCount (quotientGraph G c) H) ≡
        (∑ c ∈ (Finset.univ : Finset (Setoid (Fin m))).erase ⊥,
          injCount (quotientGraph G c) H') [MOD p] := by
      refine nat_modEq_sum _ fun c hc => ?_
      have hne : c ≠ ⊥ := (Finset.mem_erase.mp hc).1
      have : Finite (Quotient c) := Finite.of_surjective _ Quotient.mk_surjective
      have : Fintype (Quotient c) := Fintype.ofFinite _
      have hlt : Fintype.card (Quotient c) < m := by
        simpa only [Fintype.card_fin] using card_quotient_lt_of_ne_bot c hne
      let eQ : Quotient c ≃ Fin (Fintype.card (Quotient c)) := Fintype.equivFin (Quotient c)
      let GQ : LoopedGraph (Fin (Fintype.card (Quotient c))) := (quotientGraph G c).comap eQ.symm
      have eIso : Iso (quotientGraph G c) GQ :=
        { toEquiv := eQ
          map_adj_iff' := fun {u v} => by simp [GQ, eQ.symm_apply_apply] }
      rw [injCount_congr eIso (Iso.refl H), injCount_congr eIso (Iso.refl H')]
      exact ih _ hlt (hlt.le.trans hm) GQ
    exact Nat.ModEq.add_right_cancel hsum hG

/-- An injective homomorphism between two finite looped graphs with the same number of vertices
and at least as many edges in the domain is an isomorphism. -/
private theorem isIso_of_injHom_both_ways {V W : Type*} [Finite V] [Finite W]
    {H : LoopedGraph V} {H' : LoopedGraph W}
    (f : InjHom H H') (g : InjHom H' H) : Nonempty (Iso H H') := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have : Fintype W := Fintype.ofFinite W
  have hcardV : Fintype.card V = Fintype.card W :=
    le_antisymm (Fintype.card_le_of_injective f.1 f.2) (Fintype.card_le_of_injective g.1 g.2)
  have hf_bij : Function.Bijective f.1 :=
    (Fintype.bijective_iff_injective_and_card f.1).mpr ⟨f.2, hcardV⟩
  let e : V ≃ W := Equiv.ofBijective f.1 hf_bij
  let mapEF : H.edgeSet → H'.edgeSet := fun ⟨s, hs⟩ =>
    ⟨Sym2.map f.1 s, by
      induction s using Sym2.ind with | h a b =>
      exact (H'.mem_edgeSet_iff).mpr (f.1.map_adj ((H.mem_edgeSet_iff).mp hs))⟩
  let mapEG : H'.edgeSet → H.edgeSet := fun ⟨s, hs⟩ =>
    ⟨Sym2.map g.1 s, by
      induction s using Sym2.ind with | h a b =>
      exact (H.mem_edgeSet_iff).mpr (g.1.map_adj ((H'.mem_edgeSet_iff).mp hs))⟩
  have hmapEF_inj : Function.Injective mapEF := fun ⟨s₁, _⟩ ⟨s₂, _⟩ heq =>
    Subtype.ext (Sym2.map.injective f.2 (congrArg Subtype.val heq))
  have hmapEG_inj : Function.Injective mapEG := fun ⟨s₁, _⟩ ⟨s₂, _⟩ heq =>
    Subtype.ext (Sym2.map.injective g.2 (congrArg Subtype.val heq))
  have hcardE : Fintype.card H.edgeSet = Fintype.card H'.edgeSet :=
    le_antisymm (Fintype.card_le_of_injective mapEF hmapEF_inj)
      (Fintype.card_le_of_injective mapEG hmapEG_inj)
  have hmapEF_surj : Function.Surjective mapEF :=
    ((Fintype.bijective_iff_injective_and_card mapEF).mpr ⟨hmapEF_inj, hcardE⟩).2
  refine ⟨{ toEquiv := e, map_adj_iff' := fun {u v} => ⟨fun h => ?_, fun h => f.1.map_adj h⟩ }⟩
  obtain ⟨⟨s, hs⟩, hse⟩ := hmapEF_surj ⟨s(e u, e v), (H'.mem_edgeSet_iff).mpr h⟩
  induction s using Sym2.ind with | h a b =>
  have hab : H.Adj a b := (H.mem_edgeSet_iff).mp hs
  have hval : s(f.1 a, f.1 b) = s(f.1 u, f.1 v) := congrArg Subtype.val hse
  rcases Sym2.eq_iff.mp hval with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · rw [← f.2 ha, ← f.2 hb]; exact hab
  · rw [← f.2 ha, ← f.2 hb]; exact H.symm hab

/-- Every injective endomorphism of a finite looped graph is an automorphism. -/
noncomputable def autEquivInjHom {V : Type*} [Fintype V] (H : LoopedGraph V) :
    Aut H ≃ InjHom H H where
  toFun σ := ⟨σ.toHom, σ.injective⟩
  invFun f := by
    classical
    have hf_bij : Function.Bijective f.1 :=
      (Fintype.bijective_iff_injective_and_card f.1).mpr ⟨f.2, rfl⟩
    let e : V ≃ V := Equiv.ofBijective f.1 hf_bij
    let mapE : H.edgeSet → H.edgeSet := fun ⟨s, hs⟩ =>
      ⟨Sym2.map f.1 s, by
        induction s using Sym2.ind with | h a b =>
        exact (H.mem_edgeSet_iff).mpr (f.1.map_adj ((H.mem_edgeSet_iff).mp hs))⟩
    have hmapE_inj : Function.Injective mapE := fun ⟨s₁, _⟩ ⟨s₂, _⟩ h =>
      Subtype.ext (Sym2.map.injective f.2 (congrArg Subtype.val h))
    have hmapE_surj : Function.Surjective mapE :=
      ((Fintype.bijective_iff_injective_and_card mapE).mpr ⟨hmapE_inj, rfl⟩).2
    exact
      { toEquiv := e
        map_adj_iff' := fun {u v} => ⟨fun h => by
          obtain ⟨⟨s, hs⟩, hse⟩ := hmapE_surj ⟨s(e u, e v), (H.mem_edgeSet_iff).mpr h⟩
          induction s using Sym2.ind with | h a b =>
          have hab : H.Adj a b := (H.mem_edgeSet_iff).mp hs
          have hval : s(f.1 a, f.1 b) = s(f.1 u, f.1 v) := congrArg Subtype.val hse
          rcases Sym2.eq_iff.mp hval with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · rw [← f.2 ha, ← f.2 hb]; exact hab
          · rw [← f.2 ha, ← f.2 hb]; exact H.symm hab,
          fun h => f.1.map_adj h⟩ }
  left_inv σ := by ext v; rfl
  right_inv f := Subtype.ext (by ext v; rfl)

/-- If a finite graph `H` has no automorphism of prime order `p`, then `p` does not divide
`|Aut(H)|` (Cauchy's theorem, Section 3.2). -/
theorem not_dvd_card_aut_of_isReducedForm {V : Type*} [Finite V] (H : LoopedGraph V)
    {p : ℕ} (hp : p.Prime) (hred : IsReducedForm p H) : ¬ (p ∣ Nat.card (Aut H)) := by
  have : Fact p.Prime := ⟨hp⟩
  intro hdvd
  obtain ⟨σ, hσ⟩ := exists_prime_orderOf_dvd_card' p hdvd
  exact (isReducedForm_iff p H).mp hred σ hσ

/-- **Bounded version of Lemma 3.10** (remark after Lemma 3.10): if two finite reduced graphs `H`
and `H'` agree on `hom(G, ·) mod p` for all graphs `G` with at most `max |V(H)| |V(H')|` vertices,
then `H ≃ H'`. -/
theorem iso_of_homCount_modeq_le_max_card {W W' : Type*} [Fintype W] [Fintype W']
    {p : ℕ} (hp : p.Prime) (H : LoopedGraph W) (H' : LoopedGraph W')
    (hH : IsReducedForm p H) (hH' : IsReducedForm p H')
    (hhom : ∀ (m : ℕ), m ≤ max (Fintype.card W) (Fintype.card W') →
      ∀ (G : LoopedGraph (Fin m)), homCount G H ≡ homCount G H' [MOD p]) :
    Nonempty (Iso H H') := by
  have hinj := injCount_modeq_of_homCount_modeq H H' p (max (Fintype.card W) (Fintype.card W')) hhom
  -- First direction: `InjHom H H'` is nonempty.
  let eW : W ≃ Fin (Fintype.card W) := Fintype.equivFin W
  let Hfin : LoopedGraph (Fin (Fintype.card W)) := H.comap eW.symm
  have eHIso : Iso H Hfin :=
    { toEquiv := eW, map_adj_iff' := fun {u v} => by simp [Hfin, eW.symm_apply_apply] }
  have h1 := hinj (Fintype.card W) (le_max_left _ _) Hfin
  rw [← injCount_congr eHIso (Iso.refl H), ← injCount_congr eHIso (Iso.refl H')] at h1
  have hself1 : injCount H H = Nat.card (Aut H) := by
    rw [injCount_eq_card]
    exact (Nat.card_congr (autEquivInjHom H)).symm
  have hndvd1 : ¬ (p ∣ injCount H H') := by
    intro hd
    have h0 : injCount H H ≡ 0 [MOD p] := h1.trans (Nat.modEq_zero_iff_dvd.mpr hd)
    exact not_dvd_card_aut_of_isReducedForm H hp hH (hself1 ▸ Nat.modEq_zero_iff_dvd.mp h0)
  have hpos1 : 0 < Nat.card (InjHom H H') := by
    rw [← injCount_eq_card]
    exact Nat.pos_of_ne_zero fun h0 => hndvd1 (h0 ▸ dvd_zero p)
  have hne1 : Nonempty (InjHom H H') := Nat.card_pos_iff.mp hpos1 |>.1
  -- Second direction: `InjHom H' H` is nonempty.
  let eW' : W' ≃ Fin (Fintype.card W') := Fintype.equivFin W'
  let H'fin : LoopedGraph (Fin (Fintype.card W')) := H'.comap eW'.symm
  have eH'Iso : Iso H' H'fin :=
    { toEquiv := eW', map_adj_iff' := fun {u v} => by simp [H'fin, eW'.symm_apply_apply] }
  have h2 := hinj (Fintype.card W') (le_max_right _ _) H'fin
  rw [← injCount_congr eH'Iso (Iso.refl H), ← injCount_congr eH'Iso (Iso.refl H')] at h2
  have hself2 : injCount H' H' = Nat.card (Aut H') := by
    rw [injCount_eq_card]
    exact (Nat.card_congr (autEquivInjHom H')).symm
  have hndvd2 : ¬ (p ∣ injCount H' H) := by
    intro hd
    have h0 : injCount H' H' ≡ 0 [MOD p] := h2.symm.trans (Nat.modEq_zero_iff_dvd.mpr hd)
    exact not_dvd_card_aut_of_isReducedForm H' hp hH' (hself2 ▸ Nat.modEq_zero_iff_dvd.mp h0)
  have hpos2 : 0 < Nat.card (InjHom H' H) := by
    rw [← injCount_eq_card]
    exact Nat.pos_of_ne_zero fun h0 => hndvd2 (h0 ▸ dvd_zero p)
  have hne2 : Nonempty (InjHom H' H) := Nat.card_pos_iff.mp hpos2 |>.1
  exact isIso_of_injHom_both_ways hne1.some hne2.some

/-- **Lemma 3.10**: for prime `p`, two finite graphs without order-`p` automorphisms are isomorphic
if and only if they have the same mod-`p` Lovász vector. -/
theorem iso_iff_sameModPLovaszVector {W W' : Type*} [Finite W] [Finite W']
    {p : ℕ} (hp : p.Prime) (H : LoopedGraph W) (H' : LoopedGraph W')
    (hH : IsReducedForm p H) (hH' : IsReducedForm p H') :
    Nonempty (Iso H H') ↔ SameModPLovaszVector p H H' := by
  have : Fintype W := Fintype.ofFinite W
  have : Fintype W' := Fintype.ofFinite W'
  rw [sameModPLovaszVector_iff]
  constructor
  · rintro ⟨e⟩ n G
    rw [homCount_congr (Iso.refl G) e]
  · intro hsame
    exact iso_of_homCount_modeq_le_max_card hp H H' hH hH' fun m _ G => hsame m G

/-- **Existence part of Theorem 3.7**: every finite graph reduces under `→_k^*` (for any `k ≥ 2`)
to a reduced form with no automorphism of order `k`. -/
theorem exists_reducedForm {V : Type u} [Finite V] (G : LoopedGraph V) {k : ℕ} (hk : 2 ≤ k) :
    ∃ (W : Type u) (_ : Fintype W) (G' : LoopedGraph W),
      ReducesStar k G G' ∧ IsReducedForm k G' := by
  classical
  have : Fintype V := Fintype.ofFinite V
  suffices h : ∀ (n : ℕ) {V : Type u} [Fintype V] (G : LoopedGraph V),
      Fintype.card V = n →
      ∃ (W : Type u) (_ : Fintype W) (G' : LoopedGraph W),
        ReducesStar k G G' ∧ IsReducedForm k G' from h (Fintype.card V) G rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro V _ G hcard
    by_cases hred : IsReducedForm k G
    · exact ⟨V, inferInstance, G, ReducesStar.refl G, hred⟩
    · rw [isReducedForm_iff] at hred
      push Not at hred
      obtain ⟨σ, hσ⟩ := hred
      have hne : σ ≠ 1 := fun h1 => by rw [h1, orderOf_one] at hσ; omega
      have hmove : ∃ v : V, σ v ≠ v := by
        by_contra hall
        push Not at hall
        exact hne (by ext v; exact hall v)
      obtain ⟨v₀, hv₀⟩ := hmove
      have hlt : Fintype.card {v : V // σ v = v} < n := by
        rw [← hcard]
        exact Fintype.card_subtype_lt (x := v₀) hv₀
      obtain ⟨W, hW, G', hstar, hG'⟩ := ih _ hlt (G.fixedSubgraph σ) rfl
      exact ⟨W, hW, G', ReducesStar.step σ hσ (Iso.refl _) hstar, hG'⟩

/-- **Uniqueness part of Theorem 3.7**: for any prime `p` and finite graph `G`, any two reduced
forms reachable from `G` via `→_p^*` are isomorphic. -/
theorem unique_reducedForm {V W W' : Type u} [Finite V] [Finite W] [Finite W']
    (G : LoopedGraph V) {p : ℕ} (hp : p.Prime)
    {G₁ : LoopedGraph W} {G₂ : LoopedGraph W'}
    (h1 : ReducesStar p G G₁) (h1red : IsReducedForm p G₁)
    (h2 : ReducesStar p G G₂) (h2red : IsReducedForm p G₂) :
    Nonempty (Iso G₁ G₂) := by
  refine (iso_iff_sameModPLovaszVector hp G₁ G₂ h1red h2red).mpr ?_
  rw [sameModPLovaszVector_iff]
  intro n K
  exact (homCount_modeq_of_reducesStar hp h1 K).symm.trans (homCount_modeq_of_reducesStar hp h2 K)

end Papers.toc_v011a002
