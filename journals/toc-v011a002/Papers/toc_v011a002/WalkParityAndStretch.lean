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

public import Papers.toc_v011a002.Defs
public import Mathlib.Combinatorics.SimpleGraph.Walk.Counting
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.ZMod.Basic

/-!
# Tree Walk Parity and the 2-Stretch Pinned Reduction (Section 5.1–5.2)

This module formalizes the walk-counting parity lemma and the 2-stretch gadget construction from
Section 5 of Faben–Jerrum (2015):
* **Lemma 5.5** (`card_walks_eq_one_of_isPath`, `card_walks_path_length_add_two`,
  `even_card_neighbors_odd_walks`): parity of the number of neighbours of `v₁` with an odd number
  of length-`ℓ` walks to an even-degree endpoint `e_ℓ` along an odd-internal-degree path in a tree.
* **Definition 5.7 & Lemma 5.8** (`stretchPinGraph`, `computableInPolyTime_stretchPinGraph`,
  `stretchPinGraph_homCount_mod_two`): polynomial-time construction of the 2-stretch pinned graph
  `G*` and proof that its doubly pinned `H`-colouring count is congruent modulo `2` to
  `SharpIndSet G`.
-/

public section

namespace Papers.toc_v011a002

open Cslib.Complexity Turing.MultiTapeTM LoopedGraph
open scoped BigOperators

/-! ### Section 5.1: Lemma 5.5 (walk counts in trees) -/

private theorem walk_path_eq_of_isAcyclic {V : Type*} {T : SimpleGraph V} (hA : T.IsAcyclic)
    {u v : V} {p q : T.Walk u v} (hp : p.IsPath) (hq : q.IsPath) : p = q :=
  congrArg Subtype.val ((hA.subsingleton_path u v).elim ⟨p, hp⟩ ⟨q, hq⟩)

/-- In a tree `T`, if `p : T.Walk u w` is a path, then `p` is the unique walk from `u` to `w` of
length `p.length`. -/
theorem card_walks_eq_one_of_isPath {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree)
    {u w : V} (p : T.Walk u w) (hp : p.IsPath) :
    Fintype.card {q : T.Walk u w // q.length = p.length} = 1 := by
  have : Unique {q : T.Walk u w // q.length = p.length} :=
    { default := ⟨p, rfl⟩
      uniq := fun ⟨q, hq⟩ => by
        refine Subtype.ext ?_
        have hto := walk_path_eq_of_isAcyclic hT.isAcyclic q.bypass_isPath hp
        have hle : q.length ≤ q.bypass.length := by rw [hto, hq]
        exact ((SimpleGraph.Walk.length_le_bypass_length_iff q).mp hle).symm.trans hto }
  exact Fintype.card_unique

/-- Exact count of walks of length `p.length + 2` along a path `p` in a finite tree `T`:
`#{walks of length p.length + 2 from u to w} + p.length = ∑ v ∈ p.support, deg(v)`. -/
theorem card_walks_path_length_add_two {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree)
    {u w : V} (p : T.Walk u w) (hp : p.IsPath) :
    Fintype.card {q : T.Walk u w // q.length = p.length + 2} + p.length =
      (p.support.map fun v => T.degree v).sum := by
  classical
  induction p with
  | @nil u =>
    simp only [SimpleGraph.Walk.length_nil, zero_add, add_zero, SimpleGraph.Walk.support_nil,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    let e : {q : T.Walk u u // q.length = 2} ≃ T.neighborSet u :=
      { toFun := fun ⟨q, hq⟩ =>
          match q with
          | .cons h _ => ⟨_, h⟩
        invFun := fun ⟨x, hx⟩ => ⟨.cons hx (.cons hx.symm .nil), rfl⟩
        left_inv := fun ⟨q, hq⟩ => by
          cases q with
          | nil => simp at hq
          | cons h1 r =>
            cases r with
            | nil => simp at hq
            | cons h2 s =>
              cases s with
              | nil => rfl
              | cons _ _ => simp at hq
        right_inv := fun ⟨x, hx⟩ => rfl }
    rw [Fintype.card_congr e, SimpleGraph.card_neighborSet_eq_degree]
  | @cons u u₁ w huu₁ p' ih =>
    have hp' : p'.IsPath := hp.of_cons
    let eStep : {q : T.Walk u w // q.length = (SimpleGraph.Walk.cons huu₁ p').length + 2} ≃
        Σ x : T.neighborSet u, {r : T.Walk x.1 w // r.length = p'.length + 2} :=
      { toFun := fun ⟨q, hq⟩ =>
          match q with
          | .cons h r => ⟨⟨_, h⟩, ⟨r, by simp only [SimpleGraph.Walk.length_cons] at hq; omega⟩⟩
        invFun := fun ⟨⟨_, h⟩, ⟨r, hr⟩⟩ =>
          ⟨.cons h r, by change r.length + 1 = p'.length + 1 + 2; omega⟩
        left_inv := fun ⟨q, hq⟩ => by
          cases q with
          | nil => simp at hq
          | cons _ _ => rfl
        right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl }
    have hcard_split :
        Fintype.card {q : T.Walk u w // q.length = (SimpleGraph.Walk.cons huu₁ p').length + 2} =
        ∑ x : T.neighborSet u, Fintype.card {r : T.Walk x.1 w // r.length = p'.length + 2} := by
      rw [Fintype.card_congr eStep, Fintype.card_sigma]
    have hother (x : T.neighborSet u) (hx : x.1 ≠ u₁) :
        Fintype.card {r : T.Walk x.1 w // r.length = p'.length + 2} = 1 := by
      have hx_not_p' : x.1 ∉ p'.support := by
        intro hmem
        have := hT.isAcyclic.eq_snd_of_adj_start hp x.2 (List.mem_cons_of_mem _ hmem)
        exact hx (by simpa only [SimpleGraph.Walk.snd_cons] using this)
      have hx_not_cons : x.1 ∉ (SimpleGraph.Walk.cons huu₁ p').support := by
        simp only [SimpleGraph.Walk.support_cons, List.mem_cons, not_or]
        exact ⟨x.2.ne.symm, hx_not_p'⟩
      let qx : T.Walk x.1 w := SimpleGraph.Walk.cons x.2.symm (SimpleGraph.Walk.cons huu₁ p')
      have hqx : qx.IsPath := hp.cons hx_not_cons
      have hlen_qx : qx.length = p'.length + 2 := by simp only [qx, SimpleGraph.Walk.length_cons]
      rw [← hlen_qx]
      exact card_walks_eq_one_of_isPath hT qx hqx
    let x₁ : T.neighborSet u := ⟨u₁, huu₁⟩
    rw [hcard_split, ← Finset.add_sum_erase _ _ (Finset.mem_univ x₁)]
    have hsum_other :
        (∑ x ∈ (Finset.univ : Finset (T.neighborSet u)).erase x₁,
          Fintype.card {r : T.Walk x.1 w // r.length = p'.length + 2}) = T.degree u - 1 := by
      have h1 : ∀ x ∈ (Finset.univ : Finset (T.neighborSet u)).erase x₁,
          Fintype.card {r : T.Walk x.1 w // r.length = p'.length + 2} = 1 := fun x hx =>
        hother x (fun h => (Finset.mem_erase.mp hx).1 (Subtype.ext h))
      rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one,
        Finset.card_erase_of_mem (Finset.mem_univ x₁), Finset.card_univ,
        SimpleGraph.card_neighborSet_eq_degree]
    have hdeg_pos : 1 ≤ T.degree u := by
      rw [← SimpleGraph.card_neighborSet_eq_degree]
      exact Fintype.card_pos_iff.mpr ⟨x₁⟩
    rw [hsum_other]
    dsimp only [x₁]
    have hih := ih hp'
    simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.support_cons, List.map_cons,
      List.sum_cons]
    omega

/-- **Lemma 5.5**: let `H` be a finite tree, `e₀` a vertex, and `e_ℓ` a vertex of even degree
connected to `e₀` by a path `p` of length `ℓ ≥ 1` whose internal vertices all have odd degree.
Then the number of neighbours `v` of `p.snd` such that `#{walks of length ℓ from v to e_ℓ}` is odd
is EVEN. -/
theorem even_card_neighbors_odd_walks {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] (hH : H.IsTree)
    {e₀ e_l : V} (p : H.Walk e₀ e_l) (hp : p.IsPath) (hlen : 1 ≤ p.length)
    (he_even : Even (H.degree e_l))
    (hint_odd : ∀ i : ℕ, 0 < i → i < p.length → Odd (H.degree (p.getVert i))) :
    Even (Fintype.card {v : V // H.Adj p.snd v ∧
      Odd (Fintype.card {q : H.Walk v e_l // q.length = p.length})}) := by
  classical
  cases p with
  | nil => simp at hlen
  | @cons _ v₁ _ he0v1 p' =>
    have hp' : p'.IsPath := hp.of_cons
    cases p' with
    | nil =>
      have hcard : Fintype.card {v : V // H.Adj e_l v ∧
          Odd (Fintype.card {q : H.Walk v e_l // q.length = 1})} = H.degree e_l := by
        rw [← H.card_neighborSet_eq_degree]
        refine Fintype.card_congr
          { toFun := fun ⟨v, hv, _⟩ => ⟨v, hv⟩
            invFun := fun ⟨v, hv⟩ => ⟨v, hv, by
              have h1 := card_walks_eq_one_of_isPath hH (.cons hv.symm .nil)
                (SimpleGraph.Walk.IsPath.cons .nil (by simp [hv.ne.symm]))
              rw [show (SimpleGraph.Walk.cons hv.symm .nil).length = 1 from rfl] at h1
              rw [h1]; exact odd_one⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
      simpa only [SimpleGraph.Walk.snd_cons, SimpleGraph.Walk.length_cons,
        SimpleGraph.Walk.length_nil, zero_add, hcard] using he_even
    | @cons _ v₂ _ hv1v2 p'' =>
      have hp'' : p''.IsPath := hp'.of_cons
      have hv1_odd : Odd (H.degree v₁) := hint_odd 1 (by omega) (by simp)
      have hwalks_v2 : Even (Fintype.card {q : H.Walk v₂ e_l // q.length = p''.length + 2}) := by
        have hform := card_walks_path_length_add_two hH p'' hp''
        have hsum_mod : (p''.support.map fun v => H.degree v).sum % 2 = p''.length % 2 := by
          have hlen_s := p''.length_support
          have hdeg_k : ∀ (k : ℕ) (hk : k < p''.support.length),
              H.degree (p''.support[k]'hk) % 2 = if k < p''.length then 1 else 0 := by
            intro k hk
            by_cases hkl : k < p''.length
            · simp only [hkl, ↓reduceIte]
              have hk_vert : p''.support[k]'hk =
                  (SimpleGraph.Walk.cons he0v1 (.cons hv1v2 p'')).getVert (k + 2) := by
                simp only [SimpleGraph.Walk.getVert_cons_succ]
                exact (p''.getVert_eq_support_getElem (by omega)).symm
              rw [hk_vert]
              exact Nat.odd_iff.mp (hint_odd (k + 2) (by omega) (by simp; omega))
            · simp only [hkl, ↓reduceIte]
              have hkeq : k = p''.length := by omega
              have hlast : p''.support[k]'hk = e_l := by
                subst hkeq
                rw [← p''.getVert_eq_support_getElem le_rfl]
                exact p''.getVert_length
              rw [hlast]
              exact Nat.even_iff.mp he_even
          have hsum_eq :
              (p''.support.map fun v => H.degree v).sum =
              ∑ k : Fin p''.support.length, H.degree (p''.support[k.1]'k.2) := by
            rw [← Fin.sum_univ_getElem (p''.support.map fun v => H.degree v)]
            refine Fintype.sum_equiv (finCongr (List.length_map _)) _ _ fun x => ?_
            simp only [List.getElem_map]; rfl
          have hsum_zmod :
              ((p''.support.map fun v => H.degree v).sum : ZMod 2) = (p''.length : ZMod 2) := by
            rw [hsum_eq, Nat.cast_sum]
            have hterm (k : Fin p''.support.length) :
                (H.degree (p''.support[k.1]'k.2) : ZMod 2) =
                  if k.1 < p''.length then 1 else 0 := by
              have hmod := hdeg_k k.1 k.2
              have h2 : (2 : ZMod 2) = 0 := rfl
              rw [← Nat.mod_add_div (H.degree _) 2, hmod]
              split_ifs <;> (push_cast; rw [h2, zero_mul, add_zero])
            rw [Finset.sum_congr rfl fun k _ => hterm k, ← Finset.sum_filter, Finset.sum_const,
              nsmul_eq_mul, mul_one]
            congr 1
            refine (Finset.card_bij (fun k _ => k.1)
              (fun k hk => Finset.mem_range.mpr (Finset.mem_filter.mp hk).2)
              (fun _ _ _ _ h => Fin.ext h)
              (fun i hi => ⟨⟨i, by rw [hlen_s]; exact Nat.lt_succ_of_lt (Finset.mem_range.mp hi)⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hi⟩, rfl⟩)).trans
              (Finset.card_range _)
          have := congrArg ZMod.val hsum_zmod
          simpa only [ZMod.val_natCast] using this
        rw [Nat.even_iff]
        omega
      have hother (v : V) (hv1 : H.Adj v₁ v) (hvne : v ≠ v₂) :
          Fintype.card {q : H.Walk v e_l // q.length = p''.length + 2} = 1 := by
        have hv_notin : v ∉ (SimpleGraph.Walk.cons hv1v2 p'').support := fun hmem =>
          hvne (by simpa only [SimpleGraph.Walk.snd_cons] using
            hH.isAcyclic.eq_snd_of_adj_start hp' hv1 hmem)
        let qv : H.Walk v e_l := .cons hv1.symm (.cons hv1v2 p'')
        have hqv : qv.IsPath := hp'.cons hv_notin
        have hlen_qv : qv.length = p''.length + 2 := by
          simp only [qv, SimpleGraph.Walk.length_cons]
        rw [← hlen_qv]
        exact card_walks_eq_one_of_isPath hH qv hqv
      have hcard : Fintype.card {v : V // H.Adj v₁ v ∧
          Odd (Fintype.card {q : H.Walk v e_l // q.length = p''.length + 2})} =
          H.degree v₁ - 1 := by
        let e : {v : V // H.Adj v₁ v ∧
              Odd (Fintype.card {q : H.Walk v e_l // q.length = p''.length + 2})} ≃
            {x : H.neighborSet v₁ // x.1 ≠ v₂} :=
          { toFun := fun ⟨v, hv, hodd⟩ => ⟨⟨v, hv⟩, fun heq => by
              subst heq
              exact (Nat.not_odd_iff_even.mpr hwalks_v2) hodd⟩
            invFun := fun ⟨⟨v, hv⟩, hne⟩ => ⟨v, hv, by rw [hother v hv hne]; exact odd_one⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        rw [Fintype.card_congr e]
        have hsub : Fintype.card {x : H.neighborSet v₁ // x.1 ≠ v₂} =
            ((Finset.univ : Finset (H.neighborSet v₁)).erase ⟨v₂, hv1v2⟩).card := by
          rw [← Fintype.card_coe]
          refine Fintype.card_congr
            { toFun := fun ⟨x, hx⟩ =>
                ⟨x, Finset.mem_erase.mpr ⟨fun h => hx (congrArg Subtype.val h), Finset.mem_univ _⟩⟩
              invFun := fun ⟨x, hx⟩ => ⟨x, fun h => (Finset.mem_erase.mp hx).1 (Subtype.ext h)⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
        rw [hsub, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
          H.card_neighborSet_eq_degree]
      simp only [SimpleGraph.Walk.snd_cons, SimpleGraph.Walk.length_cons, Nat.add_assoc]
      rw [hcard]
      obtain ⟨t, ht⟩ := hv1_odd
      exact ⟨t, by omega⟩

/-! ### Section 5.2: The 2-stretch pinned graph `G*` and Lemma 5.8 -/

/-- The undirected simple edge list (as ordered pairs `(i, j)` of indices into `G.distinctVertices`
with `i < j`) of `G.induced`. -/
def simpleEdgePairs (G : Cslib.Complexity.Graph) : List (ℕ × ℕ) :=
  let n := G.distinctVertices.length
  (List.range n).flatMap fun i =>
    ((List.range n).filter fun j =>
      decide (i < j) && G.adjBool (G.distinctVertices.getD i 0) (G.distinctVertices.getD j 0)).map
      fun j => (i, j)

/-- Construction of the graph `G*` (Definition 5.7 and Section 5.2, Figure 3) for path length
`k ≥ 1`:
* vertex `0` is `R`,
* vertex `1` is `B`,
* vertices `2 + i` (`i < n`) are the `G`-vertices,
* vertices `2 + n + eIdx * k + s` (`eIdx < |E|`, `s < k`) are the stretch vertex (`s = 0`) and
  internal path vertices (`1 ≤ s < k`) connecting each stretch vertex to `B` by a path of
  length `k`. -/
def stretchPinGraph (k : ℕ) (G : Cslib.Complexity.Graph) : Cslib.Complexity.Graph :=
  let n := G.distinctVertices.length
  let es := simpleEdgePairs G
  let verts := List.range (2 + n + es.length * k)
  let rEdges := (List.range n).map fun i => (0, 2 + i)
  let eEdges := (List.range es.length).flatMap fun eIdx =>
    let e := es.getD eIdx (0, 0)
    let base := 2 + n + eIdx * k
    let stretchEdges := [(2 + e.1, base), (2 + e.2, base)]
    let pathEdges := (List.range (k - 1)).map fun s => (base + s, base + s + 1)
    let endEdge := [(base + (k - 1), 1)]
    stretchEdges ++ pathEdges ++ endEdge
  ⟨verts, rEdges ++ eEdges⟩

/-- Polynomial-time certificate for `simpleEdgePairs`. -/
theorem computableInPolyTime_simpleEdgePairs :
    ComputableInPolyTime simpleEdgePairs encGraph (encList (encPair encUnary encUnary)) := by
  unfold simpleEdgePairs
  have hn : ComputableInPolyTime (fun G : Cslib.Complexity.Graph => G.distinctVertices.length)
      encGraph encUnary := by fun_prop
  refine ComputableInPolyTime.flatMapWithInput (encA := encUnary)
    (encB := encPair encUnary encUnary) (ComputableInPolyTime.range.comp hn) ?_
  have hinner_list : ComputableInPolyTime
      (fun p : Cslib.Complexity.Graph × ℕ =>
        (List.range p.1.distinctVertices.length).filter fun j =>
          decide (p.2 < j) &&
            p.1.adjBool (p.1.distinctVertices.getD p.2 0) (p.1.distinctVertices.getD j 0))
      (encPair encGraph encUnary) (encList encUnary) := by
    refine ComputableInPolyTime.filterWithInput (encA := encUnary) (by fun_prop) ?_
    have hlt : ComputableInPolyTime
        (fun q : (Cslib.Complexity.Graph × ℕ) × ℕ => decide (q.1.2 < q.2))
        (encPair (encPair encGraph encUnary) encUnary) encBool := by fun_prop
    have hadj : ComputableInPolyTime
        (fun q : (Cslib.Complexity.Graph × ℕ) × ℕ =>
          q.1.1.adjBool (q.1.1.distinctVertices.getD q.1.2 0)
            (q.1.1.distinctVertices.getD q.2 0))
        (encPair (encPair encGraph encUnary) encUnary) encBool := by fun_prop
    exact ComputableInPolyTime.bool_and' hlt hadj
  refine ComputableInPolyTime.mapWithInput (encA := encUnary) (encB := encPair encUnary encUnary)
    hinner_list ?_
  fun_prop

/-- Polynomial-time certificate for `stretchPinGraph k` for any fixed `k`. -/
theorem computableInPolyTime_stretchPinGraph (k : ℕ) :
    ComputableInPolyTime (stretchPinGraph k) encGraph encGraph := by
  have hn : ComputableInPolyTime (fun G : Cslib.Complexity.Graph => G.distinctVertices.length)
      encGraph encUnary := by fun_prop
  have hes : ComputableInPolyTime simpleEdgePairs encGraph
      (encList (encPair encUnary encUnary)) := computableInPolyTime_simpleEdgePairs
  have hesLen : ComputableInPolyTime (fun G : Cslib.Complexity.Graph => (simpleEdgePairs G).length)
      encGraph encUnary :=
    (ComputableInPolyTime.length_list (encPair encUnary encUnary)).comp hes
  have htot : ComputableInPolyTime
      (fun G : Cslib.Complexity.Graph =>
        2 + G.distinctVertices.length + (simpleEdgePairs G).length * k)
      encGraph encUnary :=
    ComputableInPolyTime.unary_add.comp
      ((ComputableInPolyTime.unary_add.comp ((ComputableInPolyTime.const 2).prod hn)).prod
        (ComputableInPolyTime.unary_mul.comp (hesLen.prod (ComputableInPolyTime.const k))))
  have hverts : ComputableInPolyTime (fun G => (stretchPinGraph k G).vertices)
      encGraph (encList encNat) :=
    (ComputableInPolyTime.map ComputableInPolyTime.unary_to_binary).comp
      (ComputableInPolyTime.range.comp htot) |>.of_enc_eq fun G => by
      congr 1; simp [stretchPinGraph]
  have hrEdges : ComputableInPolyTime
      (fun G : Cslib.Complexity.Graph =>
        (List.range G.distinctVertices.length).map fun i => (0, 2 + i))
      encGraph (encList (encPair encNat encNat)) := by
    refine (ComputableInPolyTime.map (encA := encUnary) (encB := encPair encNat encNat) ?_).comp
      (ComputableInPolyTime.range.comp hn)
    exact (ComputableInPolyTime.const 0).prod
      (ComputableInPolyTime.unary_to_binary.comp
        (ComputableInPolyTime.unary_add.comp ((ComputableInPolyTime.const 2).prod .id')))
  have heEdges : ComputableInPolyTime
      (fun G : Cslib.Complexity.Graph =>
        (List.range (simpleEdgePairs G).length).flatMap fun eIdx =>
          let e := (simpleEdgePairs G).getD eIdx (0, 0)
          let base := 2 + G.distinctVertices.length + eIdx * k
          [(2 + e.1, base), (2 + e.2, base)] ++
            ((List.range (k - 1)).map fun s => (base + s, base + s + 1)) ++
            [(base + (k - 1), 1)])
      encGraph (encList (encPair encNat encNat)) := by
    refine ComputableInPolyTime.flatMapWithInput (encA := encUnary)
      (encB := encPair encNat encNat) (ComputableInPolyTime.range.comp hesLen) ?_
    have he : ComputableInPolyTime
        (fun p : Cslib.Complexity.Graph × ℕ => (simpleEdgePairs p.1).getD p.2 (0, 0))
        (encPair encGraph encUnary) (encPair encUnary encUnary) :=
      ComputableInPolyTime.listGetDWithInput (encA := encPair encUnary encUnary)
        (hes.comp (.fst _ _)) (.snd _ _) (0, 0)
    have hbase : ComputableInPolyTime
        (fun p : Cslib.Complexity.Graph × ℕ =>
          2 + p.1.distinctVertices.length + p.2 * k)
        (encPair encGraph encUnary) encUnary :=
      ComputableInPolyTime.unary_add.comp
        ((ComputableInPolyTime.unary_add.comp
          ((ComputableInPolyTime.const 2).prod (hn.comp (.fst _ _)))).prod
          (ComputableInPolyTime.unary_mul.comp
            ((ComputableInPolyTime.snd encGraph encUnary).prod (ComputableInPolyTime.const k))))
    have hbaseBin : ComputableInPolyTime
        (fun p : Cslib.Complexity.Graph × ℕ =>
          2 + p.1.distinctVertices.length + p.2 * k)
        (encPair encGraph encUnary) encNat :=
      ComputableInPolyTime.unary_to_binary.comp hbase
    have he1Bin : ComputableInPolyTime
        (fun p : Cslib.Complexity.Graph × ℕ => 2 + ((simpleEdgePairs p.1).getD p.2 (0, 0)).1)
        (encPair encGraph encUnary) encNat :=
      ComputableInPolyTime.unary_to_binary.comp
        (ComputableInPolyTime.unary_add.comp
          ((ComputableInPolyTime.const 2).prod
            ((ComputableInPolyTime.fst encUnary encUnary).comp he)))
    have he2Bin : ComputableInPolyTime
        (fun p : Cslib.Complexity.Graph × ℕ => 2 + ((simpleEdgePairs p.1).getD p.2 (0, 0)).2)
        (encPair encGraph encUnary) encNat :=
      ComputableInPolyTime.unary_to_binary.comp
        (ComputableInPolyTime.unary_add.comp
          ((ComputableInPolyTime.const 2).prod
            ((ComputableInPolyTime.snd encUnary encUnary).comp he)))
    have hstretch : ComputableInPolyTime
        (fun p : Cslib.Complexity.Graph × ℕ =>
          [(2 + ((simpleEdgePairs p.1).getD p.2 (0, 0)).1,
            2 + p.1.distinctVertices.length + p.2 * k),
           (2 + ((simpleEdgePairs p.1).getD p.2 (0, 0)).2,
            2 + p.1.distinctVertices.length + p.2 * k)])
        (encPair encGraph encUnary) (encList (encPair encNat encNat)) :=
      ComputableInPolyTime.cons' (he1Bin.prod hbaseBin)
        (ComputableInPolyTime.cons' (he2Bin.prod hbaseBin) (.const []))
    have hpath : ComputableInPolyTime
        (fun p : Cslib.Complexity.Graph × ℕ =>
          (List.range (k - 1)).map fun s =>
            (2 + p.1.distinctVertices.length + p.2 * k + s,
             2 + p.1.distinctVertices.length + p.2 * k + s + 1))
        (encPair encGraph encUnary) (encList (encPair encNat encNat)) := by
      refine ComputableInPolyTime.mapWithInput (encA := encUnary) (encB := encPair encNat encNat)
        (.const (List.range (k - 1))) ?_
      have hs1 : ComputableInPolyTime
          (fun q : (Cslib.Complexity.Graph × ℕ) × ℕ =>
            2 + q.1.1.distinctVertices.length + q.1.2 * k + q.2)
          (encPair (encPair encGraph encUnary) encUnary) encUnary :=
        ComputableInPolyTime.unary_add.comp ((hbase.comp (.fst _ _)).prod (.snd _ _))
      have hs2 : ComputableInPolyTime
          (fun q : (Cslib.Complexity.Graph × ℕ) × ℕ =>
            2 + q.1.1.distinctVertices.length + q.1.2 * k + q.2 + 1)
          (encPair (encPair encGraph encUnary) encUnary) encUnary :=
        ComputableInPolyTime.unary_add.comp (hs1.prod (.const 1))
      exact (ComputableInPolyTime.unary_to_binary.comp hs1).prod
        (ComputableInPolyTime.unary_to_binary.comp hs2)
    have hend : ComputableInPolyTime
        (fun p : Cslib.Complexity.Graph × ℕ =>
          [(2 + p.1.distinctVertices.length + p.2 * k + (k - 1), 1)])
        (encPair encGraph encUnary) (encList (encPair encNat encNat)) :=
      ComputableInPolyTime.cons'
        ((ComputableInPolyTime.unary_to_binary.comp
          (ComputableInPolyTime.unary_add.comp (hbase.prod (.const (k - 1))))).prod (.const 1))
        (.const [])
    exact ComputableInPolyTime.listAppend'
      (ComputableInPolyTime.listAppend' hstretch hpath) hend
  exact encGraph_mk_polyTime hverts (ComputableInPolyTime.listAppend' hrEdges heEdges)

/-- `0` (`R`) always belongs to `(stretchPinGraph k G).vertices`. -/
theorem zero_mem_stretchPinGraph (k : ℕ) (G : Cslib.Complexity.Graph) :
    0 ∈ (stretchPinGraph k G).vertices := by
  simp only [stretchPinGraph, List.mem_range]; omega

/-- `1` (`B`) always belongs to `(stretchPinGraph k G).vertices`. -/
theorem one_mem_stretchPinGraph (k : ℕ) (G : Cslib.Complexity.Graph) :
    1 ∈ (stretchPinGraph k G).vertices := by
  simp only [stretchPinGraph, List.mem_range]; omega

/-- Helper: build a length-`(k - s)` walk to `e_k` from a tuple of adjacent vertices. -/
private def walkOfTuple {W : Type*} {H : SimpleGraph W} {k : ℕ} {e_k : W}
    (f : Fin k → W)
    (hfstep : ∀ s (hs : s + 1 < k), H.Adj (f ⟨s, by omega⟩) (f ⟨s + 1, hs⟩))
    (hfend : ∀ (hk : 1 ≤ k), H.Adj (f ⟨k - 1, by omega⟩) e_k)
    (s : ℕ) (hs : s < k) : {q : H.Walk (f ⟨s, hs⟩) e_k // q.length = k - s} :=
  if hlast : s + 1 < k then
    let rest := walkOfTuple f hfstep hfend (s + 1) hlast
    ⟨SimpleGraph.Walk.cons (hfstep s hlast) rest.1, by
      simp only [SimpleGraph.Walk.length_cons, rest.2]; omega⟩
  else
    have hseq : s = k - 1 := by omega
    ⟨SimpleGraph.Walk.cons (hseq ▸ hfend (by omega)) .nil, by simp; omega⟩
termination_by k - s

private theorem walkOfTuple_getVert {W : Type*} {H : SimpleGraph W} {k : ℕ} {e_k : W}
    (f : Fin k → W)
    (hfstep : ∀ s (hs : s + 1 < k), H.Adj (f ⟨s, by omega⟩) (f ⟨s + 1, hs⟩))
    (hfend : ∀ (hk : 1 ≤ k), H.Adj (f ⟨k - 1, by omega⟩) e_k)
    (t : ℕ) (ht : t < k) (j : ℕ) (hj : t + j < k) :
    (walkOfTuple f hfstep hfend t ht).1.getVert j = f ⟨t + j, hj⟩ := by
  induction j generalizing t with
  | zero =>
    simp only [SimpleGraph.Walk.getVert_zero, Nat.add_zero]
  | succ j ih =>
    have hlast : t + 1 < k := by omega
    unfold walkOfTuple
    rw [dite_eq_left hlast, SimpleGraph.Walk.getVert_cons_succ]
    have := ih (t + 1) hlast (by omega)
    simpa only [show t + 1 + j = t + (j + 1) by omega] using this

private def StretchWalkTuple {W : Type*} (H : SimpleGraph W) (k : ℕ) (hk : 1 ≤ k) (e_k c : W) :
    Type _ :=
  {f : Fin k → W // f ⟨0, hk⟩ = c ∧
    (∀ s (hs : s + 1 < k), H.Adj (f ⟨s, by omega⟩) (f ⟨s + 1, hs⟩)) ∧
    H.Adj (f ⟨k - 1, by omega⟩) e_k}

private def stretchWalkTupleEquiv {W : Type*} (H : SimpleGraph W) (k : ℕ) (hk : 1 ≤ k)
    (e_k c : W) : StretchWalkTuple H k hk e_k c ≃ {q : H.Walk c e_k // q.length = k} where
  toFun := fun ⟨f, hf0, hfstep, hfend⟩ =>
    let res := walkOfTuple f hfstep (fun _ => hfend) 0 hk
    ⟨res.1.copy hf0 rfl, by simp [res.2]⟩
  invFun := fun ⟨q, hq⟩ =>
    ⟨fun s => q.getVert s.1,
     q.getVert_zero,
     fun s hs => q.adj_getVert_succ (by omega),
     by
       have h := q.adj_getVert_succ (i := k - 1) (by omega)
       have hlast : q.getVert (k - 1 + 1) = e_k := by
         rw [show k - 1 + 1 = q.length by omega]; exact q.getVert_length
       rwa [hlast] at h⟩
  left_inv := fun ⟨f, hf0, hfstep, hfend⟩ => by
    refine Subtype.ext (funext fun ⟨s, hs⟩ => ?_)
    simpa only [SimpleGraph.Walk.getVert_copy, zero_add] using
      walkOfTuple_getVert f hfstep (fun _ => hfend) 0 hk s (by omega)
  right_inv := fun ⟨q, hq⟩ => by
    refine Subtype.ext ?_
    have hwalk_eq : ∀ {a b : W} (q₁ q₂ : H.Walk a b),
        q₁.length = q₂.length → (∀ i ≤ q₁.length, q₁.getVert i = q₂.getVert i) → q₁ = q₂ := by
      intro a b q₁
      induction q₁ with
      | nil =>
        intro q₂ hlen _
        cases q₂ with
        | nil => rfl
        | cons _ _ => simp at hlen
      | @cons a x b hax r₁ ih =>
        intro q₂ hlen hget
        cases q₂ with
        | nil => simp at hlen
        | @cons _ y _ hay r₂ =>
          have hxy : x = y := by
            have := hget 1 (by simp)
            simpa [SimpleGraph.Walk.getVert_cons_succ, SimpleGraph.Walk.getVert_zero] using this
          subst hxy
          congr 1
          exact ih r₂ (by simpa using hlen) fun i hi => by
            have := hget (i + 1) (by simp; omega)
            simpa [SimpleGraph.Walk.getVert_cons_succ] using this
    let hfstep : ∀ s (hs : s + 1 < k), H.Adj (q.getVert s) (q.getVert (s + 1)) :=
      fun s hs => q.adj_getVert_succ (by omega)
    let hfend : 1 ≤ k → H.Adj (q.getVert (k - 1)) e_k := fun _ => by
      have h := q.adj_getVert_succ (i := k - 1) (by omega)
      have hlast : q.getVert (k - 1 + 1) = e_k := by
        rw [show k - 1 + 1 = q.length by omega]; exact q.getVert_length
      rwa [hlast] at h
    let wRes : H.Walk c e_k :=
      (walkOfTuple (fun s : Fin k => q.getVert s.1) hfstep hfend 0 hk).1.copy q.getVert_zero rfl
    have hlen_res : wRes.length = k := by
      simp only [wRes, SimpleGraph.Walk.length_copy,
        (walkOfTuple (fun s : Fin k => q.getVert s.1) hfstep hfend 0 hk).2, Nat.sub_zero]
    refine hwalk_eq wRes q (hlen_res.trans hq.symm) fun i hi => ?_
    rw [hlen_res] at hi
    by_cases hik : i < k
    · simpa only [wRes, SimpleGraph.Walk.getVert_copy, zero_add] using
        walkOfTuple_getVert (fun s : Fin k => q.getVert s.1) hfstep hfend 0 hk i (by omega)
    · have hieq : i = k := by omega
      rw [hieq]
      have h1 : wRes.getVert k = e_k := by
        rw [← hlen_res]; exact SimpleGraph.Walk.getVert_length wRes
      have h2 : q.getVert k = e_k := by rw [← hq]; exact q.getVert_length
      exact h1.trans h2.symm

private def StretchEdgeChoice {W : Type*} (H : SimpleGraph W) (k : ℕ) (hk : 1 ≤ k)
    (e_k c₁ c₂ : W) : Type _ :=
  Σ c : {c : W // H.Adj c₁ c ∧ H.Adj c₂ c}, StretchWalkTuple H k hk e_k c.1

/-- **Lemma 5.8**: for a finite involution-free tree `H` with degree-2 vertex `e₀` adjacent to a
leaf `l` and even-degree vertex `e_k` at distance `k ≥ 1` with no internal even-degree vertices on
the path `e₀, …, e_k`, the number of `H`-colourings of `stretchPinGraph k G` mapping `R = 0 ↦ e₀`
and `B = 1 ↦ e_k` is congruent modulo `2` to `SharpIndSet G`. -/
theorem stretchPinGraph_homCount_mod_two {W : Type*} [Fintype W]
    {H : SimpleGraph W} [DecidableRel H.Adj] (hH : H.IsTree)
    {e₀ e_k l : W} (p : H.Walk e₀ e_k) (hp : p.IsPath) (hk : 1 ≤ p.length)
    (he0_deg : H.degree e₀ = 2) (hl_adj : H.Adj e₀ l) (hl_deg : H.degree l = 1)
    (hek_even : Even (H.degree e_k))
    (hint_odd : ∀ i : ℕ, 0 < i → i < p.length → Odd (H.degree (p.getVert i)))
    (G : Cslib.Complexity.Graph) :
    (Nat.card {φ : Hom (toLoopedGraph (stretchPinGraph p.length G)) (ofSimpleGraph H) //
        φ ⟨0, zero_mem_stretchPinGraph p.length G⟩ = e₀ ∧
        φ ⟨1, one_mem_stretchPinGraph p.length G⟩ = e_k} : ZMod 2) =
      (SharpIndSet G : ZMod 2) := by
  classical
  let k := p.length
  let n := G.distinctVertices.length
  let es := simpleEdgePairs G
  let Gstar := stretchPinGraph k G
  let v₁ := p.snd
  have hp_nn : ¬ p.Nil := fun hnil => by
    have := SimpleGraph.Walk.length_eq_zero_iff.mpr hnil; omega
  have he0_v1 : H.Adj e₀ v₁ := p.adj_snd hp_nn
  have hl_ne_v1 : l ≠ v₁ := by
    intro h
    subst h
    cases p with
    | nil => simp at hk
    | cons _ q =>
      cases q with
      | nil =>
        have hdeg_ek : H.degree e_k = 1 := hl_deg
        rw [hdeg_ek] at hek_even
        exact Nat.not_even_one hek_even
      | @cons _ w₂ _ h2 r =>
        have hnd := hp.support_nodup
        simp only [SimpleGraph.Walk.support_cons, List.nodup_cons, List.mem_cons, not_or] at hnd
        have hsub : ({e₀, w₂} : Finset W) ⊆ H.neighborFinset v₁ := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rw [H.mem_neighborFinset]
          rcases hx with rfl | rfl
          · exact he0_v1.symm
          · exact h2
        have hne_ew : e₀ ≠ w₂ := fun heq => hnd.1.2 (heq ▸ r.start_mem_support)
        have hge2 : 2 ≤ H.degree v₁ :=
          (Finset.card_pair hne_ew).symm.le.trans (Finset.card_le_card hsub)
        have hdeg_v1 : H.degree v₁ = 1 := hl_deg
        omega
  have hN_e0 : ∀ c : W, H.Adj e₀ c ↔ c = l ∨ c = v₁ := by
    have hset : H.neighborFinset e₀ = {l, v₁} := by
      refine (Finset.eq_of_subset_of_card_le (s := {l, v₁}) (t := H.neighborFinset e₀)
        (fun x hx => ?_) ?_).symm
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rw [H.mem_neighborFinset]
        rcases hx with rfl | rfl
        · exact hl_adj
        · exact he0_v1
      · rw [Finset.card_pair hl_ne_v1, ← SimpleGraph.degree, he0_deg]
    intro c
    rw [← H.mem_neighborFinset, hset, Finset.mem_insert, Finset.mem_singleton]
  have hN_l : ∀ c : W, H.Adj l c ↔ c = e₀ := by
    have hset : H.neighborFinset l = {e₀} := by
      refine (Finset.eq_of_subset_of_card_le (s := {e₀}) (t := H.neighborFinset l)
        (fun x hx => ?_) ?_).symm
      · rw [Finset.mem_singleton] at hx; subst hx; exact (H.mem_neighborFinset _ _).mpr hl_adj.symm
      · rw [Finset.card_singleton, ← SimpleGraph.degree, hl_deg]
    intro c
    rw [← H.mem_neighborFinset, hset, Finset.mem_singleton]
  have hes_mem : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 < e.2 := by
    intro ⟨a, b⟩ hab
    simp only [es, simpleEdgePairs, List.mem_flatMap, List.mem_map, List.mem_filter,
      List.mem_range, Bool.and_eq_true, decide_eq_true_eq, Prod.mk.injEq] at hab
    obtain ⟨i, hi, j, ⟨hj, hij, _⟩, rfl, rfl⟩ := hab
    exact ⟨hi, hj, hij⟩
  have hes_adj : ∀ e ∈ es, ∀ (h1 : e.1 < n) (h2 : e.2 < n),
      G.induced.Adj (G.vertexEquiv ⟨e.1, h1⟩) (G.vertexEquiv ⟨e.2, h2⟩) := by
    intro ⟨a, b⟩ hab h1 h2
    simp only [es, simpleEdgePairs, List.mem_flatMap, List.mem_map, List.mem_filter,
      List.mem_range, Bool.and_eq_true, decide_eq_true_eq, Prod.mk.injEq] at hab
    obtain ⟨i, hi, j, ⟨hj, _, hadj⟩, rfl, rfl⟩ := hab
    rw [Cslib.Complexity.Graph.induced_adj, Cslib.Complexity.Graph.vertexEquiv_apply,
      Cslib.Complexity.Graph.vertexEquiv_apply]
    exact (Cslib.Complexity.Graph.adjBool_eq_true_iff G _ _).mp hadj
  have hes_iff (i j : Fin n) (hij : i.1 < j.1) :
      (i.1, j.1) ∈ es ↔ G.induced.Adj (G.vertexEquiv i) (G.vertexEquiv j) := by
    simp only [es, simpleEdgePairs, List.mem_flatMap, List.mem_map, List.mem_filter,
      List.mem_range, Bool.and_eq_true, decide_eq_true_eq, Prod.mk.injEq,
      Cslib.Complexity.Graph.induced_adj, Cslib.Complexity.Graph.vertexEquiv_apply,
      ← Cslib.Complexity.Graph.adjBool_eq_true_iff]
    constructor
    · rintro ⟨a, _, b, ⟨_, _, hadj⟩, rfl, rfl⟩; exact hadj
    · intro hadj; exact ⟨i.1, i.2, j.1, ⟨j.2, hij, hadj⟩, rfl, rfl⟩
  have hmem_Gstar (x : ℕ) : x ∈ Gstar.vertices ↔ x < 2 + n + es.length * k := by
    simp [Gstar, stretchPinGraph, es, n]
  let ChoiceFn (ψ : Fin n → Bool) : Type _ :=
    ∀ eIdx : Fin es.length,
      StretchEdgeChoice H k hk e_k
        (if ψ ⟨es[eIdx].1, (hes_mem es[eIdx] (List.getElem_mem eIdx.2)).1⟩ then v₁ else l)
        (if ψ ⟨es[eIdx].2, (hes_mem es[eIdx] (List.getElem_mem eIdx.2)).2.1⟩ then v₁ else l)
  let invVal (ψ : Fin n → Bool) (ch : ChoiceFn ψ) (x : {x // x ∈ Gstar.vertices}) : W :=
    if hx0 : x.1 = 0 then e₀
    else if hx1 : x.1 = 1 then e_k
    else if hxn : x.1 < 2 + n then
      if ψ ⟨x.1 - 2, by omega⟩ then v₁ else l
    else
      let off := x.1 - (2 + n)
      have hoff : off < es.length * k := by
        have := (hmem_Gstar x.1).mp x.2; omega
      let eIdx : Fin es.length := ⟨off / k, Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])⟩
      let s : Fin k := ⟨off % k, Nat.mod_lt off (by omega)⟩
      (ch eIdx).2.1 s
  have hinvVal_g (ψ : Fin n → Bool) (ch : ChoiceFn ψ) (i : Fin n) :
      invVal ψ ch ⟨2 + i.1, (hmem_Gstar _).mpr (by omega)⟩ = if ψ i then v₁ else l := by
    dsimp only [invVal]
    simp only [show 2 + i.1 ≠ 0 by omega, show 2 + i.1 ≠ 1 by omega,
      show 2 + i.1 < 2 + n by omega, ↓reduceDIte, Nat.add_sub_cancel_left, Fin.eta]
  have hinvVal_p (ψ : Fin n → Bool) (ch : ChoiceFn ψ) (eIdx : Fin es.length) (s : Fin k)
      (hlt : 2 + n + eIdx.1 * k + s.1 < 2 + n + es.length * k) :
      invVal ψ ch ⟨2 + n + eIdx.1 * k + s.1, (hmem_Gstar _).mpr hlt⟩ = (ch eIdx).2.1 s := by
    dsimp only [invVal]
    have hne0 : 2 + n + eIdx.1 * k + s.1 ≠ 0 := by omega
    have hne1 : 2 + n + eIdx.1 * k + s.1 ≠ 1 := by omega
    have hge : ¬ (2 + n + eIdx.1 * k + s.1 < 2 + n) := by omega
    have hsub : 2 + n + eIdx.1 * k + s.1 - (2 + n) = eIdx.1 * k + s.1 := by omega
    have hdiv : (eIdx.1 * k + s.1) / k = eIdx.1 := by
      rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt s.2, Nat.add_zero]
    have hmod : (eIdx.1 * k + s.1) % k = s.1 := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt s.2]
    simp only [hne0, hne1, hge, ↓reduceDIte]
    have hch_cong : ∀ {i₁ i₂ : Fin es.length} {s₁ s₂ : Fin k},
        i₁ = i₂ → s₁ = s₂ → (ch i₁).2.1 s₁ = (ch i₂).2.1 s₂ := by
      rintro _ _ _ _ rfl rfl; rfl
    exact hch_cong (Fin.ext (by dsimp only; rw [hsub, hdiv]))
      (Fin.ext (by dsimp only; rw [hsub, hmod]))
  have hcard_factor :
      Nat.card {φ : Hom (toLoopedGraph Gstar) (ofSimpleGraph H) //
          φ ⟨0, zero_mem_stretchPinGraph k G⟩ = e₀ ∧
          φ ⟨1, one_mem_stretchPinGraph k G⟩ = e_k} =
      ∑ ψ : Fin n → Bool, Nat.card (ChoiceFn ψ) := by
    let toF :
        {φ : Hom (toLoopedGraph Gstar) (ofSimpleGraph H) //
            φ ⟨0, zero_mem_stretchPinGraph k G⟩ = e₀ ∧
            φ ⟨1, one_mem_stretchPinGraph k G⟩ = e_k} →
        Σ ψ : Fin n → Bool, ChoiceFn ψ := fun ⟨φ, hφ0, hφ1⟩ =>
      have hg_adj (i : Fin n) : H.Adj e₀ (φ ⟨2 + i.1, (hmem_Gstar _).mpr (by omega)⟩) := by
        have h := φ.map_adj (u := ⟨0, zero_mem_stretchPinGraph k G⟩)
          (v := ⟨2 + i.1, (hmem_Gstar _).mpr (by omega)⟩)
          (Or.inl (List.mem_append_left _ (List.mem_map.mpr
            ⟨i.1, List.mem_range.mpr i.2, rfl⟩)))
        rwa [hφ0] at h
      let ψ : Fin n → Bool := fun i =>
        decide (φ ⟨2 + i.1, (hmem_Gstar _).mpr (by omega)⟩ = v₁)
      have hψ_val (i : Fin n) :
          φ ⟨2 + i.1, (hmem_Gstar _).mpr (by omega)⟩ = if ψ i then v₁ else l := by
        rcases (hN_e0 _).mp (hg_adj i) with hl_eq | hv1_eq
        · simp [ψ, hl_eq, hl_ne_v1]
        · simp [ψ, hv1_eq]
      ⟨ψ, fun eIdx =>
        let e := es[eIdx]
        have he_mem := hes_mem e (List.getElem_mem eIdx.2)
        let base := 2 + n + eIdx.1 * k
        have he_getD : es.getD eIdx.1 (0, 0) = e := List.getD_eq_getElem _ _ eIdx.2
        have hmem_eEdge {a b : ℕ} (h : (a, b) ∈
            [(2 + e.1, base), (2 + e.2, base)] ++
              ((List.range (k - 1)).map fun s => (base + s, base + s + 1)) ++
              [(base + (k - 1), 1)]) : (a, b) ∈ Gstar.edges := by
          refine List.mem_append_right _
            (List.mem_flatMap.mpr ⟨eIdx.1, List.mem_range.mpr eIdx.2, ?_⟩)
          simpa only [he_getD, base, n, es] using h
        have hbase_lt (s : Fin k) : base + s.1 < 2 + n + es.length * k := by
          have : eIdx.1 * k + s.1 < es.length * k := by
            calc eIdx.1 * k + s.1 < eIdx.1 * k + k := Nat.add_lt_add_left s.2 _
              _ = (eIdx.1 + 1) * k := (Nat.succ_mul eIdx.1 k).symm
              _ ≤ es.length * k := Nat.mul_le_mul_right k eIdx.2
          omega
        let f : Fin k → W := fun s => φ ⟨base + s.1, (hmem_Gstar _).mpr (hbase_lt s)⟩
        have hadj1 : H.Adj (if ψ ⟨e.1, he_mem.1⟩ then v₁ else l) (f ⟨0, hk⟩) := by
          have h := φ.map_adj (u := ⟨2 + e.1, (hmem_Gstar _).mpr (by have := he_mem.1; omega)⟩)
            (v := ⟨base + 0, (hmem_Gstar _).mpr (hbase_lt ⟨0, hk⟩)⟩)
            (Or.inl (hmem_eEdge (by simp)))
          rwa [hψ_val ⟨e.1, he_mem.1⟩] at h
        have hadj2 : H.Adj (if ψ ⟨e.2, he_mem.2.1⟩ then v₁ else l) (f ⟨0, hk⟩) := by
          have h := φ.map_adj (u := ⟨2 + e.2, (hmem_Gstar _).mpr (by have := he_mem.2.1; omega)⟩)
            (v := ⟨base + 0, (hmem_Gstar _).mpr (hbase_lt ⟨0, hk⟩)⟩)
            (Or.inl (hmem_eEdge (by simp)))
          rwa [hψ_val ⟨e.2, he_mem.2.1⟩] at h
        have hstep : ∀ s (hs : s + 1 < k), H.Adj (f ⟨s, by omega⟩) (f ⟨s + 1, hs⟩) := by
          intro s hs
          exact φ.map_adj (Or.inl (hmem_eEdge (by
            refine List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr
              ⟨s, List.mem_range.mpr (by omega), by simp [Nat.add_assoc]⟩)))))
        have hend : H.Adj (f ⟨k - 1, by omega⟩) e_k := by
          have h := φ.map_adj
            (u := ⟨base + (k - 1), (hmem_Gstar _).mpr (hbase_lt ⟨k - 1, by omega⟩)⟩)
            (v := ⟨1, one_mem_stretchPinGraph k G⟩)
            (Or.inl (hmem_eEdge (by simp)))
          rwa [hφ1] at h
        ⟨⟨f ⟨0, hk⟩, hadj1, hadj2⟩, ⟨f, rfl, hstep, hend⟩⟩⟩
    let invF :
        (Σ ψ : Fin n → Bool, ChoiceFn ψ) →
        {φ : Hom (toLoopedGraph Gstar) (ofSimpleGraph H) //
            φ ⟨0, zero_mem_stretchPinGraph k G⟩ = e₀ ∧
            φ ⟨1, one_mem_stretchPinGraph k G⟩ = e_k} := fun ⟨ψ, ch⟩ =>
      have hedge_dir : ∀ {a b : {x // x ∈ Gstar.vertices}}, (a.1, b.1) ∈ Gstar.edges →
          H.Adj (invVal ψ ch a) (invVal ψ ch b) := by
        intro a b hab
        simp only [Gstar, stretchPinGraph, List.mem_append, List.mem_map, List.mem_range,
          List.mem_flatMap, Prod.mk.injEq] at hab
        rcases hab with ⟨i, hi, ha, hb⟩ | ⟨eIdx, heIdx, hmem⟩
        · have ha' : a = ⟨0, zero_mem_stretchPinGraph k G⟩ := Subtype.ext ha.symm
          have hb' : b = ⟨2 + i, (hmem_Gstar _).mpr (by omega)⟩ := Subtype.ext hb.symm
          have h1 : invVal ψ ch a = e₀ := by
            rw [congrArg (invVal ψ ch) ha']; dsimp only [invVal]; simp
          have h2 : invVal ψ ch b = if ψ ⟨i, hi⟩ then v₁ else l := by
            rw [congrArg (invVal ψ ch) hb', hinvVal_g ψ ch ⟨i, hi⟩]
          rw [h1, h2]
          split_ifs
          · exact he0_v1
          · exact hl_adj
        · have he_getD : es.getD eIdx (0, 0) = es[eIdx] := List.getD_eq_getElem _ _ heIdx
          have he_mem := hes_mem es[eIdx] (List.getElem_mem heIdx)
          have hbase_lt (s : Fin k) : 2 + n + eIdx * k + s.1 < 2 + n + es.length * k := by
            have : eIdx * k + s.1 < es.length * k := by
              calc eIdx * k + s.1 < eIdx * k + k := Nat.add_lt_add_left s.2 _
                _ = (eIdx + 1) * k := (Nat.succ_mul eIdx k).symm
                _ ≤ es.length * k := Nat.mul_le_mul_right k heIdx
            omega
          rw [he_getD] at hmem
          simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
          rcases hmem with ((⟨ha, hb⟩ | ⟨ha, hb⟩) | ⟨s, hs, ha, hb⟩) | ⟨ha, hb⟩
          · have ha' : a = ⟨2 + es[eIdx].1, (hmem_Gstar _).mpr (by have := he_mem.1; omega)⟩ :=
              Subtype.ext ha
            have hb' : b = ⟨2 + n + eIdx * k + 0, (hmem_Gstar _).mpr (hbase_lt ⟨0, hk⟩)⟩ :=
              Subtype.ext (by dsimp only [n]; omega)
            have h1 : invVal ψ ch a = if ψ ⟨es[eIdx].1, he_mem.1⟩ then v₁ else l := by
              rw [congrArg (invVal ψ ch) ha', hinvVal_g ψ ch ⟨es[eIdx].1, he_mem.1⟩]
            have h2 : invVal ψ ch b = (ch ⟨eIdx, heIdx⟩).1.1 := by
              rw [congrArg (invVal ψ ch) hb',
                hinvVal_p ψ ch ⟨eIdx, heIdx⟩ ⟨0, hk⟩ (hbase_lt ⟨0, hk⟩),
                (ch ⟨eIdx, heIdx⟩).2.2.1]
            rw [h1, h2]
            exact (ch ⟨eIdx, heIdx⟩).1.2.1
          · have ha' : a = ⟨2 + es[eIdx].2, (hmem_Gstar _).mpr (by have := he_mem.2.1; omega)⟩ :=
              Subtype.ext ha
            have hb' : b = ⟨2 + n + eIdx * k + 0, (hmem_Gstar _).mpr (hbase_lt ⟨0, hk⟩)⟩ :=
              Subtype.ext (by dsimp only [n]; omega)
            have h1 : invVal ψ ch a = if ψ ⟨es[eIdx].2, he_mem.2.1⟩ then v₁ else l := by
              rw [congrArg (invVal ψ ch) ha', hinvVal_g ψ ch ⟨es[eIdx].2, he_mem.2.1⟩]
            have h2 : invVal ψ ch b = (ch ⟨eIdx, heIdx⟩).1.1 := by
              rw [congrArg (invVal ψ ch) hb',
                hinvVal_p ψ ch ⟨eIdx, heIdx⟩ ⟨0, hk⟩ (hbase_lt ⟨0, hk⟩),
                (ch ⟨eIdx, heIdx⟩).2.2.1]
            rw [h1, h2]
            exact (ch ⟨eIdx, heIdx⟩).1.2.2
          · have ha' : a = ⟨2 + n + eIdx * k + s,
                (hmem_Gstar _).mpr (hbase_lt ⟨s, by omega⟩)⟩ :=
              Subtype.ext (by dsimp only [n]; omega)
            have hb' : b = ⟨2 + n + eIdx * k + (s + 1),
                (hmem_Gstar _).mpr (hbase_lt ⟨s + 1, by omega⟩)⟩ :=
              Subtype.ext (by dsimp only [n]; omega)
            have h1 : invVal ψ ch a = (ch ⟨eIdx, heIdx⟩).2.1 ⟨s, by omega⟩ := by
              rw [congrArg (invVal ψ ch) ha',
                hinvVal_p ψ ch ⟨eIdx, heIdx⟩ ⟨s, by omega⟩ (hbase_lt ⟨s, by omega⟩)]
            have h2 : invVal ψ ch b = (ch ⟨eIdx, heIdx⟩).2.1 ⟨s + 1, by omega⟩ := by
              rw [congrArg (invVal ψ ch) hb',
                hinvVal_p ψ ch ⟨eIdx, heIdx⟩ ⟨s + 1, by omega⟩ (hbase_lt ⟨s + 1, by omega⟩)]
            rw [h1, h2]
            exact (ch ⟨eIdx, heIdx⟩).2.2.2.1 s (by omega)
          · have ha' : a = ⟨2 + n + eIdx * k + (k - 1),
                (hmem_Gstar _).mpr (hbase_lt ⟨k - 1, by omega⟩)⟩ :=
              Subtype.ext (by dsimp only [n]; omega)
            have hb' : b = ⟨1, one_mem_stretchPinGraph k G⟩ := Subtype.ext hb
            have h1 : invVal ψ ch a = (ch ⟨eIdx, heIdx⟩).2.1 ⟨k - 1, by omega⟩ := by
              rw [congrArg (invVal ψ ch) ha',
                hinvVal_p ψ ch ⟨eIdx, heIdx⟩ ⟨k - 1, by omega⟩ (hbase_lt ⟨k - 1, by omega⟩)]
            have h2 : invVal ψ ch b = e_k := by
              rw [congrArg (invVal ψ ch) hb']; dsimp only [invVal]; simp
            rw [h1, h2]
            exact (ch ⟨eIdx, heIdx⟩).2.2.2.2
      ⟨{ toFun := invVal ψ ch
         map_adj' := fun {a b} hab => by
           rcases hab with h | h
           · exact hedge_dir h
           · exact H.symm.symm _ _ (hedge_dir h) },
       ⟨by change invVal ψ ch ⟨0, zero_mem_stretchPinGraph k G⟩ = e₀; dsimp only [invVal]; simp,
        by change invVal ψ ch ⟨1, one_mem_stretchPinGraph k G⟩ = e_k; dsimp only [invVal]; simp⟩⟩
    let eFactor :
        {φ : Hom (toLoopedGraph Gstar) (ofSimpleGraph H) //
            φ ⟨0, zero_mem_stretchPinGraph k G⟩ = e₀ ∧
            φ ⟨1, one_mem_stretchPinGraph k G⟩ = e_k} ≃
        Σ ψ : Fin n → Bool, ChoiceFn ψ :=
      { toFun := toF
        invFun := invF
        left_inv := fun ⟨φ, hφ0, hφ1⟩ => by
          refine Subtype.ext (Hom.ext fun ⟨x, hx⟩ => ?_)
          change invVal (toF ⟨φ, hφ0, hφ1⟩).1 (toF ⟨φ, hφ0, hφ1⟩).2 ⟨x, hx⟩ = φ ⟨x, hx⟩
          dsimp only [invVal, toF]
          by_cases hx0 : x = 0
          · subst hx0; simp only [↓reduceDIte]; exact hφ0.symm
          · by_cases hx1 : x = 1
            · subst hx1; simp only [one_ne_zero, ↓reduceDIte]; exact hφ1.symm
            · by_cases hxn : x < 2 + n
              · simp only [hx0, hx1, hxn, ↓reduceDIte]
                have hg_adj : H.Adj e₀ (φ ⟨2 + (x - 2), (hmem_Gstar _).mpr (by omega)⟩) := by
                  have h := φ.map_adj (u := ⟨0, zero_mem_stretchPinGraph k G⟩)
                    (v := ⟨2 + (x - 2), (hmem_Gstar _).mpr (by omega)⟩)
                    (Or.inl (List.mem_append_left _ (List.mem_map.mpr
                      ⟨x - 2, List.mem_range.mpr (by omega), rfl⟩)))
                  rwa [hφ0] at h
                have hx_eq :
                    (⟨2 + (x - 2), (hmem_Gstar _).mpr (by omega)⟩ : {y // y ∈ Gstar.vertices}) =
                      ⟨x, hx⟩ := Subtype.ext (by dsimp only; omega)
                simp only [hx_eq] at hg_adj ⊢
                rcases (hN_e0 _).mp hg_adj with hl_eq | hv1_eq
                · simp [hl_eq, hl_ne_v1]
                · simp [hv1_eq]
              · simp only [hx0, hx1, hxn, ↓reduceDIte]
                congr 1
                refine Subtype.ext ?_
                dsimp only
                have hdiv := Nat.div_add_mod (x - (2 + n)) k
                rw [Nat.mul_comm] at hdiv
                omega
        right_inv := fun ⟨ψ, ch⟩ => by
          dsimp only [toF, invF]
          have hψ : (fun i : Fin n =>
              decide (invVal ψ ch ⟨2 + i.1, (hmem_Gstar _).mpr (by omega)⟩ = v₁)) = ψ := by
            funext i
            rw [hinvVal_g ψ ch i]
            cases ψ i <;> simp [hl_ne_v1]
          have hheq_outer : ∀ {ψ₁ ψ₂ : Fin n → Bool} (heq : ψ₁ = ψ₂)
              (ch₁ : ChoiceFn ψ₁) (ch₂ : ChoiceFn ψ₂),
              (∀ eIdx s, (ch₁ eIdx).2.1 s = (ch₂ eIdx).2.1 s) → HEq ch₁ ch₂ := by
            rintro ψ₁ _ rfl ch₁ ch₂ h
            refine heq_of_eq (funext fun eIdx => ?_)
            have hc : (ch₁ eIdx).1 = (ch₂ eIdx).1 := Subtype.ext
              ((ch₁ eIdx).2.2.1.symm.trans ((h eIdx ⟨0, hk⟩).trans (ch₂ eIdx).2.2.1))
            let c₁ :=
              if ψ₁ ⟨es[eIdx].1, (hes_mem es[eIdx] (List.getElem_mem eIdx.2)).1⟩ then v₁ else l
            let c₂ :=
              if ψ₁ ⟨es[eIdx].2, (hes_mem es[eIdx] (List.getElem_mem eIdx.2)).2.1⟩ then v₁ else l
            have hheq_in : ∀ {a₁ a₂ : {c : W // H.Adj c₁ c ∧ H.Adj c₂ c}} (ha : a₁ = a₂)
                (w₁ : StretchWalkTuple H k hk e_k a₁.1) (w₂ : StretchWalkTuple H k hk e_k a₂.1),
                (∀ s, w₁.1 s = w₂.1 s) → HEq w₁ w₂ := by
              rintro a₁ _ rfl w₁ w₂ hw
              exact heq_of_eq (Subtype.ext (funext hw))
            exact Sigma.ext hc (hheq_in hc (ch₁ eIdx).2 (ch₂ eIdx).2 (h eIdx))
          refine Sigma.ext hψ (hheq_outer hψ _ _ fun eIdx s => ?_)
          change invVal ψ ch ⟨2 + n + eIdx.1 * k + s.1, _⟩ = (ch eIdx).2.1 s
          exact hinvVal_p ψ ch eIdx s (by
            have h1 : eIdx.1 * k + s.1 < es.length * k := by
              have := Nat.mul_le_mul_right k (Nat.succ_le_of_lt eIdx.2)
              rw [Nat.succ_mul] at this
              omega
            omega) }
    have : Fintype {φ : Hom (toLoopedGraph Gstar) (ofSimpleGraph H) //
        φ ⟨0, zero_mem_stretchPinGraph k G⟩ = e₀ ∧
        φ ⟨1, one_mem_stretchPinGraph k G⟩ = e_k} := Fintype.ofFinite _
    have (c₁ c₂ : W) : Finite (StretchEdgeChoice H k hk e_k c₁ c₂) := by
      unfold StretchEdgeChoice StretchWalkTuple; infer_instance
    have (ψ : Fin n → Bool) : Fintype (ChoiceFn ψ) := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card, Fintype.card_congr eFactor, Fintype.card_sigma]
    exact Finset.sum_congr rfl fun ψ _ => (Nat.card_eq_fintype_card).symm
  have hEdgeChoice_mod (b₁ b₂ : Bool) :
      (Nat.card (StretchEdgeChoice H k hk e_k (if b₁ then v₁ else l) (if b₂ then v₁ else l)) :
        ZMod 2) = if b₁ = true ∧ b₂ = true then 0 else 1 := by
    have hcard_sig (c₁ c₂ : W) :
        Nat.card (StretchEdgeChoice H k hk e_k c₁ c₂) =
        ∑ c : {c : W // H.Adj c₁ c ∧ H.Adj c₂ c},
          Fintype.card {q : H.Walk c.1 e_k // q.length = k} := by
      have (c : {c : W // H.Adj c₁ c ∧ H.Adj c₂ c}) :
          Fintype (StretchWalkTuple H k hk e_k c.1) := by
        unfold StretchWalkTuple; infer_instance
      unfold StretchEdgeChoice
      rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
      exact Finset.sum_congr rfl fun c _ =>
        Fintype.card_congr (stretchWalkTupleEquiv H k hk e_k c.1)
    cases b₁ <;> cases b₂
    · simp only [Bool.false_eq_true, and_self, ↓reduceIte]
      rw [hcard_sig l l,
        Finset.sum_eq_single (⟨e₀, hl_adj.symm, hl_adj.symm⟩ : {c : W // H.Adj l c ∧ H.Adj l c})
          (fun ⟨c, hc, _⟩ _ hne => absurd (Subtype.ext ((hN_l c).mp hc)) hne)
          (fun h => absurd (Finset.mem_univ _) h)]
      rw [card_walks_eq_one_of_isPath hH p hp]; rfl
    · simp only [Bool.false_eq_true, false_and, ↓reduceIte]
      rw [hcard_sig l v₁,
        Finset.sum_eq_single (⟨e₀, hl_adj.symm, he0_v1.symm⟩ : {c : W // H.Adj l c ∧ H.Adj v₁ c})
          (fun ⟨c, hc, _⟩ _ hne => absurd (Subtype.ext ((hN_l c).mp hc)) hne)
          (fun h => absurd (Finset.mem_univ _) h)]
      rw [card_walks_eq_one_of_isPath hH p hp]; rfl
    · simp only [Bool.false_eq_true, and_false, ↓reduceIte]
      rw [hcard_sig v₁ l,
        Finset.sum_eq_single (⟨e₀, he0_v1.symm, hl_adj.symm⟩ : {c : W // H.Adj v₁ c ∧ H.Adj l c})
          (fun ⟨c, _, hc⟩ _ hne => absurd (Subtype.ext ((hN_l c).mp hc)) hne)
          (fun h => absurd (Finset.mem_univ _) h)]
      rw [card_walks_eq_one_of_isPath hH p hp]; rfl
    · simp only [and_self, ↓reduceIte]
      rw [hcard_sig v₁ v₁]
      have hev : Even (Fintype.card {v : W // H.Adj v₁ v ∧
          Odd (Fintype.card {q : H.Walk v e_k // q.length = k})}) :=
        even_card_neighbors_odd_walks hH p hp hk hek_even hint_odd
      have h2z : (2 : ZMod 2) = 0 := rfl
      have hsum_zmod :
          ((∑ c : {c : W // H.Adj v₁ c ∧ H.Adj v₁ c},
              Fintype.card {q : H.Walk c.1 e_k // q.length = k} : ℕ) : ZMod 2) =
          (Fintype.card {v : W // H.Adj v₁ v ∧
              Odd (Fintype.card {q : H.Walk v e_k // q.length = k})} : ZMod 2) := by
        rw [Nat.cast_sum]
        have hterm (c : {c : W // H.Adj v₁ c ∧ H.Adj v₁ c}) :
            (Fintype.card {q : H.Walk c.1 e_k // q.length = k} : ZMod 2) =
              if Odd (Fintype.card {q : H.Walk c.1 e_k // q.length = k}) then 1 else 0 := by
          by_cases ho : Odd (Fintype.card {q : H.Walk c.1 e_k // q.length = k})
          · rw [ite_eq_left_of_eq_true _ _ (eq_true ho),
              ← Nat.mod_add_div (Fintype.card _) 2, Nat.odd_iff.mp ho]
            push_cast; rw [h2z, zero_mul, add_zero]
          · rw [ite_eq_right_of_eq_false _ _ (eq_false ho),
              ← Nat.mod_add_div (Fintype.card _) 2,
              Nat.even_iff.mp (Nat.not_odd_iff_even.mp ho)]
            push_cast; rw [h2z, zero_mul, add_zero]
        rw [Finset.sum_congr rfl fun c _ => hterm c, ← Finset.sum_filter, Finset.sum_const,
          nsmul_eq_mul, mul_one]
        congr 1
        rw [← Fintype.card_coe]
        refine Fintype.card_congr
          { toFun := fun ⟨⟨c, hc, _⟩, hmem⟩ => ⟨c, hc, (Finset.mem_filter.mp hmem).2⟩
            invFun := fun ⟨c, hc, hodd⟩ =>
              ⟨⟨c, hc, hc⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hodd⟩⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
      rw [hsum_zmod, ← Nat.mod_add_div (Fintype.card _) 2, Nat.even_iff.mp hev]
      push_cast; rw [h2z, zero_mul, add_zero]
  rw [hcard_factor, Nat.cast_sum]
  have hprod (ψ : Fin n → Bool) :
      ((Nat.card (ChoiceFn ψ) : ℕ) : ZMod 2) =
        if G.induced.IsIndepSet
            ((Finset.univ.filter fun u : {v // v ∈ G.vertices} =>
                ψ (G.vertexEquiv.symm u) = true : Finset _) : Set _) then 1 else 0 := by
    have hcard_pi :
        Nat.card (ChoiceFn ψ) =
        ∏ eIdx : Fin es.length,
          Nat.card (StretchEdgeChoice H k hk e_k
            (if ψ ⟨es[eIdx].1, (hes_mem es[eIdx] (List.getElem_mem eIdx.2)).1⟩
              then v₁ else l)
            (if ψ ⟨es[eIdx].2, (hes_mem es[eIdx] (List.getElem_mem eIdx.2)).2.1⟩
              then v₁ else l)) := by
      have (c₁ c₂ : W) : Fintype (StretchEdgeChoice H k hk e_k c₁ c₂) := by
        unfold StretchEdgeChoice StretchWalkTuple; infer_instance
      rw [Nat.card_eq_fintype_card, Fintype.card_pi]
      exact Finset.prod_congr rfl fun eIdx _ => (Nat.card_eq_fintype_card).symm
    rw [hcard_pi, Nat.cast_prod]
    rw [Finset.prod_congr rfl fun (eIdx : Fin es.length) _ =>
      hEdgeChoice_mod
        (ψ ⟨es[eIdx].1, (hes_mem es[eIdx] (List.getElem_mem eIdx.2)).1⟩)
        (ψ ⟨es[eIdx].2, (hes_mem es[eIdx] (List.getElem_mem eIdx.2)).2.1⟩)]
    by_cases hind : G.induced.IsIndepSet
        ((Finset.univ.filter fun u : {v // v ∈ G.vertices} =>
            ψ (G.vertexEquiv.symm u) = true : Finset _) : Set _)
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hind)]
      refine Finset.prod_eq_one fun eIdx _ => ?_
      have hnb : ¬(ψ ⟨es[eIdx].1, (hes_mem es[eIdx] (List.getElem_mem eIdx.2)).1⟩ = true ∧
          ψ ⟨es[eIdx].2, (hes_mem es[eIdx] (List.getElem_mem eIdx.2)).2.1⟩ = true) := by
        rintro ⟨h1, h2⟩
        have he := hes_mem es[eIdx] (List.getElem_mem eIdx.2)
        let i₁ : Fin n := ⟨es[eIdx].1, he.1⟩
        let i₂ : Fin n := ⟨es[eIdx].2, he.2.1⟩
        have hne : G.vertexEquiv i₁ ≠ G.vertexEquiv i₂ := fun heq => by
          have := congrArg Fin.val (G.vertexEquiv.injective heq)
          dsimp only [i₁, i₂] at this
          omega
        have hm1 : G.vertexEquiv i₁ ∈ Finset.univ.filter
            (fun u => ψ (G.vertexEquiv.symm u) = true) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            simpa only [Equiv.symm_apply_apply] using h1⟩
        have hm2 : G.vertexEquiv i₂ ∈ Finset.univ.filter
            (fun u => ψ (G.vertexEquiv.symm u) = true) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            simpa only [Equiv.symm_apply_apply] using h2⟩
        exact hind hm1 hm2 hne (hes_adj es[eIdx] (List.getElem_mem eIdx.2) he.1 he.2.1)
      rw [ite_eq_right_of_eq_false _ _ (eq_false hnb)]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hind)]
      simp only [SimpleGraph.IsIndepSet, Set.Pairwise, Finset.mem_coe, Finset.mem_filter,
        Finset.mem_univ, true_and, not_forall, not_not] at hind
      obtain ⟨u, hu, v, hv, huv, hadj⟩ := hind
      let i := G.vertexEquiv.symm u
      let j := G.vertexEquiv.symm v
      have hij_ne : i.1 ≠ j.1 := fun h => huv (by
        have : i = j := Fin.ext h
        exact G.vertexEquiv.symm.injective this)
      have hadj_ij : G.induced.Adj (G.vertexEquiv i) (G.vertexEquiv j) := by
        simpa only [i, j, Equiv.apply_symm_apply] using hadj
      rcases lt_or_gt_of_ne hij_ne with hlt | hgt
      · have hmem_es : (i.1, j.1) ∈ es := (hes_iff i j hlt).mpr hadj_ij
        obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hmem_es
        let eIdx : Fin es.length := ⟨idx, hidx⟩
        refine Finset.prod_eq_zero (Finset.mem_univ eIdx) ?_
        have hboth : ψ ⟨es[eIdx].1, (hes_mem es[eIdx] (List.getElem_mem eIdx.2)).1⟩ = true ∧
            ψ ⟨es[eIdx].2, (hes_mem es[eIdx] (List.getElem_mem eIdx.2)).2.1⟩ = true :=
          ⟨by simpa [eIdx, hget] using hu, by simpa [eIdx, hget] using hv⟩
        rw [ite_eq_left_of_eq_true _ _ (eq_true hboth)]
      · have hmem_es : (j.1, i.1) ∈ es := (hes_iff j i hgt).mpr hadj_ij.symm
        obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hmem_es
        let eIdx : Fin es.length := ⟨idx, hidx⟩
        refine Finset.prod_eq_zero (Finset.mem_univ eIdx) ?_
        have hboth : ψ ⟨es[eIdx].1, (hes_mem es[eIdx] (List.getElem_mem eIdx.2)).1⟩ = true ∧
            ψ ⟨es[eIdx].2, (hes_mem es[eIdx] (List.getElem_mem eIdx.2)).2.1⟩ = true :=
          ⟨by simpa [eIdx, hget] using hv, by simpa [eIdx, hget] using hu⟩
        rw [ite_eq_left_of_eq_true _ _ (eq_true hboth)]
  rw [Finset.sum_congr rfl fun ψ _ => hprod ψ, ← Finset.sum_filter, Finset.sum_const,
    nsmul_eq_mul, mul_one]
  congr 1
  rw [sharpIndSet_eq, Nat.card_eq_fintype_card, ← Fintype.card_coe]
  refine Fintype.card_congr
    { toFun := fun ⟨ψ, hψ⟩ =>
        ⟨Finset.univ.filter fun u => ψ (G.vertexEquiv.symm u) = true,
          (Finset.mem_filter.mp hψ).2⟩
      invFun := fun ⟨S, hS⟩ =>
        ⟨fun i => decide (G.vertexEquiv i ∈ S), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          have hS' : (Finset.univ.filter fun u : {v // v ∈ G.vertices} =>
              decide (G.vertexEquiv (G.vertexEquiv.symm u) ∈ S) = true) = S := by
            ext u; simp [Equiv.apply_symm_apply]
          rwa [hS']⟩⟩
      left_inv := fun ⟨ψ, _⟩ => Subtype.ext (funext fun i => by simp [Equiv.symm_apply_apply])
      right_inv := fun ⟨S, _⟩ => Subtype.ext (by ext u; simp [Equiv.apply_symm_apply]) }

end Papers.toc_v011a002
