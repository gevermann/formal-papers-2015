module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kevin Buchin, Tim Ophelders, Bettina
   Speckmann, "Computing the Similarity Between Moving Curves", arXiv:1507.03819v1,
   https://arxiv.org/abs/1507.03819v1. Original paper copyright (c) 2015 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.Order.WithBot
public import Papers.arxiv_1507_03819.SyncDynGrid
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Topology.Connected.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Graph Reachability, `t`-Interval Keys, and Obstacle Graph Vertices (`sec:small`)

Supporting data structures and exact specifications for Section 4.4 (`sec:small`) of
Buchin–Ophelders–Speckmann (`arXiv:1507.03819`):

* **Linear-time graph reachability** (`AdjReachable`, `dfsTimeM`, `dfsTimeM_spec`): verified
  `O(|V| + |E|)` worklist DFS on any finite vertex type.
* **Exact `t`-interval endpoint encoding** (`TKey := WithTop (ℝ ×ₗ Fin 3)`, `obsTLo`, `obsTHi`,
  `obsNegTHi`, `obsNegTLo`): encodes open vs. closed `t`-extrema of connected grid obstacles so
  `t`-overlap reduces to a single total-order comparison (`tOverlap_iff_obsTLo_le_obsTHi`,
  `tOverlap_iff_obsNegTHi_le_obsNegTLo`).
* **Obstacle graph vertices** (`ObsNode P Q T`): `{nodeD, nodeU} ∪ {grid i j k}` with
  cardinality `2 + (P + 1)(Q + 1)(T + 1)` and obstacle-set / dummy-node API.

## Main definitions

* `AdjReachable`, `dfsTimeM`, `TKey`, `obsTLo`, `obsTHi`, `obsNegTHi`, `obsNegTLo`, `ObsNode`,
  `ObsNode.toSet`, `ObsNode.isNonDummy`.

## Main results

* `dfsTimeM_spec`, `tOverlap_iff_obsTLo_le_obsTHi`, `tOverlap_iff_obsNegTHi_le_obsNegTLo`,
  `ObsNode.card`, `ObsNode.isNonDummy_iff_nonempty`.

## References

* K. Buchin, T. Ophelders, B. Speckmann, *Computing the Similarity Between Moving Curves*,
  arXiv:1507.03819, Section 4.4 (`sec:small`).
-/

public section

namespace Papers.arxiv_1507_03819

open Cslib.Algorithms.Lean Cslib.Algorithms.Lean.TimeM

/-! ## Verified `O(|V| + |E|)` Worklist DFS Reachability -/

section GraphDFS

/-- Directed reachability in a graph represented by adjacency lists `adj`. -/
def AdjReachable {V : Type*} (adj : V → List V) (s t : V) : Prop :=
  Relation.ReflTransGen (fun u v => v ∈ adj u) s t

theorem AdjReachable.refl {V : Type*} {adj : V → List V} {s : V} : AdjReachable adj s s :=
  Relation.ReflTransGen.refl

theorem AdjReachable.single {V : Type*} {adj : V → List V} {u v : V} (h : v ∈ adj u) :
    AdjReachable adj u v :=
  Relation.ReflTransGen.single h

theorem AdjReachable.tail {V : Type*} {adj : V → List V} {u v w : V}
    (huv : AdjReachable adj u v) (hvw : w ∈ adj v) : AdjReachable adj u w :=
  Relation.ReflTransGen.tail huv hvw

theorem AdjReachable.trans {V : Type*} {adj : V → List V} {u v w : V}
    (huv : AdjReachable adj u v) (hvw : AdjReachable adj v w) : AdjReachable adj u w :=
  Relation.ReflTransGen.trans huv hvw

theorem AdjReachable.tail_induction_on {V : Type*} {adj : V → List V} {P : V → Prop} {s t : V}
    (h : AdjReachable adj s t) (base : P s)
    (step : ∀ {u v}, v ∈ adj u → P u → P v) : P t := by
  induction h with
  | refl => exact base
  | tail _ huv ih => exact step huv ih

/-- Worklist DFS checking whether `target` is reachable from `stack` in `O(|V| + |E|)` steps. -/
noncomputable def dfsTimeM {V : Type*} [Fintype V] [DecidableEq V]
    (adj : V → List V) (target : V) : Finset V → List V → TimeM ℕ Bool
  | _, [] => return false
  | vis, v :: rest =>
    if v = target then do
      TimeM.tick 1
      return true
    else if _hv : v ∈ vis then do
      TimeM.tick 1
      dfsTimeM adj target vis rest
    else do
      TimeM.tick ((adj v).length + 1)
      dfsTimeM adj target (insert v vis) (adj v ++ rest)
termination_by vis stack => (Fintype.card V - vis.card, stack.length)
decreasing_by
  · exact Prod.Lex.right _ (Nat.lt_succ_self _)
  · have hlt : vis.card < Fintype.card V := by
      have hsub : vis ⊂ Finset.univ :=
        Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, fun heq =>
          _hv (heq ▸ Finset.mem_univ v)⟩
      exact Finset.card_lt_card hsub
    have hcard : (insert v vis).card = vis.card + 1 := Finset.card_insert_of_notMem _hv
    exact Prod.Lex.left _ _ (by omega)

/-- Complete specification of `dfsTimeM`: exact reachability and `O(|V| + |E|)` time bound. -/
theorem dfsTimeM_spec {V : Type*} [Fintype V] [DecidableEq V]
    (adj : V → List V) (start target : V) :
    let res := dfsTimeM adj target ∅ [start]
    (res.ret = true ↔ AdjReachable adj start target) ∧
    res.time ≤ 1 + ∑ v : V, (2 * (adj v).length + 1) := by
  let Inv (vis : Finset V) (stack : List V) : Prop :=
    (∀ u ∈ vis, AdjReachable adj start u) ∧
    (∀ u ∈ stack, AdjReachable adj start u) ∧
    (∀ u ∈ vis, ∀ w ∈ adj u, w ∈ vis ∨ w ∈ stack) ∧
    (start ∈ vis ∨ start ∈ stack)
  let pot (vis : Finset V) (stack : List V) : ℕ :=
    stack.length + ∑ u ∈ Finset.univ \ vis, (2 * (adj u).length + 1)
  have haux : ∀ p : ℕ × ℕ, ∀ vis stack,
      (Fintype.card V - vis.card, stack.length) = p →
      Inv vis stack → target ∉ vis →
      ((dfsTimeM adj target vis stack).ret = true ↔ AdjReachable adj start target) ∧
      (dfsTimeM adj target vis stack).time ≤ pot vis stack := by
    intro p
    refine (WellFounded.prod_lex (wellFounded_lt (α := ℕ)) (wellFounded_lt (α := ℕ))).induction
      (C := fun p => ∀ vis stack,
        (Fintype.card V - vis.card, stack.length) = p → Inv vis stack → target ∉ vis →
        ((dfsTimeM adj target vis stack).ret = true ↔ AdjReachable adj start target) ∧
        (dfsTimeM adj target vis stack).time ≤ pot vis stack)
      p fun p ih => ?_
    intro vis stack hp hInv htnot
    cases stack with
    | nil =>
      unfold dfsTimeM; simp only [ret_pure, time_pure]
      refine ⟨⟨fun h => Bool.noConfusion h, fun hreach => ?_⟩, Nat.zero_le _⟩
      exfalso
      have hcl : ∀ u, AdjReachable adj start u → u ∈ vis := by
        intro u hu
        refine hu.tail_induction_on
          (hInv.2.2.2.resolve_right (fun h => absurd h List.not_mem_nil)) ?_
        intro a b hab ha
        exact (hInv.2.2.1 a ha b hab).resolve_right (fun h => absurd h List.not_mem_nil)
      exact htnot (hcl target hreach)
    | cons v rest =>
      unfold dfsTimeM
      by_cases hvt : v = target
      · rw [ite_eq_left hvt]; simp only [ret_bind, ret_pure, time_bind, time_tick, time_pure,
          add_zero]
        refine ⟨⟨fun _ => hvt ▸ hInv.2.1 v List.mem_cons_self, fun _ => trivial⟩, ?_⟩
        dsimp only [pot]; simp only [List.length_cons]; omega
      · rw [ite_eq_right hvt]
        by_cases hv : v ∈ vis
        · rw [dite_eq_left hv]
          simp only [ret_bind, time_bind, time_tick]
          have hInv' : Inv vis rest := by
            refine ⟨hInv.1, fun u hu => hInv.2.1 u (List.mem_cons_of_mem _ hu),
              fun u hu w hw => ?_, ?_⟩
            · rcases hInv.2.2.1 u hu w hw with h1 | h2
              · exact Or.inl h1
              · rcases List.mem_cons.mp h2 with rfl | h2'
                · exact Or.inl hv
                · exact Or.inr h2'
            · rcases hInv.2.2.2 with h1 | h2
              · exact Or.inl h1
              · rcases List.mem_cons.mp h2 with rfl | h2'
                · exact Or.inl hv
                · exact Or.inr h2'
          have hlex : Prod.Lex (· < ·) (· < ·)
              (Fintype.card V - vis.card, rest.length) p := by
            rw [← hp]; exact Prod.Lex.right _ (Nat.lt_succ_self _)
          obtain ⟨ih1, ih2⟩ := ih _ hlex vis rest rfl hInv' htnot
          refine ⟨ih1, ?_⟩
          dsimp only [pot] at ih2 ⊢
          simp only [List.length_cons]; omega
        · rw [dite_eq_right hv]
          simp only [ret_bind, time_bind, time_tick]
          have hlt : vis.card < Fintype.card V := by
            have hsub : vis ⊂ Finset.univ :=
              Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, fun heq =>
                hv (heq ▸ Finset.mem_univ v)⟩
            exact Finset.card_lt_card hsub
          have hcard : (insert v vis).card = vis.card + 1 := Finset.card_insert_of_notMem hv
          have hv_reach : AdjReachable adj start v := hInv.2.1 v List.mem_cons_self
          have hInv' : Inv (insert v vis) (adj v ++ rest) := by
            refine ⟨fun u hu => ?_, fun u hu => ?_, fun u hu w hw => ?_, ?_⟩
            · rcases Finset.mem_insert.mp hu with rfl | hu'
              · exact hv_reach
              · exact hInv.1 u hu'
            · rcases List.mem_append.mp hu with h1 | h2
              · exact hv_reach.tail h1
              · exact hInv.2.1 u (List.mem_cons_of_mem _ h2)
            · rcases Finset.mem_insert.mp hu with rfl | hu'
              · exact Or.inr (List.mem_append_left _ hw)
              · rcases hInv.2.2.1 u hu' w hw with h1 | h2
                · exact Or.inl (Finset.mem_insert_of_mem h1)
                · rcases List.mem_cons.mp h2 with hwv | h2'
                  · exact Or.inl (hwv ▸ Finset.mem_insert_self v vis)
                  · exact Or.inr (List.mem_append_right _ h2')
            · rcases hInv.2.2.2 with h1 | h2
              · exact Or.inl (Finset.mem_insert_of_mem h1)
              · rcases List.mem_cons.mp h2 with hsv | h2'
                · exact Or.inl (hsv ▸ Finset.mem_insert_self v vis)
                · exact Or.inr (List.mem_append_right _ h2')
          have htnot' : target ∉ insert v vis := by
            intro h; rcases Finset.mem_insert.mp h with h1 | h2
            · exact hvt h1.symm
            · exact htnot h2
          have hlex : Prod.Lex (· < ·) (· < ·)
              (Fintype.card V - (insert v vis).card, (adj v ++ rest).length) p := by
            rw [← hp]; exact Prod.Lex.left _ _ (by omega)
          obtain ⟨ih1, ih2⟩ := ih _ hlex (insert v vis) (adj v ++ rest) rfl hInv' htnot'
          refine ⟨ih1, ?_⟩
          have hsdiff : Finset.univ \ vis = insert v (Finset.univ \ insert v vis) := by
            ext u; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert]
            by_cases huv : u = v
            · subst huv; simp [hv]
            · simp [huv]
          have hv_not_sdiff : v ∉ Finset.univ \ insert v vis := by simp
          have hsum_eq : ∑ u ∈ Finset.univ \ vis, (2 * (adj u).length + 1) =
              (2 * (adj v).length + 1) +
                ∑ u ∈ Finset.univ \ insert v vis, (2 * (adj u).length + 1) := by
            rw [hsdiff, Finset.sum_insert hv_not_sdiff]
          dsimp only [pot] at ih2 ⊢
          rw [List.length_append] at ih2
          rw [List.length_cons, hsum_eq]
          omega
  have hInv0 : Inv ∅ [start] :=
    ⟨fun _ h => absurd h (Finset.notMem_empty _),
     fun u hu => by simp only [List.mem_singleton] at hu; subst hu; exact AdjReachable.refl,
     fun _ h => absurd h (Finset.notMem_empty _),
     Or.inr List.mem_cons_self⟩
  obtain ⟨h1, h2⟩ := haux _ ∅ [start] rfl hInv0 (Finset.notMem_empty _)
  refine ⟨h1, ?_⟩
  simpa [pot] using h2

end GraphDFS

/-! ## Exact `t`-Interval Endpoint Encoding in `WithTop (ℝ ×ₗ Fin 3)` -/

section TIntervalEncoding

/-- Totally ordered endpoint key encoding open vs. closed `t`-extrema (plus `⊤` for empty dummy
obstacles). -/
abbrev TKey : Type := WithTop (ℝ ×ₗ Fin 3)

/-- Lower `t`-endpoint key `t⁻(S)` for a preconnected obstacle `S`:
`⊤` if `S = ∅`, `↑(sInf, 1)` if the infimum is attained, `↑(sInf, 2)` if open. -/
noncomputable def obsTLo (S : Set (ℝ × ℝ × ℝ)) : TKey :=
  let _ := Classical.propDecidable
  if S.Nonempty then
    let Ts := (fun p : ℝ × ℝ × ℝ => p.2.2) '' S
    let r := sInf Ts
    WithTop.some (toLex (r, if r ∈ Ts then (1 : Fin 3) else 2))
  else ⊤

/-- Upper `t`-endpoint key `t⁺(S)` for a preconnected obstacle `S`:
`⊤` if `S = ∅`, `↑(sSup, 1)` if the supremum is attained, `↑(sSup, 0)` if open. -/
noncomputable def obsTHi (S : Set (ℝ × ℝ × ℝ)) : TKey :=
  let _ := Classical.propDecidable
  if S.Nonempty then
    let Ts := (fun p : ℝ × ℝ × ℝ => p.2.2) '' S
    let r := sSup Ts
    WithTop.some (toLex (r, if r ∈ Ts then (1 : Fin 3) else 0))
  else ⊤

/-- Negated upper `t`-endpoint key `-t⁺(S)` used for backward queries `k₂ < k₁`:
`⊤` if `S = ∅`, `↑(-sSup, 1)` if attained, `↑(-sSup, 2)` if open. -/
noncomputable def obsNegTHi (S : Set (ℝ × ℝ × ℝ)) : TKey :=
  let _ := Classical.propDecidable
  if S.Nonempty then
    let Ts := (fun p : ℝ × ℝ × ℝ => p.2.2) '' S
    let r := sSup Ts
    WithTop.some (toLex (-r, if r ∈ Ts then (1 : Fin 3) else 2))
  else ⊤

/-- Negated lower `t`-endpoint key `-t⁻(S)` used as threshold for backward queries `k₂ < k₁`:
`⊤` if `S = ∅`, `↑(-sInf, 1)` if attained, `↑(-sInf, 0)` if open. -/
noncomputable def obsNegTLo (S : Set (ℝ × ℝ × ℝ)) : TKey :=
  let _ := Classical.propDecidable
  if S.Nonempty then
    let Ts := (fun p : ℝ × ℝ × ℝ => p.2.2) '' S
    let r := sInf Ts
    WithTop.some (toLex (-r, if r ∈ Ts then (1 : Fin 3) else 0))
  else ⊤

private theorem tProj_ordConnected {S : Set (ℝ × ℝ × ℝ)} (hconn : IsPreconnected S) :
    ((fun p : ℝ × ℝ × ℝ => p.2.2) '' S).OrdConnected :=
  (hconn.image _ (continuous_snd.comp continuous_snd).continuousOn).ordConnected

private theorem tProj_bdd {S : Set (ℝ × ℝ × ℝ)} {T : ℕ}
    (hsub : ∀ p ∈ S, p.2.2 ∈ Set.Icc (0 : ℝ) T) :
    BddBelow ((fun p : ℝ × ℝ × ℝ => p.2.2) '' S) ∧
    BddAbove ((fun p : ℝ × ℝ × ℝ => p.2.2) '' S) :=
  ⟨⟨0, by rintro _ ⟨p, hp, rfl⟩; exact (hsub p hp).1⟩,
   ⟨(T : ℝ), by rintro _ ⟨p, hp, rfl⟩; exact (hsub p hp).2⟩⟩

/-- Exact forward `t`-overlap criterion (`k₁ < k₂`): for bounded preconnected sets `a, b` with
anchor timestamps `t_a < t_b` (`t_a ∈ π_t(a)`, and `t_b ∈ π_t(b)` whenever `b.Nonempty`),
`a` and `b` share a `t`-coordinate iff `obsTLo b ≤ obsTHi a`. -/
theorem tOverlap_iff_obsTLo_le_obsTHi {T : ℕ} {a b : Set (ℝ × ℝ × ℝ)}
    (ha_conn : IsPreconnected a) (hb_conn : IsPreconnected b)
    (ha_bdd : ∀ p ∈ a, p.2.2 ∈ Set.Icc (0 : ℝ) T) (hb_bdd : ∀ q ∈ b, q.2.2 ∈ Set.Icc (0 : ℝ) T)
    {ta tb : ℝ} (hta : ta ∈ (fun p : ℝ × ℝ × ℝ => p.2.2) '' a)
    (htb : b.Nonempty → tb ∈ (fun p : ℝ × ℝ × ℝ => p.2.2) '' b) (htab : ta < tb) :
    (∃ p ∈ a, ∃ q ∈ b, p.2.2 = q.2.2) ↔ obsTLo b ≤ obsTHi a := by
  classical
  set Ta := (fun p : ℝ × ℝ × ℝ => p.2.2) '' a
  set Tb := (fun p : ℝ × ℝ × ℝ => p.2.2) '' b
  have ha_ne : a.Nonempty := let ⟨p, hp, _⟩ := hta; ⟨p, hp⟩
  have hTa_ne : Ta.Nonempty := ⟨ta, hta⟩
  have hTa_bdd := tProj_bdd ha_bdd
  have hTb_bdd := tProj_bdd hb_bdd
  unfold obsTLo obsTHi
  rw [ite_eq_left ha_ne]
  constructor
  · rintro ⟨p, hp, q, hq, hpq⟩
    have hb_ne : b.Nonempty := ⟨q, hq⟩
    rw [ite_eq_left hb_ne]
    refine WithTop.coe_le_coe.mpr ?_
    have hinf_le : sInf Tb ≤ p.2.2 := csInf_le hTb_bdd.1 ⟨q, hq, hpq.symm⟩
    have hle_sup : p.2.2 ≤ sSup Ta := le_csSup hTa_bdd.2 ⟨p, hp, rfl⟩
    simp only [Prod.Lex.le_iff, ofLex_toLex]
    rcases lt_or_eq_of_le (hinf_le.trans hle_sup) with hlt | heq
    · exact Or.inl hlt
    · right
      have h1 : sInf Tb = p.2.2 := le_antisymm hinf_le (by linarith)
      have h2 : sSup Ta = p.2.2 := le_antisymm (by linarith) hle_sup
      have hmemB : sInf Tb ∈ Tb := h1 ▸ ⟨q, hq, hpq.symm⟩
      have hmemA : sSup Ta ∈ Ta := h2 ▸ ⟨p, hp, rfl⟩
      refine ⟨heq, ?_⟩
      change (if sInf Tb ∈ Tb then (1 : Fin 3) else 2) ≤ (if sSup Ta ∈ Ta then 1 else 0)
      rw [ite_eq_left hmemB, ite_eq_left hmemA]
  · intro hle
    by_cases hb_ne : b.Nonempty
    · rw [ite_eq_left hb_ne] at hle
      have hlex : toLex (sInf Tb, if sInf Tb ∈ Tb then (1 : Fin 3) else 2) ≤
          toLex (sSup Ta, if sSup Ta ∈ Ta then (1 : Fin 3) else 0) :=
        WithTop.coe_le_coe.mp hle
      simp only [Prod.Lex.le_iff, ofLex_toLex] at hlex
      rcases hlex with hlt | ⟨heq, htag⟩
      · have hTb_ne : Tb.Nonempty := let ⟨q, hq⟩ := hb_ne; ⟨q.2.2, q, hq, rfl⟩
        obtain ⟨x₁, hx₁, hx1_gt⟩ := (lt_csSup_iff hTa_bdd.2 hTa_ne).mp hlt
        obtain ⟨x₂, hx₂, hx2_lt⟩ := (csInf_lt_iff hTb_bdd.1 hTb_ne).mp hx1_gt
        rcases le_total ta x₂ with htax2 | hx2ta
        · have hx2_inA : x₂ ∈ Ta :=
            (tProj_ordConnected ha_conn).out hta hx₁ ⟨htax2, hx2_lt.le⟩
          obtain ⟨p, hp, hpt⟩ := hx2_inA
          obtain ⟨q, hq, hqt⟩ := hx₂
          exact ⟨p, hp, q, hq, hpt.trans hqt.symm⟩
        · have hta_inB : ta ∈ Tb :=
            (tProj_ordConnected hb_conn).out hx₂ (htb hb_ne) ⟨hx2ta, htab.le⟩
          obtain ⟨p, hp, hpt⟩ := hta
          obtain ⟨q, hq, hqt⟩ := hta_inB
          exact ⟨p, hp, q, hq, hpt.trans hqt.symm⟩
      · have hmemB : sInf Tb ∈ Tb := by
          by_contra hnot; rw [ite_eq_right hnot] at htag
          split_ifs at htag <;> omega
        have hmemA : sSup Ta ∈ Ta := by
          by_contra hnot; rw [ite_eq_left hmemB, ite_eq_right hnot] at htag; omega
        obtain ⟨p, hp, hpt⟩ := hmemA
        obtain ⟨q, hq, hqt⟩ := hmemB
        exact ⟨p, hp, q, hq, by dsimp only at hpt hqt; linarith⟩
    · rw [ite_eq_right hb_ne] at hle
      exact absurd hle (not_le.mpr (WithTop.coe_lt_top _))

/-- Exact backward `t`-overlap criterion (`k₂ < k₁`): for bounded preconnected sets `a, b` with
anchor timestamps `t_b < t_a`, `a` and `b` share a `t`-coordinate iff
`obsNegTHi b ≤ obsNegTLo a`. -/
theorem tOverlap_iff_obsNegTHi_le_obsNegTLo {T : ℕ} {a b : Set (ℝ × ℝ × ℝ)}
    (ha_conn : IsPreconnected a) (hb_conn : IsPreconnected b)
    (ha_bdd : ∀ p ∈ a, p.2.2 ∈ Set.Icc (0 : ℝ) T) (hb_bdd : ∀ q ∈ b, q.2.2 ∈ Set.Icc (0 : ℝ) T)
    {ta tb : ℝ} (hta : ta ∈ (fun p : ℝ × ℝ × ℝ => p.2.2) '' a)
    (htb : b.Nonempty → tb ∈ (fun p : ℝ × ℝ × ℝ => p.2.2) '' b) (htba : tb < ta) :
    (∃ p ∈ a, ∃ q ∈ b, p.2.2 = q.2.2) ↔ obsNegTHi b ≤ obsNegTLo a := by
  classical
  set Ta := (fun p : ℝ × ℝ × ℝ => p.2.2) '' a
  set Tb := (fun p : ℝ × ℝ × ℝ => p.2.2) '' b
  have ha_ne : a.Nonempty := let ⟨p, hp, _⟩ := hta; ⟨p, hp⟩
  have hTa_ne : Ta.Nonempty := ⟨ta, hta⟩
  have hTa_bdd := tProj_bdd ha_bdd
  have hTb_bdd := tProj_bdd hb_bdd
  unfold obsNegTHi obsNegTLo
  rw [ite_eq_left ha_ne]
  constructor
  · rintro ⟨p, hp, q, hq, hpq⟩
    have hb_ne : b.Nonempty := ⟨q, hq⟩
    rw [ite_eq_left hb_ne]
    refine WithTop.coe_le_coe.mpr ?_
    have hinf_le : sInf Ta ≤ p.2.2 := csInf_le hTa_bdd.1 ⟨p, hp, rfl⟩
    have hle_sup : p.2.2 ≤ sSup Tb := le_csSup hTb_bdd.2 ⟨q, hq, hpq.symm⟩
    simp only [Prod.Lex.le_iff, ofLex_toLex]
    rcases lt_or_eq_of_le (hinf_le.trans hle_sup) with hlt | heq
    · exact Or.inl (by linarith)
    · right
      have h1 : sInf Ta = p.2.2 := le_antisymm hinf_le (by linarith)
      have h2 : sSup Tb = p.2.2 := le_antisymm (by linarith) hle_sup
      have hmemB : sSup Tb ∈ Tb := h2 ▸ ⟨q, hq, hpq.symm⟩
      have hmemA : sInf Ta ∈ Ta := h1 ▸ ⟨p, hp, rfl⟩
      refine ⟨by linarith, ?_⟩
      change (if sSup Tb ∈ Tb then (1 : Fin 3) else 2) ≤ (if sInf Ta ∈ Ta then 1 else 0)
      rw [ite_eq_left hmemB, ite_eq_left hmemA]
  · intro hle
    by_cases hb_ne : b.Nonempty
    · rw [ite_eq_left hb_ne] at hle
      have hlex : toLex (-sSup Tb, if sSup Tb ∈ Tb then (1 : Fin 3) else 2) ≤
          toLex (-sInf Ta, if sInf Ta ∈ Ta then (1 : Fin 3) else 0) :=
        WithTop.coe_le_coe.mp hle
      simp only [Prod.Lex.le_iff, ofLex_toLex] at hlex
      rcases hlex with hlt | ⟨heq, htag⟩
      · have hlt' : sInf Ta < sSup Tb := by linarith
        have hTb_ne : Tb.Nonempty := let ⟨q, hq⟩ := hb_ne; ⟨q.2.2, q, hq, rfl⟩
        obtain ⟨x₁, hx₁, hx1_gt⟩ := (lt_csSup_iff hTb_bdd.2 hTb_ne).mp hlt'
        obtain ⟨x₂, hx₂, hx2_lt⟩ := (csInf_lt_iff hTa_bdd.1 hTa_ne).mp hx1_gt
        rcases le_total tb x₂ with htbx2 | hx2tb
        · have hx2_inB : x₂ ∈ Tb :=
            (tProj_ordConnected hb_conn).out (htb hb_ne) hx₁ ⟨htbx2, hx2_lt.le⟩
          obtain ⟨p, hp, hpt⟩ := hx₂
          obtain ⟨q, hq, hqt⟩ := hx2_inB
          exact ⟨p, hp, q, hq, hpt.trans hqt.symm⟩
        · have htb_inA : tb ∈ Ta :=
            (tProj_ordConnected ha_conn).out hx₂ hta ⟨hx2tb, htba.le⟩
          obtain ⟨p, hp, hpt⟩ := htb_inA
          obtain ⟨q, hq, hqt⟩ := htb hb_ne
          exact ⟨p, hp, q, hq, hpt.trans hqt.symm⟩
      · have heq' : sInf Ta = sSup Tb := by linarith
        have hmemB : sSup Tb ∈ Tb := by
          by_contra hnot; rw [ite_eq_right hnot] at htag
          split_ifs at htag <;> omega
        have hmemA : sInf Ta ∈ Ta := by
          by_contra hnot; rw [ite_eq_left hmemB, ite_eq_right hnot] at htag; omega
        obtain ⟨p, hp, hpt⟩ := hmemA
        obtain ⟨q, hq, hqt⟩ := hmemB
        exact ⟨p, hp, q, hq, by dsimp only at hpt hqt; linarith⟩
    · rw [ite_eq_right hb_ne] at hle
      exact absurd hle (not_le.mpr (WithTop.coe_lt_top _))

end TIntervalEncoding

/-! ## Obstacle Graph Vertices `ObsNode P Q T` -/

/-- Vertex type of the Section 4.4 obstacle graph: boundary nodes `d`, `u` plus all
`(P + 1)(Q + 1)(T + 1)` grid nodes (including dummy obstacles). -/
inductive ObsNode (P Q T : ℕ) where
  | nodeD : ObsNode P Q T
  | nodeU : ObsNode P Q T
  | grid (i : Fin (P + 1)) (j : Fin (Q + 1)) (k : Fin (T + 1)) : ObsNode P Q T
  deriving DecidableEq

/-- Equivalence identifying `ObsNode P Q T` with
`Unit ⊕ Unit ⊕ (Fin (P + 1) × Fin (Q + 1) × Fin (T + 1))`. -/
def ObsNode.equiv (P Q T : ℕ) :
    ObsNode P Q T ≃ Unit ⊕ Unit ⊕ (Fin (P + 1) × Fin (Q + 1) × Fin (T + 1)) where
  toFun
    | .nodeD => Sum.inl ()
    | .nodeU => Sum.inr (Sum.inl ())
    | .grid i j k => Sum.inr (Sum.inr (i, j, k))
  invFun
    | Sum.inl () => .nodeD
    | Sum.inr (Sum.inl ()) => .nodeU
    | Sum.inr (Sum.inr (i, j, k)) => .grid i j k
  left_inv
    | .nodeD => rfl
    | .nodeU => rfl
    | .grid _ _ _ => rfl
  right_inv
    | Sum.inl () => rfl
    | Sum.inr (Sum.inl ()) => rfl
    | Sum.inr (Sum.inr (_, _, _)) => rfl

noncomputable instance ObsNode.instFintype (P Q T : ℕ) : Fintype (ObsNode P Q T) :=
  Fintype.ofEquiv _ (ObsNode.equiv P Q T).symm

theorem ObsNode.card (P Q T : ℕ) :
    Fintype.card (ObsNode P Q T) = 2 + (P + 1) * (Q + 1) * (T + 1) := by
  have h := Fintype.card_congr (ObsNode.equiv P Q T)
  simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_prod, Fintype.card_fin] at h
  rw [h]; ring

theorem ObsNode.sum_eq {P Q T : ℕ} (f : ObsNode P Q T → ℕ) :
    ∑ v : ObsNode P Q T, f v =
      f .nodeD + f .nodeU +
        ∑ p : Fin (P + 1) × Fin (Q + 1) × Fin (T + 1), f (.grid p.1 p.2.1 p.2.2) := by
  have h := Fintype.sum_equiv (ObsNode.equiv P Q T) f
    (fun s => f ((ObsNode.equiv P Q T).symm s)) (fun v => by simp)
  rw [h]
  simp only [Fintype.sum_sum_type, Fintype.sum_unique, ObsNode.equiv, Equiv.coe_fn_symm_mk]
  exact (add_assoc _ _ _).symm

section ObsNodeSet

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- Obstacle set associated with a vertex of `ObsNode P Q T`. -/
noncomputable def ObsNode.toSet {P Q T : ℕ} (A : QuadMesh P T E) (B : QuadMesh Q T E) (ε : ℝ) :
    ObsNode P Q T → Set (ℝ × ℝ × ℝ)
  | .nodeD => obsD P Q
  | .nodeU => obsU P Q
  | .grid i j k => gridObstacle A B ε i j k

@[simp] theorem ObsNode.toSet_nodeD {P Q T : ℕ} (A : QuadMesh P T E) (B : QuadMesh Q T E)
    (ε : ℝ) : (ObsNode.nodeD : ObsNode P Q T).toSet A B ε = obsD P Q := by rfl

@[simp] theorem ObsNode.toSet_nodeU {P Q T : ℕ} (A : QuadMesh P T E) (B : QuadMesh Q T E)
    (ε : ℝ) : (ObsNode.nodeU : ObsNode P Q T).toSet A B ε = obsU P Q := by rfl

@[simp] theorem ObsNode.toSet_grid {P Q T : ℕ} (A : QuadMesh P T E) (B : QuadMesh Q T E)
    (ε : ℝ) (i : Fin (P + 1)) (j : Fin (Q + 1)) (k : Fin (T + 1)) :
    (ObsNode.grid i j k).toSet A B ε = gridObstacle A B ε i j k := by rfl

theorem ObsNode.toSet_mem_all {P Q T : ℕ} (A : QuadMesh P T E) (B : QuadMesh Q T E) (ε : ℝ)
    (v : ObsNode P Q T) : v.toSet A B ε ∈ (gridObstacleCover A B ε).all := by
  rw [(gridObstacleCover A B ε).mem_all_iff, gridObstacleCover_inner_eq]
  cases v with
  | nodeD => exact Or.inr (Or.inl rfl)
  | nodeU => exact Or.inl rfl
  | grid i j k => exact Or.inr (Or.inr ⟨(i, j, k), rfl⟩)

theorem ObsNode.eq_nodeU_of_toSet_eq_obsU {P Q T : ℕ} (A : QuadMesh P T E) (B : QuadMesh Q T E)
    (ε : ℝ) {v : ObsNode P Q T} (hv : v.toSet A B ε = obsU P Q) : v = .nodeU := by
  cases v with
  | nodeU => rfl
  | nodeD => exact absurd hv (obsD_ne_obsU P Q)
  | grid i j k =>
    exfalso
    have hmem : ((-1 : ℝ), (1 : ℝ), (0 : ℝ)) ∈ obsU P Q :=
      mem_obsU_iff.mpr (Or.inl ⟨by norm_num, by norm_num⟩)
    rw [ObsNode.toSet_grid] at hv
    rw [← hv] at hmem
    have hnb := mem_gridObstacleNbhd_iff.mp (gridObstacle_subset_nbhd A B ε i j k hmem).1
    linarith [hnb.1.1.1]

/-- Whether a vertex represents a non-dummy (nonempty) obstacle. -/
def ObsNode.isNonDummy {P Q T : ℕ} (A : QuadMesh P T E) (B : QuadMesh Q T E) (ε : ℝ) :
    ObsNode P Q T → Prop
  | .nodeD => True
  | .nodeU => True
  | .grid i j k => ((i : ℝ), (j : ℝ), (k : ℝ)) ∉ freeSpace3D A B ε

@[simp] theorem ObsNode.isNonDummy_nodeD {P Q T : ℕ} (A : QuadMesh P T E) (B : QuadMesh Q T E)
    (ε : ℝ) : (ObsNode.nodeD : ObsNode P Q T).isNonDummy A B ε := by trivial

@[simp] theorem ObsNode.isNonDummy_nodeU {P Q T : ℕ} (A : QuadMesh P T E) (B : QuadMesh Q T E)
    (ε : ℝ) : (ObsNode.nodeU : ObsNode P Q T).isNonDummy A B ε := by trivial

@[simp] theorem ObsNode.isNonDummy_grid {P Q T : ℕ} (A : QuadMesh P T E) (B : QuadMesh Q T E)
    (ε : ℝ) (i : Fin (P + 1)) (j : Fin (Q + 1)) (k : Fin (T + 1)) :
    (ObsNode.grid i j k).isNonDummy A B ε ↔
      ((i : ℝ), (j : ℝ), (k : ℝ)) ∉ freeSpace3D A B ε := by rfl

theorem ObsNode.isNonDummy_iff_nonempty {P Q T : ℕ} (A : QuadMesh P T E) (B : QuadMesh Q T E)
    (ε : ℝ) (v : ObsNode P Q T) :
    v.isNonDummy A B ε ↔ (v.toSet A B ε).Nonempty := by
  cases v with
  | nodeD => exact ⟨fun _ => obsD_nonempty P Q, fun _ => trivial⟩
  | nodeU => exact ⟨fun _ => obsU_nonempty P Q, fun _ => trivial⟩
  | grid i j k => exact (gridObstacle_nonempty_iff A B ε i j k).symm

end ObsNodeSet

end Papers.arxiv_1507_03819
