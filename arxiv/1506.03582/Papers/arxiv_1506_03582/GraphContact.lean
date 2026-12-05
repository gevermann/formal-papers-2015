module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xifeng Su, Rafael de la Llave, "A
   continuous family of equilibria in ferromagnetic media are ground states", arXiv:1506.03582
   (v1), https://arxiv.org/abs/1506.03582. Original paper copyright (c) 2015 the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Papers.arxiv_1506_03582.Defs
import Mathlib.Combinatorics.SimpleGraph.Walk.Decomp
import Mathlib.Combinatorics.SimpleGraph.Walk.Maps

/-!
# Ferromagnetic Graph Geometry and Contact Comparison Principles

This module formalizes the ferromagnetic interaction graph, graph-distance neighborhoods,
connected hulls of finite sets, the integral representation of Euler–Lagrange differences, and
the single-site and connected-set contact comparison principles of Xifeng Su and Rafael de la
Llave (`arXiv:1506.03582v1`, Sections 2.1.3 and 2.5) under standard Lean axioms.

Given an interaction potential `H` and reference family `u : ℝ → Λ → ℝ`, two distinct sites
`p, q : Λ` are joined by an edge in `ferromagneticGraph H u` when they are ferromagnetically
linked. Under `IsFerromagnetic` and `IsFerromagneticTransitive`, this graph is preconnected
(and connected when `Λ` is nonempty), every finite nonempty subset `B` admits a finite connected
hull `connectedHull hFerro hTrans B` containing `B`, and on an infinite site space `Λ` the
distance-`≤ 1` neighborhood of any finite nonempty subset `S` contains a site outside `S`.

In the second half of the module we establish the fundamental-theorem-of-calculus expansion of
`eulerLagrangeOp H iStar (uStar + η) - eulerLagrangeOp H iStar uStar`, prove summability of the
site-grouped Hessian integrals under `HasUniformSegmentTailDecay` and `HasFiniteMetricBalls`,
and deduce the obstacle contact comparison step, the single-site and connected-set contact
vanishing theorems, and the strict comparison dichotomy for ordered equilibria.

## Main declarations

* `Papers.arxiv_1506_03582.ferromagneticGraph`: undirected `SimpleGraph Λ` of ferromagnetically
  linked sites, together with `ferromagneticGraph_preconnected` and `ferromagneticGraph_connected`.
* `Papers.arxiv_1506_03582.distToSet`: graph distance `d(i, S)` from a site `i` to a set `S`.
* `Papers.arxiv_1506_03582.IsGraphConnectedSet`: connectedness of the induced subgraph on `S`.
* `Papers.arxiv_1506_03582.connectedHull`: finite connected hull `Con(B)` of a finite set `B`,
  with `subset_connectedHull` and `isGraphConnectedSet_connectedHull`.
* `Papers.arxiv_1506_03582.exists_notMem_distToSet_le_one`: boundary-expansion property on an
  infinite site space `Λ` (Proposition 7).
* `Papers.arxiv_1506_03582.eulerLagrangeOp_add_sub_eq_tsum` /
  `eulerLagrangeOp_add_sub_eq_diag_add_offDiag`: cluster-sum and site-grouped integral formulas
  for differences of Euler–Lagrange operators (Eq. (21)).
* `Papers.arxiv_1506_03582.eq_of_adj_of_le_of_eulerLagrange_le` /
  `contact_eq_zero_of_dist_eq_one`: single-step inequality and equality contact propagation to
  graph neighbors (Proposition 11).
* `Papers.arxiv_1506_03582.eq_on_distToSet_le_one_of_contact_obstacle` /
  `contact2_eq_zero_of_distToSet_le_one`: contact propagation across a connected set `S` and its
  distance-`≤ 1` neighborhood (Proposition 12), plus `eq_or_forall_lt_of_le_equilibria`.

## Source correspondence

* `paper5.tex`, lines 442–540 (Eqs. (8)–(11), Proposition 7).
* `paper5.tex`, lines 723–805 (Eq. (21), Proposition 11, Proposition 12).

## Formalization notes

In `paper5.tex`, the printed statements of Proposition 11 (lines 742–752) and Proposition 12
(lines 765–782) omit the contact assumption `η iStar = 0` (respectively `∃ iStar ∈ S, η iStar = 0`),
which is explicitly used in the first sentence of the proof (line 755); Proposition 7
(lines 527–540) also omits explicit `[Infinite Λ]` and `S.Nonempty` guards. These hypotheses are
stated explicitly here; see `README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_1506_03582

open Filter Topology Set MeasureTheory SimpleGraph

/-! ### Ferromagnetic graph and transitivity connectivity -/

section FerromagneticGraph

variable {Λ : Type*}

/-- The undirected ferromagnetic interaction graph on `Λ` associated with interaction `H` and
reference family `u : ℝ → Λ → ℝ`. Two sites `p, q` are adjacent when `AreLinkedSites H u p q`
and `AreLinkedSites H u q p` both hold; under `IsFerromagnetic H`, symmetry of mixed second
partial derivatives makes this equivalent to `AreLinkedSites H u p q`. -/
def ferromagneticGraph (H : InteractionPotential Λ) (u : ℝ → Λ → ℝ) : SimpleGraph Λ where
  Adj p q := AreLinkedSites H u p q ∧ AreLinkedSites H u q p
  symm := ⟨fun _ _ h ↦ ⟨h.2, h.1⟩⟩
  loopless := ⟨fun _ h ↦ (areLinkedSites_iff.mp h.1).1 rfl⟩

/-- Unfolding characterization of adjacency in `ferromagneticGraph H u`. -/
theorem ferromagneticGraph_adj_def (H : InteractionPotential Λ) (u : ℝ → Λ → ℝ) (p q : Λ) :
    (ferromagneticGraph H u).Adj p q ↔ AreLinkedSites H u p q ∧ AreLinkedSites H u q p := by
  rfl

/-- Under `IsFerromagnetic H`, adjacency in `ferromagneticGraph H u` is equivalent to
`AreLinkedSites H u p q`. -/
@[simp]
theorem ferromagneticGraph_adj_iff {H : InteractionPotential Λ} {u : ℝ → Λ → ℝ}
    (hFerro : IsFerromagnetic H) {p q : Λ} :
    (ferromagneticGraph H u).Adj p q ↔ AreLinkedSites H u p q :=
  ⟨fun h ↦ h.1, fun h ↦ ⟨h, h.symm hFerro⟩⟩

private def walkOfChain {G : SimpleGraph Λ} :
    ∀ (k : ℕ) (chain : Fin (k + 1) → Λ),
      (∀ m : Fin k, G.Adj (chain m.castSucc) (chain m.succ)) →
      G.Walk (chain 0) (chain (Fin.last k))
  | 0, _, _ => SimpleGraph.Walk.nil
  | k + 1, chain, h =>
    have h0 : G.Adj (chain 0) (chain (Fin.succ 0)) := h 0
    have htail : ∀ m : Fin k, G.Adj (chain m.succ.castSucc) (chain m.succ.succ) :=
      fun m ↦ h m.succ
    let wTail : G.Walk (chain (Fin.succ 0)) (chain (Fin.last k).succ) :=
      walkOfChain k (fun i ↦ chain i.succ) (fun m ↦ by
        simpa only [Fin.succ_castSucc] using htail m)
    (SimpleGraph.Walk.cons h0 wTail).copy rfl (congrArg chain (Fin.succ_last k))

/-- Under `IsFerromagnetic H` and `IsFerromagneticTransitive H u`, every pair of sites in `Λ` is
joined by a walk in `ferromagneticGraph H u`. -/
theorem ferromagneticGraph_preconnected {H : InteractionPotential Λ} {u : ℝ → Λ → ℝ}
    (hFerro : IsFerromagnetic H) (hTrans : IsFerromagneticTransitive H u) :
    (ferromagneticGraph H u).Preconnected := by
  intro p q
  rw [isFerromagneticTransitive_iff] at hTrans
  obtain ⟨k, _, chain, Bs, hp, hq, hchain⟩ := hTrans p q
  have hadj : ∀ m : Fin k, (ferromagneticGraph H u).Adj (chain m.castSucc) (chain m.succ) := by
    intro m
    rw [ferromagneticGraph_adj_iff hFerro, areLinkedSites_iff]
    obtain ⟨hne, hm1, hm2, hneg⟩ := hchain m
    exact ⟨hne, Bs m, hm1, hm2, hneg⟩
  exact ⟨(walkOfChain k chain hadj).copy hp hq⟩

/-- On a nonempty site space `Λ`, `ferromagneticGraph H u` is connected whenever `H` is
ferromagnetic and ferromagnetically transitive with respect to `u`. -/
theorem ferromagneticGraph_connected [Nonempty Λ] {H : InteractionPotential Λ} {u : ℝ → Λ → ℝ}
    (hFerro : IsFerromagnetic H) (hTrans : IsFerromagneticTransitive H u) :
    (ferromagneticGraph H u).Connected :=
  ⟨ferromagneticGraph_preconnected hFerro hTrans⟩

/-- Under `IsFerromagnetic H` and `IsFerromagneticTransitive H u`, the graph distance between two
sites vanishes if and only if the sites coincide. -/
theorem ferromagneticGraph_dist_eq_zero_iff {H : InteractionPotential Λ} {u : ℝ → Λ → ℝ}
    (hFerro : IsFerromagnetic H) (hTrans : IsFerromagneticTransitive H u) {i j : Λ} :
    (ferromagneticGraph H u).dist i j = 0 ↔ i = j :=
  (ferromagneticGraph_preconnected hFerro hTrans i j).dist_eq_zero_iff

/-- Two sites have unit distance in `ferromagneticGraph H u` if and only if they are adjacent. -/
theorem ferromagneticGraph_dist_eq_one_iff {H : InteractionPotential Λ} {u : ℝ → Λ → ℝ}
    {i j : Λ} :
    (ferromagneticGraph H u).dist i j = 1 ↔ (ferromagneticGraph H u).Adj i j :=
  SimpleGraph.dist_eq_one_iff_adj

/-- Under `IsFerromagnetic H`, two sites have unit distance in `ferromagneticGraph H u` if and
only if they are ferromagnetically linked. -/
theorem ferromagneticGraph_dist_eq_one_iff_areLinkedSites {H : InteractionPotential Λ}
    {u : ℝ → Λ → ℝ} (hFerro : IsFerromagnetic H) {i j : Λ} :
    (ferromagneticGraph H u).dist i j = 1 ↔ AreLinkedSites H u i j := by
  rw [SimpleGraph.dist_eq_one_iff_adj, ferromagneticGraph_adj_iff hFerro]

/-! ### Graph distance to a set, induced connectedness, and connected hull -/

/-- Graph distance `d(i, S) = inf { d(i, j) | j ∈ S }` from a vertex `i` to a subset `S`. -/
noncomputable def distToSet (G : SimpleGraph Λ) (S : Set Λ) (i : Λ) : ℕ :=
  sInf ((G.dist i) '' S)

/-- Unfolding formula for `distToSet`. -/
theorem distToSet_def (G : SimpleGraph Λ) (S : Set Λ) (i : Λ) :
    distToSet G S i = sInf ((G.dist i) '' S) := by
  rfl

/-- For any member `j ∈ S`, `distToSet G S i` is bounded above by `G.dist i j`. -/
theorem distToSet_le_dist_of_mem (G : SimpleGraph Λ) {S : Set Λ} {j : Λ} (hj : j ∈ S) (i : Λ) :
    distToSet G S i ≤ G.dist i j := by
  rw [distToSet_def]
  exact Nat.sInf_le ⟨j, hj, rfl⟩

/-- Any vertex `i ∈ S` has zero graph distance to `S`. -/
theorem distToSet_eq_zero_of_mem (G : SimpleGraph Λ) {S : Set Λ} {i : Λ} (hi : i ∈ S) :
    distToSet G S i = 0 :=
  Nat.eq_zero_of_le_zero ((distToSet_le_dist_of_mem G hi i).trans (by simp))

/-- Because `G.dist` is `ℕ`-valued, the infimum defining `distToSet G S i` is attained at some
vertex `j ∈ S` whenever `S` is nonempty. -/
theorem exists_mem_dist_eq_distToSet (G : SimpleGraph Λ) {S : Set Λ} (hS : S.Nonempty) (i : Λ) :
    ∃ j ∈ S, G.dist i j = distToSet G S i := by
  rw [distToSet_def]
  have himg : ((G.dist i) '' S).Nonempty := hS.image (G.dist i)
  exact (Set.mem_image _ _ _).mp (Nat.sInf_mem himg)

/-- In a preconnected graph `G`, the distance from `i` to a nonempty set `S` is zero if and only
if `i ∈ S`. -/
theorem distToSet_eq_zero_iff {G : SimpleGraph Λ} (hPre : G.Preconnected) {S : Set Λ}
    (hS : S.Nonempty) {i : Λ} :
    distToSet G S i = 0 ↔ i ∈ S := by
  constructor
  · intro h0
    obtain ⟨j, hjS, hdist⟩ := exists_mem_dist_eq_distToSet G hS i
    have hij : i = j := (hPre i j).dist_eq_zero_iff.mp (hdist.trans h0)
    exact hij ▸ hjS
  · exact distToSet_eq_zero_of_mem G

/-- For a nonempty subset `S`, `distToSet G S i ≤ 1` holds if and only if `G.dist i j ≤ 1` for
some `j ∈ S`. -/
theorem distToSet_le_one_iff (G : SimpleGraph Λ) {S : Set Λ} (hS : S.Nonempty) {i : Λ} :
    distToSet G S i ≤ 1 ↔ ∃ j ∈ S, G.dist i j ≤ 1 := by
  constructor
  · intro hle
    obtain ⟨j, hjS, hdist⟩ := exists_mem_dist_eq_distToSet G hS i
    exact ⟨j, hjS, hdist.le.trans hle⟩
  · rintro ⟨j, hjS, hle⟩
    exact (distToSet_le_dist_of_mem G hjS i).trans hle

/-- In a preconnected graph `G`, a vertex `i` lies at distance at most `1` from a nonempty set `S`
if and only if `i ∈ S` or `i` is adjacent to some vertex `j ∈ S`. -/
theorem distToSet_le_one_iff_mem_or_adj {G : SimpleGraph Λ} (hPre : G.Preconnected) {S : Set Λ}
    (hS : S.Nonempty) {i : Λ} :
    distToSet G S i ≤ 1 ↔ i ∈ S ∨ ∃ j ∈ S, G.Adj i j := by
  rw [distToSet_le_one_iff G hS]
  constructor
  · rintro ⟨j, hjS, hle⟩
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h0 | h1
    · left
      have hij : i = j := (hPre i j).dist_eq_zero_iff.mp h0
      exact hij ▸ hjS
    · right
      exact ⟨j, hjS, SimpleGraph.dist_eq_one_iff_adj.mp h1⟩
  · rintro (hi | ⟨j, hjS, hadj⟩)
    · exact ⟨i, hi, by simp⟩
    · exact ⟨j, hjS, (SimpleGraph.dist_eq_one_iff_adj.mpr hadj).le⟩

/-- A subset `S : Set Λ` is graph-connected in `G` when the induced subgraph `G.induce S` is
connected (in particular, `S` is nonempty and any two vertices of `S` are joined by a walk whose
vertices all lie in `S`). -/
def IsGraphConnectedSet (G : SimpleGraph Λ) (S : Set Λ) : Prop :=
  (G.induce S).Connected

@[simp]
theorem isGraphConnectedSet_iff {G : SimpleGraph Λ} {S : Set Λ} :
    IsGraphConnectedSet G S ↔ (G.induce S).Connected := by
  rfl

/-- Every graph-connected subset `S` is nonempty. -/
theorem IsGraphConnectedSet.nonempty {G : SimpleGraph Λ} {S : Set Λ}
    (h : IsGraphConnectedSet G S) : S.Nonempty := by
  rw [isGraphConnectedSet_iff] at h
  obtain ⟨⟨x, hx⟩⟩ := h.nonempty
  exact ⟨x, hx⟩

/-- The finite connected hull `Con(B)` of a finite subset `B : Finset Λ` in
`ferromagneticGraph H u`, constructed as the union over all pairs `i, j ∈ B` of the support
vertices of a chosen walk joining `i` to `j`. -/
noncomputable def connectedHull {H : InteractionPotential Λ} {u : ℝ → Λ → ℝ}
    (hFerro : IsFerromagnetic H) (hTrans : IsFerromagneticTransitive H u)
    (B : Finset Λ) : Finset Λ := by
  classical
  exact B.biUnion fun i ↦ B.biUnion fun j ↦
    ((ferromagneticGraph_preconnected hFerro hTrans i j).some).support.toFinset

/-- Characterization of membership in `connectedHull hFerro hTrans B` in terms of the chosen
connecting walks between pairs of vertices in `B`. -/
theorem mem_connectedHull_iff {H : InteractionPotential Λ} {u : ℝ → Λ → ℝ}
    (hFerro : IsFerromagnetic H) (hTrans : IsFerromagneticTransitive H u)
    {B : Finset Λ} {x : Λ} :
    x ∈ connectedHull hFerro hTrans B ↔
      ∃ i ∈ B, ∃ j ∈ B,
        x ∈ ((ferromagneticGraph_preconnected hFerro hTrans i j).some).support := by
  classical
  simp [connectedHull]

/-- Every finite set `B` is contained in its connected hull `connectedHull hFerro hTrans B`. -/
theorem subset_connectedHull {H : InteractionPotential Λ} {u : ℝ → Λ → ℝ}
    (hFerro : IsFerromagnetic H) (hTrans : IsFerromagneticTransitive H u) (B : Finset Λ) :
    B ⊆ connectedHull hFerro hTrans B := by
  intro i hi
  rw [mem_connectedHull_iff]
  exact ⟨i, hi, i, hi, SimpleGraph.Walk.start_mem_support _⟩

/-- The connected hull of a nonempty finite set `B` is nonempty. -/
theorem connectedHull_nonempty {H : InteractionPotential Λ} {u : ℝ → Λ → ℝ}
    (hFerro : IsFerromagnetic H) (hTrans : IsFerromagneticTransitive H u) {B : Finset Λ}
    (hB : B.Nonempty) :
    (connectedHull hFerro hTrans B).Nonempty :=
  hB.mono (subset_connectedHull hFerro hTrans B)

/-- The connected hull `connectedHull hFerro hTrans B` of any nonempty finite set `B` is
graph-connected in `ferromagneticGraph H u`: any `a` on `γ_{i, j}` and `b` on `γ_{i', j'}` are
joined inside `connectedHull` by following `γ_{i, j}` from `a` to `j`, then `γ_{j, i'}`, and
finally `γ_{i', j'}` from `i'` to `b`. -/
theorem isGraphConnectedSet_connectedHull {H : InteractionPotential Λ} {u : ℝ → Λ → ℝ}
    (hFerro : IsFerromagnetic H) (hTrans : IsFerromagneticTransitive H u) {B : Finset Λ}
    (hB : B.Nonempty) :
    IsGraphConnectedSet (ferromagneticGraph H u) (connectedHull hFerro hTrans B : Set Λ) := by
  classical
  rw [isGraphConnectedSet_iff]
  let S : Set Λ := (connectedHull hFerro hTrans B : Set Λ)
  have hS_ne : Nonempty S := by
    obtain ⟨x, hx⟩ := connectedHull_nonempty hFerro hTrans hB
    exact ⟨⟨x, hx⟩⟩
  refine @SimpleGraph.Connected.mk _ _ ?_ hS_ne
  intro ⟨a, ha⟩ ⟨b, hb⟩
  have ha' : a ∈ connectedHull hFerro hTrans B := ha
  have hb' : b ∈ connectedHull hFerro hTrans B := hb
  rw [mem_connectedHull_iff] at ha' hb'
  obtain ⟨i, hiB, j, hjB, ha_mem⟩ := ha'
  obtain ⟨i', hi'B, j', hj'B, hb_mem⟩ := hb'
  let γ := fun p q : Λ ↦ (ferromagneticGraph_preconnected hFerro hTrans p q).some
  let w₁ : (ferromagneticGraph H u).Walk a j := (γ i j).dropUntil a ha_mem
  let w₂ : (ferromagneticGraph H u).Walk j i' := γ j i'
  let w₃ : (ferromagneticGraph H u).Walk i' b := (γ i' j').takeUntil b hb_mem
  let w : (ferromagneticGraph H u).Walk a b := (w₁.append w₂).append w₃
  have hw₁ : ∀ x ∈ w₁.support, x ∈ S := by
    intro x hx
    have hx_sub : x ∈ (γ i j).support :=
      ((γ i j).isSubwalk_dropUntil ha_mem).support_subset hx
    exact Finset.mem_coe.mpr ((mem_connectedHull_iff hFerro hTrans).mpr ⟨i, hiB, j, hjB, hx_sub⟩)
  have hw₂ : ∀ x ∈ w₂.support, x ∈ S := fun x hx ↦
    Finset.mem_coe.mpr ((mem_connectedHull_iff hFerro hTrans).mpr ⟨j, hjB, i', hi'B, hx⟩)
  have hw₃ : ∀ x ∈ w₃.support, x ∈ S := by
    intro x hx
    have hx_sub : x ∈ (γ i' j').support :=
      ((γ i' j').isSubwalk_takeUntil hb_mem).support_subset hx
    exact Finset.mem_coe.mpr
      ((mem_connectedHull_iff hFerro hTrans).mpr ⟨i', hi'B, j', hj'B, hx_sub⟩)
  have hw : ∀ x ∈ w.support, x ∈ S := by
    intro x hx
    have hx' : x ∈ (w₁.append w₂).support ∨ x ∈ w₃.support :=
      (SimpleGraph.Walk.mem_support_append_iff _ _).mp hx
    rcases hx' with hx12 | hx3
    · rcases (SimpleGraph.Walk.mem_support_append_iff _ _).mp hx12 with hx1 | hx2
      · exact hw₁ x hx1
      · exact hw₂ x hx2
    · exact hw₃ x hx3
  exact ⟨w.induce S hw⟩

/-! ### Boundary expansion of finite sets on infinite lattices -/

private theorem exists_adj_boundary_of_walk {G : SimpleGraph Λ} {S : Finset Λ} {p q : Λ}
    (w : G.Walk p q) (hp : p ∈ S) (hq : q ∉ S) :
    ∃ i ∉ S, ∃ j ∈ S, G.Adj i j := by
  induction w with
  | nil => exact False.elim (hq hp)
  | @cons u v q hadj w' ih =>
    by_cases hv : v ∈ S
    · exact ih hv hq
    · exact ⟨v, hv, u, hp, hadj.symm⟩

/-- On an infinite site space `Λ`, if `H` is ferromagnetic and ferromagnetically transitive with
respect to `u`, every nonempty finite set `S` has an external neighbor `i ∉ S` adjacent to some
`j ∈ S` in `ferromagneticGraph H u`. -/
theorem exists_notMem_exists_mem_adj [Infinite Λ] {H : InteractionPotential Λ} {u : ℝ → Λ → ℝ}
    (hFerro : IsFerromagnetic H) (hTrans : IsFerromagneticTransitive H u) {S : Finset Λ}
    (hS : S.Nonempty) :
    ∃ i ∉ S, ∃ j ∈ S, (ferromagneticGraph H u).Adj i j := by
  obtain ⟨p, hp⟩ := hS
  obtain ⟨q, hq⟩ := Infinite.exists_notMem_finset S
  obtain ⟨w⟩ := ferromagneticGraph_preconnected hFerro hTrans p q
  exact exists_adj_boundary_of_walk w hp hq

/-- On an infinite site space `Λ`, under `IsFerromagnetic H` and
`IsFerromagneticTransitive H u`, the distance-`≤ 1` neighborhood of any nonempty finite subset
`S : Finset Λ` contains at least one site `i ∉ S`. -/
theorem exists_notMem_distToSet_le_one [Infinite Λ] {H : InteractionPotential Λ} {u : ℝ → Λ → ℝ}
    (hFerro : IsFerromagnetic H) (hTrans : IsFerromagneticTransitive H u) {S : Finset Λ}
    (hS : S.Nonempty) :
    ∃ i : Λ, i ∉ S ∧ distToSet (ferromagneticGraph H u) (S : Set Λ) i ≤ 1 := by
  obtain ⟨i, hiS, j, hjS, hadj⟩ := exists_notMem_exists_mem_adj hFerro hTrans hS
  refine ⟨i, hiS, ?_⟩
  have hdist : (ferromagneticGraph H u).dist i j = 1 :=
    SimpleGraph.dist_eq_one_iff_adj.mpr hadj
  exact (distToSet_le_dist_of_mem (ferromagneticGraph H u) (Finset.mem_coe.mpr hjS) i).trans
    hdist.le

/-- Corollary of `exists_notMem_distToSet_le_one`: for any nonempty finite set `S : Finset Λ` on
an infinite site space `Λ`, there exist `i ∉ S` and `j ∈ S` at graph distance at most `1`. -/
theorem exists_notMem_exists_mem_dist_le_one [Infinite Λ] {H : InteractionPotential Λ}
    {u : ℝ → Λ → ℝ} (hFerro : IsFerromagnetic H) (hTrans : IsFerromagneticTransitive H u)
    {S : Finset Λ} (hS : S.Nonempty) :
    ∃ i ∉ S, ∃ j ∈ S, (ferromagneticGraph H u).dist i j ≤ 1 := by
  obtain ⟨i, hiS, j, hjS, hadj⟩ := exists_notMem_exists_mem_adj hFerro hTrans hS
  exact ⟨i, hiS, j, hjS, (SimpleGraph.dist_eq_one_iff_adj.mpr hadj).le⟩

end FerromagneticGraph

/-! ### Integral representation of Euler–Lagrange differences -/

section IntegralEquation

/-- Cluster-sum fundamental-theorem-of-calculus identity for the difference of Euler–Lagrange
operators `eulerLagrangeOp H iStar (uStar + η) - eulerLagrangeOp H iStar uStar`. -/
theorem eulerLagrangeOp_add_sub_eq_tsum {Λ : Type*} {H : InteractionPotential Λ}
    (hFerro : IsFerromagnetic H) {iStar : Λ} {uStar η : Λ → ℝ}
    (h₁ : SummableEulerLagrange H iStar uStar)
    (h₂ : SummableEulerLagrange H iStar (uStar + η)) :
    eulerLagrangeOp H iStar (uStar + η) - eulerLagrangeOp H iStar uStar =
      ∑' B : Finset Λ,
        ∑ j ∈ B, η j * ∫ t in (0 : ℝ)..1,
          siteSecondPartialDeriv H B iStar j (uStar + t • η) := by
  rw [eulerLagrangeOp_def, eulerLagrangeOp_def]
  rw [summableEulerLagrange_iff] at h₁ h₂
  rw [← h₂.tsum_sub h₁]
  refine tsum_congr fun B ↦ ?_
  exact sitePartialDeriv_add_sub_eq_sum_integral (hFerro.contDiff B) iStar uStar η

private theorem intervalIntegral_finset_sum_zero_one {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ j : ι, Continuous (f j)) :
    (∫ t in (0 : ℝ)..1, ∑ j ∈ s, f j t) = ∑ j ∈ s, ∫ t in (0 : ℝ)..1, f j t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih =>
    have hk_cont : Continuous (f k) := hf k
    have hsum_cont : Continuous (fun t ↦ ∑ j ∈ s, f j t) := by fun_prop
    simp only [Finset.sum_insert hk]
    rw [intervalIntegral.integral_add (hk_cont.intervalIntegrable 0 1)
      (hsum_cont.intervalIntegrable 0 1), ih]

private theorem summable_integral_nonneg_of_uniform_bound {ι : Type*} {f : ι → ℝ → ℝ}
    (hcont : ∀ b : ι, Continuous (f b)) (hnonneg : ∀ (b : ι) (t : ℝ), 0 ≤ f b t) {C : ℝ}
    (hpt : ∀ t ∈ Set.Icc (0 : ℝ) 1, Summable (fun b : ι ↦ f b t) ∧ (∑' b : ι, f b t) ≤ C) :
    Summable fun b : ι ↦ ∫ t in (0 : ℝ)..1, f b t := by
  refine summable_of_sum_le
    (fun b ↦ intervalIntegral.integral_nonneg zero_le_one fun t _ ↦ hnonneg b t)
    (c := C) fun F ↦ ?_
  rw [← intervalIntegral_finset_sum_zero_one F hcont]
  have hsum_cont : Continuous (fun t : ℝ ↦ ∑ b ∈ F, f b t) := by fun_prop
  have hle : ∀ t ∈ Set.Icc (0 : ℝ) 1, (∑ b ∈ F, f b t) ≤ C := by
    intro t ht
    obtain ⟨hsum_t, htsum_le⟩ := hpt t ht
    exact (hsum_t.sum_le_tsum F fun b _ ↦ hnonneg b t).trans htsum_le
  have hmono := intervalIntegral.integral_mono_on zero_le_one
    (hsum_cont.intervalIntegrable 0 1) (intervalIntegrable_const (μ := volume)) hle
  simpa using hmono

/-- Under `HasFiniteMetricBalls Λ`, `IsFerromagnetic H`, and `HasUniformSegmentTailDecay H u η`,
for every site `j ∈ Function.support η` the series of integrated second partial derivatives
`∫ t in 0..1, siteSecondPartialDeriv H B iStar j (u β + t • η)` over all clusters `B : Finset Λ`
is summable. -/
theorem summable_integral_siteSecondPartialDeriv_of_tailDecay {Λ : Type*} [PseudoMetricSpace Λ]
    (hBalls : HasFiniteMetricBalls Λ) {H : InteractionPotential Λ} (hFerro : IsFerromagnetic H)
    {u : ℝ → Λ → ℝ} {η : Λ → ℝ} (hTail : HasUniformSegmentTailDecay H u η)
    (β : ℝ) (iStar : Λ) {j : Λ} (hj : j ∈ Function.support η) :
    Summable fun B : Finset Λ ↦
      ∫ t in (0 : ℝ)..1, siteSecondPartialDeriv H B iStar j (u β + t • η) := by
  classical
  rw [hasUniformSegmentTailDecay_iff] at hTail
  obtain ⟨_, hSum2, _, hUnif2⟩ := hTail β iStar j
  rw [Metric.tendstoUniformlyOn_iff] at hUnif2
  obtain ⟨L₀, hL₀⟩ := Filter.eventually_atTop.mp (hUnif2 1 zero_lt_one)
  let T : Set (Finset Λ) :=
    {B : Finset Λ | L₀ ≤ Metric.diam (B : Set Λ) ∧ ((B : Set Λ) ∩ Function.support η).Nonempty}
  have hSubSum : Summable fun B : T ↦
      ∫ t in (0 : ℝ)..1, |siteSecondPartialDeriv H B.1 iStar j (u β + t • η)| := by
    refine summable_integral_nonneg_of_uniform_bound
      (fun B ↦ (continuous_siteSecondPartialDeriv_line (hFerro.contDiff B.1) iStar j (u β) η).abs)
      (fun _ _ ↦ abs_nonneg _) (C := 1) fun t ht ↦ ?_
    have hinj : Function.Injective
        (fun B : T ↦ (⟨B.1, B.2.2⟩ :
          {B : Finset Λ // ((B : Set Λ) ∩ Function.support η).Nonempty})) := by
      intro ⟨a, _⟩ ⟨b, _⟩ h
      cases h
      rfl
    have hsum_t : Summable fun B : T ↦ |siteSecondPartialDeriv H B.1 iStar j (u β + t • η)| :=
      (hSum2 t ht).comp_injective hinj
    have hdist := hL₀ L₀ le_rfl t ht
    rw [Real.dist_eq, zero_sub, abs_neg,
      abs_of_nonneg (tsum_nonneg fun _ ↦ abs_nonneg _)] at hdist
    exact ⟨hsum_t, hdist.le⟩
  have hIndSum : Summable
      (T.indicator fun B : Finset Λ ↦
        ∫ t in (0 : ℝ)..1, |siteSecondPartialDeriv H B iStar j (u β + t • η)|) :=
    (summable_subtype_iff_indicator).mp hSubSum
  have hS₀_fin :
      {B : Finset Λ | ((B : Set Λ) ∩ (({iStar} : Finset Λ) : Set Λ)).Nonempty ∧
        Metric.diam (B : Set Λ) < L₀}.Finite :=
    finite_clusters_of_diam_lt hBalls {iStar} L₀
  obtain ⟨F₀, hF₀⟩ := hS₀_fin.exists_finset_coe
  have hDiffSum : Summable fun B : Finset Λ ↦
      (∫ t in (0 : ℝ)..1, |siteSecondPartialDeriv H B iStar j (u β + t • η)|) -
        T.indicator (fun B' : Finset Λ ↦
          ∫ t in (0 : ℝ)..1, |siteSecondPartialDeriv H B' iStar j (u β + t • η)|) B := by
    refine summable_of_ne_finset_zero (s := F₀) fun B hBF₀ ↦ ?_
    by_cases hBT : B ∈ T
    · simp [hBT]
    · have hzero :
          (∫ t in (0 : ℝ)..1, |siteSecondPartialDeriv H B iStar j (u β + t • η)|) = 0 := by
        by_cases hi : iStar ∈ B
        · by_cases hjB : j ∈ B
          · exfalso
            have hdiam : Metric.diam (B : Set Λ) < L₀ := by
              by_contra hge
              push Not at hge
              exact hBT ⟨hge, ⟨j, hjB, hj⟩⟩
            have hmemS₀ : B ∈ {B : Finset Λ |
                ((B : Set Λ) ∩ (({iStar} : Finset Λ) : Set Λ)).Nonempty ∧
                  Metric.diam (B : Set Λ) < L₀} :=
              ⟨⟨iStar, hi, Finset.mem_coe.mpr (Finset.mem_singleton_self iStar)⟩, hdiam⟩
            exact hBF₀ (Finset.mem_coe.mp (hF₀.symm ▸ hmemS₀))
          · simp [siteSecondPartialDeriv_eq_zero_of_notMem_right H iStar hjB]
        · simp [siteSecondPartialDeriv_eq_zero_of_notMem_left H hi j]
      simp [hBT, hzero]
  have hAbsSum : Summable fun B : Finset Λ ↦
      ∫ t in (0 : ℝ)..1, |siteSecondPartialDeriv H B iStar j (u β + t • η)| := by
    have hadd := hDiffSum.add hIndSum
    simpa only [sub_add_cancel] using hadd
  refine Summable.of_norm_bounded hAbsSum fun B ↦ ?_
  simpa [Real.norm_eq_abs] using
    (intervalIntegral.norm_integral_le_integral_norm (μ := volume)
      (f := fun t ↦ siteSecondPartialDeriv H B iStar j (u β + t • η)) zero_le_one)

/-- Site-grouped integral representation for a finitely supported perturbation `η`: separating
the diagonal `j = iStar` term from the off-diagonal terms `j ∈ (support η) \ {iStar}` yields the
rearranged integral identity for
`eulerLagrangeOp H iStar (uStar + η) - eulerLagrangeOp H iStar uStar`. -/
theorem eulerLagrangeOp_add_sub_eq_diag_add_offDiag {Λ : Type*} [DecidableEq Λ]
    {H : InteractionPotential Λ} (hFerro : IsFerromagnetic H) {iStar : Λ} {uStar η : Λ → ℝ}
    (h₁ : SummableEulerLagrange H iStar uStar)
    (h₂ : SummableEulerLagrange H iStar (uStar + η))
    (hsupp : (Function.support η).Finite)
    (hSumJ : ∀ j ∈ Function.support η,
      Summable fun B : Finset Λ ↦
        ∫ t in (0 : ℝ)..1, siteSecondPartialDeriv H B iStar j (uStar + t • η)) :
    eulerLagrangeOp H iStar (uStar + η) - eulerLagrangeOp H iStar uStar =
      η iStar * (∑' B : Finset Λ,
          ∫ t in (0 : ℝ)..1, siteSecondPartialDeriv H B iStar iStar (uStar + t • η)) +
        ∑ j ∈ hsupp.toFinset.erase iStar,
          η j * (∑' B : Finset Λ,
            ∫ t in (0 : ℝ)..1, siteSecondPartialDeriv H B iStar j (uStar + t • η)) := by
  rw [eulerLagrangeOp_add_sub_eq_tsum hFerro h₁ h₂]
  let S := hsupp.toFinset
  have hcluster_eq : ∀ B : Finset Λ,
      (∑ j ∈ B, η j * ∫ t in (0 : ℝ)..1, siteSecondPartialDeriv H B iStar j (uStar + t • η)) =
        ∑ j ∈ S, η j * ∫ t in (0 : ℝ)..1, siteSecondPartialDeriv H B iStar j (uStar + t • η) := by
    intro B
    have hB_union :
        (∑ j ∈ B, η j * ∫ t in (0 : ℝ)..1, siteSecondPartialDeriv H B iStar j (uStar + t • η)) =
          ∑ j ∈ B ∪ S,
            η j * ∫ t in (0 : ℝ)..1, siteSecondPartialDeriv H B iStar j (uStar + t • η) := by
      refine Finset.sum_subset Finset.subset_union_left fun j _ hjB ↦ ?_
      simp [siteSecondPartialDeriv_eq_zero_of_notMem_right H iStar hjB]
    have hS_union :
        (∑ j ∈ S, η j * ∫ t in (0 : ℝ)..1, siteSecondPartialDeriv H B iStar j (uStar + t • η)) =
          ∑ j ∈ B ∪ S,
            η j * ∫ t in (0 : ℝ)..1, siteSecondPartialDeriv H B iStar j (uStar + t • η) := by
      refine Finset.sum_subset Finset.subset_union_right fun j _ hjS ↦ ?_
      have hj0 : η j = 0 := by
        by_contra hne
        exact hjS (hsupp.mem_toFinset.mpr hne)
      simp [hj0]
    exact hB_union.trans hS_union.symm
  simp_rw [hcluster_eq]
  have hSumTerm : ∀ j ∈ S, Summable fun B : Finset Λ ↦
      η j * ∫ t in (0 : ℝ)..1, siteSecondPartialDeriv H B iStar j (uStar + t • η) := by
    intro j hj
    exact (hSumJ j (hsupp.mem_toFinset.mp hj)).mul_left (η j)
  rw [Summable.tsum_finsetSum hSumTerm]
  have hfactor : ∀ j ∈ S,
      (∑' B : Finset Λ,
          η j * ∫ t in (0 : ℝ)..1, siteSecondPartialDeriv H B iStar j (uStar + t • η)) =
        η j * ∑' B : Finset Λ,
          ∫ t in (0 : ℝ)..1, siteSecondPartialDeriv H B iStar j (uStar + t • η) :=
    fun j _ ↦ tsum_mul_left
  rw [Finset.sum_congr rfl hfactor]
  by_cases hiS : iStar ∈ S
  · exact (Finset.add_sum_erase S
      (fun j ↦ η j * ∑' B : Finset Λ,
        ∫ t in (0 : ℝ)..1, siteSecondPartialDeriv H B iStar j (uStar + t • η)) hiS).symm
  · have hi0 : η iStar = 0 := by
      by_contra hne
      exact hiS (hsupp.mem_toFinset.mpr hne)
    rw [Finset.erase_eq_of_notMem hiS, hi0, zero_mul, zero_add]

/-- Specialization of `eulerLagrangeOp_add_sub_eq_diag_add_offDiag` to a reference leaf `u β`
under `HasFiniteMetricBalls Λ` and `HasUniformSegmentTailDecay H u η`. -/
theorem eulerLagrangeOp_add_sub_eq_diag_add_offDiag_of_tailDecay {Λ : Type*}
    [PseudoMetricSpace Λ] [DecidableEq Λ] (hBalls : HasFiniteMetricBalls Λ)
    {H : InteractionPotential Λ} (hFerro : IsFerromagnetic H) {u : ℝ → Λ → ℝ} {η : Λ → ℝ}
    (hsupp : (Function.support η).Finite) (hTail : HasUniformSegmentTailDecay H u η)
    (β : ℝ) (iStar : Λ)
    (h₁ : SummableEulerLagrange H iStar (u β))
    (h₂ : SummableEulerLagrange H iStar (u β + η)) :
    eulerLagrangeOp H iStar (u β + η) - eulerLagrangeOp H iStar (u β) =
      η iStar * (∑' B : Finset Λ,
          ∫ t in (0 : ℝ)..1, siteSecondPartialDeriv H B iStar iStar (u β + t • η)) +
        ∑ j ∈ hsupp.toFinset.erase iStar,
          η j * (∑' B : Finset Λ,
            ∫ t in (0 : ℝ)..1, siteSecondPartialDeriv H B iStar j (u β + t • η)) :=
  eulerLagrangeOp_add_sub_eq_diag_add_offDiag hFerro h₁ h₂ hsupp fun _ hj ↦
    summable_integral_siteSecondPartialDeriv_of_tailDecay hBalls hFerro hTail β iStar hj

end IntegralEquation

/-! ### Contact comparison principles and ordered equilibria -/

section ContactPrinciples

variable {Λ : Type*}

private theorem eq_zero_of_summable_nonpos_of_tsum_nonneg {ι : Type*} {g : ι → ℝ}
    (hg : Summable g) (hle : ∀ b : ι, g b ≤ 0) (htsum : 0 ≤ ∑' b : ι, g b) (b₀ : ι) :
    g b₀ = 0 := by
  classical
  have hneg_sum : Summable (fun b : ι ↦ -g b) := hg.neg
  have hle_single : -g b₀ ≤ ∑' b : ι, -g b := by
    simpa using hneg_sum.sum_le_tsum ({b₀} : Finset ι) (fun b _ ↦ neg_nonneg.mpr (hle b))
  rw [tsum_neg] at hle_single
  linarith [hle b₀]

/-- Single-step obstacle contact comparison: if `w₁ ≤ w₂` everywhere, `w₁ iStar = w₂ iStar`,
and `eulerLagrangeOp H iStar w₁ ≤ eulerLagrangeOp H iStar w₂` (with both variational series
summable), then `w₁ j = w₂ j` at every neighbor `j` of `iStar` in `ferromagneticGraph H u`. -/
theorem eq_of_adj_of_le_of_eulerLagrange_le {H : InteractionPotential Λ}
    (hFerro : IsFerromagnetic H) {u : ℝ → Λ → ℝ} {w₁ w₂ : Λ → ℝ} {iStar : Λ}
    (hw_le : ∀ k : Λ, w₁ k ≤ w₂ k) (hContact : w₁ iStar = w₂ iStar)
    (hSum₁ : SummableEulerLagrange H iStar w₁) (hSum₂ : SummableEulerLagrange H iStar w₂)
    (hEL : eulerLagrangeOp H iStar w₁ ≤ eulerLagrangeOp H iStar w₂)
    {j : Λ} (hAdj : (ferromagneticGraph H u).Adj iStar j) :
    w₁ j = w₂ j := by
  let η : Λ → ℝ := w₂ - w₁
  have hw_add : w₁ + η = w₂ := by
    ext k
    simp [η]
  have hη_nonneg : ∀ k : Λ, 0 ≤ η k := fun k ↦ sub_nonneg.mpr (hw_le k)
  have hη_iStar : η iStar = 0 := sub_eq_zero.mpr hContact.symm
  let term : Finset Λ → Λ → ℝ := fun B k ↦
    η k * ∫ t in (0 : ℝ)..1, siteSecondPartialDeriv H B iStar k (w₁ + t • η)
  have hterm_nonpos : ∀ (B : Finset Λ) (k : Λ), term B k ≤ 0 := by
    intro B k
    by_cases hk : k = iStar
    · subst hk
      simp [term, hη_iStar]
    · have hint_nonpos :
          ∫ t in (0 : ℝ)..1, siteSecondPartialDeriv H B iStar k (w₁ + t • η) ≤ 0 := by
        have hneg_nonneg : 0 ≤ ∫ t in (0 : ℝ)..1,
            -siteSecondPartialDeriv H B iStar k (w₁ + t • η) :=
          intervalIntegral.integral_nonneg zero_le_one fun t _ ↦
            neg_nonneg.mpr (hFerro.secondPartial_nonpos B iStar k (w₁ + t • η) (Ne.symm hk))
        rw [intervalIntegral.integral_neg] at hneg_nonneg
        linarith
      exact mul_nonpos_of_nonneg_of_nonpos (hη_nonneg k) hint_nonpos
  let g : Finset Λ → ℝ := fun B ↦ sitePartialDeriv H B iStar w₂ - sitePartialDeriv H B iStar w₁
  have hg_eq : ∀ B : Finset Λ, g B = ∑ k ∈ B, term B k := by
    intro B
    simpa only [g, term, hw_add] using
      sitePartialDeriv_add_sub_eq_sum_integral (hFerro.contDiff B) iStar w₁ η
  have hg_nonpos : ∀ B : Finset Λ, g B ≤ 0 := fun B ↦ by
    rw [hg_eq B]
    exact Finset.sum_nonpos fun k _ ↦ hterm_nonpos B k
  rw [summableEulerLagrange_iff] at hSum₁ hSum₂
  have hg_sum : Summable g := hSum₂.sub hSum₁
  have hg_tsum_nonneg : 0 ≤ ∑' B : Finset Λ, g B := by
    have hsub : (∑' B : Finset Λ, g B) =
        eulerLagrangeOp H iStar w₂ - eulerLagrangeOp H iStar w₁ := by
      rw [eulerLagrangeOp_def, eulerLagrangeOp_def, ← hSum₂.tsum_sub hSum₁]
    linarith
  rw [ferromagneticGraph_adj_iff hFerro, areLinkedSites_iff] at hAdj
  obtain ⟨_, B₀, _, hjB₀, hneg⟩ := hAdj
  have hgB₀ : g B₀ = 0 :=
    eq_zero_of_summable_nonpos_of_tsum_nonneg hg_sum hg_nonpos hg_tsum_nonneg B₀
  rw [hg_eq B₀] at hgB₀
  have hterm_zero : term B₀ j = 0 :=
    (Finset.sum_eq_zero_iff_of_nonpos fun k _ ↦ hterm_nonpos B₀ k).mp hgB₀ j hjB₀
  have hint_neg : ∫ t in (0 : ℝ)..1, siteSecondPartialDeriv H B₀ iStar j (w₁ + t • η) < 0 := by
    have hcont : Continuous fun t : ℝ ↦ -siteSecondPartialDeriv H B₀ iStar j (w₁ + t • η) :=
      (continuous_siteSecondPartialDeriv_line (hFerro.contDiff B₀) iStar j w₁ η).neg
    have hpos : ∀ t : ℝ, 0 < -siteSecondPartialDeriv H B₀ iStar j (w₁ + t • η) := fun t ↦
      neg_pos.mpr (secondPartial_neg_of_linked_cluster hneg (w₁ + t • η))
    have hint_pos : 0 < ∫ t in (0 : ℝ)..1, -siteSecondPartialDeriv H B₀ iStar j (w₁ + t • η) :=
      intervalIntegral.intervalIntegral_pos_of_pos (hcont.intervalIntegrable 0 1) hpos zero_lt_one
    rw [intervalIntegral.integral_neg] at hint_pos
    linarith
  have hηj_zero : η j = 0 := by
    rcases mul_eq_zero.mp hterm_zero with h0 | h0
    · exact h0
    · exact False.elim ((ne_of_lt hint_neg) h0)
  have hsub_j : w₂ j - w₁ j = 0 := hηj_zero
  linarith

/-- Single-site contact vanishing theorem: if `eulerLagrangeOp H iStar uStar` agrees with
`eulerLagrangeOp H iStar (uStar + η)` (with both variational series summable), `η iStar = 0`,
and `η` has constant sign (`η ≥ 0` everywhere or `η ≤ 0` everywhere), then `η j = 0` for every
site `j` at unit distance from `iStar` in `ferromagneticGraph H u`. -/
theorem contact_eq_zero_of_dist_eq_one {H : InteractionPotential Λ} (hFerro : IsFerromagnetic H)
    {u : ℝ → Λ → ℝ} {iStar : Λ} {uStar η : Λ → ℝ}
    (hSum₁ : SummableEulerLagrange H iStar uStar)
    (hSum₂ : SummableEulerLagrange H iStar (uStar + η))
    (hEL : eulerLagrangeOp H iStar uStar = eulerLagrangeOp H iStar (uStar + η))
    (hContact : η iStar = 0)
    (hSign : (∀ k : Λ, 0 ≤ η k) ∨ (∀ k : Λ, η k ≤ 0))
    {j : Λ} (hDist : (ferromagneticGraph H u).dist iStar j = 1) :
    η j = 0 := by
  have hAdj : (ferromagneticGraph H u).Adj iStar j :=
    SimpleGraph.dist_eq_one_iff_adj.mp hDist
  rcases hSign with hnonneg | hnonpos
  · have heq := eq_of_adj_of_le_of_eulerLagrange_le hFerro
      (w₁ := uStar) (w₂ := uStar + η)
      (fun k ↦ le_add_of_nonneg_right (hnonneg k))
      (by simp [hContact]) hSum₁ hSum₂ hEL.le hAdj
    have hj : uStar j = uStar j + η j := heq
    linarith
  · have heq := eq_of_adj_of_le_of_eulerLagrange_le hFerro
      (w₁ := uStar + η) (w₂ := uStar)
      (fun k ↦ add_le_of_nonpos_right (hnonpos k))
      (by simp [hContact]) hSum₂ hSum₁ hEL.symm.le hAdj
    have hj : uStar j + η j = uStar j := heq
    linarith

private theorem prop_of_walk {V : Type*} {G : SimpleGraph V} {P : V → Prop}
    (hstep : ∀ {x y : V}, G.Adj x y → P x → P y) {x y : V} (w : G.Walk x y) (hx : P x) :
    P y := by
  induction w with
  | nil => exact hx
  | cons hadj _ ih => exact ih (hstep hadj hx)

/-- Connected-set obstacle contact comparison: if `S` is graph-connected in
`ferromagneticGraph H u`, `w₁ ≤ w₂` globally, `eulerLagrangeOp H i w₁ ≤ eulerLagrangeOp H i w₂`
holds at every contact point `i ∈ S` where `w₁ i = w₂ i`, and `w₁` touches `w₂` at least once
inside `S`, then `w₁` and `w₂` coincide throughout `S` and on the entire distance-`≤ 1`
neighborhood `{j : Λ | distToSet (ferromagneticGraph H u) S j ≤ 1}`. -/
theorem eq_on_distToSet_le_one_of_contact_obstacle {H : InteractionPotential Λ} {u : ℝ → Λ → ℝ}
    (hFerro : IsFerromagnetic H) (hTrans : IsFerromagneticTransitive H u) {S : Set Λ}
    (hConn : IsGraphConnectedSet (ferromagneticGraph H u) S) {w₁ w₂ : Λ → ℝ}
    (hw_le : ∀ k : Λ, w₁ k ≤ w₂ k)
    (hOnContact : ∀ i ∈ S, w₁ i = w₂ i →
      SummableEulerLagrange H i w₁ ∧ SummableEulerLagrange H i w₂ ∧
        eulerLagrangeOp H i w₁ ≤ eulerLagrangeOp H i w₂)
    (hTouch : ∃ iStar ∈ S, w₁ iStar = w₂ iStar) :
    (∀ i ∈ S, w₁ i = w₂ i) ∧
      (∀ j : Λ, distToSet (ferromagneticGraph H u) S j ≤ 1 → w₁ j = w₂ j) := by
  have hS_ne : S.Nonempty := hConn.nonempty
  rw [isGraphConnectedSet_iff] at hConn
  obtain ⟨iStar, hiStarS, hContact₀⟩ := hTouch
  have hOnS : ∀ i ∈ S, w₁ i = w₂ i := by
    intro i hiS
    obtain ⟨w⟩ := hConn.preconnected ⟨iStar, hiStarS⟩ ⟨i, hiS⟩
    refine prop_of_walk (P := fun v : S ↦ w₁ v.1 = w₂ v.1) ?_ w hContact₀
    intro ⟨x, hxS⟩ ⟨y, hyS⟩ hadj hx_eq
    have hadj' : (ferromagneticGraph H u).Adj x y := SimpleGraph.induce_adj.mp hadj
    obtain ⟨hS₁, hS₂, hLE⟩ := hOnContact x hxS hx_eq
    exact eq_of_adj_of_le_of_eulerLagrange_le hFerro hw_le hx_eq hS₁ hS₂ hLE hadj'
  refine ⟨hOnS, fun j hj ↦ ?_⟩
  have hPre := ferromagneticGraph_preconnected hFerro hTrans
  rcases (distToSet_le_one_iff_mem_or_adj hPre hS_ne).mp hj with hjS | ⟨i, hiS, hadj⟩
  · exact hOnS j hjS
  · have hi_eq : w₁ i = w₂ i := hOnS i hiS
    obtain ⟨hS₁, hS₂, hLE⟩ := hOnContact i hiS hi_eq
    exact eq_of_adj_of_le_of_eulerLagrange_le hFerro hw_le hi_eq hS₁ hS₂ hLE hadj.symm

/-- Connected-set contact vanishing theorem: if `S` is graph-connected in
`ferromagneticGraph H u`, both `uStar` and `uStar + η` satisfy the equilibrium equation
`eulerLagrangeOp H i · = 0` at every `i ∈ S`, `η` has constant sign (`η ≥ 0` or `η ≤ 0`), and
`η` vanishes at least at one contact site `iStar ∈ S`, then `η j = 0` for all `j : Λ` with
`distToSet (ferromagneticGraph H u) S j ≤ 1`. -/
theorem contact2_eq_zero_of_distToSet_le_one {H : InteractionPotential Λ} {u : ℝ → Λ → ℝ}
    (hFerro : IsFerromagnetic H) (hTrans : IsFerromagneticTransitive H u) {S : Set Λ}
    (hConn : IsGraphConnectedSet (ferromagneticGraph H u) S) {uStar η : Λ → ℝ}
    (hEq : ∀ i ∈ S, SummableEulerLagrange H i uStar ∧
      SummableEulerLagrange H i (uStar + η) ∧
      eulerLagrangeOp H i uStar = 0 ∧ eulerLagrangeOp H i (uStar + η) = 0)
    (hSign : (∀ k : Λ, 0 ≤ η k) ∨ (∀ k : Λ, η k ≤ 0))
    (hTouch : ∃ iStar ∈ S, η iStar = 0) :
    ∀ j : Λ, distToSet (ferromagneticGraph H u) S j ≤ 1 → η j = 0 := by
  obtain ⟨iStar, hiStarS, hη0⟩ := hTouch
  rcases hSign with hnonneg | hnonpos
  · have hobs := eq_on_distToSet_le_one_of_contact_obstacle hFerro hTrans hConn
      (w₁ := uStar) (w₂ := uStar + η)
      (fun k ↦ le_add_of_nonneg_right (hnonneg k))
      (fun i hiS _ ↦ by
        obtain ⟨hS₁, hS₂, hE₁, hE₂⟩ := hEq i hiS
        exact ⟨hS₁, hS₂, by rw [hE₁, hE₂]⟩)
      ⟨iStar, hiStarS, by simp [hη0]⟩
    intro j hj
    have heq : uStar j = uStar j + η j := hobs.2 j hj
    linarith
  · have hobs := eq_on_distToSet_le_one_of_contact_obstacle hFerro hTrans hConn
      (w₁ := uStar + η) (w₂ := uStar)
      (fun k ↦ add_le_of_nonpos_right (hnonpos k))
      (fun i hiS _ ↦ by
        obtain ⟨hS₁, hS₂, hE₁, hE₂⟩ := hEq i hiS
        exact ⟨hS₂, hS₁, by rw [hE₂, hE₁]⟩)
      ⟨iStar, hiStarS, by simp [hη0]⟩
    intro j hj
    have heq : uStar j + η j = uStar j := hobs.2 j hj
    linarith

/-- Strong comparison dichotomy for ordered equilibria: under `IsFerromagnetic H` and
`IsFerromagneticTransitive H u`, if two equilibria `w₁, w₂` satisfy `w₁ ≤ w₂` pointwise, then
either `w₁ = w₂` everywhere or `w₁ k < w₂ k` strictly at every site `k : Λ`. -/
theorem eq_or_forall_lt_of_le_equilibria {H : InteractionPotential Λ} {u : ℝ → Λ → ℝ}
    (hFerro : IsFerromagnetic H) (hTrans : IsFerromagneticTransitive H u) {w₁ w₂ : Λ → ℝ}
    (hEq₁ : IsEquilibrium H w₁) (hEq₂ : IsEquilibrium H w₂) (hle : ∀ k : Λ, w₁ k ≤ w₂ k) :
    w₁ = w₂ ∨ ∀ k : Λ, w₁ k < w₂ k := by
  by_cases hTouch : ∃ iStar : Λ, w₁ iStar = w₂ iStar
  · left
    obtain ⟨iStar, hiStar⟩ := hTouch
    funext k
    obtain ⟨w⟩ := ferromagneticGraph_preconnected hFerro hTrans iStar k
    refine prop_of_walk (P := fun x : Λ ↦ w₁ x = w₂ x) ?_ w hiStar
    intro x y hadj hx
    obtain ⟨hS₁, hE₁⟩ := isEquilibrium_iff.mp hEq₁ x
    obtain ⟨hS₂, hE₂⟩ := isEquilibrium_iff.mp hEq₂ x
    exact eq_of_adj_of_le_of_eulerLagrange_le hFerro hle hx hS₁ hS₂ (by rw [hE₁, hE₂]) hadj
  · right
    push Not at hTouch
    exact fun k ↦ lt_of_le_of_ne (hle k) (hTouch k)

end ContactPrinciples

end Papers.arxiv_1506_03582
