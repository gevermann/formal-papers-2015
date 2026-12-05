module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Johan Kok, Susanth C, and Sunny Joseph
Kalayathankal, "A Note on the Gutman Index of Jaco Graphs", arXiv:1502.07093 (2015 LaTeX
source, https://arxiv.org/abs/1502.07093). Original paper copyright (c) 2015 the author(s),
distributed under the Creative Commons Attribution 4.0 International License (CC BY 4.0,
https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import PaperLib.Combinatorics.Digraph.Acyclic
public import PaperLib.Combinatorics.Digraph.Tournament
public import Mathlib.Data.PNat.Interval

/-!
# Foundational Definitions and Structural Properties of Linear Jaco Graphs and the Gutman Index

This module formalizes the foundational definitions, uniqueness theorems, degree laws, tournament
decompositions, Jaconian and Hope sets, and vertex-extension properties for the Gutman index and
linear Jaco graphs under standard Lean axioms.

## Main declarations

- `digraphDegree`, `digraphDegree_eq_degree_of_isOrientationOf`
- `Papers.arxiv_1502_07093.gutmanIndex`, `Papers.arxiv_1502_07093.two_mul_gutmanIndex_eq_sum_univ`,
  `gutmanIndex_eq_sum_powersetCard_two`, `gutmanIndex_eq_sum_fin_lt`,
  `gutmanIndex_fin_eq_sum_lt`, `gutmanIndex_congr_iso`
- `jacoInDegAux`, `jacoReachAux`, `infiniteLinearJaco`,
  `infiniteLinearJaco_adj_iff`, `eq_infiniteLinearJaco_of_adj_iff`,
  `Papers.arxiv_1502_07093.digraphDegree_infiniteLinearJaco`
- `Papers.arxiv_1502_07093.finiteLinearJaco`, `Papers.arxiv_1502_07093.finiteLinearJaco_adj_iff`,
  `eq_finiteLinearJaco_of_adj_iff`, `linearJacoGraph`, `jacoDigraph`,
  `Papers.arxiv_1502_07093.jacoGraph`, `Papers.arxiv_1502_07093.disjointTransitiveTournaments`,
  `Papers.arxiv_1502_07093.finiteLinearJacoZeroIso`
- `jaconianVertices`, `primeJaconianVertex`, `hopeVertices`,
  `firstHopeVertex`, `isClique_hopeVertices_jacoGraph`,
  `dist_jacoGraph_succ_castSucc`, `dist_jacoGraph_succ_castSucc_last_of_le`

## Source correspondence

- `arXiv:1502.07093` (2015 LaTeX source), Section 1: total digraph degree
  (`Papers.arxiv_1502_07093.digraphDegree`) and Gutman index (`Papers.arxiv_1502_07093.gutmanIndex`,
  `gutmanIndex_eq_sum_powersetCard_two`, `gutmanIndex_eq_sum_fin_lt`).
- `arXiv:1502.07093` (2015 LaTeX source), Section 2, Definitions 2.1–2.2 and properties (i)–(iv):
  infinite and finite linear Jaco digraphs (`Papers.arxiv_1502_07093.infiniteLinearJaco`,
  `finiteLinearJaco`), underlying simple graphs (`linearJacoGraph`,
  `jacoGraph`), $m = 0$ special cases, connectedness for $m \ge 1$, Jaconian vertices,
  prime Jaconian vertex, Hope clique, and the extension structure from $J^*_n(x)$ to
  $J^*_{n+1}(x)$.

## Formalization Notes

- In Section 2 (`main.tex`, line 73), immediately after defining the finite truncation $J_n(mx + c)$
  for general $m, c \in \mathbb{N}_0$, the prose remarks *"Hence, trivially $d(v_i) \le i$ for
  $i \in \mathbb{N}$."* In general $J_n(mx + c)$ satisfies $d(v_i) \le f(i) = m i + c$
  (`digraphDegree_finiteLinearJaco_le`), which specializes to $d(v_i) \le i$ when
  $f(x) = x$ (`digraphDegree_finiteLinearJaco_one_zero_le`), whereas for $f(x) = 2x$ on
  $n = 3$ vertices one has $d(v_1) = 2 > 1$
  (`Papers.arxiv_1502_07093.digraphDegree_finiteLinearJaco_two_zero_three`).
-/

@[expose] public section

open Finset Function

namespace Papers.arxiv_1502_07093

/-! ### 1. Digraph Total Degree -/

section DigraphDegree
variable {V : Type*}

/-- The total degree $d_D(v) = d^+_D(v) + d^-_D(v)$ of a vertex `v` in a digraph `D`, defined via
`Set.ncard` of its out-neighborhood and in-neighborhood sets. -/
noncomputable def digraphDegree (D : Digraph V) (v : V) : ℕ :=
  (D.outNeighborSet v).ncard + (D.inNeighborSet v).ncard
lemma digraphDegree_def (D : Digraph V) (v : V) :
    digraphDegree D v = (D.outNeighborSet v).ncard + (D.inNeighborSet v).ncard := rfl

@[simp] theorem digraphDegree_eq_outDegree_add_inDegree [Fintype V] (D : Digraph V) (v : V) :
    digraphDegree D v = D.outDegree v + D.inDegree v := by
  rw [digraphDegree_def, D.outDegree_eq_ncard, D.inDegree_eq_ncard]

/-- If `D` is an orientation of a finite simple graph `G`, then the total digraph degree of `v` in
`D` equals `G.degree v`. -/
theorem digraphDegree_eq_degree_of_isOrientationOf [Fintype V] {D : Digraph V} {G : SimpleGraph V}
    [DecidableRel G.Adj] (h : D.IsOrientationOf G) (v : V) :
    digraphDegree D v = G.degree v := by
  rw [digraphDegree_eq_outDegree_add_inDegree, h.outDegree_add_inDegree]

end DigraphDegree

/-! ### 2. Gutman Index -/

section GutmanIndex
variable {V W : Type*}

private lemma degree_congr_fintype (G : SimpleGraph V) (v : V)
    (i₁ i₂ : Fintype (G.neighborSet v)) :
    @SimpleGraph.degree V G v i₁ = @SimpleGraph.degree V G v i₂ := by
  rw [← @SimpleGraph.ncard_neighborSet V G v i₁, ← @SimpleGraph.ncard_neighborSet V G v i₂]

/-- The Gutman index $\mathrm{Gut}(G) = \sum_{\{v, u\} \subseteq V(G)} d_G(v) d_G(u) d_G(v, u)$ of
a finite simple graph `G`, summed over all unordered pairs of distinct vertices. -/
noncomputable def gutmanIndex [Fintype V] (G : SimpleGraph V) : ℕ := by
  classical
  exact ∑ e ∈ (Finset.univ : Finset (Sym2 V)).filter (fun e ↦ ¬ e.IsDiag),
    Sym2.lift ⟨fun v u ↦ G.degree v * G.degree u * G.dist v u,
      fun v u ↦ by dsimp only; rw [mul_comm (G.degree v), G.dist_comm]⟩ e

lemma gutmanIndex_def [Fintype V] (G : SimpleGraph V) :
    gutmanIndex G =
      have := Classical.decEq V
      have := Classical.decRel G.Adj
      ∑ e ∈ (Finset.univ : Finset (Sym2 V)).filter (fun e ↦ ¬ e.IsDiag),
        Sym2.lift ⟨fun v u ↦ G.degree v * G.degree u * G.dist v u,
          fun v u ↦ by dsimp only; rw [mul_comm (G.degree v), G.dist_comm]⟩ e := rfl

private lemma gutmanIndex_eq_sum_sym2 [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    gutmanIndex G =
      ∑ e ∈ (Finset.univ : Finset (Sym2 V)).filter (fun e ↦ ¬ e.IsDiag),
        Sym2.lift ⟨fun v u ↦ G.degree v * G.degree u * G.dist v u,
          fun v u ↦ by dsimp only; rw [mul_comm (G.degree v), G.dist_comm]⟩ e := by
  rw [gutmanIndex_def]; dsimp only
  have hfilt : @Finset.filter (Sym2 V) (fun e ↦ ¬ e.IsDiag)
      (fun e ↦ @instDecidableNot e.IsDiag (@Sym2.IsDiag.decidablePred V (Classical.decEq V) e))
      Finset.univ = (Finset.univ : Finset (Sym2 V)).filter (fun e ↦ ¬ e.IsDiag) := by ext e; simp
  rw [hfilt]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  induction e with | h v u =>
    simp only [Sym2.lift_mk]
    rw [degree_congr_fintype G v _ inferInstance, degree_congr_fintype G u _ inferInstance]

@[simp] theorem gutmanIndex_bot [Fintype V] : gutmanIndex (⊥ : SimpleGraph V) = 0 := by
  classical
  rw [gutmanIndex_eq_sum_sym2]; exact Finset.sum_eq_zero fun e _ ↦ Sym2.ind (fun _ _ ↦ by simp) e

/-- The Gutman index of any simple graph on a subsingleton vertex type is `0`. -/
theorem gutmanIndex_of_subsingleton [Fintype V] [Subsingleton V] (G : SimpleGraph V) :
    gutmanIndex G = 0 := by
  classical
  rw [gutmanIndex_eq_sum_sym2]
  exact Finset.sum_eq_zero fun e he ↦
    ((Finset.mem_filter.mp he).2 (Sym2.isDiag_of_subsingleton e)).elim

/-- Twice the Gutman index equals the ordered double sum of $d_G(v) d_G(u) d_G(v, u)$ over all
ordered pairs $(v, u) \in V \times V$. -/
theorem two_mul_gutmanIndex_eq_sum_univ [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    2 * gutmanIndex G = ∑ v : V, ∑ u : V, G.degree v * G.degree u * G.dist v u := by
  classical
  let f : V → V → ℕ := fun v u ↦ G.degree v * G.degree u * G.dist v u
  rw [gutmanIndex_eq_sum_sym2, Finset.mul_sum, ← Fintype.sum_prod_type']
  have hsum_filter : ∑ p : V × V, f p.1 p.2 =
      ∑ p ∈ (Finset.univ : Finset (V × V)).filter (fun p ↦ p.1 ≠ p.2), f p.1 p.2 := by
    symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun ⟨v, u⟩ _ hp ↦ ?_
    rw [Finset.mem_filter] at hp; push Not at hp; obtain rfl : v = u := hp (Finset.mem_univ _)
    simp [f]
  rw [hsum_filter, ← Finset.sum_fiberwise_of_maps_to
    (s := (Finset.univ : Finset (V × V)).filter (fun p ↦ p.1 ≠ p.2))
    (t := (Finset.univ : Finset (Sym2 V)).filter (fun e ↦ ¬ e.IsDiag))
    (g := fun p ↦ s(p.1, p.2))
    (fun p hp ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, Sym2.mk_isDiag_iff.not.mpr (Finset.mem_filter.mp hp).2⟩)
    (fun p ↦ f p.1 p.2)]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  induction e with | h v u =>
    have hne : v ≠ u := Sym2.mk_isDiag_iff.not.mp (Finset.mem_filter.mp he).2
    have hset : ((Finset.univ : Finset (V × V)).filter (fun p ↦ p.1 ≠ p.2)).filter
        (fun p ↦ s(p.1, p.2) = s(v, u)) = {(v, u), (u, v)} := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Sym2.eq_iff, Finset.mem_insert,
        Finset.mem_singleton, Prod.mk.injEq]
      exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦
        h.elim (fun ⟨rfl, rfl⟩ ↦ ⟨hne, .inl ⟨rfl, rfl⟩⟩)
          (fun ⟨rfl, rfl⟩ ↦ ⟨hne.symm, .inr ⟨rfl, rfl⟩⟩)⟩
    rw [hset, Finset.sum_pair (fun h ↦ hne (Prod.mk.inj h).1)]
    dsimp only [Sym2.lift_mk, f]
    rw [mul_comm (G.degree u), G.dist_comm, two_mul]

/-- Subset-of-size-2 formulation of the Gutman index, matching
$\mathrm{Gut}(G) = \sum_{\{v, u\} \subseteq V(G)} d_G(v) d_G(u) d_G(v, u)$. -/
theorem gutmanIndex_eq_sum_powersetCard_two [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    gutmanIndex G =
      ∑ s ∈ (Finset.univ : Finset V).powersetCard 2,
        (∏ v ∈ s, G.degree v) * s.sup (fun v ↦ s.sup (fun u ↦ G.dist v u)) := by
  classical
  rw [gutmanIndex_eq_sum_sym2]
  refine Finset.sum_bij (fun e _ ↦ e.toFinset)
    (fun e he ↦ Finset.mem_powersetCard.mpr
      ⟨Finset.subset_univ _, Sym2.card_toFinset_of_not_isDiag e (Finset.mem_filter.mp he).2⟩)
    ?_ ?_ ?_
  · intro e₁ he₁ e₂ _ h
    induction e₁ with | h a b =>
    induction e₂ with | h c d =>
      simp only [Sym2.toFinset_mk_eq] at h
      have hab : a ≠ b := Sym2.mk_isDiag_iff.not.mp (Finset.mem_filter.mp he₁).2
      have ha : a ∈ ({c, d} : Finset V) := h ▸ Finset.mem_insert_self a {b}
      have hb : b ∈ ({c, d} : Finset V) :=
        h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rw [Sym2.eq_iff]
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      exacts [(hab rfl).elim, .inl ⟨rfl, rfl⟩, .inr ⟨rfl, rfl⟩, (hab rfl).elim]
  · intro s hs
    obtain ⟨v, u, hvu, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hs).2
    exact ⟨s(v, u), Finset.mem_filter.mpr ⟨Finset.mem_univ _, Sym2.mk_isDiag_iff.not.mpr hvu⟩,
      Sym2.toFinset_mk_eq⟩
  · intro e he
    induction e with | h v u =>
      have hvu : v ≠ u := Sym2.mk_isDiag_iff.not.mp (Finset.mem_filter.mp he).2
      simp only [Sym2.lift_mk, Sym2.toFinset_mk_eq, Finset.prod_pair hvu, Finset.sup_insert,
        Finset.sup_singleton, SimpleGraph.dist_self, zero_sup, _root_.sup_zero]
      rw [G.dist_comm, sup_idem]

/-- Vertex-labeling double-sum formula for the Gutman index along any bijection `v : Fin n ≃ V`. -/
theorem gutmanIndex_eq_sum_fin_lt {n : ℕ} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : Fin n ≃ V) :
    gutmanIndex G =
      ∑ ℓ : Fin n, ∑ j ∈ Finset.Ioi ℓ, G.degree (v ℓ) * G.degree (v j) * G.dist (v ℓ) (v j) := by
  let f : Fin n → Fin n → ℕ := fun i j ↦ G.degree (v i) * G.degree (v j) * G.dist (v i) (v j)
  have h2 : 2 * gutmanIndex G = ∑ i : Fin n, ∑ j : Fin n, f i j := by
    rw [two_mul_gutmanIndex_eq_sum_univ G, ← v.sum_comp]
    exact Finset.sum_congr rfl fun _ _ ↦ (v.sum_comp _).symm
  have hsplit : ∑ i : Fin n, ∑ j : Fin n, f i j =
      2 * ∑ ℓ : Fin n, ∑ j ∈ Finset.Ioi ℓ, f ℓ j := by
    have hinner : ∀ i : Fin n, ∑ j : Fin n, f i j =
        ∑ j ∈ Finset.Iio i, f i j + ∑ j ∈ Finset.Ioi i, f i j := fun i ↦ by
      rw [← Finset.sum_disjUnion (Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦
        lt_asymm (Finset.mem_Iio.mp hx₁) (Finset.mem_Ioi.mp hx₂))]
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
      simp only [Finset.mem_disjUnion, Finset.mem_Iio, Finset.mem_Ioi, not_or] at hj
      obtain rfl : j = i := le_antisymm (not_lt.mp hj.2) (not_lt.mp hj.1)
      simp [f]
    simp_rw [hinner, Finset.sum_add_distrib]
    have hswap : ∑ i : Fin n, ∑ j ∈ Finset.Iio i, f i j =
        ∑ j : Fin n, ∑ i ∈ Finset.Ioi j, f j i := by
      rw [Finset.sum_sigma', Finset.sum_sigma']
      refine Finset.sum_bij (fun p _ ↦ ⟨p.2, p.1⟩)
        (fun p hp ↦ by simpa using hp)
        (fun ⟨_, _⟩ _ ⟨_, _⟩ _ h ↦ by
          simp only [Sigma.mk.injEq] at h; exact Sigma.ext (eq_of_heq h.2) (heq_of_eq h.1))
        (fun ⟨b, a⟩ hp ↦ ⟨⟨a, b⟩, by simpa using hp, rfl⟩)
        (fun ⟨a, b⟩ _ ↦ by dsimp [f]; rw [mul_comm (G.degree (v a)), G.dist_comm])
    rw [hswap, two_mul]
  dsimp only [f] at h2 hsplit
  omega

/-- Triangular double-sum formula for the Gutman index of a simple graph on `Fin n`. -/
theorem gutmanIndex_fin_eq_sum_lt {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    gutmanIndex G =
      ∑ ℓ : Fin n, ∑ j ∈ Finset.Ioi ℓ, G.degree ℓ * G.degree j * G.dist ℓ j :=
  gutmanIndex_eq_sum_fin_lt G (Equiv.refl (Fin n))

/-- Graph isomorphisms preserve the Gutman index. -/
theorem gutmanIndex_congr_iso [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : gutmanIndex G = gutmanIndex H := by
  classical
  have hdeg : ∀ v : V, G.degree v = H.degree (e v) := fun v ↦ by
    rw [← G.card_neighborSet_eq_degree, ← H.card_neighborSet_eq_degree]
    exact Fintype.card_congr (e.mapNeighborSet v)
  have h2G := two_mul_gutmanIndex_eq_sum_univ G
  have h2H := two_mul_gutmanIndex_eq_sum_univ H
  have hsum : (∑ v : V, ∑ u : V, G.degree v * G.degree u * G.dist v u) =
      ∑ w : W, ∑ z : W, H.degree w * H.degree z * H.dist w z := by
    rw [← e.toEquiv.sum_comp]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [← e.toEquiv.sum_comp]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    change G.degree v * G.degree u * G.dist v u =
      H.degree (e v) * H.degree (e u) * H.dist (e v) (e u)
    rw [hdeg v, hdeg u, e.dist_eq v u]
  omega

end GutmanIndex

/-! ### 3. Infinite Linear Jaco Digraph $J_\infty(mx + c)$ -/

section InfiniteLinearJaco

/-- Computable strong-recursion auxiliary computing the indegree $d^-(v_i)$ in the infinite linear
Jaco digraph $J_\infty(mx + c)$ for positive indices $i \ge 1$. -/
def jacoInDegAux (m c : ℕ) : ℕ → ℕ :=
  WellFounded.fix Nat.lt_wfRel.wf fun i rec ↦
    ((Finset.Ioo 0 i).attach.filter fun u ↦
      i ≤ m * u.1 + c + u.1 - rec u.1 (Finset.mem_Ioo.mp u.2).2).card
lemma jacoInDegAux_def (m c i : ℕ) :
    jacoInDegAux m c i = ((Finset.Ioo 0 i).attach.filter
      fun u ↦ i ≤ m * u.1 + c + u.1 - jacoInDegAux m c u.1).card := WellFounded.fix_eq _ _ i

/-- Non-attached filter-cardinality characterization of `jacoInDegAux`. -/
theorem jacoInDegAux_eq_card_filter (m c i : ℕ) :
    jacoInDegAux m c i =
      ((Finset.Ioo 0 i).filter fun u ↦ i ≤ m * u + c + u - jacoInDegAux m c u).card := by
  rw [jacoInDegAux_def]
  exact Finset.card_bij (fun u _ ↦ u.1)
    (fun ⟨_, hu⟩ h ↦ Finset.mem_filter.mpr ⟨hu, (Finset.mem_filter.mp h).2⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun u h ↦ ⟨⟨u, (Finset.mem_filter.mp h).1⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, (Finset.mem_filter.mp h).2⟩, rfl⟩)

@[simp] theorem jacoInDegAux_zero (m c : ℕ) : jacoInDegAux m c 0 = 0 := by
  rw [jacoInDegAux_eq_card_filter]; simp
@[simp] theorem jacoInDegAux_one (m c : ℕ) : jacoInDegAux m c 1 = 0 := by
  rw [jacoInDegAux_eq_card_filter]
  have h : Finset.Ioo 0 1 = ∅ := by ext x; simp; omega
  simp [h]

/-- Computable reach threshold $(m i + c + i) - d^-(v_i)$ of vertex $v_i$ in $J_\infty(mx + c)$. -/
def jacoReachAux (m c i : ℕ) : ℕ := m * i + c + i - jacoInDegAux m c i
lemma jacoReachAux_def (m c i : ℕ) :
    jacoReachAux m c i = m * i + c + i - jacoInDegAux m c i := rfl

/-- Filter-cardinality characterization of `jacoInDegAux` in terms of `jacoReachAux`. -/
theorem jacoInDegAux_eq_card_filter_jacoReachAux (m c i : ℕ) :
    jacoInDegAux m c i = ((Finset.Ioo 0 i).filter fun u ↦ i ≤ jacoReachAux m c u).card :=
  jacoInDegAux_eq_card_filter m c i

/-- Step bound on `jacoInDegAux`: advancing from `i` to `i + 1` increases the indegree by at most
`1`. -/
theorem jacoInDegAux_add_one_le (m c : ℕ) {i : ℕ} :
    jacoInDegAux m c (i + 1) ≤ jacoInDegAux m c i + 1 := by
  rcases eq_zero_or_pos i with rfl | hi
  · simp
  · rw [jacoInDegAux_eq_card_filter_jacoReachAux, jacoInDegAux_eq_card_filter_jacoReachAux]
    have hIoo : Finset.Ioo 0 (i + 1) = insert i (Finset.Ioo 0 i) := by
      ext x; simp only [Finset.mem_Ioo, Finset.mem_insert]; omega
    rw [hIoo, Finset.filter_insert]
    have hcard_le : ((Finset.Ioo 0 i).filter fun u ↦ i + 1 ≤ jacoReachAux m c u).card ≤
        ((Finset.Ioo 0 i).filter fun u ↦ i ≤ jacoReachAux m c u).card :=
      Finset.card_le_card fun u hu ↦ Finset.mem_filter.mpr
        ⟨(Finset.mem_filter.mp hu).1, by have := (Finset.mem_filter.mp hu).2; omega⟩
    split_ifs
    · rw [Finset.card_insert_of_notMem (by simp)]; omega
    · omega

private theorem jacoInDegAux_le_and_reach_mono (m c : ℕ) :
    ∀ n : ℕ, 1 ≤ n →
      jacoInDegAux m c n ≤ m * n + c ∧
        ∀ u : ℕ, 1 ≤ u → u < n → jacoReachAux m c u ≤ jacoReachAux m c n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn1
    rcases eq_or_lt_of_le hn1 with rfl | hn2
    · exact ⟨by simp, fun _ _ h ↦ by omega⟩
    · let i := n - 1
      have hin : n = i + 1 := by omega
      obtain ⟨hi_le, hi_mono⟩ := ih i (by omega) (by omega)
      have hmono_i : ∀ a b : ℕ, 1 ≤ a → a ≤ b → b ≤ i →
          jacoReachAux m c a ≤ jacoReachAux m c b := fun a b ha1 hab hbi ↦ by
        rcases eq_or_lt_of_le hab with rfl | hab_lt
        · exact le_rfl
        · rcases eq_or_lt_of_le hbi with rfl | hbi_lt
          exacts [hi_mono a ha1 hab_lt, (ih b (by omega) (by omega)).2 a ha1 hab_lt]
      have hstep_indeg := jacoInDegAux_add_one_le m c (i := i)
      have hmul : m * (i + 1) = m * i + m := by ring
      have hstep_reach : jacoReachAux m c i ≤ jacoReachAux m c (i + 1) := by
        rw [jacoReachAux_def, jacoReachAux_def, hmul]; omega
      have hn_le : jacoInDegAux m c (i + 1) ≤ m * (i + 1) + c := by
        rcases eq_zero_or_pos m with rfl | hm1
        · by_cases hreach_i : i + 1 ≤ jacoReachAux 0 c i
          · rw [jacoReachAux_def] at hreach_i; omega
          · have hempty :
                ((Finset.Ioo 0 (i + 1)).filter fun u ↦ i + 1 ≤ jacoReachAux 0 c u) = ∅ := by
              rw [Finset.eq_empty_iff_forall_notMem]; intro u hu
              rw [Finset.mem_filter, Finset.mem_Ioo] at hu
              have := hmono_i u i (by omega) (by omega) le_rfl; omega
            rw [jacoInDegAux_eq_card_filter_jacoReachAux, hempty, Finset.card_empty]
            exact Nat.zero_le _
        · rw [hmul]; omega
      rw [hin]
      exact ⟨hn_le, fun u hu1 hun ↦ (hmono_i u i hu1 (by omega) le_rfl).trans hstep_reach⟩

/-- For every positive integer `i ≥ 1`, `jacoInDegAux m c i ≤ m * i + c`. -/
theorem jacoInDegAux_le (m c : ℕ) {i : ℕ} (hi : 1 ≤ i) :
    jacoInDegAux m c i ≤ m * i + c :=
  (jacoInDegAux_le_and_reach_mono m c i hi).1

/-- Every positive vertex index `i ≥ 1` satisfies `i ≤ jacoReachAux m c i`. -/
theorem self_le_jacoReachAux (m c : ℕ) {i : ℕ} (hi : 1 ≤ i) :
    i ≤ jacoReachAux m c i := by
  have := jacoInDegAux_le m c hi; rw [jacoReachAux_def]; omega

/-- Monotonicity of `jacoReachAux m c` on positive indices `1 ≤ u ≤ v`. -/
theorem jacoReachAux_mono (m c : ℕ) {u v : ℕ} (hu : 1 ≤ u) (huv : u ≤ v) :
    jacoReachAux m c u ≤ jacoReachAux m c v := by
  rcases eq_or_lt_of_le huv with rfl | hlt
  exacts [le_rfl, (jacoInDegAux_le_and_reach_mono m c v (by omega)).2 u hu hlt]

/-- Iterated step bound on `jacoInDegAux` for `a ≤ b`. -/
theorem jacoInDegAux_le_add_sub (m c : ℕ) {a b : ℕ} (hab : a ≤ b) :
    jacoInDegAux m c b ≤ jacoInDegAux m c a + (b - a) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction d with
  | zero => simp
  | succ d ih =>
    have hstep := jacoInDegAux_add_one_le m c (i := a + d)
    have hassoc : a + (d + 1) = a + d + 1 := by omega
    rw [hassoc]
    omega

/-- The infinite linear Jaco digraph $J_\infty(mx + c)$ on vertex set `ℕ+`, with a directed arc from
`i` to `j` precisely when `i < j` and `(j : ℕ) ≤ jacoReachAux m c (i : ℕ)`. -/
def infiniteLinearJaco (m c : ℕ) : Digraph ℕ+ where
  Adj i j := (i : ℕ) < (j : ℕ) ∧ (j : ℕ) ≤ jacoReachAux m c (i : ℕ)
lemma infiniteLinearJaco_def (m c : ℕ) :
    infiniteLinearJaco m c =
      ⟨fun i j : ℕ+ ↦ (i : ℕ) < (j : ℕ) ∧ (j : ℕ) ≤ jacoReachAux m c (i : ℕ)⟩ := rfl

/-- Decidability of the adjacency relation of `infiniteLinearJaco m c`. -/
instance instDecidableRelInfiniteLinearJacoAdj (m c : ℕ) :
    DecidableRel (infiniteLinearJaco m c).Adj :=
  fun i j ↦ decidable_of_iff ((i : ℕ) < (j : ℕ) ∧ (j : ℕ) ≤ jacoReachAux m c (i : ℕ)) .rfl
theorem infiniteLinearJaco_adj_iff_jacoReachAux (m c : ℕ) (i j : ℕ+) :
    (infiniteLinearJaco m c).Adj i j ↔ i < j ∧ (j : ℕ) ≤ jacoReachAux m c (i : ℕ) := .rfl

/-- Every arc `(i, j)` in `infiniteLinearJaco m c` satisfies `i < j`. -/
theorem lt_of_infiniteLinearJaco_adj {m c : ℕ} {i j : ℕ+}
    (h : (infiniteLinearJaco m c).Adj i j) : i < j := h.1

/-- The infinite linear Jaco digraph $J_\infty(mx + c)$ is acyclic. -/
theorem isAcyclic_infiniteLinearJaco (m c : ℕ) : (infiniteLinearJaco m c).IsAcyclic :=
  Digraph.isAcyclic_iff_exists_linearOrder.mpr ⟨inferInstance, fun _ _ h ↦ h.1⟩

/-- The infinite linear Jaco digraph $J_\infty(mx + c)$ is oriented (asymmetric). -/
theorem isOriented_infiniteLinearJaco (m c : ℕ) : (infiniteLinearJaco m c).IsOriented :=
  (isAcyclic_infiniteLinearJaco m c).isOriented

/-- The in-neighborhood of every vertex `i : ℕ+` in `infiniteLinearJaco m c` is finite. -/
theorem finite_inNeighborSet_infiniteLinearJaco (m c : ℕ) (i : ℕ+) :
    ((infiniteLinearJaco m c).inNeighborSet i).Finite :=
  (Set.finite_Ico 1 i).subset fun u hu ↦ ⟨u.2, lt_of_infiniteLinearJaco_adj hu⟩

@[simp]
theorem ncard_inNeighborSet_infiniteLinearJaco (m c : ℕ) (i : ℕ+) :
    ((infiniteLinearJaco m c).inNeighborSet i).ncard = jacoInDegAux m c (i : ℕ) := by
  rw [jacoInDegAux_eq_card_filter_jacoReachAux]
  let A : Finset ℕ := (Finset.Ioo 0 (i : ℕ)).filter fun u ↦ (i : ℕ) ≤ jacoReachAux m c u
  let f : {x // x ∈ A} ↪ ℕ+ :=
    ⟨fun x ↦ ⟨x.1, (Finset.mem_Ioo.mp (Finset.mem_filter.mp x.2).1).1⟩,
      fun x y h ↦ Subtype.ext (congrArg PNat.val h)⟩
  have hS : ((A.attach.map f : Finset ℕ+) : Set ℕ+) = (infiniteLinearJaco m c).inNeighborSet i := by
    ext u
    simp only [Finset.mem_coe, Finset.mem_map, Finset.mem_attach, true_and, Subtype.exists,
      Digraph.mem_inNeighborSet_iff, infiniteLinearJaco_adj_iff_jacoReachAux]
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨⟨_, hxi⟩, hr⟩ := Finset.mem_Ioo.mp (Finset.mem_filter.mp hx).1,
        (Finset.mem_filter.mp hx).2
      exact ⟨(PNat.coe_lt_coe _ _).mp hxi, hr⟩
    · rintro ⟨hui, hr⟩
      exact ⟨(u : ℕ), Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨u.2, hui⟩, hr⟩, PNat.eq rfl⟩
  rw [← hS, Set.ncard_coe_finset, Finset.card_map, Finset.card_attach]

/-- Intrinsic recursive characterization of adjacency in $J_\infty(mx + c)$: `(i, j)` is an arc if
and only if `i < j` and `(j : ℕ) ≤ (m * i + c + i) - d^-(v_i)`. -/
theorem infiniteLinearJaco_adj_iff (m c : ℕ) (i j : ℕ+) :
    (infiniteLinearJaco m c).Adj i j ↔
      i < j ∧ (j : ℕ) ≤ (m * (i : ℕ) + c + (i : ℕ)) -
        ((infiniteLinearJaco m c).inNeighborSet i).ncard := by
  rw [ncard_inNeighborSet_infiniteLinearJaco, ← jacoReachAux_def]; rfl

/-- Uniqueness of $J_\infty(mx + c)$: any digraph `D` on `ℕ+` satisfying the defining recursive
adjacency equivalence coincides with `infiniteLinearJaco m c`. -/
theorem eq_infiniteLinearJaco_of_adj_iff {m c : ℕ} {D : Digraph ℕ+}
    (hD : ∀ i j : ℕ+, D.Adj i j ↔
      i < j ∧ (j : ℕ) ≤ (m * (i : ℕ) + c + (i : ℕ)) - (D.inNeighborSet i).ncard) :
    D = infiniteLinearJaco m c := by
  have hindeg : ∀ n : ℕ, ∀ i : ℕ+, (i : ℕ) = n →
      (D.inNeighborSet i).ncard = ((infiniteLinearJaco m c).inNeighborSet i).ncard := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro i rfl; congr 1; ext u
      simp only [Digraph.mem_inNeighborSet_iff, hD u i, infiniteLinearJaco_adj_iff m c u i]
      exact and_congr_right fun hui ↦ by rw [ih (u : ℕ) hui u rfl]
  ext i j
  rw [hD i j, infiniteLinearJaco_adj_iff m c i j, hindeg (i : ℕ) i rfl]

/-- Upper bound on indegrees in $J_\infty(mx + c)$: $d^-(v_i) \le m i + c$. -/
theorem ncard_inNeighborSet_infiniteLinearJaco_le (m c : ℕ) (i : ℕ+) :
    ((infiniteLinearJaco m c).inNeighborSet i).ncard ≤ m * (i : ℕ) + c := by
  rw [ncard_inNeighborSet_infiniteLinearJaco]; exact jacoInDegAux_le m c i.2

/-- Monotonicity of the reach bound $(m i + c + i) - d^-(v_i)$ on `i : ℕ+`. -/
theorem reach_infiniteLinearJaco_mono (m c : ℕ) {i j : ℕ+} (hij : i ≤ j) :
    (m * (i : ℕ) + c + (i : ℕ)) - ((infiniteLinearJaco m c).inNeighborSet i).ncard ≤
      (m * (j : ℕ) + c + (j : ℕ)) - ((infiniteLinearJaco m c).inNeighborSet j).ncard := by
  rw [ncard_inNeighborSet_infiniteLinearJaco, ncard_inNeighborSet_infiniteLinearJaco,
    ← jacoReachAux_def, ← jacoReachAux_def]
  exact jacoReachAux_mono m c i.2 hij

/-- Step bound $d^-(v_{i+1}) \le d^-(v_i) + 1$ in $J_\infty(mx + c)$. -/
theorem ncard_inNeighborSet_infiniteLinearJaco_add_one_le (m c : ℕ) (i : ℕ+) :
    ((infiniteLinearJaco m c).inNeighborSet (i + 1)).ncard ≤
      ((infiniteLinearJaco m c).inNeighborSet i).ncard + 1 := by
  rw [ncard_inNeighborSet_infiniteLinearJaco, ncard_inNeighborSet_infiniteLinearJaco]
  exact jacoInDegAux_add_one_le m c

/-- Interval convexity of tails in `infiniteLinearJaco m c`: if `(k, j)` is an arc and `k < ℓ < j`,
then `(ℓ, j)` is also an arc. -/
theorem infiniteLinearJaco_adj_of_lt_of_lt {m c : ℕ} {k ℓ j : ℕ+}
    (hkj : (infiniteLinearJaco m c).Adj k j) (hkℓ : k < ℓ) (hℓj : ℓ < j) :
    (infiniteLinearJaco m c).Adj ℓ j :=
  ⟨hℓj, hkj.2.trans (jacoReachAux_mono m c k.2 hkℓ.le)⟩

/-- Smallest-tail characterization in `infiniteLinearJaco m c`: if `k` is the minimum tail of an arc
into `j`, then a vertex `ℓ < j` has an arc to `j` if and only if `k ≤ ℓ`. -/
theorem infiniteLinearJaco_adj_iff_le_of_isLeast_inNeighborSet {m c : ℕ} {k ℓ j : ℕ+}
    (hk : IsLeast ((infiniteLinearJaco m c).inNeighborSet j) k) (hℓj : ℓ < j) :
    (infiniteLinearJaco m c).Adj ℓ j ↔ k ≤ ℓ :=
  ⟨fun hℓ ↦ hk.2 hℓ, fun hkℓ ↦ (eq_or_lt_of_le hkℓ).elim (· ▸ hk.1)
    fun hlt ↦ infiniteLinearJaco_adj_of_lt_of_lt hk.1 hlt hℓj⟩

/-- Exact interval description of the out-neighborhood of `i : ℕ+` in `infiniteLinearJaco m c`. -/
theorem outNeighborSet_infiniteLinearJaco_eq_Ioc (m c : ℕ) (i : ℕ+) :
    (infiniteLinearJaco m c).outNeighborSet i =
      Set.Ioc i ⟨jacoReachAux m c (i : ℕ),
        lt_of_lt_of_le i.2 (self_le_jacoReachAux m c i.2)⟩ := by
  ext j
  simp only [Digraph.mem_outNeighborSet_iff, infiniteLinearJaco_adj_iff_jacoReachAux]
  exact and_congr_right fun _ ↦ .rfl

/-- The out-neighborhood of every vertex `i : ℕ+` in `infiniteLinearJaco m c` is finite. -/
theorem finite_outNeighborSet_infiniteLinearJaco (m c : ℕ) (i : ℕ+) :
    ((infiniteLinearJaco m c).outNeighborSet i).Finite := by
  rw [outNeighborSet_infiniteLinearJaco_eq_Ioc]; exact Set.finite_Ioc _ _

@[simp]
theorem ncard_outNeighborSet_infiniteLinearJaco (m c : ℕ) (i : ℕ+) :
    ((infiniteLinearJaco m c).outNeighborSet i).ncard =
      m * (i : ℕ) + c - ((infiniteLinearJaco m c).inNeighborSet i).ncard := by
  rw [outNeighborSet_infiniteLinearJaco_eq_Ioc, ncard_inNeighborSet_infiniteLinearJaco]
  let r : ℕ+ := ⟨jacoReachAux m c (i : ℕ), lt_of_lt_of_le i.2 (self_le_jacoReachAux m c i.2)⟩
  change (Set.Ioc i r).ncard = m * (i : ℕ) + c - jacoInDegAux m c (i : ℕ)
  rw [← Set.fintypeCard_eq_ncard, PNat.card_fintype_Ioc]
  have hr : (r : ℕ) = m * (i : ℕ) + c + (i : ℕ) - jacoInDegAux m c (i : ℕ) := rfl
  have hle := jacoInDegAux_le m c i.2
  rw [hr]; omega

/-- The total degree of vertex `k : ℕ+` in $J_\infty(mx + c)$ equals $f(k) = m k + c$. -/
@[simp]
theorem digraphDegree_infiniteLinearJaco (m c : ℕ) (k : ℕ+) :
    digraphDegree (infiniteLinearJaco m c) k = m * (k : ℕ) + c := by
  rw [digraphDegree_def, ncard_outNeighborSet_infiniteLinearJaco]
  have := ncard_inNeighborSet_infiniteLinearJaco_le m c k; omega

/-- Spine adjacency in $J_\infty(mx + c)$ when $m \ge 1$: every vertex `i` has an arc to `i + 1`. -/
theorem infiniteLinearJaco_adj_add_one {m c : ℕ} (hm : 1 ≤ m) (i : ℕ+) :
    (infiniteLinearJaco m c).Adj i (i + 1) := by
  rw [infiniteLinearJaco_adj_iff_jacoReachAux]
  refine ⟨PNat.lt_add_right i 1, ?_⟩
  change (i : ℕ) + 1 ≤ jacoReachAux m c (i : ℕ)
  by_contra hnot
  have hge_i : (i : ℕ) ≤ jacoReachAux m c (i : ℕ) := self_le_jacoReachAux m c i.2
  have hreach_eq : jacoReachAux m c (i : ℕ) = (i : ℕ) := le_antisymm (by omega) hge_i
  have hle : jacoInDegAux m c (i : ℕ) ≤ m * (i : ℕ) + c := jacoInDegAux_le m c i.2
  rw [jacoReachAux_def] at hreach_eq
  have hindeg_eq : jacoInDegAux m c (i : ℕ) = m * (i : ℕ) + c := by omega
  have hindeg_lt : jacoInDegAux m c (i : ℕ) < (i : ℕ) :=
    calc jacoInDegAux m c (i : ℕ)
      _ ≤ (Finset.Ioo 0 (i : ℕ)).card := by
          rw [jacoInDegAux_eq_card_filter_jacoReachAux]; exact Finset.card_filter_le _ _
      _ = (i : ℕ) - 1 := by simp
      _ < (i : ℕ) := by have hi0 : 0 < (i : ℕ) := i.2; omega
  have hmi : (i : ℕ) ≤ m * (i : ℕ) := Nat.le_mul_of_pos_left (i : ℕ) hm
  omega

end InfiniteLinearJaco

/-! ### 4. Finite Linear Jaco Digraph, Underlying Graph, and Special Cases -/

section FiniteLinearJaco

/-- Canonical order-preserving embedding `u ↦ u.1 + 1` of `Fin n` into `ℕ+`. -/
def finToPNat {n : ℕ} (u : Fin n) : ℕ+ := ⟨u.1 + 1, Nat.succ_pos u.1⟩
lemma finToPNat_def {n : ℕ} (u : Fin n) : finToPNat u = ⟨u.1 + 1, Nat.succ_pos u.1⟩ := rfl
@[simp] theorem coe_finToPNat {n : ℕ} (u : Fin n) : (finToPNat u : ℕ) = u.1 + 1 := rfl

/-- `finToPNat` is strictly monotone. -/
theorem finToPNat_strictMono (n : ℕ) : StrictMono (finToPNat (n := n)) :=
  fun _ _ h ↦ (PNat.coe_lt_coe _ _).mp (Nat.add_lt_add_right h 1)

/-- `finToPNat` is injective. -/
theorem finToPNat_injective (n : ℕ) : Injective (finToPNat (n := n)) :=
  (finToPNat_strictMono n).injective

@[simp] theorem finToPNat_lt_iff {n : ℕ} {u v : Fin n} : finToPNat u < finToPNat v ↔ u < v :=
  (finToPNat_strictMono n).lt_iff_lt
@[simp] theorem finToPNat_le_iff {n : ℕ} {u v : Fin n} : finToPNat u ≤ finToPNat v ↔ u ≤ v :=
  (finToPNat_strictMono n).le_iff_le

/-- The finite linear Jaco digraph $J_n(mx + c)$ on `Fin n`, induced from `infiniteLinearJaco m c`
along `finToPNat`. -/
def finiteLinearJaco (m c n : ℕ) : Digraph (Fin n) where
  Adj u v := (infiniteLinearJaco m c).Adj (finToPNat u) (finToPNat v)

lemma finiteLinearJaco_def (m c n : ℕ) :
    finiteLinearJaco m c n =
      ⟨fun u v : Fin n ↦ (infiniteLinearJaco m c).Adj (finToPNat u) (finToPNat v)⟩ := rfl

/-- Decidability of adjacency in `finiteLinearJaco m c n`. -/
instance instDecidableRelFiniteLinearJacoAdj (m c n : ℕ) :
    DecidableRel (finiteLinearJaco m c n).Adj :=
  fun u v ↦ instDecidableRelInfiniteLinearJacoAdj m c (finToPNat u) (finToPNat v)

theorem finiteLinearJaco_adj_iff_infiniteLinearJaco (m c n : ℕ) (u v : Fin n) :
    (finiteLinearJaco m c n).Adj u v ↔
      (infiniteLinearJaco m c).Adj (finToPNat u) (finToPNat v) := .rfl

theorem finiteLinearJaco_adj_iff_jacoReachAux (m c n : ℕ) (u v : Fin n) :
    (finiteLinearJaco m c n).Adj u v ↔
      u < v ∧ v.1 + 1 ≤ jacoReachAux m c (u.1 + 1) := by
  rw [finiteLinearJaco_adj_iff_infiniteLinearJaco, infiniteLinearJaco_adj_iff_jacoReachAux,
    finToPNat_lt_iff, coe_finToPNat, coe_finToPNat]

/-- Every arc `(u, v)` of `finiteLinearJaco m c n` satisfies `u < v`. -/
theorem lt_of_finiteLinearJaco_adj {m c n : ℕ} {u v : Fin n}
    (h : (finiteLinearJaco m c n).Adj u v) : u < v :=
  finToPNat_lt_iff.mp (lt_of_infiniteLinearJaco_adj h)

/-- The finite linear Jaco digraph $J_n(mx + c)$ is acyclic. -/
theorem isAcyclic_finiteLinearJaco (m c n : ℕ) : (finiteLinearJaco m c n).IsAcyclic :=
  Digraph.isAcyclic_iff_exists_linearOrder.mpr ⟨inferInstance, fun _ _ h ↦
    lt_of_finiteLinearJaco_adj h⟩

/-- The finite linear Jaco digraph $J_n(mx + c)$ is oriented (asymmetric). -/
theorem isOriented_finiteLinearJaco (m c n : ℕ) : (finiteLinearJaco m c n).IsOriented :=
  (isAcyclic_finiteLinearJaco m c n).isOriented

/-- Canonical digraph isomorphism between `finiteLinearJaco m c n` and the subdigraph of
`infiniteLinearJaco m c` induced on `{k : ℕ+ | (k : ℕ) ≤ n}`. -/
def finiteLinearJacoIsoInduce (m c n : ℕ) :
    (finiteLinearJaco m c n).Iso ((infiniteLinearJaco m c).induce {k : ℕ+ | (k : ℕ) ≤ n}) where
  toFun u := ⟨finToPNat u, Nat.succ_le_of_lt u.isLt⟩
  invFun k := ⟨(k.1 : ℕ) - 1, by
    have hk0 : 0 < (k.1 : ℕ) := k.1.2; have hkn : (k.1 : ℕ) ≤ n := k.2; omega⟩
  left_inv u := by ext; simp
  right_inv k := by
    apply Subtype.ext; apply PNat.eq
    simp only [coe_finToPNat]; have hk0 : 0 < (k.1 : ℕ) := k.1.2; omega
  map_rel_iff' := by
    intro _ _; simp [Digraph.induce_adj, finiteLinearJaco_adj_iff_infiniteLinearJaco]

/-- Truncating $J_\infty(mx + c)$ to $\{v_1, \dots, v_n\}$ preserves the indegree of every vertex
`u : Fin n`. -/
theorem inDegree_finiteLinearJaco_eq (m c n : ℕ) (u : Fin n) :
    (finiteLinearJaco m c n).inDegree u =
      ((infiniteLinearJaco m c).inNeighborSet (finToPNat u)).ncard := by
  rw [Digraph.inDegree_eq_ncard, ← Set.ncard_image_of_injective _ (finToPNat_injective n)]
  congr 1; ext k
  simp only [Set.mem_image, Digraph.mem_inNeighborSet_iff,
    finiteLinearJaco_adj_iff_infiniteLinearJaco]
  refine ⟨fun ⟨_, hw, h⟩ ↦ h ▸ hw, fun hk ↦ ?_⟩
  have hku : (k : ℕ) < u.1 + 1 := (PNat.coe_lt_coe _ _).mpr (lt_of_infiniteLinearJaco_adj hk)
  have hk0 : 0 < (k : ℕ) := k.2
  have hu_lt : u.1 < n := u.isLt
  have heq : finToPNat (⟨(k : ℕ) - 1, by omega⟩ : Fin n) = k :=
    PNat.eq (by simp only [coe_finToPNat]; omega)
  exact ⟨⟨(k : ℕ) - 1, by omega⟩, heq.symm ▸ hk, heq⟩

@[simp]
theorem inDegree_finiteLinearJaco_eq_jacoInDegAux (m c n : ℕ) (u : Fin n) :
    (finiteLinearJaco m c n).inDegree u = jacoInDegAux m c (u.1 + 1) := by
  rw [inDegree_finiteLinearJaco_eq, ncard_inNeighborSet_infiniteLinearJaco, coe_finToPNat]

/-- Intrinsic recursive characterization of adjacency in $J_n(mx + c)$: `(u, v)` is an arc if and
only if `u < v` and `v.1 + 1 ≤ (m * (u.1 + 1) + c + (u.1 + 1)) - d^-(u)`. -/
theorem finiteLinearJaco_adj_iff (m c n : ℕ) (u v : Fin n) :
    (finiteLinearJaco m c n).Adj u v ↔
      u < v ∧
        v.1 + 1 ≤ (m * (u.1 + 1) + c + (u.1 + 1)) - (finiteLinearJaco m c n).inDegree u := by
  rw [finiteLinearJaco_adj_iff_jacoReachAux, jacoReachAux_def,
    inDegree_finiteLinearJaco_eq_jacoInDegAux]

/-- Uniqueness of $J_n(mx + c)$: any digraph `D` on `Fin n` satisfying the intrinsic recursive
adjacency equivalence coincides with `finiteLinearJaco m c n`. -/
theorem eq_finiteLinearJaco_of_adj_iff {m c n : ℕ} {D : Digraph (Fin n)}
    (hD : ∀ u v : Fin n, D.Adj u v ↔
      u < v ∧ v.1 + 1 ≤ (m * (u.1 + 1) + c + (u.1 + 1)) - D.inDegree u) :
    D = finiteLinearJaco m c n := by
  have hindeg : ∀ k : ℕ, ∀ u : Fin n, u.1 = k →
      D.inDegree u = (finiteLinearJaco m c n).inDegree u := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro u rfl; rw [Digraph.inDegree_eq_ncard, Digraph.inDegree_eq_ncard]; congr 1; ext w
      simp only [Digraph.mem_inNeighborSet_iff, hD w u, finiteLinearJaco_adj_iff m c n w u]
      exact and_congr_right fun hwu ↦ by rw [ih w.1 hwu w rfl]
  ext u v; rw [hD u v, finiteLinearJaco_adj_iff m c n u v, hindeg u.1 u rfl]

/-- Exact outdegree formula in $J_n(mx + c)$. -/
theorem outDegree_finiteLinearJaco_eq (m c n : ℕ) (u : Fin n) :
    (finiteLinearJaco m c n).outDegree u =
      min n (jacoReachAux m c (u.1 + 1)) - (u.1 + 1) := by
  rw [Digraph.outDegree_eq_card_filter, ← Nat.card_Ico]
  refine Finset.card_bij (fun v _ ↦ v.1) ?_ (fun _ _ _ _ h ↦ Fin.ext h) ?_
  · intro v hv
    obtain ⟨huv, hreach⟩ := (finiteLinearJaco_adj_iff_jacoReachAux m c n u v).mp
      (Finset.mem_filter.mp hv).2
    have hlt_u : u.1 < v.1 := huv
    have hv_lt := v.isLt
    rw [Finset.mem_Ico, lt_min_iff]; omega
  · intro k hk
    rw [Finset.mem_Ico, lt_min_iff] at hk
    exact ⟨⟨k, hk.2.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (finiteLinearJaco_adj_iff_jacoReachAux m c n u _).mpr ⟨Fin.lt_def.mpr hk.1, hk.2.2⟩⟩, rfl⟩

/-- Exact total degree formula in $J_n(mx + c)$ in terms of `jacoReachAux` and `jacoInDegAux`. -/
theorem digraphDegree_finiteLinearJaco_eq (m c n : ℕ) (u : Fin n) :
    digraphDegree (finiteLinearJaco m c n) u =
      min n (jacoReachAux m c (u.1 + 1)) - (u.1 + 1) + jacoInDegAux m c (u.1 + 1) := by
  rw [digraphDegree_eq_outDegree_add_inDegree, outDegree_finiteLinearJaco_eq,
    inDegree_finiteLinearJaco_eq_jacoInDegAux]

/-- When `jacoReachAux m c (u.1 + 1) ≤ n`, vertex `u` retains its full infinite-graph degree
`m * (u.1 + 1) + c` in $J_n(mx + c)$. -/
theorem digraphDegree_finiteLinearJaco_eq_of_jacoReachAux_le {m c n : ℕ} {u : Fin n}
    (h : jacoReachAux m c (u.1 + 1) ≤ n) :
    digraphDegree (finiteLinearJaco m c n) u = m * (u.1 + 1) + c := by
  rw [digraphDegree_finiteLinearJaco_eq, min_eq_right h, jacoReachAux_def]
  have hle : jacoInDegAux m c (u.1 + 1) ≤ m * (u.1 + 1) + c := jacoInDegAux_le m c (by omega)
  omega

/-- When `n ≤ jacoReachAux m c (u.1 + 1)`, vertex `u` sends arcs to all `n - (u.1 + 1)` later
vertices in $J_n(mx + c)$. -/
theorem digraphDegree_finiteLinearJaco_eq_of_le_jacoReachAux {m c n : ℕ} {u : Fin n}
    (h : n ≤ jacoReachAux m c (u.1 + 1)) :
    digraphDegree (finiteLinearJaco m c n) u =
      n - (u.1 + 1) + jacoInDegAux m c (u.1 + 1) := by
  rw [digraphDegree_finiteLinearJaco_eq, min_eq_left h]

/-- General degree bound $d(v_i) \le m i + c$ in $J_n(mx + c)$. -/
theorem digraphDegree_finiteLinearJaco_le (m c n : ℕ) (u : Fin n) :
    digraphDegree (finiteLinearJaco m c n) u ≤ m * (u.1 + 1) + c := by
  rw [digraphDegree_finiteLinearJaco_eq, jacoReachAux_def]
  have hle : jacoInDegAux m c (u.1 + 1) ≤ m * (u.1 + 1) + c := jacoInDegAux_le m c (by omega)
  omega

/-- Degree bound $d(v_i) \le i$ in the standard Jaco digraph $J_n(x)$ (`m = 1, c = 0`). -/
theorem digraphDegree_finiteLinearJaco_one_zero_le (n : ℕ) (u : Fin n) :
    digraphDegree (finiteLinearJaco 1 0 n) u ≤ u.1 + 1 := by
  simpa using digraphDegree_finiteLinearJaco_le 1 0 n u

/-- Explicit evaluation in $J_3(2x)$ showing vertex `0 : Fin 3` ($v_1$) has total degree `2 > 1`. -/
theorem digraphDegree_finiteLinearJaco_two_zero_three :
    digraphDegree (finiteLinearJaco 2 0 3) (0 : Fin 3) = 2 ∧
      (0 : Fin 3).1 + 1 < digraphDegree (finiteLinearJaco 2 0 3) (0 : Fin 3) := by
  have hdeg : digraphDegree (finiteLinearJaco 2 0 3) (0 : Fin 3) = 2 :=
    digraphDegree_finiteLinearJaco_eq_of_jacoReachAux_le (by simp [jacoReachAux_def])
  exact ⟨hdeg, by omega⟩

/-- The underlying undirected linear Jaco graph $J^*_n(mx + c)$ on `Fin n`. -/
def linearJacoGraph (m c n : ℕ) : SimpleGraph (Fin n) :=
  (finiteLinearJaco m c n).toSimpleGraphInclusive
lemma linearJacoGraph_def (m c n : ℕ) :
    linearJacoGraph m c n = (finiteLinearJaco m c n).toSimpleGraphInclusive := rfl

/-- Adjacency in `linearJacoGraph m c n` holds iff an arc exists in either direction in
`finiteLinearJaco m c n`. -/
theorem linearJacoGraph_adj (m c n : ℕ) (u v : Fin n) :
    (linearJacoGraph m c n).Adj u v ↔
      (finiteLinearJaco m c n).Adj u v ∨ (finiteLinearJaco m c n).Adj v u := by
  simp only [linearJacoGraph_def, Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.elim (fun huv ↦ (lt_of_finiteLinearJaco_adj huv).ne)
    (fun hvu ↦ (lt_of_finiteLinearJaco_adj hvu).ne'), h⟩⟩

/-- Decidability of adjacency in `linearJacoGraph m c n`. -/
instance instDecidableRelLinearJacoGraphAdj (m c n : ℕ) :
    DecidableRel (linearJacoGraph m c n).Adj :=
  fun u v ↦ decidable_of_iff
    ((finiteLinearJaco m c n).Adj u v ∨ (finiteLinearJaco m c n).Adj v u)
    (linearJacoGraph_adj m c n u v).symm

/-- The standard finite Jaco digraph $J_n(x) = J_n(1 \cdot x + 0)$ on `Fin n`. -/
abbrev jacoDigraph (n : ℕ) : Digraph (Fin n) := finiteLinearJaco 1 0 n
lemma jacoDigraph_def (n : ℕ) : jacoDigraph n = finiteLinearJaco 1 0 n := rfl

/-- The standard underlying undirected Jaco graph $J^*_n(x)$ on `Fin n`. -/
abbrev jacoGraph (n : ℕ) : SimpleGraph (Fin n) := linearJacoGraph 1 0 n
lemma jacoGraph_def (n : ℕ) : jacoGraph n = linearJacoGraph 1 0 n := rfl

/-- `finiteLinearJaco m c n` is an orientation of `linearJacoGraph m c n`. -/
theorem isOrientationOf_finiteLinearJaco (m c n : ℕ) :
    (finiteLinearJaco m c n).IsOrientationOf (linearJacoGraph m c n) :=
  ⟨isOriented_finiteLinearJaco m c n, rfl⟩

/-- `jacoDigraph n` is an orientation of `jacoGraph n`. -/
theorem isOrientationOf_jacoDigraph (n : ℕ) :
    (jacoDigraph n).IsOrientationOf (jacoGraph n) :=
  isOrientationOf_finiteLinearJaco 1 0 n

@[simp] theorem degree_linearJacoGraph_eq_digraphDegree (m c n : ℕ) (u : Fin n) :
    (linearJacoGraph m c n).degree u = digraphDegree (finiteLinearJaco m c n) u :=
  (digraphDegree_eq_degree_of_isOrientationOf (isOrientationOf_finiteLinearJaco m c n) u).symm

/-- In `linearJacoGraph m c n`, `degree u = outDegree u + inDegree u`. -/
theorem degree_linearJacoGraph_eq_outDegree_add_inDegree (m c n : ℕ) (u : Fin n) :
    (linearJacoGraph m c n).degree u =
      (finiteLinearJaco m c n).outDegree u + (finiteLinearJaco m c n).inDegree u := by
  rw [degree_linearJacoGraph_eq_digraphDegree, digraphDegree_eq_outDegree_add_inDegree]

private theorem jacoInDegAux_and_reach_zero_left (c : ℕ) :
    ∀ u : ℕ, jacoInDegAux 0 c (u + 1) = u % (c + 1) ∧
      jacoReachAux 0 c (u + 1) = (u / (c + 1) + 1) * (c + 1) := by
  intro u
  induction u using Nat.strongRecOn with
  | ind u ih =>
    have hcpos : 0 < c + 1 := Nat.succ_pos c
    have hindeg : jacoInDegAux 0 c (u + 1) = u % (c + 1) := by
      rw [jacoInDegAux_eq_card_filter_jacoReachAux]
      have hset : ((Finset.Ioo 0 (u + 1)).filter fun k ↦ u + 1 ≤ jacoReachAux 0 c k) =
          Finset.Ico ((c + 1) * (u / (c + 1)) + 1) (u + 1) := by
        ext k; simp only [Finset.mem_filter, Finset.mem_Ioo, Finset.mem_Ico]
        constructor
        · rintro ⟨⟨hk0, hku⟩, hreach⟩
          rw [show k = k - 1 + 1 by omega, (ih (k - 1) (by omega)).2] at hreach
          have hdiv_lt : u / (c + 1) < (k - 1) / (c + 1) + 1 :=
            (Nat.div_lt_iff_lt_mul hcpos).mpr (by omega)
          have hmul_le := Nat.mul_le_mul_left (c + 1) (Nat.le_of_lt_succ hdiv_lt)
          have hw_ge := Nat.mul_div_le (k - 1) (c + 1)
          omega
        · rintro ⟨hk_lo, hk_hi⟩
          refine ⟨⟨by omega, hk_hi⟩, ?_⟩
          rw [show k = k - 1 + 1 by omega, (ih (k - 1) (by omega)).2]
          have hdiv_ge : u / (c + 1) ≤ (k - 1) / (c + 1) :=
            (Nat.le_div_iff_mul_le hcpos).mpr (by rw [mul_comm]; omega)
          have hdiv_le : (k - 1) / (c + 1) ≤ u / (c + 1) := Nat.div_le_div_right (by omega)
          rw [le_antisymm hdiv_le hdiv_ge]
          have hlt : u < (u / (c + 1) + 1) * (c + 1) :=
            (Nat.div_lt_iff_lt_mul hcpos).mp (Nat.lt_add_one (u / (c + 1)))
          omega
      rw [hset, Nat.card_Ico]
      have := Nat.div_add_mod u (c + 1); have := Nat.mod_lt u hcpos; omega
    refine ⟨hindeg, ?_⟩
    rw [jacoReachAux_def, hindeg]
    have := Nat.div_add_mod u (c + 1); have := Nat.mod_lt u hcpos
    have : (u / (c + 1) + 1) * (c + 1) = (c + 1) * (u / (c + 1)) + (c + 1) := by ring
    omega

/-- Block characterization of adjacency in $J_n(c)$ (`m = 0`): `(u, v)` is an arc iff `u < v` and
`u.1 / (c + 1) = v.1 / (c + 1)`. -/
theorem finiteLinearJaco_zero_adj_iff (c n : ℕ) (u v : Fin n) :
    (finiteLinearJaco 0 c n).Adj u v ↔ u < v ∧ u.1 / (c + 1) = v.1 / (c + 1) := by
  rw [finiteLinearJaco_adj_iff_jacoReachAux, (jacoInDegAux_and_reach_zero_left c u.1).2]
  refine and_congr_right fun huv ↦ ?_
  have hcpos : 0 < c + 1 := Nat.succ_pos c
  have hle_uv : u.1 / (c + 1) ≤ v.1 / (c + 1) :=
    Nat.div_le_div_right (Fin.lt_def.mp huv).le
  refine ⟨fun h ↦ ?_, fun heq ↦ ?_⟩
  · have := (Nat.div_lt_iff_lt_mul hcpos).mpr (by omega : v.1 < (u.1 / (c + 1) + 1) * (c + 1))
    omega
  · have hv_lt : v.1 < (v.1 / (c + 1) + 1) * (c + 1) :=
      (Nat.div_lt_iff_lt_mul hcpos).mp (Nat.lt_add_one (v.1 / (c + 1)))
    rw [heq]; omega

@[simp] theorem finiteLinearJaco_zero_zero (n : ℕ) : finiteLinearJaco 0 0 n = ⊥ := by
  ext u v
  simp only [finiteLinearJaco_zero_adj_iff, Nat.reduceAdd, Nat.div_one, Digraph.bot_adj, iff_false,
    not_and]
  exact fun huv ↦ (Fin.lt_def.mp huv).ne
@[simp] theorem linearJacoGraph_zero_zero (n : ℕ) : linearJacoGraph 0 0 n = ⊥ := by
  ext u v; simp [linearJacoGraph_adj]

/-- Disjoint union of `n / (c + 1)` transitive tournaments of order `c + 1` and one remainder
transitive tournament of order `n - (c + 1) * (n / (c + 1))`, each block given by
`Digraph.ofLinearOrder`. -/
def disjointTransitiveTournaments (c n : ℕ) :
    Digraph ((Fin (n / (c + 1)) × Fin (c + 1)) ⊕ Fin (n - (c + 1) * (n / (c + 1)))) where
  Adj
    | .inl (q₁, r₁), .inl (q₂, r₂) =>
        q₁ = q₂ ∧ (Digraph.ofLinearOrder (inferInstance : LinearOrder (Fin (c + 1)))).Adj r₁ r₂
    | .inr r₁, .inr r₂ =>
        (Digraph.ofLinearOrder
          (inferInstance : LinearOrder (Fin (n - (c + 1) * (n / (c + 1)))))).Adj r₁ r₂
    | .inl _, .inr _ => False
    | .inr _, .inl _ => False

lemma disjointTransitiveTournaments_def (c n : ℕ) :
    disjointTransitiveTournaments c n =
      ⟨fun x y ↦ match x, y with
        | .inl (q₁, r₁), .inl (q₂, r₂) =>
            q₁ = q₂ ∧ (Digraph.ofLinearOrder (inferInstance : LinearOrder (Fin (c + 1)))).Adj r₁ r₂
        | .inr r₁, .inr r₂ =>
            (Digraph.ofLinearOrder
              (inferInstance : LinearOrder (Fin (n - (c + 1) * (n / (c + 1)))))).Adj r₁ r₂
        | .inl _, .inr _ => False
        | .inr _, .inl _ => False⟩ := rfl

private lemma isTournament_and_isTrans_of_iso_ofLinearOrder {α β : Type*} [LinearOrder α]
    {D : Digraph β} (φ : (Digraph.ofLinearOrder (inferInstance : LinearOrder α)).Iso D) :
    D.IsTournament ∧ IsTrans β D.Adj := by
  refine ⟨φ.isTournament_iff.mp (Digraph.isTournament_ofLinearOrder _), ⟨fun x y z hxy hyz ↦ ?_⟩⟩
  obtain ⟨a, rfl⟩ := φ.surjective x; obtain ⟨b, rfl⟩ := φ.surjective y
  obtain ⟨d, rfl⟩ := φ.surjective z
  exact φ.map_rel_iff.mpr ((Digraph.isTrans_ofLinearOrder _).trans a b d
    (φ.map_rel_iff.mp hxy) (φ.map_rel_iff.mp hyz))

/-- Each full block `Sum.inl (q, ·)` of `disjointTransitiveTournaments c n` is a transitive
tournament. -/
theorem isTournament_and_isTrans_block_disjointTransitiveTournaments (c n : ℕ)
    (q : Fin (n / (c + 1))) :
    ((disjointTransitiveTournaments c n).induce
        (Set.range fun r ↦ Sum.inl (q, r))).IsTournament ∧
      IsTrans _ ((disjointTransitiveTournaments c n).induce
        (Set.range fun r ↦ Sum.inl (q, r))).Adj :=
  isTournament_and_isTrans_of_iso_ofLinearOrder
    { toFun := fun r ↦ ⟨Sum.inl (q, r), ⟨r, rfl⟩⟩
      invFun := fun x ↦ match x.1 with | .inl (_, r) => r | .inr _ => ⟨0, Nat.succ_pos c⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨_, ⟨_, rfl⟩⟩ ↦ rfl
      map_rel_iff' := by intro _ _; simp [Digraph.induce_adj, disjointTransitiveTournaments_def] }

/-- The remainder block `Sum.inr` of `disjointTransitiveTournaments c n` is also a transitive
tournament. -/
theorem isTournament_and_isTrans_remainder_disjointTransitiveTournaments (c n : ℕ) :
    ((disjointTransitiveTournaments c n).induce (Set.range Sum.inr)).IsTournament ∧
      IsTrans _ ((disjointTransitiveTournaments c n).induce (Set.range Sum.inr)).Adj :=
  isTournament_and_isTrans_of_iso_ofLinearOrder
    (α := Fin (n - (c + 1) * (n / (c + 1))))
    { toFun := fun r ↦ ⟨Sum.inr r, ⟨r, rfl⟩⟩
      invFun := fun x ↦ match h : x.1 with
        | .inr r => r
        | .inl _ => False.elim (by obtain ⟨_, hr⟩ := x.2; exact Sum.inr_ne_inl (hr.trans h))
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨_, ⟨_, rfl⟩⟩ ↦ rfl
      map_rel_iff' := by intro _ _; simp [Digraph.induce_adj, disjointTransitiveTournaments_def] }

private lemma mul_add_div_mod {d q r : ℕ} (hr : r < d) :
    (d * q + r) / d = q ∧ (d * q + r) % d = r := by
  have h1 := Nat.add_mul_div_left r q (by omega : 0 < d)
  have h2 := Nat.add_mul_mod_self_left r d q
  rw [Nat.div_eq_of_lt hr, zero_add, add_comm] at h1; rw [Nat.mod_eq_of_lt hr, add_comm] at h2
  exact ⟨h1, h2⟩

/-- Vertex equivalence sending `Fin n` onto the disjoint union of `(c + 1)`-blocks and remainder. -/
def zeroBlockEquiv (c n : ℕ) :
    Fin n ≃ (Fin (n / (c + 1)) × Fin (c + 1)) ⊕ Fin (n - (c + 1) * (n / (c + 1))) where
  toFun u :=
    if hq : u.1 / (c + 1) < n / (c + 1) then
      .inl (⟨u.1 / (c + 1), hq⟩, ⟨u.1 % (c + 1), Nat.mod_lt _ (Nat.succ_pos c)⟩)
    else
      .inr ⟨u.1 % (c + 1), by
        have hle : u.1 / (c + 1) ≤ n / (c + 1) := Nat.div_le_div_right u.isLt.le
        have heq : u.1 / (c + 1) = n / (c + 1) := by omega
        have hdm := Nat.div_add_mod u.1 (c + 1); rw [heq] at hdm; have := u.isLt; omega⟩
  invFun
    | .inl (q, r) => ⟨(c + 1) * q.1 + r.1, by
        have hq1 : q.1 + 1 ≤ n / (c + 1) := q.isLt
        have h1 := Nat.mul_le_mul_left (c + 1) hq1; have h2 := Nat.mul_div_le n (c + 1)
        have h3 := r.isLt; have h4 : (c + 1) * (q.1 + 1) = (c + 1) * q.1 + (c + 1) := by ring
        omega⟩
    | .inr r => ⟨(c + 1) * (n / (c + 1)) + r.1, by
        have := Nat.mul_div_le n (c + 1); have := r.isLt; omega⟩
  left_inv u := by
    dsimp only; have hdm := Nat.div_add_mod u.1 (c + 1)
    split_ifs with hq
    · ext; exact hdm
    · have hle : u.1 / (c + 1) ≤ n / (c + 1) := Nat.div_le_div_right u.isLt.le
      have heq : u.1 / (c + 1) = n / (c + 1) := by omega
      ext; dsimp only; rw [← heq]; exact hdm
  right_inv x := by
    rcases x with ⟨q, r⟩ | r <;> dsimp only
    · obtain ⟨hdiv, hmod⟩ := mul_add_div_mod r.isLt (q := q.1)
      have hlt : ((c + 1) * q.1 + r.1) / (c + 1) < n / (c + 1) := hdiv.symm ▸ q.isLt
      split_ifs; congr 1; ext <;> simp [hdiv, hmod]
    · have hr_lt : r.1 < c + 1 := by
        have h1 := r.isLt; have h2 := Nat.div_add_mod n (c + 1)
        have h3 := Nat.mod_lt n (by omega : 0 < c + 1); omega
      obtain ⟨hdiv, hmod⟩ := mul_add_div_mod hr_lt (q := n / (c + 1))
      have hnlt : ¬ ((c + 1) * (n / (c + 1)) + r.1) / (c + 1) < n / (c + 1) := by omega
      split_ifs; congr 1; ext; exact hmod

/-- Explicit digraph isomorphism between `finiteLinearJaco 0 c n` and
`disjointTransitiveTournaments c n`. -/
def finiteLinearJacoZeroIso (c n : ℕ) :
    (finiteLinearJaco 0 c n).Iso (disjointTransitiveTournaments c n) where
  toEquiv := zeroBlockEquiv c n
  map_rel_iff' := by
    intro u v
    rw [finiteLinearJaco_zero_adj_iff]
    dsimp only [zeroBlockEquiv, Equiv.coe_fn_mk]
    have hdm_u := Nat.div_add_mod u.1 (c + 1)
    have hdm_v := Nat.div_add_mod v.1 (c + 1)
    split_ifs with hqu hqv hqv
    · simp only [disjointTransitiveTournaments_def, Digraph.ofLinearOrder_adj, Fin.ext_iff,
        Fin.lt_def]
      exact ⟨fun ⟨hd, _⟩ ↦ ⟨by rw [hd] at hdm_u; omega, hd⟩,
        fun ⟨_, hd⟩ ↦ ⟨hd, by rw [hd] at hdm_u; omega⟩⟩
    · simp only [disjointTransitiveTournaments_def, false_iff, not_and]
      exact fun _ hd ↦ hqv (hd ▸ hqu)
    · simp only [disjointTransitiveTournaments_def, false_iff, not_and]
      exact fun _ hd ↦ hqu (hd.symm ▸ hqv)
    · have hle_u : u.1 / (c + 1) ≤ n / (c + 1) := Nat.div_le_div_right u.isLt.le
      have hle_v : v.1 / (c + 1) ≤ n / (c + 1) := Nat.div_le_div_right v.isLt.le
      have hd : u.1 / (c + 1) = v.1 / (c + 1) := by omega
      simp only [disjointTransitiveTournaments_def, Digraph.ofLinearOrder_adj, Fin.lt_def, hd,
        and_true]
      rw [hd] at hdm_u; exact ⟨fun _ ↦ by omega, fun _ ↦ by omega⟩

/-- For `m = 0` and `c + 1 < n`, the underlying graph `linearJacoGraph 0 c n` is disconnected. -/
theorem not_connected_linearJacoGraph_zero {c n : ℕ} (h : c + 1 < n) :
    ¬ (linearJacoGraph 0 c n).Connected := by
  have hwalk : ∀ {x y : Fin n}, (linearJacoGraph 0 c n).Walk x y →
      x.1 / (c + 1) = y.1 / (c + 1) := by
    intro x y p
    induction p with
    | nil => rfl
    | cons hadj _ ih =>
      rw [linearJacoGraph_adj, finiteLinearJaco_zero_adj_iff,
        finiteLinearJaco_zero_adj_iff] at hadj
      exact hadj.elim (fun ⟨_, hd⟩ ↦ hd.trans ih) (fun ⟨_, hd⟩ ↦ hd.symm.trans ih)
  intro hconn
  obtain ⟨p⟩ := hconn ⟨0, by omega⟩ ⟨c + 1, h⟩
  have h01 := hwalk p
  simp only [Nat.zero_div, Nat.div_self (Nat.succ_pos c)] at h01
  omega

/-- For `1 ≤ m` and `1 ≤ n`, `linearJacoGraph m c n` is connected. -/
theorem connected_linearJacoGraph {m c n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (linearJacoGraph m c n).Connected := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hreach0 : ∀ k : ℕ, (hk : k < n) → (linearJacoGraph m c n).Reachable ⟨0, hn⟩ ⟨k, hk⟩ := by
    intro k
    induction k with
    | zero => intro _; exact .refl _
    | succ k ih =>
      intro hk
      refine (ih (by omega)).trans (SimpleGraph.Adj.reachable ((linearJacoGraph_adj m c n _ _).mpr
        (.inl ?_)))
      rw [finiteLinearJaco_adj_iff_infiniteLinearJaco]
      have hsucc : finToPNat (⟨k + 1, hk⟩ : Fin n) = finToPNat (⟨k, by omega⟩ : Fin n) + 1 :=
        PNat.eq (by simp)
      rw [hsucc]; exact infiniteLinearJaco_adj_add_one hm _
  exact ⟨fun u v ↦ (hreach0 u.1 u.isLt).symm.trans (hreach0 v.1 v.isLt)⟩

/-- For `1 ≤ n`, the standard underlying Jaco graph `jacoGraph n` is connected. -/
theorem connected_jacoGraph {n : ℕ} (hn : 1 ≤ n) : (jacoGraph n).Connected :=
  connected_linearJacoGraph le_rfl hn

end FiniteLinearJaco

/-! ### 5. Jaconian Set, Prime Jaconian Vertex, Hope Clique, and Extension Structure -/

section JaconianAndExtension

/-- The Jaconian set $\mathbb{J}(J_n(mx + c))$ of vertices attaining the maximum degree in
`linearJacoGraph m c n`. -/
def jaconianVertices (m c n : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun v ↦ (linearJacoGraph m c n).degree v = (linearJacoGraph m c n).maxDegree
lemma jaconianVertices_def (m c n : ℕ) :
    jaconianVertices m c n = Finset.univ.filter fun v ↦
      (linearJacoGraph m c n).degree v = (linearJacoGraph m c n).maxDegree := rfl

@[simp] theorem mem_jaconianVertices_iff {m c n : ℕ} {v : Fin n} :
    v ∈ jaconianVertices m c n ↔
      (linearJacoGraph m c n).degree v = (linearJacoGraph m c n).maxDegree := by
  simp [jaconianVertices_def]

/-- Whenever `0 < n`, `jaconianVertices m c n` is nonempty. -/
theorem jaconianVertices_nonempty (m c n : ℕ) (hn : 0 < n) :
    (jaconianVertices m c n).Nonempty := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨v, hv⟩ := (linearJacoGraph m c n).exists_maximal_degree_vertex
  exact ⟨v, mem_jaconianVertices_iff.mpr hv.symm⟩

/-- The prime Jaconian vertex $v_i$ of $J_n(x)$ (`0 < n`), defined as the minimum-index vertex of
maximum degree in `jacoGraph n`. -/
def primeJaconianVertex (n : ℕ) (hn : 0 < n) : Fin n :=
  (jaconianVertices 1 0 n).min' (jaconianVertices_nonempty 1 0 n hn)
lemma primeJaconianVertex_def (n : ℕ) (hn : 0 < n) :
    primeJaconianVertex n hn =
      (jaconianVertices 1 0 n).min' (jaconianVertices_nonempty 1 0 n hn) := rfl

/-- The prime Jaconian vertex belongs to `jaconianVertices 1 0 n`. -/
theorem primeJaconianVertex_mem_jaconianVertices (n : ℕ) (hn : 0 < n) :
    primeJaconianVertex n hn ∈ jaconianVertices 1 0 n := Finset.min'_mem _ _

/-- The degree of `primeJaconianVertex n hn` in `jacoGraph n` equals `(jacoGraph n).maxDegree`. -/
theorem degree_primeJaconianVertex_eq_maxDegree (n : ℕ) (hn : 0 < n) :
    (jacoGraph n).degree (primeJaconianVertex n hn) = (jacoGraph n).maxDegree :=
  mem_jaconianVertices_iff.mp (primeJaconianVertex_mem_jaconianVertices n hn)

/-- Minimality of `primeJaconianVertex`: every Jaconian vertex of $J_n(x)$ is at least
`primeJaconianVertex n hn`. -/
theorem primeJaconianVertex_le_of_mem_jaconianVertices {n : ℕ} (hn : 0 < n) {v : Fin n}
    (hv : v ∈ jaconianVertices 1 0 n) : primeJaconianVertex n hn ≤ v := Finset.min'_le _ v hv

/-- The set of Hope vertices $\{v_t \mid t > i\}$ strictly beyond the prime Jaconian vertex in
`jacoGraph n`. -/
def hopeVertices (n : ℕ) (hn : 0 < n) : Set (Fin n) := {v : Fin n | primeJaconianVertex n hn < v}
lemma hopeVertices_def (n : ℕ) (hn : 0 < n) :
    hopeVertices n hn = {v : Fin n | primeJaconianVertex n hn < v} := rfl
@[simp] theorem mem_hopeVertices_iff {n : ℕ} (hn : 0 < n) {v : Fin n} :
    v ∈ hopeVertices n hn ↔ primeJaconianVertex n hn < v := .rfl

private theorem primeJaconianVertex_threshold_aux {n : ℕ} (hn : 2 ≤ n) :
    jacoReachAux 1 0 ((primeJaconianVertex n (by omega)).1 + 1) ≤ n ∧
      n + 1 ≤ jacoReachAux 1 0 ((primeJaconianVertex n (by omega)).1 + 2) ∧
      (primeJaconianVertex n (by omega)).1 + 1 < n := by
  let T : Finset (Fin n) := Finset.univ.filter fun u ↦ jacoReachAux 1 0 (u.1 + 1) ≤ n
  have h0_mem : (⟨0, by omega⟩ : Fin n) ∈ T := by simp [T, jacoReachAux_def]; omega
  let w : Fin n := T.max' ⟨⟨0, by omega⟩, h0_mem⟩
  have hw_reach : jacoReachAux 1 0 (w.1 + 1) ≤ n := (Finset.mem_filter.mp (Finset.max'_mem T _)).2
  have hn_reach : n + 1 ≤ jacoReachAux 1 0 n :=
    (infiniteLinearJaco_adj_add_one (m := 1) (c := 0) le_rfl ⟨n, by omega⟩).2
  have hw_lt : w.1 + 1 < n := by
    by_contra hge
    have hwn : w.1 + 1 = n := by have := w.isLt; omega
    rw [hwn] at hw_reach; omega
  have hw_next_reach : n + 1 ≤ jacoReachAux 1 0 (w.1 + 2) := by
    by_contra hle
    have hmem : (⟨w.1 + 1, hw_lt⟩ : Fin n) ∈ T := by
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      change jacoReachAux 1 0 (w.1 + 1 + 1) ≤ n
      have heq2 : w.1 + 1 + 1 = w.1 + 2 := by omega
      rw [heq2]; omega
    have hmax_le : w.1 + 1 ≤ w.1 := Fin.le_def.mp (Finset.le_max' T ⟨w.1 + 1, hw_lt⟩ hmem)
    omega
  have hdeg_eq_of_le : ∀ u : Fin n, u ≤ w → (jacoGraph n).degree u = u.1 + 1 := fun u huw ↦ by
    rw [degree_linearJacoGraph_eq_digraphDegree]
    simpa using digraphDegree_finiteLinearJaco_eq_of_jacoReachAux_le
      ((jacoReachAux_mono 1 0 (Nat.succ_pos u.1) (Nat.add_le_add_right huw 1)).trans hw_reach)
  have hdeg_le_all : ∀ u : Fin n, (jacoGraph n).degree u ≤ w.1 + 1 := fun u ↦ by
    by_cases huw : u ≤ w
    · rw [hdeg_eq_of_le u huw]; exact Nat.add_le_add_right huw 1
    · have hwu : w.1 + 2 ≤ u.1 + 1 := by rw [not_le, Fin.lt_def] at huw; omega
      have hreach_u : n ≤ jacoReachAux 1 0 (u.1 + 1) := by
        have := jacoReachAux_mono 1 0 (by omega) hwu; omega
      rw [degree_linearJacoGraph_eq_digraphDegree,
        digraphDegree_finiteLinearJaco_eq_of_le_jacoReachAux hreach_u]
      have := jacoInDegAux_le_add_sub 1 0 hwu
      have := jacoInDegAux_le 1 0 (i := w.1 + 2) (by omega)
      rw [jacoReachAux_def] at hw_next_reach; have := u.isLt; omega
  have hmax : (jacoGraph n).maxDegree = w.1 + 1 :=
    le_antisymm ((jacoGraph n).maxDegree_le_of_forall_degree_le _ hdeg_le_all)
      (hdeg_eq_of_le w le_rfl ▸ (jacoGraph n).degree_le_maxDegree w)
  have hw_jac : w ∈ jaconianVertices 1 0 n := by
    rw [mem_jaconianVertices_iff]
    exact (hdeg_eq_of_le w le_rfl).trans hmax.symm
  have hp_le_w := primeJaconianVertex_le_of_mem_jaconianVertices (by omega) hw_jac
  have hp_eq_w : primeJaconianVertex n (by omega) = w := by
    refine le_antisymm hp_le_w ?_
    by_contra hlt; rw [not_le] at hlt
    have hp_deg := degree_primeJaconianVertex_eq_maxDegree n (by omega)
    rw [hdeg_eq_of_le _ hp_le_w, hmax] at hp_deg
    have : (primeJaconianVertex n (by omega)).1 < w.1 := hlt; omega
  rw [hp_eq_w]; exact ⟨hw_reach, hw_next_reach, hw_lt⟩

/-- Threshold characterization of the prime Jaconian vertex $v_i$ (`2 ≤ n`). -/
theorem jacoReachAux_primeJaconianVertex_threshold {n : ℕ} (hn : 2 ≤ n) :
    jacoReachAux 1 0 ((primeJaconianVertex n (by omega)).1 + 1) ≤ n ∧
      n + 1 ≤ jacoReachAux 1 0 ((primeJaconianVertex n (by omega)).1 + 2) :=
  ⟨(primeJaconianVertex_threshold_aux hn).1, (primeJaconianVertex_threshold_aux hn).2.1⟩

/-- For `2 ≤ n`, `(primeJaconianVertex n _).1 + 1 < n`. -/
theorem primeJaconianVertex_val_add_one_lt {n : ℕ} (hn : 2 ≤ n) :
    (primeJaconianVertex n (by omega)).1 + 1 < n :=
  (primeJaconianVertex_threshold_aux hn).2.2

/-- Exact degree formula up to the prime Jaconian vertex: for `2 ≤ n` and `u ≤ primeJaconianVertex`,
`(jacoGraph n).degree u = u.1 + 1`. -/
theorem degree_jacoGraph_of_le_primeJaconianVertex {n : ℕ} (hn : 2 ≤ n) {u : Fin n}
    (hu : u ≤ primeJaconianVertex n (by omega)) :
    (jacoGraph n).degree u = u.1 + 1 := by
  rw [degree_linearJacoGraph_eq_digraphDegree]
  have hreach_i := (jacoReachAux_primeJaconianVertex_threshold hn).1
  simpa using digraphDegree_finiteLinearJaco_eq_of_jacoReachAux_le
    ((jacoReachAux_mono 1 0 (Nat.succ_pos u.1) (Nat.add_le_add_right hu 1)).trans hreach_i)

/-- In `jacoGraph n` (`2 ≤ n`), the first vertex `⟨0, _⟩` ($v_1$) has degree `1`. -/
theorem degree_jacoGraph_zero {n : ℕ} (hn : 2 ≤ n) :
    (jacoGraph n).degree ⟨0, by omega⟩ = 1 :=
  degree_jacoGraph_of_le_primeJaconianVertex hn (Fin.le_def.mpr (Nat.zero_le _))

/-- In `jacoGraph n` (`2 ≤ n`), `(jacoGraph n).maxDegree = (primeJaconianVertex n _).1 + 1`. -/
theorem maxDegree_jacoGraph {n : ℕ} (hn : 2 ≤ n) :
    (jacoGraph n).maxDegree = (primeJaconianVertex n (by omega)).1 + 1 := by
  rw [← degree_primeJaconianVertex_eq_maxDegree n (by omega)]
  exact degree_jacoGraph_of_le_primeJaconianVertex hn le_rfl

/-- Beyond the prime Jaconian vertex (`i < t < q`), `(t, q)` is an arc of `jacoDigraph n`. -/
theorem jacoDigraph_adj_of_gt_primeJaconianVertex {n : ℕ} (hn : 2 ≤ n) {t q : Fin n}
    (ht : primeJaconianVertex n (by omega) < t) (htq : t < q) :
    (jacoDigraph n).Adj t q := by
  rw [finiteLinearJaco_adj_iff_jacoReachAux]
  refine ⟨htq, ?_⟩
  have := (jacoReachAux_primeJaconianVertex_threshold hn).2
  have := jacoReachAux_mono 1 0 (u := (primeJaconianVertex n (by omega)).1 + 2)
    (v := t.1 + 1) (by omega) (by rw [Fin.lt_def] at ht; omega)
  have := q.isLt; omega

/-- The Hope vertex set `hopeVertices n _` induces a clique (the Hope graph) in `jacoGraph n`. -/
theorem isClique_hopeVertices_jacoGraph {n : ℕ} (hn : 2 ≤ n) :
    (jacoGraph n).IsClique (hopeVertices n (by omega)) := by
  intro t ht q hq hne
  rw [linearJacoGraph_adj]
  exact (lt_or_gt_of_ne hne).imp (jacoDigraph_adj_of_gt_primeJaconianVertex hn ht)
    (jacoDigraph_adj_of_gt_primeJaconianVertex hn hq)

/-- Any two distinct Hope vertices (`i < t`, `i < q`, `t ≠ q`) are adjacent in `jacoGraph n`. -/
theorem jacoGraph_adj_of_gt_primeJaconianVertex {n : ℕ} (hn : 2 ≤ n) {t q : Fin n}
    (ht : primeJaconianVertex n (by omega) < t) (hq : primeJaconianVertex n (by omega) < q)
    (hne : t ≠ q) : (jacoGraph n).Adj t q :=
  isClique_hopeVertices_jacoGraph hn ht hq hne

/-- Any two distinct Hope vertices (`i < t < q`) lie at distance `1` in `jacoGraph n`. -/
theorem dist_jacoGraph_of_gt_primeJaconianVertex {n : ℕ} (hn : 2 ≤ n) {t q : Fin n}
    (ht : primeJaconianVertex n (by omega) < t) (htq : t < q) :
    (jacoGraph n).dist t q = 1 :=
  SimpleGraph.dist_eq_one_iff_adj.mpr
    (jacoGraph_adj_of_gt_primeJaconianVertex hn ht (ht.trans htq) htq.ne)

/-- The first Hope vertex $v_{i+1}$ immediately following `primeJaconianVertex` (`2 ≤ n`). -/
def firstHopeVertex (n : ℕ) (hn : 2 ≤ n) : Fin n :=
  ⟨(primeJaconianVertex n (by omega)).1 + 1, primeJaconianVertex_val_add_one_lt hn⟩
lemma firstHopeVertex_def (n : ℕ) (hn : 2 ≤ n) :
    firstHopeVertex n hn =
      ⟨(primeJaconianVertex n (by omega)).1 + 1, primeJaconianVertex_val_add_one_lt hn⟩ := rfl
@[simp] theorem val_firstHopeVertex (n : ℕ) (hn : 2 ≤ n) :
    (firstHopeVertex n hn).1 = (primeJaconianVertex n (by omega)).1 + 1 := rfl

/-- `primeJaconianVertex` strictly precedes `firstHopeVertex`. -/
theorem primeJaconianVertex_lt_firstHopeVertex {n : ℕ} (hn : 2 ≤ n) :
    primeJaconianVertex n (by omega) < firstHopeVertex n hn := by
  rw [Fin.lt_def, val_firstHopeVertex]; omega

/-- Induced-subgraph embedding `jacoGraph n ↪g jacoGraph (n + 1)` along `Fin.castSucc`. -/
def jacoGraphCastSuccEmbedding (n : ℕ) : jacoGraph n ↪g jacoGraph (n + 1) where
  toFun := Fin.castSucc
  inj' := Fin.castSucc_injective n
  map_rel_iff' := by
    intro u v
    simp only [Function.Embedding.coeFn_mk, linearJacoGraph_adj,
      finiteLinearJaco_adj_iff_jacoReachAux, Fin.castSucc_lt_castSucc_iff, Fin.val_castSucc]
@[simp] theorem jacoGraphCastSuccEmbedding_apply (n : ℕ) (u : Fin n) :
    jacoGraphCastSuccEmbedding n u = u.castSucc := rfl

/-- Adjacency to the newly added vertex `Fin.last n` ($v_{n+1}$) in `jacoGraph (n + 1)` (`2 ≤ n`):
`u.castSucc` is adjacent to `Fin.last n` if and only if `primeJaconianVertex n _ < u`. -/
theorem jacoGraph_adj_castSucc_last_iff {n : ℕ} (hn : 2 ≤ n) (u : Fin n) :
    (jacoGraph (n + 1)).Adj u.castSucc (Fin.last n) ↔
      primeJaconianVertex n (by omega) < u := by
  rw [linearJacoGraph_adj, finiteLinearJaco_adj_iff_jacoReachAux,
    finiteLinearJaco_adj_iff_jacoReachAux]
  simp only [Fin.castSucc_lt_last u, not_lt_of_gt (Fin.castSucc_lt_last u), false_and, or_false,
    true_and, Fin.val_castSucc, Fin.val_last]
  obtain ⟨hle, hge⟩ := jacoReachAux_primeJaconianVertex_threshold hn
  refine ⟨fun hreach ↦ ?_, fun hgt ↦ ?_⟩
  · by_contra hnot; rw [not_lt] at hnot
    have hmono := jacoReachAux_mono 1 0 (u := u.1 + 1)
      (v := (primeJaconianVertex n (by omega)).1 + 1) (Nat.succ_pos u.1)
      (Nat.add_le_add_right hnot 1)
    omega
  · have hmono := jacoReachAux_mono 1 0 (u := (primeJaconianVertex n (by omega)).1 + 2)
      (v := u.1 + 1) (by omega) (by rw [Fin.lt_def] at hgt; omega)
    omega

private lemma degree_jacoGraph_succ_castSucc_aux {n : ℕ} (hn : 2 ≤ n) (u : Fin n) :
    (jacoGraph (n + 1)).degree u.castSucc =
      (jacoGraph n).degree u +
        if primeJaconianVertex n (by omega) < u then 1 else 0 := by
  simp only [← SimpleGraph.card_neighborFinset_eq_degree]
  have hpart : (jacoGraph (n + 1)).neighborFinset u.castSucc =
      ((jacoGraph n).neighborFinset u).map ⟨Fin.castSucc, Fin.castSucc_injective n⟩ ∪
        if primeJaconianVertex n (by omega) < u then {Fin.last n} else ∅ := by
    ext w; refine Fin.lastCases ?_ ?_ w
    · simp only [SimpleGraph.mem_neighborFinset, jacoGraph_adj_castSucc_last_iff hn u,
        Finset.mem_union, Finset.mem_map]
      split_ifs with hgt <;> simp [hgt, Fin.castSucc_ne_last]
    · intro v
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_union, Finset.mem_map,
        Function.Embedding.coeFn_mk, Fin.castSucc_inj, exists_eq_right]
      have hiff := (jacoGraphCastSuccEmbedding n).map_adj_iff (v := u) (w := v)
      simp only [jacoGraphCastSuccEmbedding_apply] at hiff
      rw [hiff]; split_ifs <;> simp [Fin.castSucc_ne_last]
  rw [hpart]; split_ifs with hgt
  · rw [Finset.card_union_of_disjoint] <;> simp [Fin.castSucc_ne_last]
  · simp

/-- For `u ≤ primeJaconianVertex`, extending $J^*_n(x)$ to $J^*_{n+1}(x)$ leaves the degree of `u`
unchanged. -/
theorem degree_jacoGraph_succ_castSucc_of_le {n : ℕ} (hn : 2 ≤ n) {u : Fin n}
    (hu : u ≤ primeJaconianVertex n (by omega)) :
    (jacoGraph (n + 1)).degree u.castSucc = (jacoGraph n).degree u := by
  rw [degree_jacoGraph_succ_castSucc_aux hn u]
  split_ifs with hlt
  · exact (not_lt_of_ge hu hlt).elim
  · omega

/-- For `primeJaconianVertex < u`, extending $J^*_n(x)$ to $J^*_{n+1}(x)$ increments the degree of
`u` by `1`. -/
theorem degree_jacoGraph_succ_castSucc_of_gt {n : ℕ} (hn : 2 ≤ n) {u : Fin n}
    (hu : primeJaconianVertex n (by omega) < u) :
    (jacoGraph (n + 1)).degree u.castSucc = (jacoGraph n).degree u + 1 := by
  rw [degree_jacoGraph_succ_castSucc_aux hn u]
  split_ifs with hlt
  · rfl
  · exact (hlt hu).elim

/-- In `jacoGraph (n + 1)` (`2 ≤ n`), `Fin.last n` ($v_{n+1}$) has degree `n - (i.1 + 1)`. -/
theorem degree_jacoGraph_succ_last {n : ℕ} (hn : 2 ≤ n) :
    (jacoGraph (n + 1)).degree (Fin.last n) =
      n - ((primeJaconianVertex n (by omega)).1 + 1) := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hset : (jacoGraph (n + 1)).neighborFinset (Fin.last n) =
      (Finset.Ioi (primeJaconianVertex n (by omega))).map
        ⟨Fin.castSucc, Fin.castSucc_injective n⟩ := by
    ext w; refine Fin.lastCases (by simp [Fin.castSucc_ne_last]) (fun u ↦ ?_) w
    simp [SimpleGraph.mem_neighborFinset, SimpleGraph.adj_comm,
      jacoGraph_adj_castSucc_last_iff hn u]
  rw [hset, Finset.card_map, Fin.card_Ioi]; omega

private lemma exists_walk_jacoGraph_le_of_succ {n : ℕ} (hn : 2 ≤ n) :
    ∀ k : ℕ, ∀ {x y : Fin (n + 1)} (p : (jacoGraph (n + 1)).Walk x y) (u v : Fin n),
      x = u.castSucc → y = v.castSucc → p.length ≤ k →
        ∃ q : (jacoGraph n).Walk u v, q.length ≤ p.length := by
  intro k
  induction k with
  | zero =>
    intro x y p u v hx hy hp0
    cases p with
    | nil =>
      obtain rfl : u = v := Fin.castSucc_injective n (hx.symm.trans hy)
      exact ⟨.nil, le_rfl⟩
    | cons _ _ => simp at hp0
  | succ k ih =>
    intro x y p u v hx hy hpk
    cases p with
    | nil =>
      obtain rfl : u = v := Fin.castSucc_injective n (hx.symm.trans hy)
      exact ⟨.nil, le_rfl⟩
    | @cons _ w _ h₁ p₁ =>
      subst hx
      simp only [SimpleGraph.Walk.length_cons] at hpk ⊢
      refine Fin.lastCases ?_ ?_ w h₁ p₁ hpk
      · intro h₁_last p₁_last hpk_last
        have hu_gt := (jacoGraph_adj_castSucc_last_iff hn u).mp h₁_last
        cases p₁_last with
        | nil => exact (Fin.castSucc_ne_last v hy.symm).elim
        | @cons _ z _ h₂ p₂ =>
          simp only [SimpleGraph.Walk.length_cons] at hpk_last ⊢
          refine Fin.lastCases
            (fun h₂_self _ _ ↦ ((jacoGraph (n + 1)).loopless.irrefl _ h₂_self).elim)
            (fun u' h₂_cast p₂_cast hpk_cast ↦ ?_) z h₂ p₂ hpk_last
          have hu'_gt := (jacoGraph_adj_castSucc_last_iff hn u').mp h₂_cast.symm
          obtain ⟨q₂, hq₂⟩ := ih p₂_cast u' v rfl hy (by omega)
          by_cases huu' : u = u'
          · subst huu'; exact ⟨q₂, by omega⟩
          · exact ⟨.cons (jacoGraph_adj_of_gt_primeJaconianVertex hn hu_gt hu'_gt huu') q₂,
              by simp only [SimpleGraph.Walk.length_cons]; omega⟩
      · intro w' h₁_cast p₁_cast hpk_cast
        obtain ⟨q₁, hq₁⟩ := ih p₁_cast w' v rfl hy (by omega)
        exact ⟨.cons ((jacoGraphCastSuccEmbedding n).map_adj_iff.mp h₁_cast) q₁,
          by simp only [SimpleGraph.Walk.length_cons]; omega⟩

/-- Isometric embedding property: for `2 ≤ n`, distances between existing vertices in `Fin n` are
unchanged on passing from `jacoGraph n` to `jacoGraph (n + 1)`. -/
theorem dist_jacoGraph_succ_castSucc {n : ℕ} (hn : 2 ≤ n) (u v : Fin n) :
    (jacoGraph (n + 1)).dist u.castSucc v.castSucc = (jacoGraph n).dist u v := by
  have hconn_n := connected_jacoGraph (n := n) (by omega)
  have hconn_s := connected_jacoGraph (n := n + 1) (by omega)
  refine le_antisymm ((jacoGraphCastSuccEmbedding n).toHom.dist_le (hconn_n u v)) ?_
  obtain ⟨p, hp⟩ := hconn_s.exists_walk_length_eq_dist u.castSucc v.castSucc
  obtain ⟨q, hq⟩ := exists_walk_jacoGraph_le_of_succ hn p.length p u v rfl rfl le_rfl
  exact ((jacoGraph n).dist_le q).trans (hq.trans hp.le)

/-- For `2 ≤ n` and any Hope vertex `t > primeJaconianVertex`, the distance in `jacoGraph (n + 1)`
between `t.castSucc` and `Fin.last n` is `1`. -/
theorem dist_jacoGraph_succ_castSucc_last_of_gt {n : ℕ} (hn : 2 ≤ n) {t : Fin n}
    (ht : primeJaconianVertex n (by omega) < t) :
    (jacoGraph (n + 1)).dist t.castSucc (Fin.last n) = 1 :=
  SimpleGraph.dist_eq_one_iff_adj.mpr ((jacoGraph_adj_castSucc_last_iff hn t).mpr ht)

/-- In `jacoGraph n` (`2 ≤ n`), `firstHopeVertex n hn` achieves the minimum distance from any vertex
`k ≤ primeJaconianVertex` to any Hope vertex `t > primeJaconianVertex`. -/
theorem dist_jacoGraph_firstHopeVertex_le {n : ℕ} (hn : 2 ≤ n) {k t : Fin n}
    (hk : k ≤ primeJaconianVertex n (by omega))
    (ht : primeJaconianVertex n (by omega) < t) :
    (jacoGraph n).dist k (firstHopeVertex n hn) ≤ (jacoGraph n).dist k t := by
  have hwalk : ∀ {u z : Fin n} (p : (jacoGraph n).Walk u z),
      u ≤ primeJaconianVertex n (by omega) → primeJaconianVertex n (by omega) < z →
        ∃ q : (jacoGraph n).Walk u (firstHopeVertex n hn), q.length ≤ p.length := by
    intro u z p
    induction p with
    | nil => exact fun hu hz ↦ (not_lt_of_ge hu hz).elim
    | @cons u w _ hadj _ ih =>
      intro hu hz
      by_cases hw : w ≤ primeJaconianVertex n (by omega)
      · obtain ⟨q, hq⟩ := ih hw hz; exact ⟨.cons hadj q, Nat.succ_le_succ hq⟩
      · rw [not_le] at hw
        have h_uw : u < w := lt_of_le_of_lt hu hw
        have hadj_dir : (finiteLinearJaco 1 0 n).Adj u w :=
          ((linearJacoGraph_adj 1 0 n u w).mp hadj).resolve_right
            fun hrev ↦ lt_asymm h_uw (lt_of_finiteLinearJaco_adj hrev)
        rw [finiteLinearJaco_adj_iff_jacoReachAux] at hadj_dir
        have hh_le_w : (firstHopeVertex n hn).1 + 1 ≤ w.1 + 1 := by
          rw [val_firstHopeVertex]; rw [Fin.lt_def] at hw; omega
        have hadj_uh : (jacoGraph n).Adj u (firstHopeVertex n hn) :=
          (linearJacoGraph_adj 1 0 n _ _).mpr (.inl ((finiteLinearJaco_adj_iff_jacoReachAux 1 0 n
            _ _).mpr ⟨lt_of_le_of_lt hu (primeJaconianVertex_lt_firstHopeVertex hn),
              hh_le_w.trans hadj_dir.2⟩))
        exact ⟨.cons hadj_uh .nil, by simp⟩
  obtain ⟨p, hp⟩ := (connected_jacoGraph (n := n) (by omega)).exists_walk_length_eq_dist k t
  obtain ⟨q, hq⟩ := hwalk p hk ht
  exact ((jacoGraph n).dist_le q).trans (hq.trans hp.le)

/-- Helper extracting the first step from `Fin.last n` to `k.castSucc` along any walk. -/
private lemma walk_from_last_first_step {n : ℕ} {x y : Fin (n + 1)}
    (p : (jacoGraph (n + 1)).Walk x y) (k : Fin n) (hx : x = Fin.last n) (hy : y = k.castSucc) :
    ∃ t : Fin n, (jacoGraph (n + 1)).Adj (Fin.last n) t.castSucc ∧
      (jacoGraph (n + 1)).dist t.castSucc k.castSucc + 1 ≤ p.length := by
  cases p with
  | nil => exact (Fin.castSucc_ne_last k (hy.symm.trans hx)).elim
  | @cons _ w _ hadj q =>
    subst hx hy
    simp only [SimpleGraph.Walk.length_cons]
    refine Fin.lastCases
      (fun hself _ ↦ ((jacoGraph (n + 1)).loopless.irrefl _ hself).elim)
      (fun t hadj_t q_t ↦ ⟨t, hadj_t, Nat.succ_le_succ ((jacoGraph (n + 1)).dist_le q_t)⟩)
      w hadj q

/-- For `2 ≤ n` and `k ≤ primeJaconianVertex`, the distance from `k.castSucc` to `Fin.last n` in
`jacoGraph (n + 1)` equals `(jacoGraph n).dist k (firstHopeVertex n hn) + 1`. -/
theorem dist_jacoGraph_succ_castSucc_last_of_le {n : ℕ} (hn : 2 ≤ n) {k : Fin n}
    (hk : k ≤ primeJaconianVertex n (by omega)) :
    (jacoGraph (n + 1)).dist k.castSucc (Fin.last n) =
      (jacoGraph n).dist k (firstHopeVertex n hn) + 1 := by
  have hconn_s := connected_jacoGraph (n := n + 1) (by omega)
  refine le_antisymm ?_ ?_
  · calc
      (jacoGraph (n + 1)).dist k.castSucc (Fin.last n)
        ≤ (jacoGraph (n + 1)).dist k.castSucc (firstHopeVertex n hn).castSucc +
            (jacoGraph (n + 1)).dist (firstHopeVertex n hn).castSucc (Fin.last n) :=
          hconn_s.dist_triangle
      _ = (jacoGraph n).dist k (firstHopeVertex n hn) + 1 := by
          rw [dist_jacoGraph_succ_castSucc hn,
            dist_jacoGraph_succ_castSucc_last_of_gt hn (primeJaconianVertex_lt_firstHopeVertex hn)]
  · obtain ⟨p, hp⟩ := hconn_s.exists_walk_length_eq_dist (Fin.last n) k.castSucc
    rw [SimpleGraph.dist_comm] at hp
    obtain ⟨t, hadj_t, hlen⟩ := walk_from_last_first_step p k rfl rfl
    have ht_gt := (jacoGraph_adj_castSucc_last_iff hn t).mp hadj_t.symm
    rw [dist_jacoGraph_succ_castSucc hn, SimpleGraph.dist_comm] at hlen
    have := dist_jacoGraph_firstHopeVertex_le hn hk ht_gt; omega

/-- In `jacoGraph n` (`2 ≤ n`), vertices `0` ($v_1$) and `1` ($v_2$) are adjacent. -/
theorem jacoGraph_adj_zero_one {n : ℕ} (hn : 2 ≤ n) :
    (jacoGraph n).Adj ⟨0, by omega⟩ ⟨1, hn⟩ :=
  (linearJacoGraph_adj 1 0 n _ _).mpr (.inl ((finiteLinearJaco_adj_iff_jacoReachAux 1 0 n _ _).mpr
    ⟨Fin.lt_def.mpr zero_lt_one, by simp [jacoReachAux_def]⟩))

/-- For `3 ≤ n`, `1 ≤ (primeJaconianVertex n _).1` (so `(jacoGraph n).maxDegree ≥ 2`). -/
theorem one_le_primeJaconianVertex_val {n : ℕ} (hn : 3 ≤ n) :
    1 ≤ (primeJaconianVertex n (by omega)).1 := by
  have hmax : 2 ≤ (jacoGraph n).maxDegree := by
    refine le_trans ?_ ((jacoGraph n).degree_le_maxDegree ⟨1, by omega⟩)
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hlt12 : (⟨1, by omega⟩ : Fin n) < ⟨2, hn⟩ := Fin.mk_lt_mk.mpr (by omega)
    have h0 : (⟨0, by omega⟩ : Fin n) ∈ (jacoGraph n).neighborFinset ⟨1, by omega⟩ :=
      (SimpleGraph.mem_neighborFinset _ _ _).mpr (jacoGraph_adj_zero_one (by omega)).symm
    have h2 : (⟨2, hn⟩ : Fin n) ∈ (jacoGraph n).neighborFinset ⟨1, by omega⟩ :=
      (SimpleGraph.mem_neighborFinset _ _ _).mpr ((linearJacoGraph_adj 1 0 n _ _).mpr (.inl
        ((finiteLinearJaco_adj_iff_jacoReachAux 1 0 n _ _).mpr
          ⟨hlt12, (infiniteLinearJaco_adj_add_one (m := 1) (c := 0) le_rfl 2).2⟩)))
    have hsub : ({⟨0, by omega⟩, ⟨2, hn⟩} : Finset (Fin n)) ⊆
        (jacoGraph n).neighborFinset ⟨1, by omega⟩ := fun x hx ↦
      (Finset.mem_insert.mp hx).elim (fun h ↦ h ▸ h0) (fun h ↦ Finset.mem_singleton.mp h ▸ h2)
    exact (by simp : 2 = ({⟨0, by omega⟩, ⟨2, hn⟩} : Finset (Fin n)).card).trans_le
      (Finset.card_le_card hsub)
  rw [maxDegree_jacoGraph (by omega)] at hmax; omega

/-- Exact degree formula above the prime Jaconian vertex (`2 ≤ n`, `primeJaconianVertex < t`). -/
theorem degree_jacoGraph_of_gt_primeJaconianVertex {n : ℕ} (hn : 2 ≤ n) {t : Fin n}
    (ht : primeJaconianVertex n (by omega) < t) :
    (jacoGraph n).degree t = n - (t.1 + 1) + (jacoDigraph n).inDegree t := by
  have hthresh := (jacoReachAux_primeJaconianVertex_threshold hn).2
  have hmono := jacoReachAux_mono 1 0 (u := (primeJaconianVertex n (by omega)).1 + 2)
    (v := t.1 + 1) (by omega) (by rw [Fin.lt_def] at ht; omega)
  rw [degree_linearJacoGraph_eq_digraphDegree,
    digraphDegree_finiteLinearJaco_eq_of_le_jacoReachAux (by omega),
    inDegree_finiteLinearJaco_eq_jacoInDegAux]

/-- Handshaking identity on `jacoGraph n` and orientation arc-count bridge. -/
theorem sum_degrees_jacoGraph_eq_twice_card_edges (n : ℕ) :
    ∑ u : Fin n, (jacoGraph n).degree u = 2 * #(jacoGraph n).edgeFinset ∧
      #(jacoGraph n).edgeFinset = (jacoDigraph n).arcCount :=
  ⟨(jacoGraph n).sum_degrees_eq_twice_card_edges,
    (isOrientationOf_jacoDigraph n).arcCount_eq_card_edgeFinset.symm⟩

end JaconianAndExtension

end Papers.arxiv_1502_07093
