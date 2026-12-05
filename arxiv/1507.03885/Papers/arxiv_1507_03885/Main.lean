module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaspars Balodis, Jānis Iraids, "Quantum
   Lower Bound for Graph Collision Implies Lower Bound for Triangle Detection",
   arXiv:1507.03885, https://arxiv.org/abs/1507.03885. Original paper copyright (c) 2015 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import PaperLib.Computability.QueryComplexity.QuantumComposition
import Mathlib.Data.Finset.Powerset

/-!
# Quantum Lower Bound for Graph Collision Implies Lower Bound for Triangle Detection

Complete Lean 4 formalization of Kaspars Balodis and Jānis Iraids, *"Quantum Lower Bound for Graph
Collision Implies Lower Bound for Triangle Detection"* (`arXiv:1507.03885`, `gc_triangle.tex`),
verified strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with
zero megatheorem axioms.

## Source correspondence (`gc_triangle.tex`, `arXiv:1507.03885`)

* **Definition 1** (`gc_triangle.tex:46-49`, `\textsc{Triangle}`): `HasTriangle`,
  `graphOfEdgeBits`, `edgeBitsOfGraph`, `simpleGraphEquivBitString`, `triangleProblem`,
  `triangleQueryComplexity`, plus exact query-count equivalence with the symmetric irreflexive
  `n × n` adjacency-matrix oracle (`IsUndirectedAdjMatrix`, `triangleAdjMatrixFn`,
  `IsTriangleAdjMatrixComputable`, `isTriangleAdjMatrixComputable_iff`,
  `triangleAdjMatrixQueryComplexity_eq`) and vertex-count monotonicity
  (`triangleQueryComplexity_mono`).
* **Definition 2** (`gc_triangle.tex:55-61`, `\textsc{Graph-Collision}_G` and
  `Q(\textsc{Graph-Collision})`): `IsMarked`, `HasGraphCollision`, `graphCollision`,
  `graphCollisionQueryComplexity`, `exists_graph_eq_graphCollisionQueryComplexity`.
* **Reduction construction** (`gc_triangle.tex:88-202` and Fig. 1 `gc_triangle.tex:102-193`):
  Mathlib's bipartite double cover `SimpleGraph.bipartiteDoubleCover` (`G_2`), `liftMarking`,
  `hasGraphCollision_bipartiteDoubleCover_iff`, `cliqueFree_three_bipartiteDoubleCover`, the
  `3n`-vertex graph `reductionGraph` (`G'`), `triangle_vertices_in_reductionGraph`,
  `adj_triple_reductionGraph_iff`, `hasTriangle_reductionGraph_iff`, the zero-overhead literal
  projection `reductionProjection`, `triangleProblem_comp_reductionProjection`,
  `boundedQueryComplexity_or_compose_graphCollision_le`, and the 5-vertex `figure1Graph` check.
* **Theorem 2** (`gc_triangle.tex:204-210`, Reichardt 2011, Theorem 1.5):
  `reichardt_composition` (`Q_2(f • g) = Θ(Q_2(f) Q_2(g))`, proved under standard Lean axioms in
  `PaperLib.Computability.QueryComplexity.QuantumComposition`).
* **Theorem 1** (`gc_triangle.tex:84-86`): `theorem_1`, `theorem_1_of_ge`, `theorem_1_omega`, plus
  unconditional intended-domain non-vacuity and `Ω(√n)` / `Ω(n)` search lower bounds
  (`sqrt_sub_one_le_four_mul_graphCollision_top`, `theorem_1_nonvacuity`).
* **Corollary 1** (`gc_triangle.tex:217-219`): `corollary_1` (`Q_2(GC) = ω(√n) → Q_2(Triangle) =
  ω(n)` via `Asymptotics.IsLittleO`) and `corollary_1_not_isBigO` (`Q_2(GC) ≠ O(√n) →
  Q_2(Triangle) ≠ O(n)` via `¬Asymptotics.IsBigO`).
-/

public section

namespace Papers.arxiv_1507_03885

open Finset SimpleGraph Asymptotics Filter Cslib Cslib.Quantum PaperLib PaperLib.QuantumQuery

/-! ### Section 1, Definition 1: The `TRIANGLE` problem (`gc_triangle.tex:46-49`) -/

/-- Strictly ordered vertex pairs `(u, v)` with `u < v` in `Fin n`, indexing the `n.choose 2`
potential undirected edges of an `n`-vertex simple graph. -/
abbrev EdgePair (n : ℕ) : Type :=
  {p : Fin n × Fin n // p.1 < p.2}

private theorem card_edgePair (n : ℕ) : Fintype.card (EdgePair n) = n.choose 2 := by
  let S2 := {s : Finset (Fin n) // #s = 2}
  have heq : Fintype.card (EdgePair n) = Fintype.card S2 := by
    refine Fintype.card_congr
      { toFun := fun ⟨⟨u, v⟩, h⟩ ↦ ⟨{u, v}, card_pair h.ne⟩
        invFun := fun ⟨s, hs⟩ ↦
          have hne : s.Nonempty := card_pos.1 (by omega)
          ⟨(s.min' hne, s.max' hne), by
            refine lt_of_le_of_ne (min'_le s _ (max'_mem s hne)) fun heq ↦ ?_
            have hsub : s = {s.min' hne} := eq_singleton_iff_unique_mem.2
              ⟨min'_mem s hne, fun x hx ↦
                le_antisymm ((le_max' s x hx).trans_eq heq.symm) (min'_le s x hx)⟩
            have : #s = 1 := by rw [hsub, card_singleton]
            omega⟩
        left_inv := fun ⟨⟨u, v⟩, h⟩ ↦ by
          apply Subtype.ext
          apply Prod.ext
          · exact min'_insert u {v} (singleton_nonempty v) |>.trans (min_eq_left h.le)
          · exact max'_insert u {v} (singleton_nonempty v) |>.trans (max_eq_right h.le)
        right_inv := fun ⟨s, hs⟩ ↦ by
          apply Subtype.ext
          obtain ⟨a, b, hab, rfl⟩ := card_eq_two.1 hs
          dsimp only
          rw [min'_insert a {b} (singleton_nonempty b), max'_insert a {b} (singleton_nonempty b),
            min'_singleton, max'_singleton]
          rcases lt_or_gt_of_ne hab with h | h
          · rw [min_eq_left h.le, max_eq_right h.le]
          · rw [min_eq_right h.le, max_eq_left h.le, pair_comm] }
  have hS2 : Fintype.card S2 = #((univ : Finset (Fin n)).powersetCard 2) := by
    rw [← Fintype.card_coe]
    exact Fintype.card_congr (Equiv.subtypeEquivRight fun s ↦ by simp [mem_powersetCard])
  rw [heq, hS2, card_powersetCard, card_univ, Fintype.card_fin]

/-- Canonical bijection between strictly ordered edge pairs of `Fin n` and `Fin (n.choose 2)`. -/
noncomputable def edgeIndexEquiv (n : ℕ) : EdgePair n ≃ Fin (n.choose 2) :=
  Fintype.equivFinOfCardEq (card_edgePair n)

/-- Canonical unordered edge index in `Fin (n.choose 2)` associated to distinct `u ≠ v : Fin n`. -/
noncomputable def unorderedEdgeIndex {n : ℕ} {u v : Fin n} (h : u ≠ v) : Fin (n.choose 2) :=
  if hlt : u < v then
    edgeIndexEquiv n ⟨(u, v), hlt⟩
  else
    edgeIndexEquiv n ⟨(v, u), lt_of_le_of_ne (not_lt.1 hlt) h.symm⟩

/-- `unorderedEdgeIndex` is symmetric in the two endpoints. -/
theorem unorderedEdgeIndex_symm {n : ℕ} {u v : Fin n} (h : u ≠ v) :
    unorderedEdgeIndex h.symm = unorderedEdgeIndex h := by
  simp only [unorderedEdgeIndex]
  rcases lt_or_gt_of_ne h with hlt | hgt
  · simp [hlt, not_lt.2 hlt.le]
  · simp [hgt, not_lt.2 hgt.le]

/-- For `u < v`, `unorderedEdgeIndex` agrees with `edgeIndexEquiv n ⟨(u, v), hlt⟩`. -/
@[simp]
theorem unorderedEdgeIndex_of_lt {n : ℕ} {u v : Fin n} (hlt : u < v) :
    unorderedEdgeIndex hlt.ne = edgeIndexEquiv n ⟨(u, v), hlt⟩ := by
  simp [unorderedEdgeIndex, hlt]

/-- Decode an edge-indicator bitstring `x : BitString (n.choose 2)` as an `n`-vertex undirected
simple graph `SimpleGraph (Fin n)`. -/
def graphOfEdgeBits (n : ℕ) (x : BitString (n.choose 2)) : SimpleGraph (Fin n) where
  Adj u v := ∃ h : u ≠ v, x (unorderedEdgeIndex h) = true
  symm := ⟨fun _ _ ⟨h, hx⟩ ↦ ⟨h.symm, (unorderedEdgeIndex_symm h).symm ▸ hx⟩⟩
  loopless := ⟨fun _ ⟨h, _⟩ ↦ h rfl⟩

/-- Adjacency characterization of `graphOfEdgeBits n x`. -/
theorem graphOfEdgeBits_adj {n : ℕ} (x : BitString (n.choose 2)) (u v : Fin n) :
    (graphOfEdgeBits n x).Adj u v ↔ ∃ h : u ≠ v, x (unorderedEdgeIndex h) = true := by
  rfl

/-- Encode an `n`-vertex simple graph `G : SimpleGraph (Fin n)` as its edge-indicator bitstring in
`BitString (n.choose 2)`. -/
noncomputable def edgeBitsOfGraph {n : ℕ} (G : SimpleGraph (Fin n)) : BitString (n.choose 2) := by
  classical
  exact fun e ↦ decide (G.Adj ((edgeIndexEquiv n).symm e).1.1 ((edgeIndexEquiv n).symm e).1.2)

/-- `edgeBitsOfGraph` and `graphOfEdgeBits` form a canonical bijection between `n`-vertex simple
graphs and `BitString (n.choose 2)`. -/
noncomputable def simpleGraphEquivBitString (n : ℕ) :
    SimpleGraph (Fin n) ≃ BitString (n.choose 2) where
  toFun := edgeBitsOfGraph
  invFun := graphOfEdgeBits n
  left_inv G := by
    classical
    ext u v
    simp only [graphOfEdgeBits_adj, edgeBitsOfGraph, unorderedEdgeIndex]
    refine ⟨fun ⟨h, hx⟩ ↦ ?_, fun hadj ↦ ⟨G.ne_of_adj hadj, ?_⟩⟩
    · split_ifs at hx with hlt
      · simpa using hx
      · exact SimpleGraph.adj_symm G (by simpa using hx)
    · split_ifs with hlt
      · simpa using hadj
      · simpa using hadj.symm
  right_inv x := by
    classical
    ext e
    rcases he : (edgeIndexEquiv n).symm e with ⟨⟨u, v⟩, hlt⟩
    have he' : edgeIndexEquiv n ⟨(u, v), hlt⟩ = e :=
      (edgeIndexEquiv n).eq_symm_apply.1 he.symm
    simp only [edgeBitsOfGraph, he, graphOfEdgeBits_adj]
    cases hxe : x e
    · rw [decide_eq_false_iff_not]
      rintro ⟨_, hx⟩
      rw [unorderedEdgeIndex_of_lt hlt, he', hxe] at hx
      exact Bool.false_ne_true hx
    · rw [decide_eq_true_eq]
      exact ⟨hlt.ne, by rw [unorderedEdgeIndex_of_lt hlt, he', hxe]⟩

/-- Decoding `edgeBitsOfGraph G` recovers `G`. -/
@[simp]
theorem graphOfEdgeBits_edgeBitsOfGraph {n : ℕ} (G : SimpleGraph (Fin n)) :
    graphOfEdgeBits n (edgeBitsOfGraph G) = G :=
  (simpleGraphEquivBitString n).left_inv G

/-- An undirected simple graph `G` contains a triangle, i.e., a complete subgraph (`3`-clique) on
three vertices (`gc_triangle.tex:46-47`). -/
def HasTriangle {V : Type*} (G : SimpleGraph V) : Prop :=
  ¬G.CliqueFree 3

/-- A graph contains a triangle iff it contains a `3`-clique. -/
theorem hasTriangle_iff_exists_three_clique {V : Type*} (G : SimpleGraph V) :
    HasTriangle G ↔ ∃ s : Finset V, G.IsNClique 3 s := by
  simp [HasTriangle, CliqueFree]

/-- A graph contains a triangle iff it has three pairwise adjacent vertices. -/
theorem hasTriangle_iff_exists_adj {V : Type*} (G : SimpleGraph V) :
    HasTriangle G ↔ ∃ u v w : V, G.Adj u v ∧ G.Adj v w ∧ G.Adj u w := by
  classical
  rw [hasTriangle_iff_exists_three_clique]
  refine ⟨fun ⟨s, hs⟩ ↦ ?_, fun ⟨u, v, w, huv, hvw, huw⟩ ↦ ?_⟩
  · obtain ⟨u, v, w, huv, huw, hvw, rfl⟩ := card_eq_three.1 hs.2
    exact ⟨u, v, w,
      hs.1 (by simp) (by simp) huv,
      hs.1 (by simp) (by simp) hvw,
      hs.1 (by simp) (by simp) huw⟩
  · refine ⟨{u, v, w}, (is3Clique_triple_iff (G := G)).2 ⟨huv, huw, hvw⟩⟩

/-- Graph isomorphisms preserve triangle containment. -/
theorem hasTriangle_of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    HasTriangle G ↔ HasTriangle H := by
  simp only [hasTriangle_iff_exists_adj]
  refine ⟨fun ⟨u, v, w, h1, h2, h3⟩ ↦ ⟨e u, e v, e w, e.map_rel_iff.2 h1, e.map_rel_iff.2 h2,
      e.map_rel_iff.2 h3⟩,
    fun ⟨u, v, w, h1, h2, h3⟩ ↦ ⟨e.symm u, e.symm v, e.symm w, e.symm.map_rel_iff.2 h1,
      e.symm.map_rel_iff.2 h2, e.symm.map_rel_iff.2 h3⟩⟩

/-- **Definition 1 (`gc_triangle.tex:46-49`)**: the `n`-vertex `TRIANGLE` Boolean function,
returning `true` iff the queried `n`-vertex undirected simple graph contains a triangle. -/
noncomputable def triangleProblem (n : ℕ) : BooleanFunction (n.choose 2) := by
  classical
  exact fun x ↦ decide (HasTriangle (graphOfEdgeBits n x))

/-- `triangleProblem n x = true` iff the decoded `n`-vertex graph contains a triangle. -/
theorem triangleProblem_eq_true_iff {n : ℕ} (x : BitString (n.choose 2)) :
    triangleProblem n x = true ↔ HasTriangle (graphOfEdgeBits n x) := by
  classical
  simp [triangleProblem]

/-- Evaluating `triangleProblem n` on `edgeBitsOfGraph G` decides whether `G` has a triangle. -/
theorem triangleProblem_edgeBitsOfGraph {n : ℕ} (G : SimpleGraph (Fin n)) :
    triangleProblem n (edgeBitsOfGraph G) = true ↔ HasTriangle G := by
  rw [triangleProblem_eq_true_iff, graphOfEdgeBits_edgeBitsOfGraph]

/-- Bounded-error quantum query complexity `Q_2(TRIANGLE)` on `n`-vertex graphs
(`gc_triangle.tex:43, 46-49`). -/
noncomputable def triangleQueryComplexity (n : ℕ) : ℕ :=
  boundedQueryComplexity (triangleProblem n)

/-- Promise predicate for symmetric, irreflexive `n × n` adjacency matrices `A : BitString (n * n)`
indexed via `finProdFinEquiv : Fin n × Fin n ≃ Fin (n * n)` (`gc_triangle.tex:48`). -/
def IsUndirectedAdjMatrix (n : ℕ) (A : BitString (n * n)) : Prop :=
  (∀ u : Fin n, A (finProdFinEquiv (u, u)) = false) ∧
    ∀ u v : Fin n, A (finProdFinEquiv (u, v)) = A (finProdFinEquiv (v, u))

/-- Simple graph decoded from a symmetric irreflexive `n × n` adjacency matrix
`A : BitString (n * n)`, where `(u, v)` is queried at `finProdFinEquiv (u, v)`. -/
def graphOfAdjMatrix (n : ℕ) (A : BitString (n * n)) : SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧ A (finProdFinEquiv (u, v)) = true ∧ A (finProdFinEquiv (v, u)) = true
  symm := ⟨fun _ _ ⟨h, h1, h2⟩ ↦ ⟨h.symm, h2, h1⟩⟩
  loopless := ⟨fun _ ⟨h, _⟩ ↦ h rfl⟩

/-- On any valid undirected adjacency matrix `A`, `(graphOfAdjMatrix n A).Adj x y` holds iff
querying entry `(x, y)` returns `true` (`gc_triangle.tex:48`). -/
theorem graphOfAdjMatrix_adj_of_isUndirected {n : ℕ} {A : BitString (n * n)}
    (hA : IsUndirectedAdjMatrix n A) (x y : Fin n) :
    (graphOfAdjMatrix n A).Adj x y ↔ A (finProdFinEquiv (x, y)) = true := by
  refine ⟨fun h ↦ h.2.1, fun hxy ↦ ⟨fun heq ↦ ?_, hxy, (hA.2 x y).symm.trans hxy⟩⟩
  subst heq
  simp [hA.1 x] at hxy

/-- Triangle-detection function on `n × n` adjacency-matrix oracles (`gc_triangle.tex:46-49`). -/
noncomputable def triangleAdjMatrixFn (n : ℕ) : BooleanFunction (n * n) := by
  classical
  exact fun A ↦ decide (HasTriangle (graphOfAdjMatrix n A))

/-- Quantum computability of `TRIANGLE` in `T` queries within error `ε` against the full `n × n`
ordered-pair adjacency-matrix black box `(x, y) ↦ [(x, y) ∈ E]` (`gc_triangle.tex:48`). -/
def IsTriangleAdjMatrixComputable (n : ℕ) (ε : ℝ) (T : ℕ) : Prop :=
  (n = 0 ∧ 0 ≤ ε) ∨
    ∃ (k : ℕ) (U : ℕ → State (n * n) (Fin k) →ₗᵢ[ℂ] State (n * n) (Fin k))
      (ψ₀ : State (n * n) (Fin k)) (S : Finset (Fin (n * n) × Bool × Fin k)),
      ComputesWithinOn U ψ₀ T S ε (IsUndirectedAdjMatrix n) (triangleAdjMatrixFn n)

/-- Querying the full `n × n` adjacency matrix of an undirected simple graph has the exact same
`T`-query quantum computability as `triangleProblem n` on `n.choose 2` unordered-pair bits. -/
theorem isTriangleAdjMatrixComputable_iff (n : ℕ) (ε : ℝ) (T : ℕ) :
    IsTriangleAdjMatrixComputable n ε T ↔ IsQuantumComputable ε (triangleProblem n) T := by
  classical
  let σ : Fin (n * n) → Literal (n.choose 2) := fun idx ↦
    let p := finProdFinEquiv.symm idx
    if h : p.1 = p.2 then .const false else .var (unorderedEdgeIndex h) false
  have hσ_eval (x : BitString (n.choose 2)) (u v : Fin n) :
      evalProjection σ x (finProdFinEquiv (u, v)) =
        if h : u = v then false else x (unorderedEdgeIndex h) := by
    rw [evalProjection_apply]
    simp only [σ, Equiv.symm_apply_apply]
    split_ifs with h <;> simp
  have hσ_valid (x : BitString (n.choose 2)) : IsUndirectedAdjMatrix n (evalProjection σ x) := by
    refine ⟨fun u ↦ by rw [hσ_eval]; simp, fun u v ↦ ?_⟩
    by_cases h : u = v
    · subst h; rfl
    · rw [hσ_eval, hσ_eval]
      simp [h, Ne.symm h, unorderedEdgeIndex_symm h]
  have hσ_graph (x : BitString (n.choose 2)) :
      graphOfAdjMatrix n (evalProjection σ x) = graphOfEdgeBits n x := by
    ext u v
    rw [graphOfAdjMatrix_adj_of_isUndirected (hσ_valid x), graphOfEdgeBits_adj, hσ_eval]
    by_cases h : u = v
    · subst h; simp
    · simp [h]
  have hσ_comp : triangleAdjMatrixFn n ∘ evalProjection σ = triangleProblem n := by
    ext x; simp [triangleAdjMatrixFn, triangleProblem, hσ_graph]
  let τ : Fin (n.choose 2) → Literal (n * n) := fun e ↦
    let p := ((edgeIndexEquiv n).symm e).1
    .var (finProdFinEquiv p) false
  have hτ_graph {A : BitString (n * n)} (hA : IsUndirectedAdjMatrix n A) :
      graphOfEdgeBits n (evalProjection τ A) = graphOfAdjMatrix n A := by
    ext u v
    rw [graphOfEdgeBits_adj, graphOfAdjMatrix_adj_of_isUndirected hA]
    by_cases h : u = v
    · subst h; simp [hA.1 u]
    · simp only [evalProjection_apply, τ, unorderedEdgeIndex]
      split_ifs with hlt
      · simp only [Equiv.symm_apply_apply, Literal.eval_var, Bool.xor_false, exists_prop,
          and_iff_right h]
      · simp only [Equiv.symm_apply_apply, Literal.eval_var, Bool.xor_false, hA.2 v u,
          exists_prop, and_iff_right h]
  refine ⟨?_, ?_⟩
  · rintro (⟨rfl, hε⟩ | ⟨k, U, ψ₀, S, hc⟩)
    · refine isQuantumComputable_of_forall_eq hε (triangleProblem 0 fun _ ↦ false)
        (fun x ↦ congrArg (triangleProblem 0) (funext fun i ↦ Fin.elim0 i)) T
    · rw [← hσ_comp]
      exact hc.isQuantumComputable_comp_evalProjection σ hσ_valid
  · intro hc
    have hε := hc.err_nonneg
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact Or.inl ⟨rfl, hε⟩
    · have hpos : 0 < n * n := Nat.mul_pos hn hn
      obtain ⟨W, hW, U, ψ₀, S, hψ, hx⟩ :=
        (isQuantumComputable_pos_iff.{0} hpos ε _ T).1 (hc.comp_evalProjection τ)
      have hc_on : ComputesWithinOn U ψ₀ T S ε (IsUndirectedAdjMatrix n) (triangleAdjMatrixFn n) :=
        ⟨hψ, fun A hA ↦ by
          have heq : (triangleProblem n ∘ evalProjection τ) A = triangleAdjMatrixFn n A := by
            simp [triangleProblem, triangleAdjMatrixFn, hτ_graph hA]
          simpa only [heq] using hx A⟩
      obtain ⟨U', ψ₀', S', hc'⟩ := hc_on.equiv (Fintype.equivFin W)
      exact Or.inr ⟨Fintype.card W, U', ψ₀', S', hc'⟩

/-- The bounded-error quantum query complexity of `TRIANGLE` in the `n × n` adjacency-matrix black
box model equals `triangleQueryComplexity n` identically. -/
theorem triangleAdjMatrixQueryComplexity_eq (n : ℕ) :
    sInf {T : ℕ | IsTriangleAdjMatrixComputable n (1 / 3) T} = triangleQueryComplexity n := by
  refine le_antisymm ?_ ?_
  · exact Nat.sInf_le ((isTriangleAdjMatrixComputable_iff n (1 / 3) _).2
      (isQuantumComputable_boundedQueryComplexity (triangleProblem n)))
  · have hmem : IsTriangleAdjMatrixComputable n (1 / 3)
        (sInf {T : ℕ | IsTriangleAdjMatrixComputable n (1 / 3) T}) :=
      Nat.sInf_mem (s := {T : ℕ | IsTriangleAdjMatrixComputable n (1 / 3) T})
        ⟨n.choose 2, (isTriangleAdjMatrixComputable_iff n (1 / 3) _).2
          (isQuantumComputable_length (by norm_num) (triangleProblem n))⟩
    exact ((isTriangleAdjMatrixComputable_iff n (1 / 3) _).1 hmem).queryComplexity_le

/-- `triangleQueryComplexity` is monotone in the number of vertices: padding an `m`-vertex graph
with `n - m` isolated vertices preserves triangle containment with zero extra queries. -/
theorem triangleQueryComplexity_mono {m n : ℕ} (hmn : m ≤ n) :
    triangleQueryComplexity m ≤ triangleQueryComplexity n := by
  classical
  let σ : Fin (n.choose 2) → Literal (m.choose 2) := fun e ↦
    let p := (edgeIndexEquiv n).symm e
    if h : p.1.2.1 < m then
      have h1 : p.1.1.1 < m := lt_trans p.2 h
      have hlt : (⟨p.1.1.1, h1⟩ : Fin m) < ⟨p.1.2.1, h⟩ := p.2
      .var (edgeIndexEquiv m ⟨(⟨p.1.1.1, h1⟩, ⟨p.1.2.1, h⟩), hlt⟩) false
    else .const false
  have hadj (x : BitString (m.choose 2)) (u v : Fin n) :
      (graphOfEdgeBits n (evalProjection σ x)).Adj u v ↔
        ∃ (hu : u.1 < m) (hv : v.1 < m),
          (graphOfEdgeBits m x).Adj ⟨u.1, hu⟩ ⟨v.1, hv⟩ := by
    have hlt_case {a b : Fin n} (hab : a < b) :
        (graphOfEdgeBits n (evalProjection σ x)).Adj a b ↔
          ∃ (ha : a.1 < m) (hb : b.1 < m),
            (graphOfEdgeBits m x).Adj ⟨a.1, ha⟩ ⟨b.1, hb⟩ := by
      rw [graphOfEdgeBits_adj]
      simp only [unorderedEdgeIndex_of_lt hab, evalProjection_apply, σ, Equiv.symm_apply_apply,
        exists_prop, and_iff_right hab.ne]
      split_ifs with hb
      · have ha : a.1 < m := lt_trans hab hb
        have hab' : (⟨a.1, ha⟩ : Fin m) < ⟨b.1, hb⟩ := hab
        simp only [Literal.eval_var, Bool.xor_false, graphOfEdgeBits_adj,
          unorderedEdgeIndex_of_lt hab', exists_prop, and_iff_right hab'.ne]
        exact ⟨fun hx ↦ ⟨ha, hb, hx⟩, fun ⟨_, _, hx⟩ ↦ hx⟩
      · simp [hb]
    rcases lt_trichotomy u v with h | rfl | h
    · exact hlt_case h
    · simp
    · rw [adj_comm, hlt_case h]
      exact ⟨fun ⟨hv, hu, hadj'⟩ ↦ ⟨hu, hv, hadj'.symm⟩,
        fun ⟨hu, hv, hadj'⟩ ↦ ⟨hv, hu, hadj'.symm⟩⟩
  have hcomp : triangleProblem n ∘ evalProjection σ = triangleProblem m := by
    ext x
    rw [Function.comp_apply, Bool.eq_iff_iff, triangleProblem_eq_true_iff,
      triangleProblem_eq_true_iff, hasTriangle_iff_exists_adj, hasTriangle_iff_exists_adj]
    refine ⟨fun ⟨u, v, w, h1, h2, h3⟩ ↦ ?_, fun ⟨u, v, w, h1, h2, h3⟩ ↦ ?_⟩
    · obtain ⟨hu, hv, h1'⟩ := (hadj x u v).1 h1
      obtain ⟨_, hw, h2'⟩ := (hadj x v w).1 h2
      obtain ⟨_, _, h3'⟩ := (hadj x u w).1 h3
      exact ⟨⟨u.1, hu⟩, ⟨v.1, hv⟩, ⟨w.1, hw⟩, h1', h2', h3'⟩
    · refine ⟨Fin.castLE hmn u, Fin.castLE hmn v, Fin.castLE hmn w,
        (hadj x _ _).2 ⟨u.2, v.2, h1⟩, (hadj x _ _).2 ⟨v.2, w.2, h2⟩,
        (hadj x _ _).2 ⟨u.2, w.2, h3⟩⟩
  simpa only [triangleQueryComplexity, hcomp] using
    boundedQueryComplexity_comp_evalProjection_le (triangleProblem n) σ

/-! ### Section 1, Definition 2: The `GRAPH-COLLISION` problem (`gc_triangle.tex:55-61`) -/

/-- A vertex `x : V` is marked by a Boolean coloring `f : V → Bool` iff `f x = true`
(`gc_triangle.tex:57`). -/
def IsMarked {V : Type*} (f : V → Bool) (x : V) : Prop :=
  f x = true

/-- A coloring `f : V → Bool` has a graph collision on an undirected graph `G : SimpleGraph V` iff
there exists an edge whose both endpoints are marked (`gc_triangle.tex:58`). -/
def HasGraphCollision {V : Type*} (G : SimpleGraph V) (f : V → Bool) : Prop :=
  ∃ x y : V, G.Adj x y ∧ IsMarked f x ∧ IsMarked f y

/-- **Definition 2 (`gc_triangle.tex:55-59`)**: the `GRAPH-COLLISION_G` Boolean function for a
known `n`-vertex undirected graph `G : SimpleGraph (Fin n)`, taking value `true` on a queried
coloring `f : Fin n → Bool` iff `G` has an edge with both endpoints marked. -/
noncomputable def graphCollision {n : ℕ} (G : SimpleGraph (Fin n)) : BooleanFunction n := by
  classical
  exact fun f ↦ decide (HasGraphCollision G f)

/-- `graphCollision G f = true` iff `(G, f)` has a marked edge. -/
theorem graphCollision_eq_true_iff {n : ℕ} (G : SimpleGraph (Fin n)) (f : BitString n) :
    graphCollision G f = true ↔ HasGraphCollision G f := by
  classical
  simp [graphCollision]

/-- Worst-case bounded-error quantum query complexity `Q_2(GRAPH-COLLISION)` over all `n`-vertex
undirected graphs `G` (`gc_triangle.tex:61`). -/
noncomputable def graphCollisionQueryComplexity (n : ℕ) : ℕ := by
  classical
  exact (univ : Finset (SimpleGraph (Fin n))).sup fun G ↦ boundedQueryComplexity (graphCollision G)

/-- Every `n`-vertex graph `G` has `Q_2(GRAPH-COLLISION_G) ≤ Q_2(GRAPH-COLLISION)`. -/
theorem boundedQueryComplexity_graphCollision_le {n : ℕ} (G : SimpleGraph (Fin n)) :
    boundedQueryComplexity (graphCollision G) ≤ graphCollisionQueryComplexity n := by
  classical
  exact le_sup (f := fun H : SimpleGraph (Fin n) ↦ boundedQueryComplexity (graphCollision H))
    (mem_univ G)

/-- `graphCollisionQueryComplexity n` is attained by a hardest `n`-vertex simple graph `G`
(`gc_triangle.tex:61`). -/
theorem exists_graph_eq_graphCollisionQueryComplexity (n : ℕ) :
    ∃ G : SimpleGraph (Fin n),
      boundedQueryComplexity (graphCollision G) = graphCollisionQueryComplexity n := by
  classical
  obtain ⟨G, -, hG⟩ := exists_mem_eq_sup (univ : Finset (SimpleGraph (Fin n))) ⟨⊥, mem_univ ⊥⟩
    (fun H ↦ boundedQueryComplexity (graphCollision H))
  exact ⟨G, hG.symm⟩

/-! ### Section 2: Graph transformation `G → G_2 → G'` (`gc_triangle.tex:88-202`) -/

/-- Lift a vertex marking `f : V → Bool` on `G` to its bipartite double cover
`G.bipartiteDoubleCover : SimpleGraph (V ⊕ V)` by marking both `v_1 = Sum.inl v` and
`v_2 = Sum.inr v` whenever `v` is marked (`gc_triangle.tex:91-92`). -/
def liftMarking {V : Type*} (f : V → Bool) : V ⊕ V → Bool :=
  Sum.elim f f

/-- Collision equivalence of `G` and its bipartite double cover `G_2 = G.bipartiteDoubleCover`
(`gc_triangle.tex:92`): marking both `v_1` and `v_2` for every marked `v` in `G` yields a collision
in `G_2` iff `G` has a collision. -/
theorem hasGraphCollision_bipartiteDoubleCover_iff {V : Type*} (G : SimpleGraph V) (f : V → Bool) :
    HasGraphCollision G.bipartiteDoubleCover (liftMarking f) ↔ HasGraphCollision G f := by
  refine ⟨fun ⟨a, b, hab, ha, hb⟩ ↦ ?_, fun ⟨x, y, hxy, hx, hy⟩ ↦ ?_⟩
  · rcases a with x | x <;> rcases b with y | y <;> simp only [bipartiteDoubleCover] at hab
    · exact ⟨x, y, hab, ha, hb⟩
    · exact ⟨y, x, SimpleGraph.adj_symm G hab, hb, ha⟩
  · exact ⟨Sum.inl x, Sum.inr y, hxy, hx, hy⟩

/-- The bipartite double cover `G_2 = G.bipartiteDoubleCover` contains no triangle
(`gc_triangle.tex:93`). -/
theorem cliqueFree_three_bipartiteDoubleCover {V : Type*} (G : SimpleGraph V) :
    G.bipartiteDoubleCover.CliqueFree 3 := by
  classical
  intro s hs
  obtain ⟨a, b, c, hab_ne, hac_ne, hbc_ne, hs_eq⟩ := card_eq_three.1 hs.2
  rw [hs_eq] at hs
  have hab := hs.1 (by simp) (by simp) hab_ne
  have hbc := hs.1 (by simp) (by simp) hbc_ne
  have hac := hs.1 (by simp) (by simp) hac_ne
  rcases a with x | x <;> rcases b with y | y <;> rcases c with z | z <;>
    simp only [bipartiteDoubleCover] at hab hbc hac

/-- Vertex type of the `3n`-vertex reduction graph `G'` (`gc_triangle.tex:91-98`):
`Sum.inl (Sum.inl v)` is `v_1`, `Sum.inl (Sum.inr v)` is `v_2`, and `Sum.inr i` is `z_i`. -/
abbrev ReductionVertex (n : ℕ) : Type :=
  (Fin n ⊕ Fin n) ⊕ Fin n

private theorem card_reductionVertex (n : ℕ) : Fintype.card (ReductionVertex n) = 3 * n := by
  simp only [ReductionVertex, Fintype.card_sum, Fintype.card_fin]
  omega

/-- Canonical bijection identifying the `3n` vertices of `G'` with `Fin (3 * n)`. -/
noncomputable def reductionVertexEquiv (n : ℕ) : ReductionVertex n ≃ Fin (3 * n) :=
  Fintype.equivFinOfCardEq (card_reductionVertex n)

private def reductionAdj {n : ℕ} (G : SimpleGraph (Fin n)) (f : Fin n → BitString n) :
    ReductionVertex n → ReductionVertex n → Prop
  | .inl a, .inl b => G.bipartiteDoubleCover.Adj a b
  | .inr i, .inl (.inl v) => f i v = true
  | .inr i, .inl (.inr v) => f i v = true
  | .inl (.inl v), .inr i => f i v = true
  | .inl (.inr v), .inr i => f i v = true
  | .inr _, .inr _ => False

/-- The `3n`-vertex reduction graph `G'` formed from the bipartite double cover `G_2` of `G` and
`n` added vertices `z_1, …, z_n`, connecting `z_i` to both `v_1` and `v_2` iff `f_i(v) = 1`
(`gc_triangle.tex:95-99`). -/
def reductionGraph {n : ℕ} (G : SimpleGraph (Fin n)) (f : Fin n → BitString n) :
    SimpleGraph (ReductionVertex n) where
  Adj := reductionAdj G f
  symm := ⟨fun a b hab ↦ by
    rcases a with (v | v) | i <;> rcases b with (w | w) | j
    all_goals first | exact SimpleGraph.adj_symm G.bipartiteDoubleCover hab | exact hab⟩
  loopless := ⟨fun a ha ↦ by
    rcases a with (v | v) | i
    · exact G.bipartiteDoubleCover.loopless.irrefl _ ha
    · exact G.bipartiteDoubleCover.loopless.irrefl _ ha
    · exact ha⟩

/-- Every triangle `{a, b, c}` in `G'` has the form `{z_i, v_1, w_2}` for some `i, v, w : Fin n`
(`gc_triangle.tex:199`). -/
theorem triangle_vertices_in_reductionGraph {n : ℕ} (G : SimpleGraph (Fin n))
    (f : Fin n → BitString n) {a b c : ReductionVertex n}
    (hab : (reductionGraph G f).Adj a b) (hbc : (reductionGraph G f).Adj b c)
    (hac : (reductionGraph G f).Adj a c) :
    ∃ i v w : Fin n,
      ({a, b, c} : Set (ReductionVertex n)) =
        {Sum.inr i, Sum.inl (Sum.inl v), Sum.inl (Sum.inr w)} ∧
      G.Adj v w ∧ IsMarked (f i) v ∧ IsMarked (f i) w := by
  rcases a with (u | u) | i <;> rcases b with (v | v) | j <;> rcases c with (w | w) | k <;>
    simp only [reductionGraph, reductionAdj, bipartiteDoubleCover] at hab hbc hac
  · exact ⟨k, u, v, by ext x; simp; tauto, hab, hac, hbc⟩
  · exact ⟨j, u, w, by ext x; simp; tauto, hac, hab, hbc⟩
  · exact ⟨k, v, u, by ext x; simp; tauto, SimpleGraph.adj_symm G hab, hbc, hac⟩
  · exact ⟨j, w, u, by ext x; simp; tauto, SimpleGraph.adj_symm G hac, hbc, hab⟩
  · exact ⟨i, v, w, by ext x; simp, hbc, hab, hac⟩
  · exact ⟨i, w, v, by ext x; simp; tauto, SimpleGraph.adj_symm G hbc, hac, hab⟩

/-- A triple `{z_i, v_1, w_2}` forms a triangle in `G'` iff `(v, w)` is a collision edge of `G`
under `f_i`, i.e., `G.Adj v w` and `f_i(v) = f_i(w) = 1` (`gc_triangle.tex:200`). -/
theorem adj_triple_reductionGraph_iff {n : ℕ} (G : SimpleGraph (Fin n)) (f : Fin n → BitString n)
    (i v w : Fin n) :
    ((reductionGraph G f).Adj (.inr i) (.inl (.inl v)) ∧
      (reductionGraph G f).Adj (.inl (.inl v)) (.inl (.inr w)) ∧
      (reductionGraph G f).Adj (.inr i) (.inl (.inr w))) ↔
      G.Adj v w ∧ IsMarked (f i) v ∧ IsMarked (f i) w := by
  simp only [reductionGraph, reductionAdj, bipartiteDoubleCover, IsMarked]
  tauto

/-- `G'` contains a triangle iff at least one of the `n` instances `f_i` has a graph collision in
`G` (`gc_triangle.tex:200-201`). -/
theorem hasTriangle_reductionGraph_iff {n : ℕ} (G : SimpleGraph (Fin n))
    (f : Fin n → BitString n) :
    HasTriangle (reductionGraph G f) ↔ ∃ i : Fin n, HasGraphCollision G (f i) := by
  rw [hasTriangle_iff_exists_adj]
  refine ⟨fun ⟨a, b, c, hab, hbc, hac⟩ ↦ ?_, fun ⟨i, v, w, hvw, hv, hw⟩ ↦ ?_⟩
  · obtain ⟨i, v, w, -, hvw, hv, hw⟩ := triangle_vertices_in_reductionGraph G f hab hbc hac
    exact ⟨i, v, w, hvw, hv, hw⟩
  · exact ⟨.inr i, .inl (.inl v), .inl (.inr w),
      (adj_triple_reductionGraph_iff G f i v w).2 ⟨hvw, hv, hw⟩⟩

/-- Zero-overhead literal projection mapping `n` stacked `GRAPH-COLLISION_G` inputs
`x : BitString (n * n)` to the edge-indicator bitstring of `G'` on `Fin (3 * n)`:
edges inside `G_2` and among `{z_i}` are input-independent constants, and each edge `(z_i, v_1)` or
`(z_i, v_2)` reads the single bit `f_i(v) =
  x (finProdFinEquiv (i, v))` (`gc_triangle.tex:95-99`). -/
noncomputable def reductionProjection {n : ℕ} (G : SimpleGraph (Fin n)) :
    Fin ((3 * n).choose 2) → Literal (n * n) := by
  classical
  exact fun e ↦
    let p := (edgeIndexEquiv (3 * n)).symm e
    match (reductionVertexEquiv n).symm p.1.1, (reductionVertexEquiv n).symm p.1.2 with
    | .inl a, .inl b => .const (decide (G.bipartiteDoubleCover.Adj a b))
    | .inr i, .inl (.inl v) => .var (finProdFinEquiv (i, v)) false
    | .inr i, .inl (.inr v) => .var (finProdFinEquiv (i, v)) false
    | .inl (.inl v), .inr i => .var (finProdFinEquiv (i, v)) false
    | .inl (.inr v), .inr i => .var (finProdFinEquiv (i, v)) false
    | .inr _, .inr _ => .const false

/-- Graph isomorphism between `reductionGraph G (blockSlice x)` and the `3n`-vertex graph decoded
from `evalProjection (reductionProjection G) x`. -/
noncomputable def reductionGraphIso {n : ℕ} (G : SimpleGraph (Fin n)) (x : BitString (n * n)) :
    reductionGraph G (blockSlice x) ≃g
      graphOfEdgeBits (3 * n) (evalProjection (reductionProjection G) x) where
  toEquiv := reductionVertexEquiv n
  map_rel_iff' {a b} := by
    classical
    let ea := reductionVertexEquiv n a
    let eb := reductionVertexEquiv n b
    have hlt_eval {p q : ReductionVertex n}
        (hpq : reductionVertexEquiv n p < reductionVertexEquiv n q) :
        evalProjection (reductionProjection G) x (unorderedEdgeIndex hpq.ne) = true ↔
          (reductionGraph G (blockSlice x)).Adj p q := by
      rw [unorderedEdgeIndex_of_lt hpq, evalProjection_apply]
      simp only [reductionProjection, Equiv.symm_apply_apply]
      rcases p with (u | u) | i <;> rcases q with (v | v) | j <;>
        simp [reductionGraph, reductionAdj, blockSlice_apply]
    rw [graphOfEdgeBits_adj]
    rcases lt_trichotomy ea eb with hlt | heq | hgt
    · simp only [hlt_eval hlt, exists_prop]
      exact ⟨And.right, fun h ↦ ⟨hlt.ne, h⟩⟩
    · have hab : a = b := (reductionVertexEquiv n).injective heq
      subst hab; simp
    · simp only [← unorderedEdgeIndex_symm hgt.ne', hlt_eval hgt, adj_comm, exists_prop]
      exact ⟨And.right, fun h ↦ ⟨hgt.ne', h⟩⟩

/-- Detecting a triangle in `G'` computes `OR_n • GRAPH-COLLISION_G` identically
(`gc_triangle.tex:89, 201`). -/
theorem triangleProblem_comp_reductionProjection {n : ℕ} (G : SimpleGraph (Fin n)) :
    triangleProblem (3 * n) ∘ evalProjection (reductionProjection G) =
      composeBool (orBool n) (graphCollision G) := by
  ext x
  rw [Function.comp_apply, Bool.eq_iff_iff, triangleProblem_eq_true_iff,
    ← hasTriangle_of_iso (reductionGraphIso G x), hasTriangle_reductionGraph_iff,
    composeBool_apply, orBool_eq_true_iff]
  simp only [← blockSlice_apply, graphCollision_eq_true_iff]

/-- By literal projection simulation, solving `OR_n • GRAPH-COLLISION_G` takes at most
`Q_2(TRIANGLE_{3n})` quantum queries (`gc_triangle.tex:89, 201`). -/
theorem boundedQueryComplexity_or_compose_graphCollision_le {n : ℕ} (G : SimpleGraph (Fin n)) :
    boundedQueryComplexity (composeBool (orBool n) (graphCollision G)) ≤
      triangleQueryComplexity (3 * n) := by
  rw [← triangleProblem_comp_reductionProjection G]
  exact boundedQueryComplexity_comp_evalProjection_le (triangleProblem (3 * n))
    (reductionProjection G)

/-! ### Section 2: Main theorems and corollary (`gc_triangle.tex:84-86, 204-219`) -/

/-- **Theorem 2 (`gc_triangle.tex:204-210`; Reichardt 2011, Theorem 1.5)**: for all Boolean
functions `f : {0, 1}^n → {0, 1}` and `g : {0, 1}^m → {0, 1}`, the bounded-error quantum query
complexity of their block composition
`(f • g)(x) = f(g(x_1, …, x_m), …, g(x_{(n-1)m+1}, …, x_{nm}))` satisfies
`Q_2(f • g) = Θ(Q_2(f) Q_2(g))`, with explicit constants `1 / 324` and `3888`. -/
theorem reichardt_composition {n m : ℕ} (f : BooleanFunction n) (g : BooleanFunction m) :
    (1 / 324 : ℝ) * (boundedQueryComplexity f : ℝ) * (boundedQueryComplexity g : ℝ) ≤
        (boundedQueryComplexity (composeBool f g) : ℝ) ∧
      (boundedQueryComplexity (composeBool f g) : ℝ) ≤
        3888 * (boundedQueryComplexity f : ℝ) * (boundedQueryComplexity g : ℝ) :=
  boundedQueryComplexity_composeBool_bounds f g

/-- **Theorem 1 (`gc_triangle.tex:84-86`)**: if `G` is an `n`-vertex undirected simple graph such
that `GRAPH-COLLISION_G` has bounded-error quantum query complexity `t`, then the `3n`-vertex
`TRIANGLE` problem has bounded-error quantum query complexity at least `(1 / 1296) · t √n`
(i.e. `Ω(t √n)`). -/
theorem theorem_1 {n t : ℕ} (G : SimpleGraph (Fin n))
    (ht : boundedQueryComplexity (graphCollision G) = t) :
    (1 / 1296 : ℝ) * ((t : ℝ) * √(n : ℝ)) ≤ (triangleQueryComplexity (3 * n) : ℝ) := by
  have hor : √(n : ℝ) ≤ 4 * (boundedQueryComplexity (orBool n) : ℝ) :=
    sqrt_le_four_mul_boundedQueryComplexity_orBool n
  have hcomp : (1 / 324 : ℝ) * (boundedQueryComplexity (orBool n) : ℝ) *
      (boundedQueryComplexity (graphCollision G) : ℝ) ≤
      (boundedQueryComplexity (composeBool (orBool n) (graphCollision G)) : ℝ) :=
    (reichardt_composition (orBool n) (graphCollision G)).1
  have hred : (boundedQueryComplexity (composeBool (orBool n) (graphCollision G)) : ℝ) ≤
      (triangleQueryComplexity (3 * n) : ℝ) := by
    exact_mod_cast boundedQueryComplexity_or_compose_graphCollision_le G
  rw [ht] at hcomp
  have hmul : (t : ℝ) * √(n : ℝ) ≤ (t : ℝ) * (4 * (boundedQueryComplexity (orBool n) : ℝ)) :=
    mul_le_mul_of_nonneg_left hor (Nat.cast_nonneg t)
  linarith

/-- Monotone extension of **Theorem 1 (`gc_triangle.tex:84-86`)** to every graph size `N ≥ 3n`. -/
theorem theorem_1_of_ge {n N t : ℕ} (G : SimpleGraph (Fin n))
    (ht : boundedQueryComplexity (graphCollision G) = t) (hN : 3 * n ≤ N) :
    (1 / 1296 : ℝ) * ((t : ℝ) * √(n : ℝ)) ≤ (triangleQueryComplexity N : ℝ) :=
  (theorem_1 G ht).trans (by exact_mod_cast triangleQueryComplexity_mono hN)

/-- Uniform existential `Ω`-form of **Theorem 1 (`gc_triangle.tex:84-86`)**: there exists an
absolute constant `c > 0` such that every `n`-vertex graph `G` with `Q_2(GRAPH-COLLISION_G) = t`
implies `Q_2(TRIANGLE_{3n}) ≥ c · t √n`. -/
theorem theorem_1_omega :
    ∃ c : ℝ, 0 < c ∧ ∀ (n t : ℕ) (G : SimpleGraph (Fin n)),
      boundedQueryComplexity (graphCollision G) = t →
      c * ((t : ℝ) * √(n : ℝ)) ≤ (triangleQueryComplexity (3 * n) : ℝ) :=
  ⟨1 / 1296, by norm_num, fun _ _ G ht ↦ theorem_1 G ht⟩

/-- **Corollary 1 (`gc_triangle.tex:217-219`)**: if `Q_2(GRAPH-COLLISION) = ω(√n)` (i.e.
`√n = o(Q_2(GRAPH-COLLISION_n))` as `n → ∞`), then `Q_2(TRIANGLE) = ω(n)` (i.e.
`n = o(Q_2(TRIANGLE_n))` as `n → ∞`). -/
theorem corollary_1
    (h : (fun n : ℕ ↦ √(n : ℝ)) =o[atTop] (fun n : ℕ ↦ (graphCollisionQueryComplexity n : ℝ))) :
    (fun n : ℕ ↦ (n : ℝ)) =o[atTop] (fun n : ℕ ↦ (triangleQueryComplexity n : ℝ)) := by
  refine IsLittleO.of_bound fun ε hε ↦ ?_
  have hc_pos : 0 < ε / (4 * 1296) := by positivity
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (h.bound hc_pos)
  refine eventually_atTop.2 ⟨max (3 * n₀) 6, fun N hN ↦ ?_⟩
  let n := N / 3
  have hn_ge_n0 : n₀ ≤ n := by omega
  have hn_ge2 : 2 ≤ n := by omega
  have h3n_le : 3 * n ≤ N := Nat.mul_div_le N 3
  have hN_le_4n : (N : ℝ) ≤ 4 * (n : ℝ) := by exact_mod_cast (show N ≤ 4 * n by omega)
  have hgc : √(n : ℝ) ≤ ε / (4 * 1296) * (graphCollisionQueryComplexity n : ℝ) := by
    have hb := hn₀ n hn_ge_n0
    simpa only [Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.norm_of_nonneg (Nat.cast_nonneg _)] using hb
  obtain ⟨G, hG⟩ := exists_graph_eq_graphCollisionQueryComplexity n
  have htri := theorem_1_of_ge G hG h3n_le
  have hsq : √(n : ℝ) * √(n : ℝ) = (n : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg n)
  have hmul : (n : ℝ) ≤
      ε / (4 * 1296) * ((graphCollisionQueryComplexity n : ℝ) * √(n : ℝ)) := by
    calc (n : ℝ) = √(n : ℝ) * √(n : ℝ) := hsq.symm
      _ ≤ (ε / (4 * 1296) * (graphCollisionQueryComplexity n : ℝ)) * √(n : ℝ) :=
          mul_le_mul_of_nonneg_right hgc (Real.sqrt_nonneg _)
      _ = ε / (4 * 1296) * ((graphCollisionQueryComplexity n : ℝ) * √(n : ℝ)) := by ring
  rw [Real.norm_of_nonneg (Nat.cast_nonneg N), Real.norm_of_nonneg (Nat.cast_nonneg _)]
  have h4n : 4 * (n : ℝ) ≤ ε * (triangleQueryComplexity N : ℝ) := by
    have htri' : (graphCollisionQueryComplexity n : ℝ) * √(n : ℝ) ≤
        1296 * (triangleQueryComplexity N : ℝ) := by linarith
    have hstep := mul_le_mul_of_nonneg_left htri' hc_pos.le
    linarith
  exact hN_le_4n.trans h4n

/-- Subsequence formulation of **Corollary 1 (`gc_triangle.tex:217-219`)**: if
`Q_2(GRAPH-COLLISION)` is not `O(√n)`, then `Q_2(TRIANGLE)` is not `O(n)`. -/
theorem corollary_1_not_isBigO
    (h : ¬((fun n : ℕ ↦ (graphCollisionQueryComplexity n : ℝ)) =O[atTop]
      (fun n : ℕ ↦ √(n : ℝ)))) :
    ¬((fun n : ℕ ↦ (triangleQueryComplexity n : ℝ)) =O[atTop] (fun n : ℕ ↦ (n : ℝ))) := by
  intro htriO
  apply h
  obtain ⟨C, hC⟩ := htriO.bound
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 hC
  refine isBigO_iff.2 ⟨3 * 1296 * max C 0, eventually_atTop.2 ⟨max N₀ 1, fun n hn ↦ ?_⟩⟩
  have hn_pos : 0 < (√(n : ℝ)) := Real.sqrt_pos.2 (Nat.cast_pos.2 (by omega))
  have h3n : N₀ ≤ 3 * n := by omega
  have hbd : (triangleQueryComplexity (3 * n) : ℝ) ≤ max C 0 * (3 * (n : ℝ)) := by
    have h0 := hN₀ (3 * n) h3n
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _),
      Nat.cast_mul, Nat.cast_ofNat] at h0
    exact h0.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (by positivity))
  obtain ⟨G, hG⟩ := exists_graph_eq_graphCollisionQueryComplexity n
  have ht1 := theorem_1 G hG
  have hsq : (n : ℝ) = √(n : ℝ) * √(n : ℝ) := (Real.mul_self_sqrt (Nat.cast_nonneg n)).symm
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have hmul : (graphCollisionQueryComplexity n : ℝ) * √(n : ℝ) ≤
      (3 * 1296 * max C 0 * √(n : ℝ)) * √(n : ℝ) := by
    calc (graphCollisionQueryComplexity n : ℝ) * √(n : ℝ)
        ≤ 1296 * (triangleQueryComplexity (3 * n) : ℝ) := by linarith
      _ ≤ 1296 * (max C 0 * (3 * (n : ℝ))) := by linarith
      _ = (3 * 1296 * max C 0 * √(n : ℝ)) * √(n : ℝ) := by
          conv_lhs => rw [hsq]
          ring
  exact le_of_mul_le_mul_right hmul hn_pos

/-! ### Unconditional baseline lower bounds, non-vacuity, and Figure 1 witness -/

/-- Search reduction for `GRAPH-COLLISION` on the complete graph `K_n` (`gc_triangle.tex:74`):
for every `n ≥ 2`, `√(n - 1) ≤ 4 · Q_2(GRAPH-COLLISION_{K_n})`. -/
theorem sqrt_sub_one_le_four_mul_graphCollision_top {n : ℕ} (hn : 2 ≤ n) :
    √((n - 1 : ℕ) : ℝ) ≤
      4 * (boundedQueryComplexity (graphCollision (⊤ : SimpleGraph (Fin n))) : ℝ) := by
  let σ : Fin n → Literal (n - 1) := fun i ↦
    if i.1 = 0 then .const true else .var ⟨i.1 - 1, by omega⟩ false
  have hcomp : graphCollision (⊤ : SimpleGraph (Fin n)) ∘ evalProjection σ = orBool (n - 1) := by
    ext y
    rw [Function.comp_apply, Bool.eq_iff_iff, graphCollision_eq_true_iff, orBool_eq_true_iff]
    simp only [HasGraphCollision, IsMarked, top_adj, ne_eq, evalProjection_apply]
    refine ⟨fun ⟨u, v, huv, hu, hv⟩ ↦ ?_, fun ⟨j, hj⟩ ↦ ?_⟩
    · by_cases hu0 : u.1 = 0
      · have hv0 : v.1 ≠ 0 := fun h ↦ huv (Fin.ext (hu0.trans h.symm))
        exact ⟨⟨v.1 - 1, by omega⟩, by simpa [σ, hv0] using hv⟩
      · exact ⟨⟨u.1 - 1, by omega⟩, by simpa [σ, hu0] using hu⟩
    · refine ⟨⟨0, by omega⟩, ⟨j.1 + 1, by omega⟩, fun h ↦ by
        have := congrArg Fin.val h; simp at this, by simp [σ], by simpa [σ] using hj⟩
  have hle : boundedQueryComplexity (orBool (n - 1)) ≤
      boundedQueryComplexity (graphCollision (⊤ : SimpleGraph (Fin n))) := by
    rw [← hcomp]
    exact boundedQueryComplexity_comp_evalProjection_le _ σ
  exact (sqrt_le_four_mul_boundedQueryComplexity_orBool (n - 1)).trans
    (by exact_mod_cast Nat.mul_le_mul_left 4 hle)

/-- Intended-domain joint non-vacuity and unconditional `Ω(√n)` / `Ω(n)` lower bounds
(`gc_triangle.tex:74, 84-86`): for every `n ≥ 2`, the `n`-vertex complete graph `K_n` satisfies
the hypothesis of `theorem_1` with `t ≥ 1` and `√(n - 1) / 4 ≤ t`, simultaneously yielding
`√(n - 1) / 4 ≤ Q_2(GRAPH-COLLISION_n)` and `(1 / 5184) · √(n - 1) · √n ≤ Q_2(TRIANGLE_{3n})`. -/
theorem theorem_1_nonvacuity (n : ℕ) (hn : 2 ≤ n) :
    ∃ (G : SimpleGraph (Fin n)) (t : ℕ),
      1 ≤ t ∧
      boundedQueryComplexity (graphCollision G) = t ∧
      √((n - 1 : ℕ) : ℝ) / 4 ≤ (t : ℝ) ∧
      √((n - 1 : ℕ) : ℝ) / 4 ≤ (graphCollisionQueryComplexity n : ℝ) ∧
      (1 / 5184 : ℝ) * (√((n - 1 : ℕ) : ℝ) * √(n : ℝ)) ≤ (triangleQueryComplexity (3 * n) : ℝ) := by
  let G : SimpleGraph (Fin n) := ⊤
  let t := boundedQueryComplexity (graphCollision G)
  have hsqrt := sqrt_sub_one_le_four_mul_graphCollision_top hn
  have ht_lb : √((n - 1 : ℕ) : ℝ) / 4 ≤ (t : ℝ) := by dsimp [t, G]; linarith
  have ht_pos : 1 ≤ t := by
    have hpos : (0 : ℝ) < (t : ℝ) := lt_of_lt_of_le
      (div_pos (Real.sqrt_pos.2 (Nat.cast_pos.2 (by omega))) (by norm_num)) ht_lb
    have : 0 < t := by exact_mod_cast hpos
    omega
  have hgc : (t : ℝ) ≤ (graphCollisionQueryComplexity n : ℝ) := by
    exact_mod_cast boundedQueryComplexity_graphCollision_le G
  have htri := theorem_1 G rfl
  have hprod : √((n - 1 : ℕ) : ℝ) / 4 * √(n : ℝ) ≤ (t : ℝ) * √(n : ℝ) :=
    mul_le_mul_of_nonneg_right ht_lb (Real.sqrt_nonneg _)
  exact ⟨G, t, ht_pos, rfl, ht_lb, ht_lb.trans hgc, by linarith⟩

/-- The concrete 5-vertex example graph `G` on `{a, b, c, d, e} = Fin 5` depicted in Figure 1
(`gc_triangle.tex:102-193`), with edges `{a-b, b-c, c-d, c-e, d-e}`. -/
def figure1Graph : SimpleGraph (Fin 5) :=
  SimpleGraph.fromRel fun u v ↦
    (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 3) ∨ (u = 2 ∧ v = 4) ∨ (u = 3 ∧ v = 4)

/-- Verification of Figure 1 (`gc_triangle.tex:102-193`): `figure1Graph` itself contains the
triangle `{c, d, e}`, its bipartite double cover `G_2` is triangle-free, marking `{d, e}` in the
first coloring `f_1` creates the triangle `{z_1, d_1, e_2}` in the 15-vertex graph `G'`, and
unmarked colorings leave `G'` triangle-free. -/
theorem figure1_properties :
    HasTriangle figure1Graph ∧
      figure1Graph.bipartiteDoubleCover.CliqueFree 3 ∧
      HasTriangle (reductionGraph figure1Graph
        (fun i v ↦ decide (i = 0 ∧ (v = 3 ∨ v = 4)))) ∧
      ¬HasTriangle (reductionGraph figure1Graph (fun _ _ ↦ false)) := by
  refine ⟨(hasTriangle_iff_exists_adj _).2 ⟨2, 3, 4, ?_, ?_, ?_⟩,
    cliqueFree_three_bipartiteDoubleCover figure1Graph,
    (hasTriangle_reductionGraph_iff _ _).2 ⟨0, 3, 4, ?_, ?_, ?_⟩, ?_⟩
  · simp [figure1Graph, fromRel_adj]
  · simp [figure1Graph, fromRel_adj]
  · simp [figure1Graph, fromRel_adj]
  · simp [figure1Graph, fromRel_adj]
  · simp [IsMarked]
  · simp [IsMarked]
  · rw [hasTriangle_reductionGraph_iff]
    rintro ⟨_, _, _, -, h, -⟩
    simp [IsMarked] at h

end Papers.arxiv_1507_03885
