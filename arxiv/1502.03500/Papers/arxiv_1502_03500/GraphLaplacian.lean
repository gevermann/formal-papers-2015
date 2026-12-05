module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eloy Garcia, Yongcan Cao, Xiaofeng Wang,
   David W. Casbeer, "Decentralized Event-Triggered Consensus of Linear Multi-agent Systems
   under Directed Graphs", arXiv:1502.03500v1, https://arxiv.org/abs/1502.03500v1. Public domain
   dedication under CC Public Domain (https://creativecommons.org/licenses/publicdomain/),
   provided without warranties. Modifications: formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.WeightedLaplacian
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Matrix
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Directed Communication Graphs, Laplacians, and Spanning-Tree Spectral Margin

This module formalizes under standard Lean axioms the graph-theoretic and spectral foundations
for decentralized event-triggered consensus of linear multi-agent systems over directed
communication graphs (`arXiv:1502.03500v1`, Section II.A and Section III):

1. **Communication digraphs and Laplacian matrices**: For an `N`-agent directed graph
   `G : Digraph (Fin N)` in which an edge `G.Adj i j` indicates that agent `j` receives information
   from in-neighbor `i`, we define `neighborFinset`, `neighborCard`, `HasDirectedPath`,
   `IsStronglyConnectedDigraph`, `HasDirectedSpanningTree`, `adjMatrix`, `degreeMatrix`,
   `laplacianMatrix`, `complexLaplacian`, and vector-valued `consensusDiscrepancy`, proving exact
   compatibility with `Matrix.outLaplacian` and Kronecker state-space actions.
2. **Spanning-tree kernel and Gershgorin spectrum**: Under `HasDirectedSpanningTree G`, backward
   extremum propagation along directed paths from a root shows that the right kernel of
   `laplacianMatrix G` (and `complexLaplacian G`) is one-dimensional and spanned by the all-ones
   vector, that `ker ((complexLaplacian G) ^ 2) = ker (complexLaplacian G)`, and that every nonzero
   eigenvalue `μ` of `complexLaplacian G` satisfies `0 < μ.re`. We define `nonzeroEigenvalueReSet`
   and `spectralMargin` (`\mathrm{Re}(\lambda_2)`).

## Main declarations

- `Papers.arxiv_1502_03500.neighborFinset`, `Papers.arxiv_1502_03500.neighborCard`,
  `Papers.arxiv_1502_03500.HasDirectedPath`,
  `Papers.arxiv_1502_03500.IsStronglyConnectedDigraph`,
  `Papers.arxiv_1502_03500.HasDirectedSpanningTree`
- `Papers.arxiv_1502_03500.adjMatrix`, `Papers.arxiv_1502_03500.degreeMatrix`,
  `Papers.arxiv_1502_03500.laplacianMatrix`, `Papers.arxiv_1502_03500.complexLaplacian`,
  `Papers.arxiv_1502_03500.consensusDiscrepancy`
- `Papers.arxiv_1502_03500.laplacianMatrix_mulVec_eq_zero_iff`,
  `Papers.arxiv_1502_03500.complexLaplacian_mulVec_eq_zero_iff`,
  `Papers.arxiv_1502_03500.re_pos_of_isRoot_charpoly`,
  `Papers.arxiv_1502_03500.nonzeroEigenvalueReSet`,
  `Papers.arxiv_1502_03500.spectralMargin`,
  `Papers.arxiv_1502_03500.spectralMargin_nonneg`,
  `Papers.arxiv_1502_03500.spectralMargin_le_re`

## Source correspondence

- Section II.A (`ETCdirGraph_arxiv.tex`, lines 68–75) and Section II.B (`ETCdirGraph_arxiv.tex`,
  equations (1)–(3), lines 82–102).
-/

@[expose] public section

namespace Papers.arxiv_1502_03500

open scoped Kronecker Matrix Polynomial

/-! ### 1. Directed Communication Graphs and Laplacian Matrices -/

section CommunicationDigraph

variable {N : ℕ}

/-- In-neighbor finset `\mathcal{N}_i = {j | G.Adj j i}` of agent `i` in a communication digraph
`G`, consisting of all agents `j` from which agent `i` obtains information. -/
noncomputable def neighborFinset (G : Digraph (Fin N)) (i : Fin N) : Finset (Fin N) :=
  @Finset.filter (Fin N) (fun j ↦ G.Adj j i) (fun j ↦ Classical.propDecidable (G.Adj j i))
    Finset.univ

/-- Definitional expansion of `neighborFinset`. -/
theorem neighborFinset_def (G : Digraph (Fin N)) (i : Fin N) :
    neighborFinset G i =
      @Finset.filter (Fin N) (fun j ↦ G.Adj j i) (fun j ↦ Classical.propDecidable (G.Adj j i))
        Finset.univ :=
  rfl

/-- Agent `j` belongs to `neighborFinset G i` if and only if `(j, i)` is an arc of `G`. -/
@[simp, grind =]
theorem mem_neighborFinset_iff {G : Digraph (Fin N)} {i j : Fin N} :
    j ∈ neighborFinset G i ↔ G.Adj j i := by
  simp [neighborFinset]

/-- Cardinality `N_i = |\mathcal{N}_i|` of the neighbor set of agent `i`. -/
noncomputable def neighborCard (G : Digraph (Fin N)) (i : Fin N) : ℕ :=
  (neighborFinset G i).card

/-- Definitional expansion of `neighborCard`. -/
theorem neighborCard_def (G : Digraph (Fin N)) (i : Fin N) :
    neighborCard G i = (neighborFinset G i).card :=
  rfl

/-- Reflexive-transitive directed reachability from agent `i` to agent `j` in `G`. -/
def HasDirectedPath (G : Digraph (Fin N)) (i j : Fin N) : Prop :=
  Relation.ReflTransGen G.Adj i j

/-- Definitional expansion of `HasDirectedPath`. -/
theorem hasDirectedPath_def (G : Digraph (Fin N)) (i j : Fin N) :
    HasDirectedPath G i j ↔ Relation.ReflTransGen G.Adj i j :=
  Iff.rfl

/-- Characterization of `HasDirectedPath` via `Relation.ReflTransGen`. -/
@[simp, grind =]
theorem hasDirectedPath_iff {G : Digraph (Fin N)} {i j : Fin N} :
    HasDirectedPath G i j ↔ Relation.ReflTransGen G.Adj i j :=
  Iff.rfl

/-- Every agent reaches itself by a trivial directed path. -/
@[refl]
theorem HasDirectedPath.refl (G : Digraph (Fin N)) (i : Fin N) : HasDirectedPath G i i :=
  Relation.ReflTransGen.refl

/-- Directed reachability is transitive. -/
theorem HasDirectedPath.trans {G : Digraph (Fin N)} {i j k : Fin N}
    (hij : HasDirectedPath G i j) (hjk : HasDirectedPath G j k) : HasDirectedPath G i k :=
  Relation.ReflTransGen.trans hij hjk

/-- Positive-length reachability `Relation.TransGen G.Adj i j` is equivalent to the existence of a
nonempty sequence of edges `(i, p₁), (p₁, p₂), ..., (p_κ, j)` in `G`. -/
theorem transGen_adj_iff_exists_edge_seq {G : Digraph (Fin N)} {i j : Fin N} :
    Relation.TransGen G.Adj i j ↔
      ∃ (m : ℕ) (p : Fin (m + 2) → Fin N),
        p 0 = i ∧ p (Fin.last (m + 1)) = j ∧
          ∀ l : Fin (m + 1), G.Adj (p l.castSucc) (p l.succ) := by
  constructor
  · intro h
    induction h with
    | @single b hab =>
      refine ⟨0, ![i, b], rfl, rfl, fun l ↦ ?_⟩
      fin_cases l
      exact hab
    | @tail b c _ hbc ih =>
      obtain ⟨m, p, hp0, hplast, hpstep⟩ := ih
      let q : Fin (m + 3) → Fin N := Fin.snoc p c
      refine ⟨m + 1, q, ?_, ?_, fun l ↦ ?_⟩
      · simpa [q, Fin.snoc] using hp0
      · exact Fin.snoc_last (α := fun _ ↦ Fin N) c p
      · refine Fin.lastCases ?_ (fun k ↦ ?_) l
        · have h1 : q (Fin.last (m + 1)).castSucc = p (Fin.last (m + 1)) :=
            Fin.snoc_castSucc (α := fun _ ↦ Fin N) c p (Fin.last (m + 1))
          have h2 : q (Fin.last (m + 1)).succ = c :=
            Fin.snoc_last (α := fun _ ↦ Fin N) c p
          rw [h1, h2, hplast]
          exact hbc
        · have h1 : q k.castSucc.castSucc = p k.castSucc :=
            Fin.snoc_castSucc (α := fun _ ↦ Fin N) c p k.castSucc
          have hsucc : k.castSucc.succ = k.succ.castSucc := by
            ext
            simp [Fin.val_castSucc]
          have h2 : q k.castSucc.succ = p k.succ := by
            dsimp only [q]
            rw [hsucc]
            exact Fin.snoc_castSucc (α := fun _ ↦ Fin N) c p k.succ
          rw [h1, h2]
          exact hpstep k
  · rintro ⟨m, p, rfl, rfl, hpstep⟩
    induction m with
    | zero =>
      exact Relation.TransGen.single (hpstep 0)
    | succ m ih =>
      let q : Fin (m + 2) → Fin N := fun k ↦ p k.castSucc
      have hq : Relation.TransGen G.Adj (q 0) (q (Fin.last (m + 1))) :=
        ih q fun l ↦ by
          have hsucc : l.succ.castSucc = l.castSucc.succ := by
            ext
            simp [Fin.val_castSucc]
          dsimp only [q]
          rw [hsucc]
          exact hpstep l.castSucc
      have hlast : G.Adj (q (Fin.last (m + 1))) (p (Fin.last (m + 2))) := by
        simpa [q] using hpstep (Fin.last (m + 1))
      exact Relation.TransGen.tail hq hlast

/-- For distinct agents `i ≠ j`, `HasDirectedPath G i j` holds if and only if there is a nonempty
edge sequence from `i` to `j`. -/
theorem hasDirectedPath_iff_transGen_of_ne {G : Digraph (Fin N)} {i j : Fin N} (hne : i ≠ j) :
    HasDirectedPath G i j ↔ Relation.TransGen G.Adj i j := by
  rw [hasDirectedPath_iff, Relation.reflTransGen_iff_eq_or_transGen]
  exact ⟨fun h ↦ h.resolve_left hne.symm, Or.inr⟩

/-- A nonempty communication digraph on `Fin N` is strongly connected if every agent has a directed
path to every other agent. -/
def IsStronglyConnectedDigraph (G : Digraph (Fin N)) : Prop :=
  Nonempty (Fin N) ∧ ∀ i j : Fin N, HasDirectedPath G i j

/-- Definitional expansion of `IsStronglyConnectedDigraph`. -/
theorem isStronglyConnectedDigraph_def (G : Digraph (Fin N)) :
    IsStronglyConnectedDigraph G ↔ Nonempty (Fin N) ∧ ∀ i j : Fin N, HasDirectedPath G i j :=
  Iff.rfl

/-- Characterization of `IsStronglyConnectedDigraph`. -/
@[simp, grind =]
theorem isStronglyConnectedDigraph_iff {G : Digraph (Fin N)} :
    IsStronglyConnectedDigraph G ↔
      Nonempty (Fin N) ∧ ∀ i j : Fin N, Relation.ReflTransGen G.Adj i j :=
  Iff.rfl

/-- Strong connectivity is equivalent to nonemptiness together with a nonempty edge sequence
between every pair of distinct agents. -/
theorem isStronglyConnectedDigraph_iff_forall_ne_transGen {G : Digraph (Fin N)} :
    IsStronglyConnectedDigraph G ↔
      Nonempty (Fin N) ∧ ∀ i j : Fin N, i ≠ j → Relation.TransGen G.Adj i j := by
  refine and_congr_right' (forall₂_congr fun i j ↦ ?_)
  by_cases hij : i = j
  · subst hij
    exact ⟨fun _ h ↦ absurd rfl h, fun _ ↦ HasDirectedPath.refl G i⟩
  · simpa [hij] using hasDirectedPath_iff_transGen_of_ne (G := G) hij

/-- A communication digraph `G` has a directed spanning tree if there exists a root agent `r` with
directed paths to all other agents. -/
def HasDirectedSpanningTree (G : Digraph (Fin N)) : Prop :=
  ∃ r : Fin N, ∀ j : Fin N, HasDirectedPath G r j

/-- Definitional expansion of `HasDirectedSpanningTree`. -/
theorem hasDirectedSpanningTree_def (G : Digraph (Fin N)) :
    HasDirectedSpanningTree G ↔ ∃ r : Fin N, ∀ j : Fin N, HasDirectedPath G r j :=
  Iff.rfl

/-- Characterization of `HasDirectedSpanningTree` in terms of `Relation.ReflTransGen`. -/
@[simp, grind =]
theorem hasDirectedSpanningTree_iff {G : Digraph (Fin N)} :
    HasDirectedSpanningTree G ↔ ∃ r : Fin N, ∀ j : Fin N, Relation.ReflTransGen G.Adj r j :=
  Iff.rfl

/-- Existence of a directed spanning tree is equivalent to existence of a root agent `r` with
nonempty edge sequences to every distinct agent `j ≠ r`. -/
theorem hasDirectedSpanningTree_iff_exists_forall_ne_transGen {G : Digraph (Fin N)} :
    HasDirectedSpanningTree G ↔
      ∃ r : Fin N, ∀ j : Fin N, r ≠ j → Relation.TransGen G.Adj r j := by
  refine exists_congr fun r ↦ forall_congr' fun j ↦ ?_
  by_cases hrj : r = j
  · subst hrj
    exact ⟨fun _ h ↦ absurd rfl h, fun _ ↦ HasDirectedPath.refl G r⟩
  · simpa [hrj] using hasDirectedPath_iff_transGen_of_ne (G := G) hrj

/-- Every strongly connected communication digraph has a directed spanning tree. -/
theorem IsStronglyConnectedDigraph.hasDirectedSpanningTree {G : Digraph (Fin N)}
    (h : IsStronglyConnectedDigraph G) : HasDirectedSpanningTree G := by
  obtain ⟨⟨r⟩, hpath⟩ := h
  exact ⟨r, hpath r⟩

/-- Any digraph on `Fin N` with a directed spanning tree has at least one agent (`0 < N`). -/
theorem HasDirectedSpanningTree.pos {G : Digraph (Fin N)} (h : HasDirectedSpanningTree G) :
    0 < N := by
  obtain ⟨r, _⟩ := h
  exact r.pos

/-- Adjacency matrix `\mathcal{A}` of a communication digraph `G`, with entry `a_{ij} = 1` if
`(j, i)` is an edge of `G` (`G.Adj j i`) and `0` otherwise. -/
noncomputable def adjMatrix (G : Digraph (Fin N)) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ @ite ℝ (G.Adj j i) (Classical.propDecidable (G.Adj j i)) 1 0

/-- Definitional expansion of `adjMatrix`. -/
theorem adjMatrix_def (G : Digraph (Fin N)) :
    adjMatrix G =
      Matrix.of fun i j ↦ @ite ℝ (G.Adj j i) (Classical.propDecidable (G.Adj j i)) 1 0 :=
  rfl

/-- Evaluation of `adjMatrix G i j` under any `Decidable (G.Adj j i)` instance. -/
theorem adjMatrix_apply (G : Digraph (Fin N)) (i j : Fin N) [Decidable (G.Adj j i)] :
    adjMatrix G i j = if G.Adj j i then 1 else 0 := by
  simp only [adjMatrix, Matrix.of_apply]
  congr

/-- Entry `adjMatrix G i j` equals `1` when `G.Adj j i`. -/
@[simp, grind =]
theorem adjMatrix_apply_of_adj {G : Digraph (Fin N)} {i j : Fin N} (h : G.Adj j i) :
    adjMatrix G i j = 1 := by
  classical
  rw [adjMatrix_apply, ite_eq_left_iff.mpr fun hn ↦ absurd h hn]

/-- Entry `adjMatrix G i j` equals `0` when `¬ G.Adj j i`. -/
@[simp, grind =]
theorem adjMatrix_apply_of_not_adj {G : Digraph (Fin N)} {i j : Fin N} (h : ¬ G.Adj j i) :
    adjMatrix G i j = 0 := by
  classical
  rw [adjMatrix_apply, ite_eq_right_iff.mpr fun ha ↦ absurd ha h]

/-- Characterization of `adjMatrix G i j` via membership in `neighborFinset G i`. -/
theorem adjMatrix_apply_neighborFinset (G : Digraph (Fin N)) (i j : Fin N) :
    adjMatrix G i j = if j ∈ neighborFinset G i then 1 else 0 := by
  by_cases h : G.Adj j i <;> simp [h]

/-- Every entry of `adjMatrix G` is nonnegative (`0 ≤ adjMatrix G i j`). -/
theorem adjMatrix_nonneg (G : Digraph (Fin N)) (i j : Fin N) : 0 ≤ adjMatrix G i j := by
  by_cases h : G.Adj j i <;> simp [h]

/-- `adjMatrix G` is a nonnegative weight matrix. -/
theorem isNonnegWeightMatrix_adjMatrix (G : Digraph (Fin N)) :
    (adjMatrix G).IsNonnegWeightMatrix :=
  Matrix.isNonnegWeightMatrix_iff.mpr (adjMatrix_nonneg G)

/-- Strong connectivity of `G` is equivalent to nonemptiness and `Matrix.IsStronglyConnected` of
`adjMatrix G`. -/
theorem isStronglyConnectedDigraph_iff_matrix {G : Digraph (Fin N)} :
    IsStronglyConnectedDigraph G ↔ Nonempty (Fin N) ∧ (adjMatrix G).IsStronglyConnected := by
  rw [isStronglyConnectedDigraph_iff, ← Matrix.isStronglyConnected_transpose_iff,
    Matrix.isStronglyConnected_iff]
  refine and_congr_right' (forall₂_congr fun i j ↦ ?_)
  have hadj : (adjMatrix G)ᵀ.supportDigraph.Adj = G.Adj := by
    ext u v
    by_cases h : G.Adj u v <;> simp [Matrix.supportDigraph_adj, h]
  rw [hadj]

/-- Summing `adjMatrix G i j` over `neighborFinset G i` equals `(adjMatrix G).outWeight i`. -/
theorem sum_neighborFinset_adjMatrix_eq_outWeight (G : Digraph (Fin N)) (i : Fin N) :
    ∑ j ∈ neighborFinset G i, adjMatrix G i j = (adjMatrix G).outWeight i := by
  rw [Matrix.outWeight_def]
  refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
  rw [mem_neighborFinset_iff] at hj
  exact adjMatrix_apply_of_not_adj hj

/-- Summing `adjMatrix G i j` over `neighborFinset G i` equals `(neighborCard G i : ℝ)`. -/
@[simp]
theorem sum_neighborFinset_adjMatrix (G : Digraph (Fin N)) (i : Fin N) :
    ∑ j ∈ neighborFinset G i, adjMatrix G i j = (neighborCard G i : ℝ) := by
  have h1 : ∀ j ∈ neighborFinset G i, adjMatrix G i j = 1 := fun j hj ↦
    adjMatrix_apply_of_adj (mem_neighborFinset_iff.mp hj)
  rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_one, neighborCard_def]

/-- Row weight `(adjMatrix G).outWeight i` equals `(neighborCard G i : ℝ)`. -/
@[simp]
theorem outWeight_adjMatrix (G : Digraph (Fin N)) (i : Fin N) :
    (adjMatrix G).outWeight i = (neighborCard G i : ℝ) := by
  rw [← sum_neighborFinset_adjMatrix_eq_outWeight, sum_neighborFinset_adjMatrix]

/-- In-degree diagonal matrix `\mathcal{D}` of `G`, with diagonal entries
`d_{ii} = ∑_{j ∈ \mathcal{N}_i} a_{ij}`. -/
noncomputable def degreeMatrix (G : Digraph (Fin N)) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.diagonal fun i ↦ ∑ j ∈ neighborFinset G i, adjMatrix G i j

/-- Definitional expansion of `degreeMatrix`. -/
theorem degreeMatrix_def (G : Digraph (Fin N)) :
    degreeMatrix G = Matrix.diagonal fun i ↦ ∑ j ∈ neighborFinset G i, adjMatrix G i j :=
  rfl

/-- `degreeMatrix G` equals `Matrix.diagonal (adjMatrix G).outWeight`. -/
theorem degreeMatrix_eq_diagonal_outWeight (G : Digraph (Fin N)) :
    degreeMatrix G = Matrix.diagonal (adjMatrix G).outWeight := by
  ext i j
  simp [degreeMatrix_def, Matrix.diagonal_apply]

/-- Entrywise evaluation of `degreeMatrix G`. -/
@[simp, grind =]
theorem degreeMatrix_apply (G : Digraph (Fin N)) (i j : Fin N) :
    degreeMatrix G i j = if i = j then (neighborCard G i : ℝ) else 0 := by
  simp [degreeMatrix_def, Matrix.diagonal_apply]

/-- Real Laplacian matrix `\mathcal{L} = \mathcal{D} - \mathcal{A}` of a communication digraph
`G`. -/
noncomputable def laplacianMatrix (G : Digraph (Fin N)) : Matrix (Fin N) (Fin N) ℝ :=
  degreeMatrix G - adjMatrix G

/-- Definitional expansion of `laplacianMatrix`. -/
theorem laplacianMatrix_def (G : Digraph (Fin N)) :
    laplacianMatrix G = degreeMatrix G - adjMatrix G :=
  rfl

/-- `laplacianMatrix G` coincides identically with `(adjMatrix G).outLaplacian` for every digraph
`G` (including digraphs with self-loops). -/
theorem laplacianMatrix_eq_outLaplacian (G : Digraph (Fin N)) :
    laplacianMatrix G = (adjMatrix G).outLaplacian := by
  rw [laplacianMatrix_def, degreeMatrix_eq_diagonal_outWeight, Matrix.outLaplacian_def]

/-- Entrywise formula for `laplacianMatrix G`. -/
theorem laplacianMatrix_apply (G : Digraph (Fin N)) (i j : Fin N) :
    laplacianMatrix G i j =
      (if i = j then (neighborCard G i : ℝ) else 0) - adjMatrix G i j := by
  rw [laplacianMatrix_def, Matrix.sub_apply, degreeMatrix_apply]

/-- Action of `laplacianMatrix G` on a scalar vector `v : Fin N → ℝ`:
`(L *ᵥ v) i = ∑_{j ∈ \mathcal{N}_i} (v i - v j)`. -/
theorem laplacianMatrix_mulVec_apply (G : Digraph (Fin N)) (v : Fin N → ℝ) (i : Fin N) :
    (laplacianMatrix G *ᵥ v) i = ∑ j ∈ neighborFinset G i, (v i - v j) := by
  rw [laplacianMatrix_eq_outLaplacian, Matrix.outLaplacian_mulVec_apply]
  have hsub : ∑ j ∈ neighborFinset G i, adjMatrix G i j * (v i - v j) =
      ∑ j : Fin N, adjMatrix G i j * (v i - v j) := by
    refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
    rw [mem_neighborFinset_iff] at hj
    rw [adjMatrix_apply_of_not_adj hj, zero_mul]
  rw [← hsub]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [adjMatrix_apply_of_adj (mem_neighborFinset_iff.mp hj), one_mul]

/-- Every constant real vector lies in the right kernel of `laplacianMatrix G`. -/
@[simp]
theorem laplacianMatrix_mulVec_const (G : Digraph (Fin N)) (c : ℝ) :
    laplacianMatrix G *ᵥ (fun _ ↦ c) = 0 := by
  rw [laplacianMatrix_eq_outLaplacian]
  exact Matrix.outLaplacian_mulVec_const (adjMatrix G) c

/-- The all-ones real vector `1_N` lies in the right kernel of `laplacianMatrix G`. -/
theorem laplacianMatrix_mulVec_ones (G : Digraph (Fin N)) :
    laplacianMatrix G *ᵥ (fun _ ↦ (1 : ℝ)) = 0 :=
  laplacianMatrix_mulVec_const G 1

/-- Complexification `\mathcal{L}_{\mathbb{C}}` of the real graph Laplacian `laplacianMatrix G`. -/
noncomputable def complexLaplacian (G : Digraph (Fin N)) : Matrix (Fin N) (Fin N) ℂ :=
  (laplacianMatrix G).map Complex.ofReal

/-- Definitional expansion of `complexLaplacian`. -/
theorem complexLaplacian_def (G : Digraph (Fin N)) :
    complexLaplacian G = (laplacianMatrix G).map Complex.ofReal :=
  rfl

/-- Entrywise evaluation of `complexLaplacian G`. -/
@[simp, grind =]
theorem complexLaplacian_apply (G : Digraph (Fin N)) (i j : Fin N) :
    complexLaplacian G i j = (laplacianMatrix G i j : ℂ) :=
  rfl

/-- Action of `complexLaplacian G` on a complex vector `z : Fin N → ℂ`. -/
theorem complexLaplacian_mulVec_apply (G : Digraph (Fin N)) (z : Fin N → ℂ) (i : Fin N) :
    (complexLaplacian G *ᵥ z) i = ∑ j ∈ neighborFinset G i, (z i - z j) := by
  rw [Matrix.mulVec, dotProduct]
  have hreal (v : Fin N → ℝ) :
      ∑ j : Fin N, laplacianMatrix G i j * v j = ∑ j ∈ neighborFinset G i, (v i - v j) :=
    laplacianMatrix_mulVec_apply G v i
  apply Complex.ext
  · simp only [complexLaplacian_apply, Complex.re_sum, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, Complex.sub_re]
    exact hreal fun j ↦ (z j).re
  · simp only [complexLaplacian_apply, Complex.im_sum, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero, Complex.sub_im]
    exact hreal fun j ↦ (z j).im

/-- Real part of `(complexLaplacian G *ᵥ z) i` equals `(laplacianMatrix G *ᵥ Re z) i`. -/
theorem re_complexLaplacian_mulVec (G : Digraph (Fin N)) (z : Fin N → ℂ) (i : Fin N) :
    ((complexLaplacian G *ᵥ z) i).re = (laplacianMatrix G *ᵥ fun j ↦ (z j).re) i := by
  rw [complexLaplacian_mulVec_apply, laplacianMatrix_mulVec_apply, Complex.re_sum]
  rfl

/-- Imaginary part of `(complexLaplacian G *ᵥ z) i` equals `(laplacianMatrix G *ᵥ Im z) i`. -/
theorem im_complexLaplacian_mulVec (G : Digraph (Fin N)) (z : Fin N → ℂ) (i : Fin N) :
    ((complexLaplacian G *ᵥ z) i).im = (laplacianMatrix G *ᵥ fun j ↦ (z j).im) i := by
  rw [complexLaplacian_mulVec_apply, laplacianMatrix_mulVec_apply, Complex.im_sum]
  rfl

/-- Every constant complex vector lies in the right kernel of `complexLaplacian G`. -/
@[simp]
theorem complexLaplacian_mulVec_const (G : Digraph (Fin N)) (c : ℂ) :
    complexLaplacian G *ᵥ (fun _ ↦ c) = 0 := by
  ext i
  simp [complexLaplacian_mulVec_apply]

/-- The all-ones complex vector `1_N` lies in the right kernel of `complexLaplacian G`. -/
theorem complexLaplacian_mulVec_ones (G : Digraph (Fin N)) :
    complexLaplacian G *ᵥ (fun _ ↦ (1 : ℂ)) = 0 :=
  complexLaplacian_mulVec_const G 1

/-- Local relative state discrepancy `z_i = ∑_{j ∈ \mathcal{N}_i} (y_i - y_j)` seen by agent `i` in
an additive commutative group `E`. -/
noncomputable def consensusDiscrepancy (G : Digraph (Fin N)) {E : Type*} [AddCommGroup E]
    (y : Fin N → E) (i : Fin N) : E :=
  ∑ j ∈ neighborFinset G i, (y i - y j)

/-- Definitional expansion of `consensusDiscrepancy`. -/
theorem consensusDiscrepancy_def (G : Digraph (Fin N)) {E : Type*} [AddCommGroup E]
    (y : Fin N → E) (i : Fin N) :
    consensusDiscrepancy G y i = ∑ j ∈ neighborFinset G i, (y i - y j) :=
  rfl

/-- Kronecker action of `laplacianMatrix G ⊗ₖ M` on a stacked family `y : Fin N → Fin n → ℝ`:
`((L ⊗ₖ M) *ᵥ (p ↦ y p.1 p.2)) (i, a) = (M *ᵥ consensusDiscrepancy G y i) a`. -/
theorem laplacianMatrix_kronecker_mulVec_apply {m n : ℕ} (G : Digraph (Fin N))
    (M : Matrix (Fin m) (Fin n) ℝ) (y : Fin N → Fin n → ℝ) (i : Fin N) (a : Fin m) :
    ((laplacianMatrix G ⊗ₖ M) *ᵥ fun p : Fin N × Fin n ↦ y p.1 p.2) (i, a) =
      (M *ᵥ consensusDiscrepancy G y i) a := by
  rw [Matrix.mulVec, dotProduct, ← Finset.univ_product_univ, Finset.sum_product]
  have h1 :
      (∑ j : Fin N, ∑ b : Fin n, (laplacianMatrix G ⊗ₖ M) (i, a) (j, b) * y j b) =
        ∑ j : Fin N, laplacianMatrix G i j * (M *ᵥ y j) a := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Matrix.kronecker_apply, mul_assoc]
  rw [h1]
  have h2 : ∑ j : Fin N, laplacianMatrix G i j * (M *ᵥ y j) a =
      (laplacianMatrix G *ᵥ fun j ↦ (M *ᵥ y j) a) i := rfl
  rw [h2, laplacianMatrix_mulVec_apply, consensusDiscrepancy_def]
  have hlin :
      M *ᵥ (∑ j ∈ neighborFinset G i, (y i - y j)) =
        ∑ j ∈ neighborFinset G i, (M *ᵥ y i - M *ᵥ y j) := by
    rw [← Matrix.mulVecLin_apply, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_sub, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply]
  rw [hlin, Finset.sum_apply]
  rfl

/-- Specializing `laplacianMatrix_kronecker_mulVec_apply` to `M = 1` identifies
`(\mathcal{L} ⊗ I_n) y` entrywise with `consensusDiscrepancy G y`. -/
theorem laplacianMatrix_kronecker_one_mulVec_apply {n : ℕ} (G : Digraph (Fin N))
    (y : Fin N → Fin n → ℝ) (i : Fin N) (a : Fin n) :
    ((laplacianMatrix G ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ fun p : Fin N × Fin n ↦ y p.1 p.2)
        (i, a) =
      consensusDiscrepancy G y i a := by
  rw [laplacianMatrix_kronecker_mulVec_apply, Matrix.one_mulVec]

end CommunicationDigraph

/-! ### 2. Spanning-Tree Spectral Theorem and Spectral Margin -/

section SpanningTreeSpectrum

variable {N : ℕ}

private theorem eq_of_hasDirectedPath_of_max {G : Digraph (Fin N)} {v : Fin N → ℝ}
    (hv : laplacianMatrix G *ᵥ v = 0) {i j : Fin N} (hpath : HasDirectedPath G i j)
    (hmax : ∀ k : Fin N, v k ≤ v j) : v i = v j := by
  induction hpath with
  | refl => rfl
  | @tail w u _ hwu ih =>
    have hrow : ∑ k ∈ neighborFinset G u, (v u - v k) = 0 := by
      rw [← laplacianMatrix_mulVec_apply, hv, Pi.zero_apply]
    have hnonneg : ∀ k ∈ neighborFinset G u, 0 ≤ v u - v k := fun k _ ↦ sub_nonneg.mpr (hmax k)
    have hall := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hrow
    have hwu_mem : w ∈ neighborFinset G u := mem_neighborFinset_iff.mpr hwu
    have hvw : v w = v u := (sub_eq_zero.mp (hall w hwu_mem)).symm
    exact (ih fun k ↦ hvw ▸ hmax k).trans hvw

/-- Under `HasDirectedSpanningTree G`, a real vector `v` lies in the right kernel of
`laplacianMatrix G` if and only if `v` is constant across all agents. -/
theorem laplacianMatrix_mulVec_eq_zero_iff {G : Digraph (Fin N)} (hG : HasDirectedSpanningTree G)
    {v : Fin N → ℝ} :
    laplacianMatrix G *ᵥ v = 0 ↔ ∃ c : ℝ, v = fun _ ↦ c := by
  refine ⟨fun hv ↦ ?_, ?_⟩
  · obtain ⟨r, hr⟩ := hG
    have hne : (Finset.univ : Finset (Fin N)).Nonempty := ⟨r, Finset.mem_univ r⟩
    obtain ⟨j_max, -, hj_max⟩ := Finset.exists_max_image Finset.univ v hne
    have hr_max : v r = v j_max :=
      eq_of_hasDirectedPath_of_max hv (hr j_max) fun k ↦ hj_max k (Finset.mem_univ k)
    have hnv : laplacianMatrix G *ᵥ (-v) = 0 := by rw [Matrix.mulVec_neg, hv, neg_zero]
    obtain ⟨j_min, -, hj_min⟩ := Finset.exists_max_image Finset.univ (-v) hne
    have hr_min : (-v) r = (-v) j_min :=
      eq_of_hasDirectedPath_of_max hnv (hr j_min) fun k ↦ hj_min k (Finset.mem_univ k)
    refine ⟨v r, funext fun k ↦ le_antisymm ?_ ?_⟩
    · rw [hr_max]
      exact hj_max k (Finset.mem_univ k)
    · have hle : (-v) k ≤ (-v) r := by
        rw [hr_min]
        exact hj_min k (Finset.mem_univ k)
      change -v k ≤ -v r at hle
      linarith
  · rintro ⟨c, rfl⟩
    exact laplacianMatrix_mulVec_const G c

/-- Under `HasDirectedSpanningTree G`, a complex vector `z` lies in the right kernel of
`complexLaplacian G` if and only if `z` is constant across all agents. -/
theorem complexLaplacian_mulVec_eq_zero_iff {G : Digraph (Fin N)} (hG : HasDirectedSpanningTree G)
    {z : Fin N → ℂ} :
    complexLaplacian G *ᵥ z = 0 ↔ ∃ c : ℂ, z = fun _ ↦ c := by
  refine ⟨fun hz ↦ ?_, ?_⟩
  · have hre : laplacianMatrix G *ᵥ (fun i ↦ (z i).re) = 0 := by
      ext i
      rw [← re_complexLaplacian_mulVec, hz]
      rfl
    have him : laplacianMatrix G *ᵥ (fun i ↦ (z i).im) = 0 := by
      ext i
      rw [← im_complexLaplacian_mulVec, hz]
      rfl
    obtain ⟨cre, hcre⟩ := (laplacianMatrix_mulVec_eq_zero_iff hG).mp hre
    obtain ⟨cim, hcim⟩ := (laplacianMatrix_mulVec_eq_zero_iff hG).mp him
    refine ⟨⟨cre, cim⟩, funext fun i ↦ Complex.ext ?_ ?_⟩
    · exact congrFun hcre i
    · exact congrFun hcim i
  · rintro ⟨c, rfl⟩
    exact complexLaplacian_mulVec_const G c

/-- Under `HasDirectedSpanningTree G`, the right kernel of `(complexLaplacian G).mulVecLin` is the
`ℂ`-span of the all-ones vector. -/
theorem ker_complexLaplacian_eq_span_ones {G : Digraph (Fin N)} (hG : HasDirectedSpanningTree G) :
    LinearMap.ker (complexLaplacian G).mulVecLin =
      Submodule.span ℂ {fun _ : Fin N ↦ (1 : ℂ)} := by
  ext z
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, complexLaplacian_mulVec_eq_zero_iff hG,
    Submodule.mem_span_singleton]
  refine ⟨?_, ?_⟩
  · rintro ⟨c, rfl⟩
    exact ⟨c, funext fun _ ↦ mul_one c⟩
  · rintro ⟨c, rfl⟩
    exact ⟨c, funext fun _ ↦ mul_one c⟩

/-- Under `HasDirectedSpanningTree G`, the geometric multiplicity of `0` for `complexLaplacian G`
equals `1`. -/
theorem finrank_ker_complexLaplacian_eq_one {G : Digraph (Fin N)}
    (hG : HasDirectedSpanningTree G) :
    Module.finrank ℂ (LinearMap.ker (complexLaplacian G).mulVecLin) = 1 := by
  obtain ⟨r, hr⟩ := hG
  have hne : (fun _ : Fin N ↦ (1 : ℂ)) ≠ 0 := fun h ↦ one_ne_zero (congrFun h r)
  rw [ker_complexLaplacian_eq_span_ones ⟨r, hr⟩, finrank_span_singleton hne]

private theorem eq_zero_of_laplacianMatrix_mulVec_eq_const {G : Digraph (Fin N)}
    [Nonempty (Fin N)] {w : Fin N → ℝ} {c : ℝ} (hw : laplacianMatrix G *ᵥ w = fun _ ↦ c) :
    c = 0 := by
  obtain ⟨j_max, -, hj_max⟩ := Finset.exists_max_image Finset.univ w Finset.univ_nonempty
  obtain ⟨j_min, -, hj_min⟩ := Finset.exists_min_image Finset.univ w Finset.univ_nonempty
  have hc_nonneg : 0 ≤ c := by
    have h1 := congrFun hw j_max
    rw [laplacianMatrix_mulVec_apply] at h1
    rw [← h1]
    exact Finset.sum_nonneg fun k _ ↦ sub_nonneg.mpr (hj_max k (Finset.mem_univ k))
  have hc_nonpos : c ≤ 0 := by
    have h2 := congrFun hw j_min
    rw [laplacianMatrix_mulVec_apply] at h2
    rw [← h2]
    exact Finset.sum_nonpos fun k _ ↦ sub_nonpos.mpr (hj_min k (Finset.mem_univ k))
  exact le_antisymm hc_nonpos hc_nonneg

/-- Under `HasDirectedSpanningTree G`, `complexLaplacian G` has no nontrivial generalized
eigenvectors of rank `2` at `0`: `ker ((complexLaplacian G) ^ 2) = ker (complexLaplacian G)`. -/
theorem ker_sq_complexLaplacian_eq_ker {G : Digraph (Fin N)} (hG : HasDirectedSpanningTree G) :
    LinearMap.ker (((complexLaplacian G) ^ 2).mulVecLin) =
      LinearMap.ker (complexLaplacian G).mulVecLin := by
  obtain ⟨r, hr⟩ := hG
  let _ : Nonempty (Fin N) := ⟨r⟩
  ext z
  simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, sq, ← Matrix.mulVec_mulVec]
  refine ⟨fun hz ↦ ?_, fun hz ↦ by rw [hz, Matrix.mulVec_zero]⟩
  obtain ⟨c, hc⟩ := (complexLaplacian_mulVec_eq_zero_iff ⟨r, hr⟩).mp hz
  have hre : laplacianMatrix G *ᵥ (fun i ↦ (z i).re) = fun _ ↦ c.re := by
    ext i
    rw [← re_complexLaplacian_mulVec, hc]
  have him : laplacianMatrix G *ᵥ (fun i ↦ (z i).im) = fun _ ↦ c.im := by
    ext i
    rw [← im_complexLaplacian_mulVec, hc]
  have hc0 : c = 0 :=
    Complex.ext (eq_zero_of_laplacianMatrix_mulVec_eq_const hre)
      (eq_zero_of_laplacianMatrix_mulVec_eq_const him)
  rw [hc, hc0]
  rfl

/-- Under `HasDirectedSpanningTree G`, the generalized kernel of rank `2` at `0` has dimension `1`:
`finrank ℂ (ker (((complexLaplacian G) ^ 2).mulVecLin)) = 1`. -/
theorem finrank_ker_sq_complexLaplacian_eq_one {G : Digraph (Fin N)}
    (hG : HasDirectedSpanningTree G) :
    Module.finrank ℂ (LinearMap.ker (((complexLaplacian G) ^ 2).mulVecLin)) = 1 := by
  rw [ker_sq_complexLaplacian_eq_ker hG, finrank_ker_complexLaplacian_eq_one hG]

/-- **Gershgorin / maximum-modulus positivity for Laplacian eigenvectors**: for *any* directed
graph `G : Digraph (Fin N)`, every nonzero eigenvalue `μ ≠ 0` with a nonzero right eigenvector
`complexLaplacian G *ᵥ z = μ • z` satisfies `0 < μ.re`. -/
theorem re_pos_of_mulVec_eq_smul {G : Digraph (Fin N)} {μ : ℂ} {z : Fin N → ℂ} (hμ : μ ≠ 0)
    (hz : z ≠ 0) (heig : complexLaplacian G *ᵥ z = μ • z) : 0 < μ.re := by
  obtain ⟨k₀, hk₀⟩ : ∃ k : Fin N, z k ≠ 0 := Function.ne_iff.mp hz
  have hne : (Finset.univ : Finset (Fin N)).Nonempty := ⟨k₀, Finset.mem_univ k₀⟩
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_max_image Finset.univ (fun i ↦ ‖z i‖) hne
  have hzi₀_pos : 0 < ‖z i₀‖ :=
    lt_of_lt_of_le (norm_pos_iff.mpr hk₀) (hi₀ k₀ (Finset.mem_univ k₀))
  set S : Finset (Fin N) := (neighborFinset G i₀).erase i₀
  set d : ℝ := (S.card : ℝ)
  have hd_nonneg : 0 ≤ d := Nat.cast_nonneg S.card
  have hsum_eq : ∑ j ∈ neighborFinset G i₀, (z i₀ - z j) = ∑ j ∈ S, (z i₀ - z j) := by
    by_cases hmem : i₀ ∈ neighborFinset G i₀
    · have hadd := Finset.add_sum_erase (neighborFinset G i₀) (fun j ↦ z i₀ - z j) hmem
      rw [sub_self, zero_add] at hadd
      exact hadd.symm
    · have her : (neighborFinset G i₀).erase i₀ = neighborFinset G i₀ :=
        Finset.erase_eq_of_notMem hmem
      change ∑ j ∈ neighborFinset G i₀, (z i₀ - z j) =
        ∑ j ∈ (neighborFinset G i₀).erase i₀, (z i₀ - z j)
      rw [her]
  have hrow := congrFun heig i₀
  rw [complexLaplacian_mulVec_apply, hsum_eq, Pi.smul_apply, smul_eq_mul, Finset.sum_sub_distrib,
    Finset.sum_const, nsmul_eq_mul] at hrow
  have hcard_mul : (S.card : ℂ) * z i₀ = (d : ℂ) * z i₀ := rfl
  have heq : ((d : ℂ) - μ) * z i₀ = ∑ j ∈ S, z j := by
    have hsum : (d : ℂ) * z i₀ - ∑ j ∈ S, z j = μ * z i₀ := by
      rw [← hcard_mul]
      exact hrow
    rw [sub_mul]
    linear_combination hsum
  have hnorm : ‖(d : ℂ) - μ‖ * ‖z i₀‖ ≤ d * ‖z i₀‖ := by
    rw [← norm_mul, heq]
    calc
      ‖∑ j ∈ S, z j‖ ≤ ∑ j ∈ S, ‖z j‖ := norm_sum_le S z
      _ ≤ ∑ _j ∈ S, ‖z i₀‖ := Finset.sum_le_sum fun j _ ↦ hi₀ j (Finset.mem_univ j)
      _ = d * ‖z i₀‖ := by simp [d]
  have hball : ‖(d : ℂ) - μ‖ ≤ d := le_of_mul_le_mul_right hnorm hzi₀_pos
  have hsq : ‖(d : ℂ) - μ‖ ^ 2 ≤ d ^ 2 := sq_le_sq₀ (norm_nonneg _) hd_nonneg |>.mpr hball
  rw [Complex.sq_norm, Complex.normSq_apply] at hsq
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, zero_sub,
    mul_neg, neg_mul, neg_neg] at hsq
  have hμ_pos : 0 < μ.re * μ.re + μ.im * μ.im := by
    simpa [Complex.normSq_apply] using Complex.normSq_pos.mpr hμ
  have hprod_pos : 0 < 2 * d * μ.re := by nlinarith
  by_contra hle
  push Not at hle
  have hnonpos : 2 * d * μ.re ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) hle
  linarith

/-- Equivalence between characteristic-polynomial roots and endomorphism eigenvalues for any
complex `N × N` matrix. -/
theorem isRoot_charpoly_iff_hasEigenvalue (A : Matrix (Fin N) (Fin N) ℂ) (μ : ℂ) :
    A.charpoly.IsRoot μ ↔ Module.End.HasEigenvalue A.mulVecLin μ := by
  have heq : A.mulVecLin = Matrix.toLin' A := rfl
  rw [heq, Module.End.hasEigenvalue_iff_mem_spectrum, A.spectrum_toLin',
    A.mem_spectrum_iff_isRoot_charpoly]

/-- Every eigenvalue `μ ≠ 0` of `(complexLaplacian G).mulVecLin` has strictly positive real part. -/
theorem re_pos_of_hasEigenvalue {G : Digraph (Fin N)} {μ : ℂ} (hμ : μ ≠ 0)
    (heig : Module.End.HasEigenvalue (complexLaplacian G).mulVecLin μ) : 0 < μ.re := by
  obtain ⟨z, hz_mem, hz_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot heig
  rw [Module.End.mem_eigenspace_iff, Matrix.mulVecLin_apply] at hz_mem
  exact re_pos_of_mulVec_eq_smul hμ hz_ne hz_mem

/-- Every nonzero root `μ ≠ 0` of `(complexLaplacian G).charpoly` satisfies `0 < μ.re`. -/
theorem re_pos_of_isRoot_charpoly {G : Digraph (Fin N)} {μ : ℂ} (hμ : μ ≠ 0)
    (hroot : (complexLaplacian G).charpoly.IsRoot μ) : 0 < μ.re :=
  re_pos_of_hasEigenvalue hμ ((isRoot_charpoly_iff_hasEigenvalue (complexLaplacian G) μ).mp hroot)

/-- Every root `μ` of `(complexLaplacian G).charpoly` has nonnegative real part (`0 ≤ μ.re`). -/
theorem re_nonneg_of_isRoot_charpoly {G : Digraph (Fin N)} {μ : ℂ}
    (hroot : (complexLaplacian G).charpoly.IsRoot μ) : 0 ≤ μ.re := by
  by_cases hμ : μ = 0
  · subst hμ
    simp
  · exact (re_pos_of_isRoot_charpoly hμ hroot).le

/-- Set of real parts of all nonzero eigenvalues of `complexLaplacian G`. -/
def nonzeroEigenvalueReSet (G : Digraph (Fin N)) : Set ℝ :=
  {x : ℝ | ∃ μ : ℂ, μ ≠ 0 ∧ (complexLaplacian G).charpoly.IsRoot μ ∧ x = μ.re}

/-- Definitional expansion of `nonzeroEigenvalueReSet`. -/
theorem nonzeroEigenvalueReSet_def (G : Digraph (Fin N)) :
    nonzeroEigenvalueReSet G =
      {x : ℝ | ∃ μ : ℂ, μ ≠ 0 ∧ (complexLaplacian G).charpoly.IsRoot μ ∧ x = μ.re} :=
  rfl

/-- Membership characterization for `nonzeroEigenvalueReSet`. -/
@[simp, grind =]
theorem mem_nonzeroEigenvalueReSet_iff {G : Digraph (Fin N)} {x : ℝ} :
    x ∈ nonzeroEigenvalueReSet G ↔
      ∃ μ : ℂ, μ ≠ 0 ∧ (complexLaplacian G).charpoly.IsRoot μ ∧ x = μ.re :=
  Iff.rfl

/-- `nonzeroEigenvalueReSet G` is finite because `(complexLaplacian G).charpoly` is monic and
therefore nonzero. -/
theorem nonzeroEigenvalueReSet_finite (G : Digraph (Fin N)) :
    (nonzeroEigenvalueReSet G).Finite := by
  have hp : (complexLaplacian G).charpoly ≠ 0 :=
    (Matrix.charpoly_monic (complexLaplacian G)).ne_zero
  refine ((complexLaplacian G).charpoly.roots.toFinset.finite_toSet.image Complex.re).subset ?_
  rintro x ⟨μ, -, hroot, rfl⟩
  exact ⟨μ, Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp).mpr hroot), rfl⟩

/-- `nonzeroEigenvalueReSet G` is bounded below by `0`. -/
theorem nonzeroEigenvalueReSet_bddBelow (G : Digraph (Fin N)) :
    BddBelow (nonzeroEigenvalueReSet G) := by
  refine ⟨0, ?_⟩
  rintro x ⟨μ, hμ, hroot, rfl⟩
  exact (re_pos_of_isRoot_charpoly hμ hroot).le

/-- Minimum real part `\mathrm{Re}(\lambda_2(\mathcal{L}))` among all nonzero eigenvalues of the
graph Laplacian `complexLaplacian G`. -/
noncomputable def spectralMargin (G : Digraph (Fin N)) : ℝ :=
  sInf (nonzeroEigenvalueReSet G)

/-- Definitional expansion of `spectralMargin`. -/
theorem spectralMargin_def (G : Digraph (Fin N)) :
    spectralMargin G = sInf (nonzeroEigenvalueReSet G) :=
  rfl

/-- `spectralMargin G` is nonnegative for every digraph `G`. -/
theorem spectralMargin_nonneg (G : Digraph (Fin N)) : 0 ≤ spectralMargin G := by
  rw [spectralMargin_def]
  exact Real.sInf_nonneg fun x hx ↦ by
    obtain ⟨μ, hμ, hroot, rfl⟩ := hx
    exact (re_pos_of_isRoot_charpoly hμ hroot).le

/-- Every nonzero root `μ` of `(complexLaplacian G).charpoly` satisfies
`spectralMargin G ≤ μ.re`. -/
theorem spectralMargin_le_re {G : Digraph (Fin N)} {μ : ℂ} (hμ : μ ≠ 0)
    (hroot : (complexLaplacian G).charpoly.IsRoot μ) :
    spectralMargin G ≤ μ.re :=
  csInf_le (nonzeroEigenvalueReSet_bddBelow G) ⟨μ, hμ, hroot, rfl⟩

end SpanningTreeSpectrum

end Papers.arxiv_1502_03500
