module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yaping Mao, Zhiwei Guo, Hong-Jian Lai, and
   Haixing Zhao, "On the Equitable Vertex Arboricity of Graphs", arXiv:1506.00132 (v1),
   https://arxiv.org/abs/1506.00132. Original paper copyright (c) 2015 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ExtremalGraphTheory.TriangleLinkGraph
public import Papers.arxiv_1506_00132.Defs

/-!
# Characterization of Graphs with Given Strong Equitable Vertex $k$-Arboricity (`arXiv:1506.00132`)

Formalizes Section 3 (*Graphs with given strong equitable vertex $k$-arboricity*, lines 507–782) of
Yaping Mao, Zhiwei Guo, Hong-Jian Lai, and Haixing Zhao, *On the Equitable Vertex Arboricity of
Graphs* (`arXiv:1506.00132` v1, `main.tex`).

For a nonempty finite simple graph $G$ of order $n$:
1. **Bounds**: $1 \le {va_k}^\equiv(G) \le \lceil n / 2 \rceil$ for $k \ge 1$.
2. **Characterization of ${va_k}^\equiv(G) = 1$**: holds if and only if $G$ is acyclic (a forest)
   of maximum degree $\Delta(G) \le k$ (or simply $G$ is acyclic when $k = \infty$).
3. **Unified matching-partition engine**: when $n = 3m + 2r$ and $m + r = q \ge 1$, a matching of
   size $m$ in the complement $G^c$ yields an equitable $(q, k)$-tree-coloring for all $k \ge 2$
   (`equitablyTreeColorable_of_hasMatchingOfSize`), while any equitable $(q, k)$-tree-coloring
   forces $m \le \nu(G^c)$ (`maxMatchingSize_ge_of_equitablyTreeColorable`).
4. **Order-$4$ complement-path equivalence**: on $4$-vertex graphs, $G$ is acyclic with
   $\Delta(G) \le 2$ if and only if $P_4 \sqsubseteq G^c$
   (`isAcyclic_and_maxDegree_le_two_iff_pathGraph_four_isContained_compl`).
5. **Characterization of ${va_k}^\equiv(G) = \lceil n / 2 \rceil$**: odd $n \ge 3$ ($G = K_n$),
   even $n \ge 2$ (handling $n = 2$, $n = 4$ both at $k = 2$ via $P_4 \not\sqsubseteq G^c$ and for
   general $k \ge 2$ via $\neg(G.\text{IsAcyclic} \wedge \Delta(G) \le k)$, and $n \ge 6$ via
   maximum matchings of $G^c$, equivalently $\nu(G^c) \le 1$), and their combined odd/even
   characterizations.
6. **Characterization of ${va_k}^\equiv(G) = \lceil n / 2 \rceil - 1$** for $n \ge 9$, $n \ne 10$,
   and $k \ge 2$ via maximum matchings in $G^c$.
7. **Non-trivial, non-complete intended-domain witnesses** on orders $n = 6$, $9$, and $12$, plus
   **six Section 3 boundary counterexamples** at $n = 1$ and $k = 0, 1, 2, 3$.

## Main declarations

- **General bounds and value-$1$ characterizations**:
  `Papers.arxiv_1506_00132.strongEquitableVertexArboricity_bounds`,
  `Papers.arxiv_1506_00132.strongEquitableVertexArboricity_eq_one_iff`, and
  `Papers.arxiv_1506_00132.strongEquitableVertexArboricity_eq_one_iff_top`.
- **Complement-matching and $4$-vertex tree-coloring infrastructure**:
  `Papers.arxiv_1506_00132.equitablyTreeColorable_of_hasMatchingOfSize`,
  `Papers.arxiv_1506_00132.maxMatchingSize_ge_of_equitablyTreeColorable`, and
  `Papers.arxiv_1506_00132.isAcyclic_and_maxDegree_le_two_iff_pathGraph_four_isContained_compl`.
- **Characterization of ${va_k}^\equiv(G) = \lceil n / 2 \rceil$ and $\lceil n / 2 \rceil - 1$**:
  `Papers.arxiv_1506_00132.strongEquitableVertexArboricity_eq_ceil_half_iff_of_odd`,
  `Papers.arxiv_1506_00132.strongEquitableVertexArboricity_eq_two_iff_of_card_four`,
  `strongEquitableVertexArboricity_eq_ceil_half_iff_maxMatchingSize_le_one`,
  `Papers.arxiv_1506_00132.strongEquitableVertexArboricity_eq_ceil_half_iff_of_even`,
  `Papers.arxiv_1506_00132.strongEquitableVertexArboricity_eq_ceil_half_iff`,
  `Papers.arxiv_1506_00132.strongEquitableVertexArboricity_eq_ceil_half_iff_two`, and
  `Papers.arxiv_1506_00132.strongEquitableVertexArboricity_eq_ceil_half_sub_one_iff`.
- **Concrete non-complete witnesses**:
  `Papers.arxiv_1506_00132.strongEquitableVertexArboricity_delete_one_edge_fin_six`,
  `Papers.arxiv_1506_00132.strongEquitableVertexArboricity_delete_one_edge_fin_nine`, and
  `Papers.arxiv_1506_00132.strongEquitableVertexArboricity_delete_two_edges_fin_twelve`.
- **Section 3 boundary counterexamples** (in `Papers.arxiv_1506_00132`):
  `Papers.arxiv_1506_00132.strongEquitableVertexArboricity_fin_one`,
  `Papers.arxiv_1506_00132.strongEquitableVertexArboricity_completeGraph_three_zero`,
  `Papers.arxiv_1506_00132.not_top_and_strongEquitableVertexArboricity_eq_ceil_half_one`,
  `Papers.arxiv_1506_00132.strongEquitableVertexArboricity_delete_one_edge_fin_nine_one`,
  `strongEquitableVertexArboricity_completeGraph_six_two_and_maxMatchingSize_zero`, and
  `not_pathGraph_four_compl_and_strongEquitableVertexArboricity_star_four_three`.

## Source correspondence

- `main.tex`, Section 3 (lines 507–782):
  - Proposition 3.1 (lines 511–522):
    `strongEquitableVertexArboricity_bounds`.
  - Proposition 3.2 (lines 526–537):
    `strongEquitableVertexArboricity_eq_one_iff` and
    `strongEquitableVertexArboricity_eq_one_iff_top`.
  - Theorem 3.1 (lines 539–552):
    `strongEquitableVertexArboricity_eq_ceil_half_iff_two` and
    `strongEquitableVertexArboricity_eq_ceil_half_iff`.
  - Lemma 3.1 (lines 555–591):
    `strongEquitableVertexArboricity_eq_ceil_half_iff_of_odd`.
  - Lemma 3.2 (lines 593–650):
    `isAcyclic_and_maxDegree_le_two_iff_pathGraph_four_isContained_compl`,
    `strongEquitableVertexArboricity_eq_two_iff_of_card_four`,
    `strongEquitableVertexArboricity_eq_ceil_half_iff_maxMatchingSize_le_one`, and
    `strongEquitableVertexArboricity_eq_ceil_half_iff_of_even`.
  - Theorem 3.2 (lines 654–781):
    `strongEquitableVertexArboricity_eq_ceil_half_sub_one_iff`.

## Formalization Notes

- **Statement discrepancies in Proposition 3.1, Lemma 3.1, Lemma 3.2, Theorem 3.1,
  and Theorem 3.2**:
  1. Lemma 3.2 (line 594) says *"let $n \ge 3$ be an even integer"* before condition $(1)$
     ($n = 2$); we state `2 ≤ Fintype.card V` (with `strongEquitableVertexArboricity_fin_one`
     witnessing $n = 1$ for Theorem 3.1).
  2. Lemma 3.2 condition $(3)$ (line 603) writes $1 \le |M| \le m - 1$, omitting $|M| = 0$
     ($G = K_n$); Theorem 3.1 (line 550) states $|M| \le m - 1$ ($\nu(G^c) \le 1$). Witnessed
     at $n = 6$, $k = 2$ by
     `strongEquitableVertexArboricity_completeGraph_six_two_and_maxMatchingSize_zero`.
  3. Condition $(2)$ ($n = 4$: $P_4 \not\sqsubseteq G^c$) holds at $k = 2$; for $k \ge 3$,
     $K_{1, 3}$ has ${va_k}^\equiv(K_{1, 3}) = 1$ with $P_4 \not\sqsubseteq K_3 \sqcup K_1$
     (`not_pathGraph_four_compl_and_strongEquitableVertexArboricity_star_four_three`). Both
     `strongEquitableVertexArboricity_eq_ceil_half_iff_two` ($k = 2$) and
     `strongEquitableVertexArboricity_eq_ceil_half_iff` ($k \ge 2$) are proved.
  4. Proposition 3.1 needs $k \ge 1$ (`strongEquitableVertexArboricity_completeGraph_three_zero` at
     $k = 0$), and Lemma 3.1, Lemma 3.2, Theorem 3.1, and Theorem 3.2 need
     $k \ge 2$ (`not_top_and_strongEquitableVertexArboricity_eq_ceil_half_one` on $K_5 - e$ at
     $k = 1$, and `strongEquitableVertexArboricity_delete_one_edge_fin_nine_one` on $K_9 - e$ at
     $k < 2$ satisfying $9 \le n$, $n \ne 10$, and the matching condition of Theorem 3.2).
-/

@[expose] public section

open scoped Finset SimpleGraph

namespace Papers.arxiv_1506_00132

open SimpleGraph

/-! ### 1. General Bounds and Characterization of ${va_k}^\equiv(G) = 1$ -/

section BoundsAndOne

variable {V : Type*}

/-- For `1 ≤ k`, every nonempty finite simple graph `G` satisfies
`1 ≤ strongEquitableVertexArboricity G k` and
`strongEquitableVertexArboricity G k ≤ (Fintype.card V + 1) / 2`. -/
theorem strongEquitableVertexArboricity_bounds [Fintype V] [Nonempty V] (G : SimpleGraph V)
    {k : ℕ∞} (hk : 1 ≤ k) :
    1 ≤ strongEquitableVertexArboricity G k ∧
      strongEquitableVertexArboricity G k ≤ (Fintype.card V + 1) / 2 :=
  ⟨one_le_strongEquitableVertexArboricity G k,
   (strongEquitableVertexArboricity_le_iff G k
      (by have := Fintype.card_pos (α := V); omega)).mpr fun _ ht' ↦
    equitablyTreeColorable_of_ceil_half_le G hk ht'⟩

/-- On any finite vertex type `V` and `k : ℕ`, a graph `G` satisfies
`strongEquitableVertexArboricity G (k : ℕ∞) = 1` if and only if `G` is acyclic and has maximum
degree at most `k`. -/
theorem strongEquitableVertexArboricity_eq_one_iff [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (k : ℕ) :
    strongEquitableVertexArboricity G (k : ℕ∞) = 1 ↔ G.IsAcyclic ∧ G.maxDegree ≤ k := by
  constructor
  · intro h1
    obtain ⟨c, -, htree⟩ := equitablyTreeColorable_of_strongEquitableVertexArboricity_le G h1.le
    obtain ⟨hacyc0, hdeg0⟩ := isTreeColoring_coe_iff_maxDegree.mp htree 0
    let iso : G ≃g G.induce {v : V | c v = 0} :=
      { toFun := fun v ↦ ⟨v, Fin.eq_zero (c v)⟩
        invFun := Subtype.val
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_rel_iff' := Iff.rfl }
    exact ⟨iso.isAcyclic_iff.mpr hacyc0, iso.maxDegree_eq ▸ hdeg0⟩
  · rintro ⟨hacyc, hdeg⟩
    refine le_antisymm ?_ (one_le_strongEquitableVertexArboricity G (k : ℕ∞))
    refine (strongEquitableVertexArboricity_le_iff G (k : ℕ∞) le_rfl).mpr fun t' ht' ↦ ?_
    obtain ⟨c, heq⟩ := exists_isEquitableColoring (V := V) ht'
    exact ⟨c, heq, isTreeColoring_coe_iff_maxDegree.mpr fun i ↦ ⟨hacyc.induce _,
      (Copy.maxDegree_mono (Embedding.induce {v : V | c v = i}).toCopy).trans hdeg⟩⟩

/-- On any finite vertex type `V`, `strongEquitableVertexArboricity G ⊤ = 1` if and only if `G` is
acyclic. -/
theorem strongEquitableVertexArboricity_eq_one_iff_top [Finite V] (G : SimpleGraph V) :
    strongEquitableVertexArboricity G ⊤ = 1 ↔ G.IsAcyclic := by
  refine ⟨fun h1 ↦ ?_, fun hacyc ↦ le_antisymm
    ((strongEquitableVertexArboricity_le_iff G ⊤ le_rfl).mpr fun t' ht' ↦
      let ⟨c, heq⟩ := exists_isEquitableColoring (V := V) ht'
      ⟨c, heq, fun i ↦ ⟨hacyc.induce _, fun _ ↦ le_top⟩⟩)
    (one_le_strongEquitableVertexArboricity G ⊤)⟩
  obtain ⟨c, -, htree⟩ := equitablyTreeColorable_of_strongEquitableVertexArboricity_le G h1.le
  exact ((htree 0).1).comap ⟨fun v ↦ ⟨v, Fin.eq_zero (c v)⟩, fun h ↦ h⟩
    (fun _ _ h ↦ congrArg Subtype.val h)

end BoundsAndOne

/-! ### 2. Unified Complement-Matching Partition Engine -/

section MatchingPartitionEngine

variable {V : Type*}

/-- If every color class of `c : V → α` either has extended cardinality at most `2`, or has
extended cardinality at most `3` and contains a pair of distinct non-adjacent vertices of `G`, then
`c` is a `k`-tree-coloring of `G` for every `2 ≤ k`. -/
private lemma isTreeColoring_of_forall_le_two_or_nonadj [Finite V] {α : Type*}
    {G : SimpleGraph V} {k : ℕ∞} (hk : 2 ≤ k) {c : V → α}
    (hcl : ∀ i : α, {v : V | c v = i}.encard ≤ 2 ∨
      ({v : V | c v = i}.encard ≤ 3 ∧
        ∃ u w : V, c u = i ∧ c w = i ∧ u ≠ w ∧ ¬ G.Adj u w)) :
    IsTreeColoring G k c := by
  classical
  cases nonempty_fintype V
  let H : SimpleGraph V :=
    { Adj := fun u v ↦ G.Adj u v ∧ c u = c v
      symm := ⟨fun _ _ ⟨h1, h2⟩ ↦ ⟨h1.symm, h2.symm⟩⟩
      loopless := ⟨fun _ ⟨h1, _⟩ ↦ G.loopless.irrefl _ h1⟩ }
  have hind_eq : ∀ i : α, H.induce {v : V | c v = i} = G.induce {v : V | c v = i} := by
    intro i; ext ⟨u, hu⟩ ⟨v, hv⟩
    exact ⟨fun ⟨h, _⟩ ↦ h, fun h ↦ ⟨h, hu.trans hv.symm⟩⟩
  have hHbip : H.IsBipartite := by
    have hex : ∀ i : α, ∃ col_i : V → Fin 2,
        ∀ a b : V, c a = i → c b = i → G.Adj a b → col_i a ≠ col_i b := fun i ↦ by
      rcases hcl i with h2 | ⟨h3, u, w, hu, hw, huw, hnadj⟩
      · have hcard2 : Fintype.card {v : V | c v = i} ≤ 2 := by
          rw [← Set.toFinset_card, ← Set.ncard_eq_toFinset_card']
          exact Nat.cast_le.mp ((Set.toFinite _).cast_ncard_eq.trans_le h2)
        let emb := Fintype.equivFin {v : V | c v = i}
        refine ⟨fun v ↦ if hv : c v = i then
            ⟨(emb ⟨v, hv⟩).val, (emb ⟨v, hv⟩).isLt.trans_le hcard2⟩ else 0,
          fun a b ha hb hab hcol ↦ ?_⟩
        simp only [ha, hb, ↓reduceDIte, Fin.ext_iff] at hcol
        exact hab.ne (congrArg Subtype.val (emb.injective (Fin.ext hcol)))
      · refine ⟨fun v ↦ if v = u ∨ v = w then 0 else 1, fun a b ha hb hab hcol ↦ ?_⟩
        have hab_ne : a ≠ b := hab.ne
        dsimp at hcol; split_ifs at hcol with hauw hbuw hbuw
        · rcases hauw with rfl | rfl <;> rcases hbuw with rfl | rfl
          · exact hab_ne rfl
          · exact hnadj hab
          · exact hnadj hab.symm
          · exact hab_ne rfl
        · exact absurd hcol (by decide)
        · exact absurd hcol (by decide)
        · rw [not_or] at hauw hbuw
          have hsub : ({u, w, a, b} : Set V) ⊆ {v : V | c v = i} := fun z hz ↦ by
            rcases hz with rfl | rfl | rfl | rfl <;> assumption
          have h4 : ({u, w, a, b} : Set V).encard = 4 := by
            rw [Set.encard_insert_of_notMem (by simp [huw, Ne.symm hauw.1, Ne.symm hbuw.1]),
              Set.encard_insert_of_notMem (by simp [Ne.symm hauw.2, Ne.symm hbuw.2]),
              Set.encard_pair hab_ne]; norm_num
          exact absurd ((h4 ▸ Set.encard_mono hsub).trans h3) (by norm_num)
    choose col hcol using hex
    refine ⟨Coloring.mk (fun v ↦ col (c v) v) fun {u v} ⟨huv, hcuv⟩ ↦ ?_⟩
    rw [← hcuv]; exact hcol (c u) u v rfl hcuv.symm huv
  have h3all : ∀ i : α, {v : V | c v = i}.encard ≤ 3 := fun i ↦
    (hcl i).elim (fun h2 ↦ h2.trans (by norm_num)) And.left
  have hHtree := (isTreeColoring_of_isBipartite_of_encard_le_three hHbip le_rfl h3all).mono_k hk
  exact fun i ↦ by simpa [hind_eq i] using hHtree i

/-- When `Fintype.card V = 3 * m + 2 * r` with `m + r = q` and `2 ≤ k`, any matching of
size `m` in the complement `Gᶜ` yields an equitable `(q, k)`-tree-coloring of `G` by extending the
`m` non-edges of `G` to `3`-vertex color classes and partitioning the remaining `2 * r` vertices
into `r` classes of size `2`. -/
theorem equitablyTreeColorable_of_hasMatchingOfSize [Fintype V] {G : SimpleGraph V} {m r q : ℕ}
    (hcard : Fintype.card V = 3 * m + 2 * r) (hmr : m + r = q) {k : ℕ∞}
    (hk : 2 ≤ k) (hmatch : Gᶜ.HasMatchingOfSize m) :
    EquitablyTreeColorable G q k := by
  classical
  obtain ⟨M, hM, hMcard⟩ := hmatch
  let U : Finset V := (edgeMatchingVerts M)ᶜ
  have hcard_U : U.card = m + 2 * r := by
    rw [Finset.card_compl, hcard, hM.card_edgeMatchingVerts, hMcard]; omega
  let eM : Fin m ≃ M := (Fintype.equivFinOfCardEq (by simp [hMcard])).symm
  let eU : Fin (m + 2 * r) ≃ U := (Fintype.equivFinOfCardEq (by simp [hcard_U])).symm
  let S : Fin q → Finset V := fun i ↦
    if hi : i.val < m then
      insert (eU ⟨i.val, by omega⟩).1 (eM ⟨i.val, hi⟩).1.toFinset
    else
      {(eU ⟨m + 2 * (i.val - m), by have := i.isLt; omega⟩).1,
       (eU ⟨m + 2 * (i.val - m) + 1, by have := i.isLt; omega⟩).1}
  have hS_card : ∀ i : Fin q, (S i).card = if i.val < m then 3 else 2 := fun i ↦ by
    have hi_lt := i.isLt
    by_cases hi : i.val < m
    · simp only [S, hi, ↓reduceDIte, ↓reduceIte]
      have hnotMem : (eU ⟨i.val, by omega⟩).1 ∉ (eM ⟨i.val, hi⟩).1.toFinset := fun hmem ↦
        (Finset.mem_compl.mp (eU ⟨i.val, by omega⟩).2)
          (mem_edgeMatchingVerts_iff.mpr ⟨_, (eM _).2, Sym2.mem_toFinset.mp hmem⟩)
      rw [Finset.card_insert_of_notMem hnotMem,
        Sym2.card_toFinset_of_not_isDiag _ (hM.not_isDiag (eM _).2)]
    · simp only [S, hi, ↓reduceDIte, ↓reduceIte]
      refine Finset.card_pair fun h ↦ ?_
      have := congrArg Fin.val (eU.injective (Subtype.ext h)); dsimp at this; omega
  have hS_disj : (Set.univ : Set (Fin q)).PairwiseDisjoint S := by
    intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro v hvi hvj
    by_cases hi : i.val < m <;> by_cases hj : j.val < m
    · simp only [S, hi, hj, ↓reduceDIte, Finset.mem_insert, Sym2.mem_toFinset] at hvi hvj
      rcases hvi with rfl | hvi <;> rcases hvj with h | hvj
      · have hval : i.val = j.val := by simpa using Fin.ext_iff.mp (eU.injective (Subtype.ext h))
        exact hij (Fin.ext hval)
      · exact (Finset.mem_compl.mp (eU _).2) (mem_edgeMatchingVerts_iff.mpr ⟨_, (eM _).2, hvj⟩)
      · exact (Finset.mem_compl.mp (eU _).2)
          (mem_edgeMatchingVerts_iff.mpr ⟨_, (eM _).2, h ▸ hvi⟩)
      · have hval : i.val = j.val := by
          simpa using Fin.ext_iff.mp
            (eM.injective (Subtype.ext (hM.eq_of_mem (eM _).2 (eM _).2 hvi hvj)))
        exact hij (Fin.ext hval)
    · simp only [S, hi, hj, ↓reduceDIte, Finset.mem_insert, Finset.mem_singleton,
        Sym2.mem_toFinset] at hvi hvj
      rcases hvj with rfl | rfl <;> rcases hvi with h | hvi
      · have := Fin.ext_iff.mp (eU.injective (Subtype.ext h)); dsimp at this; omega
      · exact (Finset.mem_compl.mp (eU _).2) (mem_edgeMatchingVerts_iff.mpr ⟨_, (eM _).2, hvi⟩)
      · have := Fin.ext_iff.mp (eU.injective (Subtype.ext h)); dsimp at this; omega
      · exact (Finset.mem_compl.mp (eU _).2) (mem_edgeMatchingVerts_iff.mpr ⟨_, (eM _).2, hvi⟩)
    · simp only [S, hi, hj, ↓reduceDIte, Finset.mem_insert, Finset.mem_singleton,
        Sym2.mem_toFinset] at hvi hvj
      rcases hvi with rfl | rfl <;> rcases hvj with h | hvj
      · have := Fin.ext_iff.mp (eU.injective (Subtype.ext h.symm)); dsimp at this; omega
      · exact (Finset.mem_compl.mp (eU _).2) (mem_edgeMatchingVerts_iff.mpr ⟨_, (eM _).2, hvj⟩)
      · have := Fin.ext_iff.mp (eU.injective (Subtype.ext h.symm)); dsimp at this; omega
      · exact (Finset.mem_compl.mp (eU _).2) (mem_edgeMatchingVerts_iff.mpr ⟨_, (eM _).2, hvj⟩)
    · simp only [S, hi, hj, ↓reduceDIte, Finset.mem_insert, Finset.mem_singleton] at hvi hvj
      rcases hvi with rfl | rfl <;> rcases hvj with h | h <;>
        (have := Fin.ext_iff.mp (eU.injective (Subtype.ext h)); dsimp at this;
          exact hij (Fin.ext (by omega)))
  have hS_sum : (∑ i : Fin q, (S i).card) = Fintype.card V := by
    have hsplit : (∑ i : Fin q, (S i).card) =
        ∑ i : Fin q, (2 + if i.val < m then 1 else 0) :=
      Finset.sum_congr rfl fun i _ ↦ by rw [hS_card i]; split_ifs <;> omega
    have hcnt : #{i : Fin q | i.val < m} = m := by
      let f0 : Fin m ↪ Fin q := ⟨fun j ↦ ⟨j.val, by have := j.isLt; omega⟩,
        fun _ _ h ↦ Fin.ext (by simpa using Fin.ext_iff.mp h)⟩
      have heq_f : Finset.univ.map f0 = Finset.univ.filter (fun i : Fin q ↦ i.val < m) := by
        ext i; simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_filter, f0]
        exact ⟨fun ⟨j, hj⟩ ↦ hj ▸ j.isLt, fun hi ↦ ⟨⟨i.val, hi⟩, Fin.ext rfl⟩⟩
      rw [← heq_f, Finset.card_map, Finset.card_univ, Fintype.card_fin]
    rw [hsplit, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, Finset.sum_boole, hcnt, hcard]
    simp; omega
  have hS_univ : Finset.univ.biUnion S = Finset.univ := by
    refine Finset.eq_univ_of_card _ ?_
    rw [Finset.card_biUnion (fun i _ j _ hij ↦ hS_disj (Set.mem_univ i) (Set.mem_univ j) hij)]
    exact hS_sum
  have hex_i : ∀ v : V, ∃ i : Fin q, v ∈ S i := fun v ↦ by
    simpa using (hS_univ ▸ Finset.mem_univ v : v ∈ Finset.univ.biUnion S)
  let c : V → Fin q := fun v ↦ Classical.choose (hex_i v)
  have hfib : ∀ i : Fin q, ({v : V | c v = i} : Finset V) = S i := fun i ↦ by
    ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, c]
    refine ⟨fun h ↦ h ▸ Classical.choose_spec (hex_i v), fun hv ↦ ?_⟩
    by_contra hne
    exact Finset.disjoint_left.mp (hS_disj (Set.mem_univ _) (Set.mem_univ i) hne)
      (Classical.choose_spec (hex_i v)) hv
  have heq : IsEquitableColoring c := by
    rw [isEquitableColoring_iff_card_filter]
    intro i j; rw [hfib i, hfib j, hS_card i, hS_card j]; split_ifs <;> omega
  refine ⟨c, heq, isTreeColoring_of_forall_le_two_or_nonadj hk fun i ↦ ?_⟩
  have henc : ({v : V | c v = i} : Set V).encard = (((S i).card : ℕ) : ℕ∞) := by
    rw [← (Set.toFinite _).cast_ncard_eq, ← hfib i, ← Set.ncard_coe_finset]
    congr 2; ext v; simp
  by_cases hi : i.val < m
  · right
    rw [henc, hS_card i]; simp only [hi, ↓reduceIte]
    refine ⟨le_rfl, ?_⟩
    rcases heq_eM : eM ⟨i.val, hi⟩ with ⟨e, heM⟩
    induction e using Sym2.ind with | _ u w =>
    have hadj_c : Gᶜ.Adj u w := Gᶜ.mem_edgeSet.mp (hM.1 heM)
    rw [compl_adj] at hadj_c
    have huS : u ∈ S i := by simp [S, hi, heq_eM]
    have hwS : w ∈ S i := by simp [S, hi, heq_eM]
    rw [← hfib i] at huS hwS
    exact ⟨u, w, (Finset.mem_filter.mp huS).2, (Finset.mem_filter.mp hwS).2, hadj_c.1, hadj_c.2⟩
  · left; rw [henc, hS_card i]; simp [hi]

/-- Converse matching bound: if `Fintype.card V = 3 * m + 2 * r` with `m + r = q` (`1 ≤ q`) and `G`
admits an equitable `(q, k)`-tree-coloring, then `Gᶜ` contains a matching of size `m` (obtained by
choosing one non-edge inside each of the `m` color classes of cardinality `3`), so
`m ≤ Gᶜ.maxMatchingSize`. -/
theorem maxMatchingSize_ge_of_equitablyTreeColorable [Fintype V] {G : SimpleGraph V} {m r q : ℕ}
    (hcard : Fintype.card V = 3 * m + 2 * r) (hmr : m + r = q) (hq : 1 ≤ q) {k : ℕ∞}
    (hcol : EquitablyTreeColorable G q k) :
    m ≤ Gᶜ.maxMatchingSize := by
  classical
  obtain ⟨c, heq, htree⟩ := hcol
  have h23 : ∀ i : Fin q, #{v : V | c v = i} = 2 ∨ #{v : V | c v = i} = 3 := fun i ↦ by
    by_cases h3q : Fintype.card V = 3 * q
    · have hdvd : Fintype.card (Fin q) ∣ Fintype.card V := ⟨3, by simp [h3q, mul_comm]⟩
      have hdiv := card_filter_eq_div_of_isEquitableColoring_of_dvd heq hdvd i
      exact Or.inr (by simpa [Fintype.card_fin, h3q, Nat.mul_div_left 3 hq] using hdiv)
    · have hdiv2 : Fintype.card V / q = 2 := le_antisymm
        (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hq).mpr (by omega)))
        ((Nat.le_div_iff_mul_le hq).mpr (by omega))
      simpa [Fintype.card_fin, hdiv2] using
        card_filter_eq_or_eq_add_one_of_isEquitableColoring heq i
  let T3 : Finset (Fin q) := Finset.univ.filter fun i : Fin q ↦ #{v : V | c v = i} = 3
  let T2 : Finset (Fin q) := Finset.univ.filter fun i : Fin q ↦ #{v : V | c v = i} ≠ 3
  have hpart_q : T3.card + T2.card = q := by
    simpa [T3, T2] using Finset.card_filter_add_card_filter_not
      (s := Finset.univ) (fun i : Fin q ↦ #{v : V | c v = i} = 3)
  have hT3_card : T3.card = m := by
    have hsum_v : (∑ i : Fin q, #{v : V | c v = i}) = Fintype.card V := by
      rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise
        (f := c) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
    have hsplit : (∑ i : Fin q, #{v : V | c v = i}) =
        (∑ i ∈ T3, #{v : V | c v = i}) + (∑ i ∈ T2, #{v : V | c v = i}) := by
      simpa [T3, T2] using (Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun i : Fin q ↦ #{v : V | c v = i} = 3) (fun i ↦ #{v : V | c v = i})).symm
    have hsum3 : (∑ i ∈ T3, #{v : V | c v = i}) = 3 * T3.card :=
      (Finset.sum_congr rfl fun i hi ↦ (Finset.mem_filter.mp hi).2).trans (by simp [T3, mul_comm])
    have hsum2 : (∑ i ∈ T2, #{v : V | c v = i}) = 2 * T2.card :=
      (Finset.sum_congr rfl fun i hi ↦
        (h23 i).resolve_right (Finset.mem_filter.mp hi).2).trans (by simp [T2, mul_comm])
    rw [hsplit, hsum3, hsum2, hcard] at hsum_v; omega
  have hex_nonedge : ∀ i ∈ T3, ∃ e : Sym2 V, e ∈ Gᶜ.edgeSet ∧ ∀ v ∈ e, c v = i := fun i hi ↦ by
    obtain ⟨x, y, z, hxy, hxz, hyz, hset⟩ := Finset.card_eq_three.mp (Finset.mem_filter.mp hi).2
    have hmem : ∀ w ∈ ({x, y, z} : Finset V), c w = i := fun w hw ↦ by
      rw [← hset] at hw; exact (Finset.mem_filter.mp hw).2
    have hx := hmem x (by simp); have hy := hmem y (by simp); have hz := hmem z (by simp)
    have hnot3 : ¬ (G.Adj x y ∧ G.Adj x z ∧ G.Adj y z) := fun ⟨h1, h2, h3⟩ ↦ by
      let x' : {v : V | c v = i} := ⟨x, hx⟩; let y' : {v : V | c v = i} := ⟨y, hy⟩
      let z' : {v : V | c v = i} := ⟨z, hz⟩
      exact (htree i).1.cliqueFree_three {x', y', z'} (is3Clique_triple_iff.mpr ⟨h1, h2, h3⟩)
    by_cases h1 : G.Adj x y
    · by_cases h2 : G.Adj x z
      · exact ⟨s(y, z), Gᶜ.mem_edgeSet.mpr ⟨hyz, fun h3 ↦ hnot3 ⟨h1, h2, h3⟩⟩,
          fun v hv ↦ by rcases Sym2.mem_iff.mp hv with rfl | rfl <;> assumption⟩
      · exact ⟨s(x, z), Gᶜ.mem_edgeSet.mpr ⟨hxz, h2⟩,
          fun v hv ↦ by rcases Sym2.mem_iff.mp hv with rfl | rfl <;> assumption⟩
    · exact ⟨s(x, y), Gᶜ.mem_edgeSet.mpr ⟨hxy, h1⟩,
        fun v hv ↦ by rcases Sym2.mem_iff.mp hv with rfl | rfl <;> assumption⟩
  choose f hf using hex_nonedge
  let M : Finset (Sym2 V) := T3.attach.image (fun i ↦ f i.1 i.2)
  have hsame : ∀ {a b : {i // i ∈ T3}} {v : V},
      v ∈ f a.1 a.2 → v ∈ f b.1 b.2 → a = b := fun {a b v} hva hvb ↦
    Subtype.ext (((hf a.1 a.2).2 v hva).symm.trans ((hf b.1 b.2).2 v hvb))
  have hfinj : Function.Injective (fun i : {i // i ∈ T3} ↦ f i.1 i.2) := fun a b hab ↦ by
    obtain ⟨u, w, heq_a⟩ := Sym2.exists.mp ⟨f a.1 a.2, rfl⟩
    have hu_a : u ∈ f a.1 a.2 := heq_a ▸ Sym2.mem_mk_left u w
    exact hsame hu_a (by dsimp at hab; rwa [← hab])
  have hM_match : Gᶜ.IsMatchingSet (M : Set (Sym2 V)) :=
    ⟨fun e he ↦ by
      obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp he); exact (hf a.1 a.2).1,
     fun e₁ he₁ e₂ he₂ hne ↦ Set.disjoint_left.mpr fun v hva hvb ↦ by
      obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp he₁)
      obtain ⟨b, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp he₂)
      exact hne (congrArg (fun x : {i // i ∈ T3} ↦ f x.1 x.2) (hsame hva hvb))⟩
  refine le_maxMatchingSize_of_hasMatchingOfSize ⟨M, hM_match, ?_⟩
  rw [Finset.card_image_of_injective _ hfinj, Finset.card_attach, hT3_card]

end MatchingPartitionEngine

/-! ### 3. Order-$4$ Complement-Path Equivalence -/

section CardFourHelper

private lemma fin4_distinct_injective {V : Type*} {u v w x : V}
    (huv : u ≠ v) (huw : u ≠ w) (hux : u ≠ x) (hvw : v ≠ w) (hvx : v ≠ x) (hwx : w ≠ x) :
    Function.Injective
      (fun i : Fin 4 ↦ if i = 0 then u else if i = 1 then v else if i = 2 then w else x) := by
  intro a b hab; fin_cases a <;> fin_cases b <;> dsimp at hab
  all_goals first | rfl | exact (huv hab).elim | exact (huv hab.symm).elim |
    exact (huw hab).elim | exact (huw hab.symm).elim | exact (hux hab).elim |
    exact (hux hab.symm).elim | exact (hvw hab).elim | exact (hvw hab.symm).elim |
    exact (hvx hab).elim | exact (hvx hab.symm).elim | exact (hwx hab).elim |
    exact (hwx hab.symm).elim

private lemma pathGraph_four_copy_compl {V : Type*} {G : SimpleGraph V}
    {u v w x : V} (huv : u ≠ v) (huw : u ≠ w) (hux : u ≠ x)
    (hvw : v ≠ w) (hvx : v ≠ x) (hwx : w ≠ x)
    (h1 : ¬ G.Adj u v) (h2 : ¬ G.Adj v w) (h3 : ¬ G.Adj w x) :
    pathGraph 4 ⊑ Gᶜ := by
  refine ⟨⟨⟨fun i ↦ if i = 0 then u else if i = 1 then v else if i = 2 then w else x,
    fun {a b} hab ↦ ?_⟩, fin4_distinct_injective huv huw hux hvw hvx hwx⟩⟩
  have h6 : (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) ∨
      (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2) := by revert a b hab; decide
  rcases h6 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [⟨huv, h1⟩, ⟨huv.symm, mt Adj.symm h1⟩, ⟨hvw, h2⟩, ⟨hvw.symm, mt Adj.symm h2⟩,
    ⟨hwx, h3⟩, ⟨hwx.symm, mt Adj.symm h3⟩]

private lemma not_four_cycle_of_isAcyclic {V : Type*} {G : SimpleGraph V}
    (hacyc : G.IsAcyclic) {u v w x : V} (huw : u ≠ w) (hvx : v ≠ x)
    (h1 : G.Adj u v) (h2 : G.Adj v w) (h3 : G.Adj w x) (h4 : G.Adj x u) : False := by
  let f : Fin 4 → V := fun i ↦ if i = 0 then u else if i = 1 then v else if i = 2 then w else x
  have hhom : ∀ {a b : Fin 4}, (cycleGraph 4).Adj a b → G.Adj (f a) (f b) := fun {a b} hab ↦ by
    have h8 : (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) ∨
        (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2) ∨ (a = 3 ∧ b = 0) ∨ (a = 0 ∧ b = 3) := by
      revert a b hab; decide
    rcases h8 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [h1, h1.symm, h2, h2.symm, h3, h3.symm, h4, h4.symm]
  exact isAcyclic_iff_free_cycleGraph.mp hacyc 4 (by decide)
    ⟨⟨⟨f, @hhom⟩, fin4_distinct_injective h1.ne huw h4.ne.symm h2.ne hvx h3.ne⟩⟩

private lemma not_adj_three_of_degree_le_two {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {u a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hd : G.degree u ≤ 2) (hua : G.Adj u a) (hub : G.Adj u b) : ¬ G.Adj u c := by
  classical
  intro huc
  have hsub : ({a, b, c} : Finset V) ⊆ G.neighborFinset u := fun z hz ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;> exact (G.mem_neighborFinset u _).mpr ‹_›
  have hle := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc,
    G.card_neighborFinset_eq_degree] at hle
  omega

private lemma pathGraph_four_copy_compl_fin4 {G : SimpleGraph (Fin 4)}
    {u v w x : Fin 4} (h : u ≠ v ∧ u ≠ w ∧ u ≠ x ∧ v ≠ w ∧ v ≠ x ∧ w ≠ x)
    (h1 : ¬ G.Adj u v) (h2 : ¬ G.Adj v w) (h3 : ¬ G.Adj w x) :
    pathGraph 4 ⊑ Gᶜ :=
  pathGraph_four_copy_compl h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2 h1 h2 h3

private lemma pathGraph_four_isContained_compl_of_adj (G : SimpleGraph (Fin 4))
    [DecidableRel G.Adj] (hacyc : G.IsAcyclic) (hdeg : G.maxDegree ≤ 2)
    (h01 : G.Adj 0 1) : pathGraph 4 ⊑ Gᶜ := by
  have hd : ∀ v : Fin 4, G.degree v ≤ 2 := fun v ↦ (G.degree_le_maxDegree v).trans hdeg
  by_cases h12 : G.Adj 1 2
  · have hn02 : ¬ G.Adj 0 2 := fun h02 ↦
      hacyc.cliqueFree_three {0, 1, 2} (is3Clique_triple_iff.mpr ⟨h01, h02, h12⟩)
    have hn13 : ¬ G.Adj 1 3 :=
      not_adj_three_of_degree_le_two (by decide) (by decide) (by decide) (hd 1) h01.symm h12
    by_cases h03 : G.Adj 0 3
    · have hn23 : ¬ G.Adj 2 3 := fun h23 ↦
        not_four_cycle_of_isAcyclic hacyc (by decide) (by decide) h01 h12 h23 h03.symm
      exact pathGraph_four_copy_compl_fin4 (by decide) hn13 (mt Adj.symm hn23) (mt Adj.symm hn02)
    · exact pathGraph_four_copy_compl_fin4 (by decide) (mt Adj.symm hn02) h03 (mt Adj.symm hn13)
  · by_cases h13 : G.Adj 1 3
    · have hn03 : ¬ G.Adj 0 3 := fun h03 ↦
        hacyc.cliqueFree_three {0, 1, 3} (is3Clique_triple_iff.mpr ⟨h01, h03, h13⟩)
      by_cases h02 : G.Adj 0 2
      · have hn23 : ¬ G.Adj 2 3 := fun h23 ↦
          not_four_cycle_of_isAcyclic hacyc (by decide) (by decide) h01 h13 h23.symm h02.symm
        exact pathGraph_four_copy_compl_fin4 (by decide) h12 hn23 (mt Adj.symm hn03)
      · exact pathGraph_four_copy_compl_fin4 (by decide) (mt Adj.symm hn03) h02 (mt Adj.symm h12)
    · by_cases h02 : G.Adj 0 2
      · have hn03 : ¬ G.Adj 0 3 :=
          not_adj_three_of_degree_le_two (by decide) (by decide) (by decide) (hd 0) h01 h02
        exact pathGraph_four_copy_compl_fin4 (by decide) hn03 (mt Adj.symm h13) h12
      · exact pathGraph_four_copy_compl_fin4 (by decide) h02 (mt Adj.symm h12) h13

private lemma pathGraph_four_isContained_compl_of_fin4 (G : SimpleGraph (Fin 4))
    [DecidableRel G.Adj] (hacyc : G.IsAcyclic) (hdeg : G.maxDegree ≤ 2) :
    pathGraph 4 ⊑ Gᶜ := by
  by_cases h01 : G.Adj 0 1
  · exact pathGraph_four_isContained_compl_of_adj G hacyc hdeg h01
  · by_cases h23 : G.Adj 2 3
    · let p : Fin 4 ≃ Fin 4 :=
        { toFun := fun i ↦ if i = 0 then 2 else if i = 1 then 3 else if i = 2 then 0 else 1
          invFun := fun i ↦ if i = 0 then 2 else if i = 1 then 3 else if i = 2 then 0 else 1
          left_inv := fun i ↦ by fin_cases i <;> rfl
          right_inv := fun i ↦ by fin_cases i <;> rfl }
      let iso : G.comap p ≃g G := { toEquiv := p, map_rel_iff' := Iff.rfl }
      let isoC : (G.comap p)ᶜ ≃g Gᶜ :=
        { toEquiv := p, map_rel_iff' := by simp [compl_adj, p.injective.eq_iff] }
      exact (isContained_congr_right isoC).mp (pathGraph_four_isContained_compl_of_adj
        (G.comap p) (iso.isAcyclic_iff.mpr hacyc) (iso.maxDegree_eq ▸ hdeg) h23)
    · by_cases h12 : G.Adj 1 2
      · by_cases h02 : G.Adj 0 2
        · by_cases h13 : G.Adj 1 3
          · have hn03 : ¬ G.Adj 0 3 := fun h03 ↦
              not_four_cycle_of_isAcyclic hacyc (by decide) (by decide) h02 h12.symm h13 h03.symm
            exact pathGraph_four_copy_compl_fin4 (by decide)
              (mt Adj.symm h01) hn03 (mt Adj.symm h23)
          · exact pathGraph_four_copy_compl_fin4 (by decide) h01 h13 (mt Adj.symm h23)
        · exact pathGraph_four_copy_compl_fin4 (by decide) (mt Adj.symm h01) h02 h23
      · exact pathGraph_four_copy_compl_fin4 (by decide) h01 h12 h23

/-- On a `4`-vertex graph `G`, `G` is acyclic with `G.maxDegree ≤ 2` if and only if the complement
`Gᶜ` contains a copy of `pathGraph 4` (`pathGraph 4 ⊑ Gᶜ`). -/
theorem isAcyclic_and_maxDegree_le_two_iff_pathGraph_four_isContained_compl {V : Type*}
    [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] (hcard : Fintype.card V = 4) :
    (G.IsAcyclic ∧ G.maxDegree ≤ 2) ↔ pathGraph 4 ⊑ Gᶜ := by
  classical
  constructor
  · rintro ⟨hacyc, hdeg⟩
    let eqv : Fin 4 ≃ V := (Fintype.equivFinOfCardEq hcard).symm
    let iso : G.comap eqv ≃g G := { toEquiv := eqv, map_rel_iff' := Iff.rfl }
    have hcopy := pathGraph_four_isContained_compl_of_fin4 (G.comap eqv)
      (iso.isAcyclic_iff.mpr hacyc) (by rw [iso.maxDegree_eq]; exact hdeg)
    let isoCompl : (G.comap eqv)ᶜ ≃g Gᶜ :=
      { toEquiv := eqv, map_rel_iff' := by simp [compl_adj, eqv.injective.eq_iff] }
    exact (isContained_congr_right isoCompl).mp hcopy
  · rintro ⟨f⟩
    let eqv : Fin 4 ≃ V := Equiv.ofBijective f
      ((Fintype.bijective_iff_injective_and_card f).mpr ⟨f.injective, by simp [hcard]⟩)
    have hle : G ≤ (pathGraph 4)ᶜ.map eqv.toEmbedding := fun u v huv ↦ by
      rw [map_adj]
      refine ⟨eqv.symm u, eqv.symm v, ⟨fun h ↦ huv.ne (eqv.symm.injective h), fun hp ↦ ?_⟩,
        eqv.apply_symm_apply u, eqv.apply_symm_apply v⟩
      have hc : Gᶜ.Adj (f (eqv.symm u)) (f (eqv.symm v)) := f.toHom.map_rel hp
      have hu : f (eqv.symm u) = u := eqv.apply_symm_apply u
      have hv : f (eqv.symm v) = v := eqv.apply_symm_apply v
      rw [hu, hv, compl_adj] at hc; exact hc.2 huv
    let iso : (pathGraph 4)ᶜ.map eqv.toEmbedding ≃g pathGraph 4 :=
      (Iso.map eqv (pathGraph 4)ᶜ).symm.trans pathGraphFourComplIso.symm
    have hdeg_p4 : (pathGraph 4).maxDegree ≤ 2 := by decide
    exact ⟨(iso.isAcyclic_iff.mpr (isAcyclic_pathGraph 4)).anti hle,
      (maxDegree_mono hle).trans (iso.maxDegree_eq ▸ hdeg_p4)⟩

end CardFourHelper

/-! ### 4. Characterization of ${va_k}^\equiv(G) = \lceil n / 2 \rceil$ -/

section CeilHalfCharacterization

variable {V : Type*}

/-- For odd order `n ≥ 3` and `2 ≤ k`, `strongEquitableVertexArboricity G k = (n + 1) / 2` if and
only if `G = ⊤`. -/
theorem strongEquitableVertexArboricity_eq_ceil_half_iff_of_odd [Fintype V] {G : SimpleGraph V}
    (hn3 : 3 ≤ Fintype.card V) (hodd : Odd (Fintype.card V)) {k : ℕ∞} (hk : 2 ≤ k) :
    strongEquitableVertexArboricity G k = (Fintype.card V + 1) / 2 ↔ G = ⊤ := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨l, hl⟩ := hodd
  have hl1 : 1 ≤ l := by omega
  have hcard_32 : Fintype.card V = 3 * 1 + 2 * (l - 1) := by omega
  have hmr : 1 + (l - 1) = l := by omega
  constructor
  · intro heq
    by_contra hne_top
    obtain ⟨e, he⟩ := edgeSet_nonempty.mpr (fun h ↦ hne_top (compl_eq_bot.mp h) : Gᶜ ≠ ⊥)
    classical
    have hcol : EquitablyTreeColorable G l k :=
      equitablyTreeColorable_of_hasMatchingOfSize hcard_32 hmr hk
        ⟨{e}, by simpa using he, Finset.card_singleton e⟩
    have hle : strongEquitableVertexArboricity G k ≤ l :=
      (strongEquitableVertexArboricity_le_iff G k hl1).mpr fun t' ht' ↦ by
        rcases eq_or_lt_of_le ht' with rfl | hgt
        · exact hcol
        · exact equitablyTreeColorable_of_ceil_half_le G (le_trans one_le_two hk) (by omega)
    omega
  · rintro rfl
    refine le_antisymm
      (strongEquitableVertexArboricity_bounds (⊤ : SimpleGraph V) (le_trans one_le_two hk)).2 ?_
    rw [show (Fintype.card V + 1) / 2 = l + 1 by omega]
    refine le_strongEquitableVertexArboricity_of_not_equitablyTreeColorable
      (⊤ : SimpleGraph V) fun hcol ↦ ?_
    have hge := maxMatchingSize_ge_of_equitablyTreeColorable hcard_32 hmr hl1 hcol
    rw [compl_top] at hge
    have h0 : (⊥ : SimpleGraph V).maxMatchingSize ≤ 0 := maxMatchingSize_le_iff.mpr fun M hM ↦ by
      have hemp : M = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun e he ↦ by simpa using hM.1 he
      simp [hemp]
    omega

/-- On a `2`-vertex type, every simple graph is either `⊤` or `⊥`. -/
private lemma eq_top_or_eq_bot_of_card_two [Fintype V] (hcard : Fintype.card V = 2)
    (G : SimpleGraph V) : G = ⊤ ∨ G = ⊥ := by
  classical
  obtain ⟨u, v, huv, huniv⟩ :=
    Finset.card_eq_two.mp (by simp [hcard] : (Finset.univ : Finset V).card = 2)
  have hmem : ∀ x : V, x = u ∨ x = v := fun x ↦ by
    simpa using (huniv ▸ Finset.mem_univ x : x ∈ ({u, v} : Finset V))
  by_cases hadj : G.Adj u v
  · left; ext a b
    rcases hmem a with rfl | rfl <;> rcases hmem b with rfl | rfl <;>
      simp [hadj, hadj.symm, huv, huv.symm]
  · right; have hnvu : ¬ G.Adj v u := mt Adj.symm hadj
    ext a b
    rcases hmem a with rfl | rfl <;> rcases hmem b with rfl | rfl <;> simp [hadj, hnvu]

/-- Predicate for `G` inducing a forest where every vertex has degree at most `k : ℕ∞`, handling
both finite `k : ℕ` (`G.maxDegree ≤ k`) and `k = ⊤`. -/
private lemma equitablyTreeColorable_one_iff {G : SimpleGraph V} {k : ℕ∞} :
    EquitablyTreeColorable G 1 k ↔
      G.IsAcyclic ∧ ∀ v : V, (G.neighborSet v).encard ≤ k := by
  constructor
  · rintro ⟨c, -, htree⟩
    let iso : G ≃g G.induce {v : V | c v = 0} :=
      { toFun := fun v ↦ ⟨v, Fin.eq_zero (c v)⟩, invFun := Subtype.val,
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := Iff.rfl }
    refine ⟨iso.isAcyclic_iff.mpr (htree 0).1, fun v ↦ ?_⟩
    have heq : G.neighborSet v =
        Subtype.val '' ((G.induce {w : V | c w = 0}).neighborSet ⟨v, Fin.eq_zero (c v)⟩) := by
      ext w; simp only [mem_neighborSet, Set.mem_image, Subtype.exists]
      exact ⟨fun h ↦ ⟨w, Fin.eq_zero (c w), h, rfl⟩, fun ⟨z, _, hz, hzw⟩ ↦ hzw ▸ hz⟩
    rw [heq, Subtype.val_injective.encard_image]
    exact (htree 0).2 ⟨v, Fin.eq_zero (c v)⟩
  · rintro ⟨hacyc, hdeg⟩
    have heq0 : IsEquitableColoring (fun _ : V ↦ (0 : Fin 1)) := fun i j ↦ by
      rw [Fin.eq_zero i, Fin.eq_zero j]; exact le_self_add
    refine ⟨fun _ ↦ 0, heq0, fun i ↦ ⟨hacyc.induce _, fun v ↦ ?_⟩⟩
    have hsub : Subtype.val '' ((G.induce {w : V | (0 : Fin 1) = i}).neighborSet v) ⊆
        G.neighborSet v.1 := by rintro _ ⟨w, hw, rfl⟩; exact hw
    exact (Subtype.val_injective.encard_image _).symm.trans_le
      ((Set.encard_mono hsub).trans (hdeg v.1))

/-- On a `4`-vertex graph `G` with `1 ≤ k`, `strongEquitableVertexArboricity G k = 2` if and only
if it is not the case that `G` is acyclic with `(G.maxDegree : ℕ∞) ≤ k`. -/
private lemma strongEquitableVertexArboricity_eq_two_iff_not_acyclic_maxDegree_of_card_four
    [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] (hcard : Fintype.card V = 4)
    {k : ℕ∞} (hk : 1 ≤ k) :
    strongEquitableVertexArboricity G k = 2 ↔ ¬ (G.IsAcyclic ∧ (G.maxDegree : ℕ∞) ≤ k) := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have ⟨hlo, hhi⟩ := strongEquitableVertexArboricity_bounds G hk
  have h1 : strongEquitableVertexArboricity G k = 2 ↔ ¬ EquitablyTreeColorable G 1 k := by
    refine ⟨fun h2 hcol1 ↦ ?_, fun hnot1 ↦ ?_⟩
    · have hle1 : strongEquitableVertexArboricity G k ≤ 1 :=
        (strongEquitableVertexArboricity_le_iff G k le_rfl).mpr fun t' ht' ↦ by
          rcases eq_or_lt_of_le ht' with rfl | hgt
          · exact hcol1
          · exact equitablyTreeColorable_of_ceil_half_le G hk (by omega)
      omega
    · have hge2 := le_strongEquitableVertexArboricity_of_not_equitablyTreeColorable G hnot1
      omega
  rw [h1, equitablyTreeColorable_one_iff]
  refine not_congr (and_congr_right' ⟨fun h ↦ ?_, fun h v ↦ ?_⟩)
  · obtain ⟨v, hv⟩ := G.exists_maximal_degree_vertex
    rw [hv, ← G.encard_neighborSet]; exact h v
  · rw [G.encard_neighborSet]
    exact (Nat.cast_le.mpr (G.degree_le_maxDegree v)).trans h

/-- On a `4`-vertex graph `G`, `${va_2}^\equiv(G) = 2` if and only if the complement `Gᶜ` does not
contain `pathGraph 4` as a subgraph (`¬ (pathGraph 4 ⊑ Gᶜ)`). -/
theorem strongEquitableVertexArboricity_eq_two_iff_of_card_four [Fintype V] {G : SimpleGraph V}
    (hcard : Fintype.card V = 4) :
    strongEquitableVertexArboricity G 2 = 2 ↔ ¬ (pathGraph 4 ⊑ Gᶜ) := by
  classical
  rw [strongEquitableVertexArboricity_eq_two_iff_not_acyclic_maxDegree_of_card_four hcard
      (by norm_num : (1 : ℕ∞) ≤ 2),
    ← isAcyclic_and_maxDegree_le_two_iff_pathGraph_four_isContained_compl hcard]
  exact not_congr (and_congr_right' (by norm_cast))

/-- For even order `n ≥ 6` and `2 ≤ k`, `strongEquitableVertexArboricity G k = (n + 1) / 2` if and
only if `Gᶜ.maxMatchingSize ≤ 1` (since `3 * m + 2 * r = n` and `m + r = n / 2 - 1` uniquely force
`m = 2`). -/
theorem strongEquitableVertexArboricity_eq_ceil_half_iff_maxMatchingSize_le_one [Fintype V]
    {G : SimpleGraph V} (heven : Even (Fintype.card V)) (hn6 : 6 ≤ Fintype.card V)
    {k : ℕ∞} (hk : 2 ≤ k) :
    strongEquitableVertexArboricity G k = (Fintype.card V + 1) / 2 ↔ Gᶜ.maxMatchingSize ≤ 1 := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨l, hl⟩ := heven
  have hcard_32 : Fintype.card V = 3 * 2 + 2 * (l - 3) := by omega
  have hmr : 2 + (l - 3) = l - 1 := by omega
  have hq1 : 1 ≤ l - 1 := by omega
  constructor
  · intro heq; by_contra! hgt
    have hcol : EquitablyTreeColorable G (l - 1) k :=
      equitablyTreeColorable_of_hasMatchingOfSize hcard_32 hmr hk
        (hasMatchingOfSize_iff_le_maxMatchingSize.mpr hgt)
    have hle : strongEquitableVertexArboricity G k ≤ l - 1 :=
      (strongEquitableVertexArboricity_le_iff G k hq1).mpr fun t' ht' ↦ by
        rcases eq_or_lt_of_le ht' with rfl | hgt_t
        · exact hcol
        · exact equitablyTreeColorable_of_ceil_half_le G (le_trans one_le_two hk) (by omega)
    omega
  · intro hle1
    refine le_antisymm
      (strongEquitableVertexArboricity_bounds G (le_trans one_le_two hk)).2 ?_
    have hnot : ¬ EquitablyTreeColorable G (l - 1) k := fun hcol ↦ by
      have := maxMatchingSize_ge_of_equitablyTreeColorable hcard_32 hmr hq1 hcol; omega
    have hge := le_strongEquitableVertexArboricity_of_not_equitablyTreeColorable G hnot
    omega

/-- Characterization of `strongEquitableVertexArboricity G k = (Fintype.card V + 1) / 2` for even
order `n ≥ 2` and `2 ≤ k` across `n = 2`, `n = 4`, and `n ≥ 6`. -/
theorem strongEquitableVertexArboricity_eq_ceil_half_iff_of_even [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (heven : Even (Fintype.card V)) (hn2 : 2 ≤ Fintype.card V)
    {k : ℕ∞} (hk : 2 ≤ k) :
    strongEquitableVertexArboricity G k = (Fintype.card V + 1) / 2 ↔
      (Fintype.card V = 2 ∧ (G = ⊤ ∨ G = ⊥)) ∨
      (Fintype.card V = 4 ∧ ¬ (G.IsAcyclic ∧ (G.maxDegree : ℕ∞) ≤ k)) ∨
      (6 ≤ Fintype.card V ∧ ∃ m r : ℕ, 3 * m + 2 * r = Fintype.card V ∧
        m + r = (Fintype.card V + 1) / 2 - 1 ∧
        ∀ M : Finset (Sym2 V), Gᶜ.IsMatchingSet (M : Set (Sym2 V)) →
          M.card = Gᶜ.maxMatchingSize → M.card ≤ m - 1) := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨l, hl⟩ := heven
  rcases (by omega : Fintype.card V = 2 ∨ Fintype.card V = 4 ∨ 6 ≤ Fintype.card V) with h2 | h4 | h6
  · have ⟨hlo, hhi⟩ := strongEquitableVertexArboricity_bounds G (le_trans one_le_two hk)
    rw [show (Fintype.card V + 1) / 2 = 1 by omega]
    exact ⟨fun _ ↦ Or.inl ⟨h2, eq_top_or_eq_bot_of_card_two h2 G⟩, fun _ ↦ by omega⟩
  · rw [show (Fintype.card V + 1) / 2 = 2 by omega,
      strongEquitableVertexArboricity_eq_two_iff_not_acyclic_maxDegree_of_card_four h4
        (le_trans one_le_two hk)]
    refine ⟨fun h ↦ Or.inr (Or.inl ⟨h4, h⟩), ?_⟩
    rintro (⟨hc, -⟩ | ⟨-, h⟩ | ⟨hc, -⟩) <;> first | exact h | omega
  · rw [strongEquitableVertexArboricity_eq_ceil_half_iff_maxMatchingSize_le_one ⟨l, hl⟩ h6 hk]
    refine ⟨fun hle1 ↦ Or.inr (Or.inr ⟨h6, 2, l - 3, by omega, by omega,
      fun M _ hMcard ↦ by omega⟩), ?_⟩
    rintro (⟨hc, -⟩ | ⟨hc, -⟩ | ⟨-, m, r, hmr1, hmr2, hmax⟩) <;> try omega
    obtain ⟨M, hM, hMcard⟩ := Gᶜ.exists_isMatchingSet_card_eq_maxMatchingSize
    have := hmax M hM hMcard; omega

/-- General-`k` (`2 ≤ k`) characterization of graphs of order `n ≥ 2` satisfying
`strongEquitableVertexArboricity G k = ⌈n / 2⌉`. -/
theorem strongEquitableVertexArboricity_eq_ceil_half_iff [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hn2 : 2 ≤ Fintype.card V) {k : ℕ∞} (hk : 2 ≤ k) :
    strongEquitableVertexArboricity G k = (Fintype.card V + 1) / 2 ↔
      (Odd (Fintype.card V) ∧ 3 ≤ Fintype.card V ∧ G = ⊤) ∨
      (Even (Fintype.card V) ∧
        ((Fintype.card V = 2 ∧ (G = ⊤ ∨ G = ⊥)) ∨
         (Fintype.card V = 4 ∧ ¬ (G.IsAcyclic ∧ (G.maxDegree : ℕ∞) ≤ k)) ∨
         (6 ≤ Fintype.card V ∧ ∃ m r : ℕ, 3 * m + 2 * r = Fintype.card V ∧
           m + r = (Fintype.card V + 1) / 2 - 1 ∧
           ∀ M : Finset (Sym2 V), Gᶜ.IsMatchingSet (M : Set (Sym2 V)) →
             M.card = Gᶜ.maxMatchingSize → M.card ≤ m - 1))) := by
  rcases Nat.even_or_odd (Fintype.card V) with heven | hodd
  · rw [strongEquitableVertexArboricity_eq_ceil_half_iff_of_even heven hn2 hk]
    simp [Nat.not_odd_iff_even.mpr heven, heven]
  · have hn3 : 3 ≤ Fintype.card V := by rcases hodd with ⟨m, hm⟩; omega
    rw [strongEquitableVertexArboricity_eq_ceil_half_iff_of_odd hn3 hodd hk]
    simp [hodd, hn3, Nat.not_even_iff_odd.mpr hodd]

/-- Characterization of graphs of order `n ≥ 2` satisfying `${va_2}^\equiv(G) = ⌈n / 2⌉` across odd
`n ≥ 3` and even `n ∈ {2, 4}` or `n ≥ 6`. -/
theorem strongEquitableVertexArboricity_eq_ceil_half_iff_two [Fintype V] {G : SimpleGraph V}
    (hn2 : 2 ≤ Fintype.card V) :
    strongEquitableVertexArboricity G 2 = (Fintype.card V + 1) / 2 ↔
      (Odd (Fintype.card V) ∧ 3 ≤ Fintype.card V ∧ G = ⊤) ∨
      (Even (Fintype.card V) ∧
        ((Fintype.card V = 2 ∧ (G = ⊤ ∨ G = ⊥)) ∨
         (Fintype.card V = 4 ∧ ¬ (pathGraph 4 ⊑ Gᶜ)) ∨
         (6 ≤ Fintype.card V ∧ ∃ m r : ℕ, 3 * m + 2 * r = Fintype.card V ∧
           m + r = (Fintype.card V + 1) / 2 - 1 ∧
           ∀ M : Finset (Sym2 V), Gᶜ.IsMatchingSet (M : Set (Sym2 V)) →
             M.card = Gᶜ.maxMatchingSize → M.card ≤ m - 1))) := by
  classical
  rw [strongEquitableVertexArboricity_eq_ceil_half_iff hn2 le_rfl]
  refine or_congr_right (and_congr_right fun _ ↦ or_congr_right (or_congr_left
    (and_congr_right fun h4 ↦ ?_)))
  rw [← isAcyclic_and_maxDegree_le_two_iff_pathGraph_four_isContained_compl h4]
  exact not_congr (and_congr_right' (by norm_cast))

end CeilHalfCharacterization

/-! ### 5. Characterization of ${va_k}^\equiv(G) = \lceil n / 2 \rceil - 1$ -/

section CeilHalfSubOneCharacterization

variable {V : Type*}

/-- Common helper characterizing `strongEquitableVertexArboricity G k = q₀ + 1` via
`m₁ ≤ Gᶜ.maxMatchingSize ∧ Gᶜ.maxMatchingSize ≤ m₀ - 1` when `n = 3 * m₀ + 2 * r₀ = 3 * m₁ + 2 * r₁`
with `m₀ + r₀ = q₀ ≥ 1`, `m₁ + r₁ = q₀ + 1`, `m₁ ≤ m₀`, and `(n + 1) / 2 = q₀ + 2`. -/
private lemma strongEquitableVertexArboricity_eq_succ_iff_maxMatchingSize_bounds [Fintype V]
    [Nonempty V] {G : SimpleGraph V} {q₀ m₀ r₀ m₁ r₁ : ℕ}
    (hq₀ : 1 ≤ q₀) (hceil : (Fintype.card V + 1) / 2 = q₀ + 2)
    (hc₀ : Fintype.card V = 3 * m₀ + 2 * r₀) (hmr₀ : m₀ + r₀ = q₀)
    (hc₁ : Fintype.card V = 3 * m₁ + 2 * r₁) (hmr₁ : m₁ + r₁ = q₀ + 1) (hm₁₀ : m₁ ≤ m₀)
    {k : ℕ∞} (hk : 2 ≤ k) :
    strongEquitableVertexArboricity G k = q₀ + 1 ↔
      m₁ ≤ Gᶜ.maxMatchingSize ∧ Gᶜ.maxMatchingSize ≤ m₀ - 1 := by
  have hk1 : 1 ≤ k := le_trans one_le_two hk
  constructor
  · intro heq_va
    refine ⟨maxMatchingSize_ge_of_equitablyTreeColorable hc₁ hmr₁ (by omega)
      (equitablyTreeColorable_of_strongEquitableVertexArboricity_le G heq_va.le), ?_⟩
    by_contra! hge
    have hmatch₀ : Gᶜ.HasMatchingOfSize m₀ :=
      hasMatchingOfSize_iff_le_maxMatchingSize.mpr (by omega)
    have hcol₀ : EquitablyTreeColorable G q₀ k :=
      equitablyTreeColorable_of_hasMatchingOfSize hc₀ hmr₀ hk hmatch₀
    have hcol₁ : EquitablyTreeColorable G (q₀ + 1) k :=
      equitablyTreeColorable_of_hasMatchingOfSize hc₁ hmr₁ hk (hmatch₀.mono_size hm₁₀)
    have hle : strongEquitableVertexArboricity G k ≤ q₀ :=
      (strongEquitableVertexArboricity_le_iff G k hq₀).mpr fun t' ht' ↦ by
        rcases (by omega : t' = q₀ ∨ t' = q₀ + 1 ∨ q₀ + 2 ≤ t') with rfl | rfl | hgt
        · exact hcol₀
        · exact hcol₁
        · exact equitablyTreeColorable_of_ceil_half_le G hk1 (by omega)
    omega
  · rintro ⟨hge, hle⟩
    refine le_antisymm ?_ ?_
    · have hcol₁ : EquitablyTreeColorable G (q₀ + 1) k :=
        equitablyTreeColorable_of_hasMatchingOfSize hc₁ hmr₁ hk
          (hasMatchingOfSize_iff_le_maxMatchingSize.mpr hge)
      refine (strongEquitableVertexArboricity_le_iff G k (by omega)).mpr fun t' ht' ↦ ?_
      rcases eq_or_lt_of_le ht' with rfl | hgt
      · exact hcol₁
      · exact equitablyTreeColorable_of_ceil_half_le G hk1 (by omega)
    · refine le_strongEquitableVertexArboricity_of_not_equitablyTreeColorable G fun hcol₀ ↦ ?_
      have := maxMatchingSize_ge_of_equitablyTreeColorable hc₀ hmr₀ hq₀ hcol₀
      omega

/-- For a simple graph `G` of order `n ≥ 9` with `n ≠ 10` and `2 ≤ k`,
`strongEquitableVertexArboricity G k = (n + 1) / 2 - 1` if and only if either
(1) `n ≥ 12` is even and every maximum matching `M` of `Gᶜ` satisfies `2 ≤ M.card ≤ m - 1` (i.e.,
`M.card = 2` or `3`, since `m = 4`), where `3 * m + 2 * r = n` and `m + r = ⌈n / 2⌉ - 2`, or
(2) `n ≥ 9` is odd and every maximum matching `M` of `Gᶜ` satisfies `1 ≤ M.card ≤ m - 1` (i.e.,
`M.card = 1` or `2`, since `m = 3`), where `3 * m + 2 * r = n` and `m + r = ⌈n / 2⌉ - 2`. -/
theorem strongEquitableVertexArboricity_eq_ceil_half_sub_one_iff [Fintype V] {G : SimpleGraph V}
    (hn9 : 9 ≤ Fintype.card V) (hn10 : Fintype.card V ≠ 10) {k : ℕ∞} (hk : 2 ≤ k) :
    strongEquitableVertexArboricity G k = (Fintype.card V + 1) / 2 - 1 ↔
      (Even (Fintype.card V) ∧ 12 ≤ Fintype.card V ∧
        ∃ m r : ℕ, 3 * m + 2 * r = Fintype.card V ∧
          m + r = (Fintype.card V + 1) / 2 - 2 ∧
          ∀ M : Finset (Sym2 V), Gᶜ.IsMatchingSet (M : Set (Sym2 V)) →
            M.card = Gᶜ.maxMatchingSize → 2 ≤ M.card ∧ M.card ≤ m - 1) ∨
      (Odd (Fintype.card V) ∧ 9 ≤ Fintype.card V ∧
        ∃ m r : ℕ, 3 * m + 2 * r = Fintype.card V ∧
          m + r = (Fintype.card V + 1) / 2 - 2 ∧
          ∀ M : Finset (Sym2 V), Gᶜ.IsMatchingSet (M : Set (Sym2 V)) →
            M.card = Gᶜ.maxMatchingSize → 1 ≤ M.card ∧ M.card ≤ m - 1) := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  rcases Nat.even_or_odd (Fintype.card V) with heven | hodd
  · have hnot_odd : ¬ Odd (Fintype.card V) := Nat.not_odd_iff_even.mpr heven
    obtain ⟨l, hl⟩ := heven
    rw [show (Fintype.card V + 1) / 2 - 1 = (l - 2) + 1 by omega,
      strongEquitableVertexArboricity_eq_succ_iff_maxMatchingSize_bounds
        (q₀ := l - 2) (m₀ := 4) (r₀ := l - 6) (m₁ := 2) (r₁ := l - 3)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by decide) hk]
    refine ⟨fun ⟨hge2, hle3⟩ ↦ Or.inl ⟨⟨l, hl⟩, by omega, 4, l - 6, by omega, by omega,
      fun M _ hMc ↦ by omega⟩, ?_⟩
    rintro (⟨-, -, m, r, hmr1, hmr2, hmax⟩ | ⟨ho, -⟩)
    · obtain ⟨M₀, hM₀, hM₀card⟩ := Gᶜ.exists_isMatchingSet_card_eq_maxMatchingSize
      have := hmax M₀ hM₀ hM₀card; omega
    · exact (hnot_odd ho).elim
  · have hnot_even : ¬ Even (Fintype.card V) := Nat.not_even_iff_odd.mpr hodd
    obtain ⟨l, hl⟩ := hodd
    rw [show (Fintype.card V + 1) / 2 - 1 = (l - 1) + 1 by omega,
      strongEquitableVertexArboricity_eq_succ_iff_maxMatchingSize_bounds
        (q₀ := l - 1) (m₀ := 3) (r₀ := l - 4) (m₁ := 1) (r₁ := l - 1)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by decide) hk]
    refine ⟨fun ⟨hge1, hle2⟩ ↦ Or.inr ⟨⟨l, hl⟩, hn9, 3, l - 4, by omega, by omega,
      fun M _ hMc ↦ by omega⟩, ?_⟩
    rintro (⟨he, -⟩ | ⟨-, -, m, r, hmr1, hmr2, hmax⟩)
    · exact (hnot_even he).elim
    · obtain ⟨M₀, hM₀, hM₀card⟩ := Gᶜ.exists_isMatchingSet_card_eq_maxMatchingSize
      have := hmax M₀ hM₀ hM₀card; omega

end CeilHalfSubOneCharacterization

/-! ### 6. Concrete Intended-Domain Witnesses and Boundary Counterexamples -/

section Witnesses

private lemma compl_fromEdgeSet_compl {V : Type*} {S : Set (Sym2 V)} :
    (fromEdgeSet Sᶜ)ᶜ = fromEdgeSet S := by
  ext u v; simp only [compl_adj, fromEdgeSet_adj, Set.mem_compl_iff, not_and, not_not]; tauto

private lemma ne_top_and_ne_bot_fromEdgeSet_compl {V : Type*} {S : Set (Sym2 V)}
    {u v x y : V} (huv_ne : u ≠ v) (huv : s(u, v) ∈ S)
    (hxy_ne : x ≠ y) (hxy : s(x, y) ∉ S) :
    fromEdgeSet Sᶜ ≠ ⊤ ∧ fromEdgeSet Sᶜ ≠ ⊥ :=
  ⟨fun h ↦ by
    have hadj : (fromEdgeSet Sᶜ).Adj u v := by rw [h, top_adj]; exact huv_ne
    rw [fromEdgeSet_adj] at hadj; exact hadj.1 huv,
   fun h ↦ by
    have hadj : (fromEdgeSet Sᶜ).Adj x y := by rw [fromEdgeSet_adj]; exact ⟨hxy, hxy_ne⟩
    rw [h] at hadj; exact hadj⟩

private lemma maxMatchingSize_fromEdgeSet_singleton {n : ℕ} (hn : 2 ≤ n) :
    (fromEdgeSet ({s((⟨0, by omega⟩ : Fin n), ⟨1, by omega⟩)} :
      Set (Sym2 (Fin n)))).maxMatchingSize = 1 := by
  let u₀ : Fin n := ⟨0, by omega⟩; let u₁ : Fin n := ⟨1, by omega⟩
  have hne : u₀ ≠ u₁ := by simp [u₀, u₁, Fin.ext_iff]
  refine le_antisymm (maxMatchingSize_le_iff.mpr fun M hM ↦ ?_) ?_
  · refine (Finset.card_le_card (t := {s(u₀, u₁)}) fun e he ↦ ?_).trans (by simp)
    have he_adj := hM.1 he
    induction e using Sym2.ind with | _ a b =>
    exact Finset.mem_singleton.mpr (he_adj : (fromEdgeSet {s(u₀, u₁)}).Adj a b).1
  · refine le_maxMatchingSize_of_hasMatchingOfSize ⟨{s(u₀, u₁)}, ?_, by simp⟩
    rw [Finset.coe_singleton, isMatchingSet_singleton_iff, mem_edgeSet, fromEdgeSet_adj]
    exact ⟨Set.mem_singleton _, hne⟩

/-- Concrete non-trivial, non-complete witness for `n = 6`: on `G = fromEdgeSet {s(0, 1)}ᶜ`,
`G ≠ ⊤`, `G ≠ ⊥`, `Gᶜ.maxMatchingSize = 1`, and `${va_2}^\equiv(G) = 3 = ⌈6 / 2⌉`. -/
theorem strongEquitableVertexArboricity_delete_one_edge_fin_six :
    let G : SimpleGraph (Fin 6) := fromEdgeSet ({s((0 : Fin 6), 1)} : Set (Sym2 (Fin 6)))ᶜ
    G ≠ ⊤ ∧ G ≠ ⊥ ∧ Gᶜ.maxMatchingSize = 1 ∧ strongEquitableVertexArboricity G 2 = 3 := by
  intro G
  obtain ⟨hne_top, hne_bot⟩ := ne_top_and_ne_bot_fromEdgeSet_compl
    (S := ({s((0 : Fin 6), 1)} : Set (Sym2 (Fin 6))))
    (u := 0) (v := 1) (x := 0) (y := 2) (by decide) (Set.mem_singleton _) (by decide) (by simp)
  have hmatch : Gᶜ.maxMatchingSize = 1 :=
    (compl_fromEdgeSet_compl (S := {s((0 : Fin 6), 1)})) ▸
      maxMatchingSize_fromEdgeSet_singleton (n := 6) (by decide)
  have hiff := strongEquitableVertexArboricity_eq_ceil_half_iff_maxMatchingSize_le_one
    (G := G) ⟨3, by simp⟩ (by simp) (k := 2) le_rfl
  exact ⟨hne_top, hne_bot, hmatch, by simpa [Fintype.card_fin] using hiff.mpr (by omega)⟩

/-- Concrete non-trivial, non-complete witness for odd `n = 9`: on `G = fromEdgeSet {s(0, 1)}ᶜ`,
`G ≠ ⊤`, `G ≠ ⊥`, `Gᶜ.maxMatchingSize = 1`, and `${va_2}^\equiv(G) = 4 = ⌈9 / 2⌉ - 1`. -/
theorem strongEquitableVertexArboricity_delete_one_edge_fin_nine :
    let G : SimpleGraph (Fin 9) := fromEdgeSet ({s((0 : Fin 9), 1)} : Set (Sym2 (Fin 9)))ᶜ
    G ≠ ⊤ ∧ G ≠ ⊥ ∧ Gᶜ.maxMatchingSize = 1 ∧ strongEquitableVertexArboricity G 2 = 4 := by
  intro G
  obtain ⟨hne_top, hne_bot⟩ := ne_top_and_ne_bot_fromEdgeSet_compl
    (S := ({s((0 : Fin 9), 1)} : Set (Sym2 (Fin 9))))
    (u := 0) (v := 1) (x := 0) (y := 2) (by decide) (Set.mem_singleton _) (by decide) (by simp)
  have hmatch : Gᶜ.maxMatchingSize = 1 :=
    (compl_fromEdgeSet_compl (S := {s((0 : Fin 9), 1)})) ▸
      maxMatchingSize_fromEdgeSet_singleton (n := 9) (by decide)
  have hiff := strongEquitableVertexArboricity_eq_ceil_half_sub_one_iff
    (G := G) (by simp) (by simp) (k := 2) le_rfl
  exact ⟨hne_top, hne_bot, hmatch, by
    simpa [Fintype.card_fin] using hiff.mpr (Or.inr
      ⟨⟨4, by simp⟩, by simp, 3, 0, by simp, by simp, fun M _ hMc ↦ by rw [hMc, hmatch]; decide⟩)⟩

/-- Concrete non-trivial, non-complete witness for even `n = 12`: on
`G = fromEdgeSet {s(0, 1), s(2, 3)}ᶜ`, `G ≠ ⊤`, `G ≠ ⊥`, `Gᶜ.maxMatchingSize = 2`, and
`${va_2}^\equiv(G) = 5 = ⌈12 / 2⌉ - 1`. -/
theorem strongEquitableVertexArboricity_delete_two_edges_fin_twelve :
    let G : SimpleGraph (Fin 12) :=
      fromEdgeSet ({s((0 : Fin 12), 1), s(2, 3)} : Set (Sym2 (Fin 12)))ᶜ
    G ≠ ⊤ ∧ G ≠ ⊥ ∧ Gᶜ.maxMatchingSize = 2 ∧ strongEquitableVertexArboricity G 2 = 5 := by
  intro G
  obtain ⟨hne_top, hne_bot⟩ := ne_top_and_ne_bot_fromEdgeSet_compl
    (S := ({s((0 : Fin 12), 1), s(2, 3)} : Set (Sym2 (Fin 12))))
    (u := 0) (v := 1) (x := 0) (y := 2) (by decide) (Set.mem_insert _ _) (by decide) (by simp)
  have hmatch : Gᶜ.maxMatchingSize = 2 := by
    rw [compl_fromEdgeSet_compl (S := {s((0 : Fin 12), 1), s(2, 3)})]
    let e₁ : Sym2 (Fin 12) := s(0, 1); let e₂ : Sym2 (Fin 12) := s(2, 3)
    refine le_antisymm (maxMatchingSize_le_iff.mpr fun M hM ↦ ?_) ?_
    · refine (Finset.card_le_card (t := {e₁, e₂}) fun e he ↦ ?_).trans
        (Finset.card_pair (by decide)).le
      have he_adj := hM.1 he
      induction e using Sym2.ind with | _ a b =>
      exact Finset.mem_insert.mpr
        ((he_adj : (fromEdgeSet ({e₁, e₂} : Set _)).Adj a b).1.imp id Finset.mem_singleton.mpr)
    · refine le_maxMatchingSize_of_hasMatchingOfSize
        ⟨{e₁, e₂}, ⟨fun e he ↦ ?_, fun a ha b hb hab ↦ Set.disjoint_left.mpr fun v hva hvb ↦ ?_⟩,
          Finset.card_pair (by decide)⟩
      · rcases Finset.mem_insert.mp (Finset.mem_coe.mp he) with rfl | he
        · simp [e₁]
        · rw [Finset.mem_singleton.mp he]; simp [e₂]
      · simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact hab rfl
        · simp only [e₁, e₂, SetLike.mem_coe, Sym2.mem_iff] at hva hvb
          rcases hva with rfl | rfl <;> rcases hvb with h | h <;> exact absurd h (by decide)
        · simp only [e₁, e₂, SetLike.mem_coe, Sym2.mem_iff] at hva hvb
          rcases hva with rfl | rfl <;> rcases hvb with h | h <;> exact absurd h (by decide)
        · exact hab rfl
  have hiff := strongEquitableVertexArboricity_eq_ceil_half_sub_one_iff
    (G := G) (by simp) (by simp) (k := 2) le_rfl
  exact ⟨hne_top, hne_bot, hmatch, by
    simpa [Fintype.card_fin] using hiff.mpr (Or.inl
      ⟨⟨6, by simp⟩, by simp, 4, 0, by simp, by simp, fun M _ hMc ↦ by rw [hMc, hmatch]; decide⟩)⟩

/-- Boundary counterexample at `k = 0`: every `(t, 0)`-tree-coloring of
`K₃ = (⊤ : SimpleGraph (Fin 3))` is proper, so `${va_0}^\equiv(K_3) = 3 > ⌈3 / 2⌉ = 2`. -/
theorem strongEquitableVertexArboricity_completeGraph_three_zero :
    strongEquitableVertexArboricity (⊤ : SimpleGraph (Fin 3)) 0 = 3 := by
  refine le_antisymm ?_ ?_
  · rw [strongEquitableVertexArboricity_le_iff _ _ (by decide)]
    intro t' ht'
    exact equitablyTreeColorable_of_card_le _ 0 (by omega) (by simpa using ht')
  · refine le_strongEquitableVertexArboricity_of_not_equitablyTreeColorable _ ?_
    rintro ⟨c, -, htree⟩
    rw [isTreeColoring_zero_iff] at htree
    have h01 : (c 0).val ≠ (c 1).val := Fin.val_ne_of_ne (htree (u := 0) (v := 1) (by decide))
    have h02 : (c 0).val ≠ (c 2).val := Fin.val_ne_of_ne (htree (u := 0) (v := 2) (by decide))
    have h12 : (c 1).val ≠ (c 2).val := Fin.val_ne_of_ne (htree (u := 1) (v := 2) (by decide))
    have hlt0 : (c 0).val < 2 := (c 0).isLt
    have hlt1 : (c 1).val < 2 := (c 1).isLt
    have hlt2 : (c 2).val < 2 := (c 2).isLt
    omega

/-- Non-complete odd-order counterexample at `k = 1`: on `G = fromEdgeSet {s(0, 1)}ᶜ` (`K₅ - e`),
`G ≠ ⊤` yet `${va_1}^\equiv(G) = 3 = ⌈5 / 2⌉`, because every `3`-vertex subset induces either a
triangle or a `P₃` of maximum degree `2 > 1`. -/
theorem not_top_and_strongEquitableVertexArboricity_eq_ceil_half_one :
    let G : SimpleGraph (Fin 5) := fromEdgeSet ({s((0 : Fin 5), 1)} : Set (Sym2 (Fin 5)))ᶜ
    G ≠ ⊤ ∧ strongEquitableVertexArboricity G 1 = (5 + 1) / 2 := by
  intro G
  refine ⟨(ne_top_and_ne_bot_fromEdgeSet_compl
    (S := ({s((0 : Fin 5), 1)} : Set (Sym2 (Fin 5))))
    (u := 0) (v := 1) (x := 0) (y := 2) (by decide) (Set.mem_singleton _)
    (by decide) (by simp)).1, ?_⟩
  refine le_antisymm ?_ ?_
  · simpa [Fintype.card_fin] using (strongEquitableVertexArboricity_bounds G le_rfl).2
  · refine le_strongEquitableVertexArboricity_of_not_equitablyTreeColorable G fun hcol ↦ ?_
    classical
    obtain ⟨c, -, htree⟩ := hcol
    have hsum : #{v : Fin 5 | c v = 0} + #{v : Fin 5 | c v = 1} = 5 := by
      have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 5)))
        (fun v ↦ c v = 0)
      have hnot : (Finset.univ.filter fun v : Fin 5 ↦ ¬ c v = 0) =
          Finset.univ.filter fun v : Fin 5 ↦ c v = 1 := by
        ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
      rw [hnot, Finset.card_univ, Fintype.card_fin] at htot
      exact htot
    have hex : ∃ i : Fin 2, 3 ≤ #{v : Fin 5 | c v = i} := by
      by_cases h0 : 3 ≤ #{v : Fin 5 | c v = 0}
      · exact ⟨0, h0⟩
      · exact ⟨1, by omega⟩
    obtain ⟨i, hi3⟩ := hex
    obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hi3
    obtain ⟨a, b, d, hab, had, hbd, hTset⟩ := Finset.card_eq_three.mp hTcard
    have ha : c a = i := (Finset.mem_filter.mp (hTsub (hTset ▸ by simp))).2
    have hb : c b = i := (Finset.mem_filter.mp (hTsub (hTset ▸ by simp))).2
    have hd : c d = i := (Finset.mem_filter.mp (hTsub (hTset ▸ by simp))).2
    have hdeg_contra : ∀ {u x y : Fin 5}, c u = i → c x = i → c y = i →
        x ≠ y → G.Adj u x → G.Adj u y → False := fun {u x y} hu hx hy hxy hux huy ↦ by
      have hsub : ({⟨x, hx⟩, ⟨y, hy⟩} : Set {v : Fin 5 | c v = i}) ⊆
          (G.induce {v : Fin 5 | c v = i}).neighborSet ⟨u, hu⟩ := by
        rintro z (rfl | rfl)
        · exact hux
        · exact huy
      have h2 : ({⟨x, hx⟩, ⟨y, hy⟩} : Set {v : Fin 5 | c v = i}).encard = 2 :=
        Set.encard_pair (fun h ↦ hxy (congrArg Subtype.val h))
      have hle := ((h2 ▸ Set.encard_mono hsub).trans ((htree i).2 ⟨u, hu⟩))
      norm_num at hle
    have hnot_adj : ∀ {x y z : Fin 5}, x ≠ y → x ≠ z → y ≠ z → ¬ G.Adj x y →
        G.Adj z x ∧ G.Adj z y := fun {x y z} hxy hxz hyz hnxy ↦ by
      have hs : s(x, y) = s((0 : Fin 5), 1) := by
        by_contra hne
        exact hnxy (by simp [G, fromEdgeSet_adj, hne, hxy])
      rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        exact ⟨by simp [G, fromEdgeSet_adj, hxz.symm, hyz.symm],
          by simp [G, fromEdgeSet_adj, hxz.symm, hyz.symm]⟩
    by_cases hab_adj : G.Adj a b
    · by_cases had_adj : G.Adj a d
      · exact hdeg_contra ha hb hd hbd hab_adj had_adj
      · obtain ⟨hba, hbd'⟩ := hnot_adj had hab hbd.symm had_adj
        exact hdeg_contra hb ha hd had hba hbd'
    · obtain ⟨hda, hdb⟩ := hnot_adj hab had hbd hab_adj
      exact hdeg_contra hd ha hb hab hda hdb

/-- Witness for `G = K₆` at `k = 2`: `${va_2}^\equiv(K_6) = 3 = ⌈6 / 2⌉` while
`K₆ᶜ.maxMatchingSize = 0` (so `1 ≤ |M|` cannot be satisfied when `M` is empty). -/
theorem strongEquitableVertexArboricity_completeGraph_six_two_and_maxMatchingSize_zero :
    let G : SimpleGraph (Fin 6) := ⊤
    strongEquitableVertexArboricity G 2 = (6 + 1) / 2 ∧ Gᶜ.maxMatchingSize = 0 := by
  intro G
  have hmatch : Gᶜ.maxMatchingSize = 0 := by
    dsimp only [G]
    rw [compl_top]
    refine Nat.eq_zero_of_le_zero (maxMatchingSize_le_iff.mpr fun M hM ↦ ?_)
    have hemp : M = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun e he ↦ by simpa using hM.1 he
    simp [hemp]
  have hiff := strongEquitableVertexArboricity_eq_ceil_half_iff_maxMatchingSize_le_one
    (G := G) ⟨3, by simp⟩ (by simp) (k := 2) le_rfl
  exact ⟨by simpa [Fintype.card_fin] using hiff.mpr (by omega), hmatch⟩

/-- Witness on `4` vertices at `k = 3`: the star `G = completeBipartiteGraph (Fin 1) (Fin 3)`
satisfies `¬ (pathGraph 4 ⊑ Gᶜ)` yet `strongEquitableVertexArboricity G 3 = 1`. -/
theorem not_pathGraph_four_compl_and_strongEquitableVertexArboricity_star_four_three :
    let G := completeBipartiteGraph (Fin 1) (Fin 3)
    ¬ (pathGraph 4 ⊑ Gᶜ) ∧ strongEquitableVertexArboricity G 3 = 1 := by
  intro G
  classical
  have hcard : Fintype.card (Fin 1 ⊕ Fin 3) = 4 := by decide
  have hdeg3 : G.degree (Sum.inl 0) = 3 := by
    rw [← G.card_neighborFinset_eq_degree]
    have hnbr : G.neighborFinset (Sum.inl 0) = {Sum.inr 0, Sum.inr 1, Sum.inr 2} := by
      ext x
      rcases x with a | b
      · simp [G, completeBipartiteGraph_adj]
      · simp only [mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton, Sum.inr.injEq]
        refine ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩
        · fin_cases b <;> simp
        · simp [G, completeBipartiteGraph_adj]
    rw [hnbr]
    decide
  have hnot_p4 : ¬ (pathGraph 4 ⊑ Gᶜ) := by
    intro hcopy
    have hle2 :=
      (isAcyclic_and_maxDegree_le_two_iff_pathGraph_four_isContained_compl hcard).mpr hcopy
    have hle3 : 3 ≤ G.maxDegree := hdeg3.symm.le.trans (G.degree_le_maxDegree (Sum.inl 0))
    omega
  refine ⟨hnot_p4, ?_⟩
  have hacyc : G.IsAcyclic := by
    intro v w hw
    match w with
    | .nil => exact hw.ne_nil rfl
    | .cons _ .nil => exact absurd hw.three_le_length (by simp)
    | .cons _ (.cons _ .nil) => exact absurd hw.three_le_length (by simp)
    | .cons (v := v₁) h01 (.cons (v := v₂) h12 (.cons (v := v₃) h23 p)) =>
      have hnodup := hw.support_nodup
      simp only [Walk.support_cons, List.tail_cons, List.nodup_cons, List.mem_cons] at hnodup
      have h_inl : ∀ {x y : Fin 1 ⊕ Fin 3}, (∃ a, x = Sum.inl a) → G.Adj x y →
          ∃ b, y = Sum.inr b := by
        rintro x y ⟨a, rfl⟩ hadj
        rcases y with b | b
        · simp [G, completeBipartiteGraph_adj] at hadj
        · exact ⟨b, rfl⟩
      have h_inr : ∀ {x y : Fin 1 ⊕ Fin 3}, (∃ a, x = Sum.inr a) → G.Adj x y →
          y = Sum.inl 0 := by
        rintro x y ⟨a, rfl⟩ hadj
        rcases y with b | b
        · exact congrArg Sum.inl (Fin.eq_zero b)
        · simp [G, completeBipartiteGraph_adj] at hadj
      rcases v with a | a
      · obtain ⟨b, rfl⟩ := h_inl ⟨a, rfl⟩ h01
        have hv2 : v₂ = Sum.inl 0 := h_inr ⟨b, rfl⟩ h12
        have hv_eq : Sum.inl a = (Sum.inl 0 : Fin 1 ⊕ Fin 3) :=
          congrArg Sum.inl (Fin.eq_zero a)
        have hmem : Sum.inl (0 : Fin 1) ∈ p.support := hv_eq ▸ p.end_mem_support
        exact hnodup.2.1 (hv2 ▸ hmem)
      · have hv1 : v₁ = Sum.inl 0 := h_inr ⟨a, rfl⟩ h01
        obtain ⟨b, rfl⟩ := h_inl ⟨0, hv1⟩ h12
        have hv3 : v₃ = Sum.inl 0 := h_inr ⟨b, rfl⟩ h23
        have hmem : Sum.inl (0 : Fin 1) ∈ p.support := hv3 ▸ p.start_mem_support
        exact hnodup.1 (Or.inr (hv1 ▸ hmem))
  have hmax3 : G.maxDegree ≤ 3 := by
    have hlt := G.maxDegree_lt_card_verts
    omega
  exact (strongEquitableVertexArboricity_eq_one_iff G 3).mpr ⟨hacyc, hmax3⟩

/-- Order-`1` boundary witness: for every `G : SimpleGraph (Fin 1)` and `k : ℕ∞`,
`${va_k}^\equiv(G) = 1 = ⌈1 / 2⌉` while neither `3 ≤ 1` nor `Even 1` holds. -/
theorem strongEquitableVertexArboricity_fin_one (G : SimpleGraph (Fin 1)) (k : ℕ∞) :
    strongEquitableVertexArboricity G k = (Fintype.card (Fin 1) + 1) / 2 ∧
      ¬ (3 ≤ Fintype.card (Fin 1)) ∧ ¬ Even (Fintype.card (Fin 1)) := by
  have h1 := one_le_strongEquitableVertexArboricity G k
  have hle : strongEquitableVertexArboricity G k ≤ 1 :=
    (strongEquitableVertexArboricity_le_iff G k le_rfl).mpr fun t' ht' ↦
      equitablyTreeColorable_of_card_le G k ht' (by simpa [Fintype.card_fin] using ht')
  exact ⟨by rw [le_antisymm hle h1, Fintype.card_fin], by decide, by decide⟩

/-- Counterexample on `9` vertices (`9 ≤ n`, `n ≠ 10`) showing `2 ≤ k` is necessary in the
next-to-maximal arboricity characterization: `G = fromEdgeSet {s(0, 1)}ᶜ` (`K₉ - e`) satisfies the
matching condition (`Odd 9`, `Gᶜ.maxMatchingSize = 1 ∈ [1, 2]`), yet for every `k < 2`,
`${va_k}^\equiv(G) ≠ 4 = ⌈9 / 2⌉ - 1` (at `k = 1`, `${va_1}^\equiv(G) = 5`). -/
theorem strongEquitableVertexArboricity_delete_one_edge_fin_nine_one :
    let G : SimpleGraph (Fin 9) := fromEdgeSet ({s((0 : Fin 9), 1)} : Set (Sym2 (Fin 9)))ᶜ
    9 ≤ Fintype.card (Fin 9) ∧ Fintype.card (Fin 9) ≠ 10 ∧ Odd (Fintype.card (Fin 9)) ∧
      (∃ m r : ℕ, 3 * m + 2 * r = Fintype.card (Fin 9) ∧
        m + r = (Fintype.card (Fin 9) + 1) / 2 - 2 ∧
        ∀ M : Finset (Sym2 (Fin 9)), Gᶜ.IsMatchingSet (M : Set (Sym2 (Fin 9))) →
          M.card = Gᶜ.maxMatchingSize → 1 ≤ M.card ∧ M.card ≤ m - 1) ∧
      strongEquitableVertexArboricity G 1 = (Fintype.card (Fin 9) + 1) / 2 ∧
      (∀ {k : ℕ∞}, k < 2 →
        strongEquitableVertexArboricity G k ≠ (Fintype.card (Fin 9) + 1) / 2 - 1) := by
  intro G
  have hmatch : Gᶜ.maxMatchingSize = 1 :=
    (compl_fromEdgeSet_compl (S := {s((0 : Fin 9), 1)})) ▸
      maxMatchingSize_fromEdgeSet_singleton (n := 9) (by decide)
  have hge5 : 5 ≤ strongEquitableVertexArboricity G 1 := by
    refine le_strongEquitableVertexArboricity_of_not_equitablyTreeColorable G fun hcol ↦ ?_
    classical
    obtain ⟨c, -, htree⟩ := hcol
    have hsum : (∑ i : Fin 4, #{v : Fin 9 | c v = i}) = 9 := by
      have huniv : (Finset.univ : Finset (Fin 9)) =
          Finset.univ.biUnion (fun i : Fin 4 ↦ Finset.univ.filter fun v ↦ c v = i) := by
        ext v; simp
      have hdisj : ((Finset.univ : Finset (Fin 4)) : Set (Fin 4)).PairwiseDisjoint
          (fun i ↦ Finset.univ.filter fun v : Fin 9 ↦ c v = i) := fun i _ j _ hij ↦
        Finset.disjoint_left.mpr fun v hvi hvj ↦
          hij ((Finset.mem_filter.mp hvi).2.symm.trans (Finset.mem_filter.mp hvj).2)
      have hcard_u := congrArg Finset.card huniv
      rw [Finset.card_univ, Fintype.card_fin, Finset.card_biUnion hdisj] at hcard_u
      exact hcard_u.symm
    have hex : ∃ i : Fin 4, 3 ≤ #{v : Fin 9 | c v = i} := by
      by_contra! hle2
      have hsum_le : (∑ i : Fin 4, #{v : Fin 9 | c v = i}) ≤ ∑ _i : Fin 4, 2 :=
        Finset.sum_le_sum fun i _ ↦ Nat.lt_succ_iff.mp (hle2 i)
      simp at hsum_le
      omega
    obtain ⟨i, hi3⟩ := hex
    obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hi3
    obtain ⟨a, b, d, hab, had, hbd, hTset⟩ := Finset.card_eq_three.mp hTcard
    have ha : c a = i := (Finset.mem_filter.mp (hTsub (hTset ▸ by simp))).2
    have hb : c b = i := (Finset.mem_filter.mp (hTsub (hTset ▸ by simp))).2
    have hd : c d = i := (Finset.mem_filter.mp (hTsub (hTset ▸ by simp))).2
    have hdeg_contra : ∀ {u x y : Fin 9}, c u = i → c x = i → c y = i →
        x ≠ y → G.Adj u x → G.Adj u y → False := fun {u x y} hu hx hy hxy hux huy ↦ by
      have hsub : ({⟨x, hx⟩, ⟨y, hy⟩} : Set {v : Fin 9 | c v = i}) ⊆
          (G.induce {v : Fin 9 | c v = i}).neighborSet ⟨u, hu⟩ := by
        rintro z (rfl | rfl)
        · exact hux
        · exact huy
      have h2 : ({⟨x, hx⟩, ⟨y, hy⟩} : Set {v : Fin 9 | c v = i}).encard = 2 :=
        Set.encard_pair (fun h ↦ hxy (congrArg Subtype.val h))
      have hle := ((h2 ▸ Set.encard_mono hsub).trans ((htree i).2 ⟨u, hu⟩))
      norm_num at hle
    have hnot_adj : ∀ {x y z : Fin 9}, x ≠ y → x ≠ z → y ≠ z → ¬ G.Adj x y →
        G.Adj z x ∧ G.Adj z y := fun {x y z} hxy hxz hyz hnxy ↦ by
      have hs : s(x, y) = s((0 : Fin 9), 1) := by
        by_contra hne
        exact hnxy (by simp [G, fromEdgeSet_adj, hne, hxy])
      rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        exact ⟨by simp [G, fromEdgeSet_adj, hxz.symm, hyz.symm],
          by simp [G, fromEdgeSet_adj, hxz.symm, hyz.symm]⟩
    by_cases hab_adj : G.Adj a b
    · by_cases had_adj : G.Adj a d
      · exact hdeg_contra ha hb hd hbd hab_adj had_adj
      · obtain ⟨hba, hbd'⟩ := hnot_adj had hab hbd.symm had_adj
        exact hdeg_contra hb ha hd had hba hbd'
    · obtain ⟨hda, hdb⟩ := hnot_adj hab had hbd hab_adj
      exact hdeg_contra hd ha hb hab hda hdb
  have heq5 : strongEquitableVertexArboricity G 1 = (Fintype.card (Fin 9) + 1) / 2 :=
    le_antisymm
      (by simpa [Fintype.card_fin] using (strongEquitableVertexArboricity_bounds G le_rfl).2)
      (by simpa [Fintype.card_fin] using hge5)
  refine ⟨by decide, by decide, ⟨4, by decide⟩,
    ⟨3, 0, by decide, by decide, fun M _ hMc ↦ by rw [hMc, hmatch]; decide⟩,
    heq5, fun {k} hk ↦ ?_⟩
  have hk1 : k ≤ 1 := by
    cases k with
    | top => norm_num at hk
    | coe m => exact Nat.cast_le.mpr (by have : m < 2 := Nat.cast_lt.mp hk; omega)
  have hle_k := strongEquitableVertexArboricity_anti_k G hk1
  rw [Fintype.card_fin] at heq5 ⊢
  omega

end Witnesses

end Papers.arxiv_1506_00132
