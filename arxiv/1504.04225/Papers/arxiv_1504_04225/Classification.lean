module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruifang Liu, Jie Xue, and Litao Guo,
   "On the second largest distance eigenvalue of a graph", arXiv:1504.04225v1,
   https://arxiv.org/abs/1504.04225v1. Original paper copyright (c) 2015 Ruifang Liu, Jie Xue,
   and Litao Guo, licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode,
   Sections 5-6). Modifications: mathematical statements and proofs translated and formalized
   in Lean 4; no endorsement by the original authors or licensors is implied.
   See README.md.
-/

public import Papers.arxiv_1504_04225.Preliminaries

/-!
# Structural Classification under $\lambda_2(D(G)) \le \frac{17 - \sqrt{329}}{2}$

Formalizes Lemma 2.6 of Section 2: every finite connected simple graph forbidding induced copies
of `cycleGraph 4`, `cycleGraph 5`, `pathGraph 5`, `graphH1`, `graphH2`, and `graphH3` is either
complete (`⊤`), in the clique-pendant family $\mathbb{K}_s^t$
(`Papers.arxiv_1504_04225.InCliquePendantFamily`), or in the cone-of-cliques family
$\mathbb{K}_n^{n_1,\ldots,n_k}$ (`Papers.arxiv_1504_04225.InConeCliquesFamily`), and consequently
every connected finite simple graph with $\lambda_2(D(G)) \le \frac{17 - \sqrt{329}}{2}$ lies in
one of these three classes, for Ruifang Liu, Jie Xue, and Litao Guo, *On the second largest
distance eigenvalue of a graph* (`arXiv:1504.04225v1`).

## Main declarations

- **Diameter & common-neighbor bounds (`SimpleGraph`)**:
  `Connected.diam_le_three_of_isForbiddenSubgraph`,
  `commonNeighbors_subsingleton_of_forbidden`.
- **Forbidden-subgraph classification (`SimpleGraph`)**:
  `Connected.eq_top_or_inCliquePendant_or_inConeCliques_of_forbidden`,
  `Connected.iso_top_or_inCliquePendant_or_inConeCliques_of_forbidden`.
- **Spectral classification (`SimpleGraph`)**:
  `Connected.eq_top_or_inCliquePendant_or_inConeCliques_of_second_distEigenvalue_le`,
  `Connected.iso_top_or_inCliquePendant_or_inConeCliques_of_second_distEigenvalue_le`.

## Source correspondence

Corresponds to `arXiv:1504.04225v1`:
- Section 2 (Lemma 2.6):
  `Connected.diam_le_three_of_isForbiddenSubgraph`,
  `commonNeighbors_subsingleton_of_forbidden`,
  `Connected.eq_top_or_inCliquePendant_or_inConeCliques_of_forbidden`,
  `Connected.iso_top_or_inCliquePendant_or_inConeCliques_of_forbidden`,
  `Connected.eq_top_or_inCliquePendant_or_inConeCliques_of_second_distEigenvalue_le`,
  `Connected.iso_top_or_inCliquePendant_or_inConeCliques_of_second_distEigenvalue_le`.
-/

@[expose] public section

namespace Papers.arxiv_1504_04225

open SimpleGraph

section ForbiddenHelpers

private lemma false_of_fin4 {V : Type*} {G : SimpleGraph V} {H : SimpleGraph (Fin 4)}
    (hf : IsForbiddenSubgraph G H) (g : Fin 4 → V)
    (hne : ∀ {i j : Fin 4}, i < j → g i ≠ g j)
    (hmap : ∀ {i j : Fin 4}, i < j → (G.Adj (g i) (g j) ↔ H.Adj i j)) : False := by
  have hinj : Function.Injective g := fun i j hij ↦ by
    rcases lt_trichotomy i j with h | rfl | h
    · exact False.elim (hne h hij)
    · rfl
    · exact False.elim (hne h hij.symm)
  refine hf.false ⟨⟨g, hinj⟩, fun {i j} ↦ ?_⟩
  rcases lt_trichotomy i j with hij | rfl | hij
  · exact hmap hij
  · simp
  · rw [G.adj_comm, H.adj_comm]; exact hmap hij

private lemma false_of_fin5 {V : Type*} {G : SimpleGraph V} {H : SimpleGraph (Fin 5)}
    (hf : IsForbiddenSubgraph G H) (g : Fin 5 → V)
    (hne : ∀ {i j : Fin 5}, i < j → g i ≠ g j)
    (hmap : ∀ {i j : Fin 5}, i < j → (G.Adj (g i) (g j) ↔ H.Adj i j)) : False := by
  have hinj : Function.Injective g := fun i j hij ↦ by
    rcases lt_trichotomy i j with h | rfl | h
    · exact False.elim (hne h hij)
    · rfl
    · exact False.elim (hne h hij.symm)
  refine hf.false ⟨⟨g, hinj⟩, fun {i j} ↦ ?_⟩
  rcases lt_trichotomy i j with hij | rfl | hij
  · exact hmap hij
  · simp
  · rw [G.adj_comm, H.adj_comm]; exact hmap hij

private lemma false_of_cycleGraph4 {V : Type*} {G : SimpleGraph V}
    (hc4 : IsForbiddenSubgraph G (cycleGraph 4)) {a b c d : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d) (hda : G.Adj d a)
    (hnac : ¬ G.Adj a c) (hnbd : ¬ G.Adj b d) (hac : a ≠ c) (hbd : b ≠ d) : False := by
  let g : Fin 4 → V := ![a, b, c, d]
  refine false_of_fin4 hc4 g (fun {i j} hij ↦ ?_) (fun {i j} hij ↦ ?_)
  · fin_cases i <;> fin_cases j <;> try exact absurd hij (by decide)
    all_goals dsimp [g]
    · exact hab.ne
    · exact hac
    · exact hda.ne.symm
    · exact hbc.ne
    · exact hbd
    · exact hcd.ne
  · fin_cases i <;> fin_cases j <;> try exact absurd hij (by decide)
    · simp [g, hab, (by decide : (cycleGraph 4).Adj 0 1)]
    · simp [g, hnac, (by decide : ¬ (cycleGraph 4).Adj 0 2)]
    · simp [g, hda.symm, (by decide : (cycleGraph 4).Adj 0 3)]
    · simp [g, hbc, (by decide : (cycleGraph 4).Adj 1 2)]
    · simp [g, hnbd, (by decide : ¬ (cycleGraph 4).Adj 1 3)]
    · simp [g, hcd, (by decide : (cycleGraph 4).Adj 2 3)]

private lemma false_of_graphH1 {V : Type*} {G : SimpleGraph V}
    (hh1 : IsForbiddenSubgraph G graphH1) {a b c d : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d) (hda : G.Adj d a) (hbd : G.Adj b d)
    (hnac : ¬ G.Adj a c) (hac : a ≠ c) : False := by
  let g : Fin 4 → V := ![a, b, c, d]
  refine false_of_fin4 hh1 g (fun {i j} hij ↦ ?_) (fun {i j} hij ↦ ?_)
  · fin_cases i <;> fin_cases j <;> try exact absurd hij (by decide)
    all_goals dsimp [g]
    · exact hab.ne
    · exact hac
    · exact hda.ne.symm
    · exact hbc.ne
    · exact hbd.ne
    · exact hcd.ne
  · fin_cases i <;> fin_cases j <;> try exact absurd hij (by decide)
    all_goals simp [g, graphH1_adj, hab, hbc, hcd, hda.symm, hbd, hnac]

private lemma false_of_cycleGraph5 {V : Type*} {G : SimpleGraph V}
    (hc5 : IsForbiddenSubgraph G (cycleGraph 5)) {v₀ v₁ v₂ v₃ v₄ : V}
    (h01 : G.Adj v₀ v₁) (h12 : G.Adj v₁ v₂) (h23 : G.Adj v₂ v₃)
    (h34 : G.Adj v₃ v₄) (h40 : G.Adj v₄ v₀)
    (hn02 : ¬ G.Adj v₀ v₂) (hn03 : ¬ G.Adj v₀ v₃) (hn13 : ¬ G.Adj v₁ v₃)
    (hn14 : ¬ G.Adj v₁ v₄) (hn24 : ¬ G.Adj v₂ v₄) : False := by
  let g : Fin 5 → V := ![v₀, v₁, v₂, v₃, v₄]
  refine false_of_fin5 hc5 g (fun {i j} hij ↦ ?_) (fun {i j} hij ↦ ?_)
  · fin_cases i <;> fin_cases j <;> try exact absurd hij (by decide)
    all_goals dsimp [g]
    · exact h01.ne
    · exact fun h ↦ hn03 (h ▸ h23)
    · exact fun h ↦ hn13 (h ▸ h01.symm)
    · exact h40.ne.symm
    · exact h12.ne
    · exact fun h ↦ hn14 (h ▸ h34)
    · exact fun h ↦ hn24 (h ▸ h12.symm)
    · exact h23.ne
    · exact fun h ↦ hn02 (h ▸ h40).symm
    · exact h34.ne
  · fin_cases i <;> fin_cases j <;> try exact absurd hij (by decide)
    · simp [g, h01, (by decide : (cycleGraph 5).Adj 0 1)]
    · simp [g, hn02, (by decide : ¬ (cycleGraph 5).Adj 0 2)]
    · simp [g, hn03, (by decide : ¬ (cycleGraph 5).Adj 0 3)]
    · simp [g, h40.symm, (by decide : (cycleGraph 5).Adj 0 4)]
    · simp [g, h12, (by decide : (cycleGraph 5).Adj 1 2)]
    · simp [g, hn13, (by decide : ¬ (cycleGraph 5).Adj 1 3)]
    · simp [g, hn14, (by decide : ¬ (cycleGraph 5).Adj 1 4)]
    · simp [g, h23, (by decide : (cycleGraph 5).Adj 2 3)]
    · simp [g, hn24, (by decide : ¬ (cycleGraph 5).Adj 2 4)]
    · simp [g, h34, (by decide : (cycleGraph 5).Adj 3 4)]

private lemma false_of_pathGraph5 {V : Type*} {G : SimpleGraph V}
    (hp5 : IsForbiddenSubgraph G (pathGraph 5)) {v₀ v₁ v₂ v₃ v₄ : V}
    (h01 : G.Adj v₀ v₁) (h12 : G.Adj v₁ v₂) (h23 : G.Adj v₂ v₃) (h34 : G.Adj v₃ v₄)
    (hn02 : ¬ G.Adj v₀ v₂) (hn03 : ¬ G.Adj v₀ v₃) (hn04 : ¬ G.Adj v₀ v₄)
    (hn13 : ¬ G.Adj v₁ v₃) (hn14 : ¬ G.Adj v₁ v₄) (hn24 : ¬ G.Adj v₂ v₄) : False := by
  let g : Fin 5 → V := ![v₀, v₁, v₂, v₃, v₄]
  refine false_of_fin5 hp5 g (fun {i j} hij ↦ ?_) (fun {i j} hij ↦ ?_)
  · fin_cases i <;> fin_cases j <;> try exact absurd hij (by decide)
    all_goals dsimp [g]
    · exact h01.ne
    · exact fun h ↦ hn03 (h ▸ h23)
    · exact fun h ↦ hn13 (h ▸ h01.symm)
    · exact fun h ↦ hn14 (h ▸ h01.symm)
    · exact h12.ne
    · exact fun h ↦ hn14 (h ▸ h34)
    · exact fun h ↦ hn24 (h ▸ h12.symm)
    · exact h23.ne
    · exact fun h ↦ hn14 (h ▸ h12)
    · exact h34.ne
  · fin_cases i <;> fin_cases j <;> try exact absurd hij (by decide)
    all_goals simp [g, pathGraph_adj, h01, h12, h23, h34,
      hn02, hn03, hn04, hn13, hn14, hn24]

private lemma false_of_graphH2 {V : Type*} {G : SimpleGraph V}
    (hh2 : IsForbiddenSubgraph G graphH2) {v₀ v₁ v₂ v₃ v₄ : V}
    (h01 : G.Adj v₀ v₁) (h12 : G.Adj v₁ v₂) (h23 : G.Adj v₂ v₃) (h14 : G.Adj v₁ v₄)
    (hn02 : ¬ G.Adj v₀ v₂) (hn03 : ¬ G.Adj v₀ v₃) (hn04 : ¬ G.Adj v₀ v₄)
    (hn13 : ¬ G.Adj v₁ v₃) (hn24 : ¬ G.Adj v₂ v₄) (hn34 : ¬ G.Adj v₃ v₄)
    (hn04_ne : v₀ ≠ v₄) : False := by
  let g : Fin 5 → V := ![v₀, v₁, v₂, v₃, v₄]
  refine false_of_fin5 hh2 g (fun {i j} hij ↦ ?_) (fun {i j} hij ↦ ?_)
  · fin_cases i <;> fin_cases j <;> try exact absurd hij (by decide)
    all_goals dsimp [g]
    · exact h01.ne
    · exact fun h ↦ hn03 (h ▸ h23)
    · exact fun h ↦ hn13 (h ▸ h01.symm)
    · exact hn04_ne
    · exact h12.ne
    · exact fun h ↦ hn34 (h ▸ h14)
    · exact h14.ne
    · exact h23.ne
    · exact fun h ↦ hn34 (h ▸ h23.symm)
    · exact fun h ↦ hn13 (h ▸ h14)
  · fin_cases i <;> fin_cases j <;> try exact absurd hij (by decide)
    all_goals simp [g, graphH2_adj, h01, h12, h23, h14,
      hn02, hn03, hn04, hn13, hn24, hn34]

private lemma false_of_graphH3 {V : Type*} {G : SimpleGraph V}
    (hh3 : IsForbiddenSubgraph G graphH3) {v₀ v₁ v₂ v₃ v₄ : V}
    (h01 : G.Adj v₀ v₁) (h12 : G.Adj v₁ v₂) (h23 : G.Adj v₂ v₃)
    (h04 : G.Adj v₀ v₄) (h14 : G.Adj v₁ v₄)
    (hn02 : ¬ G.Adj v₀ v₂) (hn03 : ¬ G.Adj v₀ v₃)
    (hn13 : ¬ G.Adj v₁ v₃) (hn24 : ¬ G.Adj v₂ v₄) (hn34 : ¬ G.Adj v₃ v₄) : False := by
  let g : Fin 5 → V := ![v₀, v₁, v₂, v₃, v₄]
  refine false_of_fin5 hh3 g (fun {i j} hij ↦ ?_) (fun {i j} hij ↦ ?_)
  · fin_cases i <;> fin_cases j <;> try exact absurd hij (by decide)
    all_goals dsimp [g]
    · exact h01.ne
    · exact fun h ↦ hn03 (h ▸ h23)
    · exact fun h ↦ hn13 (h ▸ h01.symm)
    · exact h04.ne
    · exact h12.ne
    · exact fun h ↦ hn34 (h ▸ h14)
    · exact h14.ne
    · exact h23.ne
    · exact fun h ↦ hn34 (h ▸ h23.symm)
    · exact fun h ↦ hn13 (h ▸ h14)
  · fin_cases i <;> fin_cases j <;> try exact absurd hij (by decide)
    all_goals simp [g, graphH3_adj, h01, h12, h23, h04, h14,
      hn02, hn03, hn13, hn24, hn34]

end ForbiddenHelpers

section DiameterAndCommonNeighbors

private lemma not_adj_of_length_eq_dist {V : Type*} {G : SimpleGraph V} {u v : V}
    {p : G.Walk u v} (hp : p.length = G.dist u v) {i j : ℕ}
    (hij : i + 1 < j) (hj : j ≤ p.length) :
    ¬ G.Adj (p.getVert i) (p.getVert j) := by
  intro hadj
  let q : G.Walk u v := (p.take i).append (Walk.cons hadj (p.drop j))
  have hle : G.dist u v ≤ q.length := dist_le q
  have hq : q.length = i + 1 + (p.length - j) := by
    simp [q, Walk.length_append, Walk.take_length, Walk.drop_length,
      min_eq_left (by omega : i ≤ p.length)]
    omega
  omega

/-- Any connected graph forbidding `pathGraph 5` has diameter at most `3`. -/
theorem Connected.diam_le_three_of_isForbiddenSubgraph {V : Type*} {G : SimpleGraph V}
    (hG : G.Connected) (hp5 : IsForbiddenSubgraph G (pathGraph 5)) : G.diam ≤ 3 := by
  have : Nonempty V := hG.nonempty
  obtain ⟨u, v, huv⟩ := G.exists_dist_eq_diam
  rw [← huv]
  by_contra! hgt
  obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist u v
  have hp4 : 4 ≤ p.length := by omega
  exact false_of_pathGraph5 hp5
    (p.adj_getVert_succ (i := 0) (by omega)) (p.adj_getVert_succ (i := 1) (by omega))
    (p.adj_getVert_succ (i := 2) (by omega)) (p.adj_getVert_succ (i := 3) (by omega))
    (not_adj_of_length_eq_dist hp (i := 0) (j := 2) (by omega) (by omega))
    (not_adj_of_length_eq_dist hp (i := 0) (j := 3) (by omega) (by omega))
    (not_adj_of_length_eq_dist hp (i := 0) (j := 4) (by omega) (by omega))
    (not_adj_of_length_eq_dist hp (i := 1) (j := 3) (by omega) (by omega))
    (not_adj_of_length_eq_dist hp (i := 1) (j := 4) (by omega) (by omega))
    (not_adj_of_length_eq_dist hp (i := 2) (j := 4) (by omega) (by omega))

/-- In a graph forbidding `cycleGraph 4` and `graphH1`, any two distinct non-adjacent
vertices have at most one common neighbor. -/
theorem commonNeighbors_subsingleton_of_forbidden {V : Type*} {G : SimpleGraph V}
    (hc4 : IsForbiddenSubgraph G (cycleGraph 4)) (hh1 : IsForbiddenSubgraph G graphH1)
    {u v : V} (hne : u ≠ v) (hnadj : ¬ G.Adj u v) : (G.commonNeighbors u v).Subsingleton := by
  intro w₁ hw₁ w₂ hw₂
  rw [mem_commonNeighbors] at hw₁ hw₂
  by_contra hww
  by_cases hadj : G.Adj w₁ w₂
  · exact false_of_graphH1 hh1 hw₁.1 hw₁.2.symm hw₂.2 hw₂.1.symm hadj hnadj hne
  · exact false_of_cycleGraph4 hc4 hw₁.1 hw₁.2.symm hw₂.2 hw₂.1.symm hnadj hadj hne hww

end DiameterAndCommonNeighbors

section CaseOneCliquePendant

private lemma neighborSet_eq_singleton_of_dist_three {V : Type*} {G : SimpleGraph V}
    (hc4 : IsForbiddenSubgraph G (cycleGraph 4)) (hp5 : IsForbiddenSubgraph G (pathGraph 5))
    (hh1 : IsForbiddenSubgraph G graphH1) (hh3 : IsForbiddenSubgraph G graphH3)
    {u x y v : V} (hcomm : G.commonNeighbors u v = ∅)
    (hux : G.Adj u x) (hxy : G.Adj x y) (hyv : G.Adj y v)
    (hnuy : ¬ G.Adj u y) (hnuv : ¬ G.Adj u v) (hnxv : ¬ G.Adj x v) :
    G.neighborSet u = {x} := by
  ext w
  rw [mem_neighborSet, Set.mem_singleton_iff]
  refine ⟨fun huw ↦ ?_, fun h ↦ h ▸ hux⟩
  by_contra hwx
  have hnwv : ¬ G.Adj w v := fun hwv ↦ by
    have hmem : w ∈ G.commonNeighbors u v := (G.mem_commonNeighbors).mpr ⟨huw, hwv.symm⟩
    rw [hcomm] at hmem
    exact hmem
  have huy_ne : u ≠ y := by rintro rfl; exact hnuv hyv
  by_cases hwx_adj : G.Adj w x <;> by_cases hwy_adj : G.Adj w y
  · exact false_of_graphH1 hh1 huw hwy_adj hxy.symm hux.symm hwx_adj hnuy huy_ne
  · exact false_of_graphH3 hh3 hux hxy hyv huw hwx_adj.symm hnuy hnuv hnxv
      (fun h ↦ hwy_adj h.symm) (fun h ↦ hnwv h.symm)
  · exact false_of_cycleGraph4 hc4 hux hxy hwy_adj.symm huw.symm hnuy (fun h ↦ hwx_adj h.symm)
      huy_ne (Ne.symm hwx)
  · exact false_of_pathGraph5 hp5 huw.symm hux hxy hyv hwx_adj hwy_adj hnwv hnuy hnuv hnxv

private lemma isClique_pendant_core {V : Type*} {G : SimpleGraph V}
    (hc4 : IsForbiddenSubgraph G (cycleGraph 4)) (hh1 : IsForbiddenSubgraph G graphH1)
    (hh2 : IsForbiddenSubgraph G graphH2)
    {u x y v : V} (hux : G.Adj u x) (hxy : G.Adj x y) (hyv : G.Adj y v)
    (hnuy : ¬ G.Adj u y) (hnuv : ¬ G.Adj u v) (hnxv : ¬ G.Adj x v)
    (hNu : G.neighborSet u = {x}) (hNv : G.neighborSet v = {y}) :
    let C₀ : Set V := (G.neighborSet x ∪ G.neighborSet y) \ {u, v}
    x ∈ C₀ ∧ y ∈ C₀ ∧ G.IsClique C₀ := by
  intro C₀
  have hxu : x ≠ u := hux.ne.symm
  have hxv : x ≠ v := by rintro rfl; exact hnuv hux
  have hyu : y ≠ u := by rintro rfl; exact hnuv hyv
  have hyv' : y ≠ v := hyv.ne
  have hxC : x ∈ C₀ := ⟨Or.inr ((G.mem_neighborSet y x).mpr hxy.symm), by simp [hxu, hxv]⟩
  have hyC : y ∈ C₀ := ⟨Or.inl ((G.mem_neighborSet x y).mpr hxy), by simp [hyu, hyv']⟩
  have hboth : ∀ z ∈ C₀, z ≠ x → z ≠ y → G.Adj x z ∧ G.Adj y z := by
    rintro z ⟨hzxy, hzuv⟩ hzx hzy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hzuv
    have hnu : ¬ G.Adj u z := fun h ↦ by
      have hmem : z ∈ G.neighborSet u := (G.mem_neighborSet u z).mpr h
      rw [hNu, Set.mem_singleton_iff] at hmem
      exact hzx hmem
    have hnv : ¬ G.Adj v z := fun h ↦ by
      have hmem : z ∈ G.neighborSet v := (G.mem_neighborSet v z).mpr h
      rw [hNv, Set.mem_singleton_iff] at hmem
      exact hzy hmem
    rcases hzxy with hxz | hyz
    · rw [mem_neighborSet] at hxz
      refine ⟨hxz, ?_⟩
      by_contra hnyz
      exact false_of_graphH2 hh2 hux hxy hyv hxz hnuy hnuv hnu hnxv hnyz (fun h ↦ hnv h)
        (Ne.symm hzuv.1)
    · rw [mem_neighborSet] at hyz
      refine ⟨?_, hyz⟩
      by_contra hnxz
      exact false_of_graphH2 hh2 hyv.symm hxy.symm hux.symm hyz
        (fun h ↦ hnxv h.symm) (fun h ↦ hnuv h.symm) hnv
        (fun h ↦ hnuy h.symm) hnxz (fun h ↦ hnu h) (Ne.symm hzuv.2)
  refine ⟨hxC, hyC, fun z₁ hz₁ z₂ hz₂ hne ↦ ?_⟩
  by_cases hz₁x : z₁ = x
  · subst hz₁x
    by_cases hz₂y : z₂ = y
    · exact hz₂y ▸ hxy
    · exact (hboth z₂ hz₂ hne.symm hz₂y).1
  · by_cases hz₁y : z₁ = y
    · subst hz₁y
      by_cases hz₂x : z₂ = x
      · exact hz₂x ▸ hxy.symm
      · exact (hboth z₂ hz₂ hz₂x hne.symm).2
    · by_cases hz₂x : z₂ = x
      · exact hz₂x ▸ (hboth z₁ hz₁ hz₁x hz₁y).1.symm
      · by_cases hz₂y : z₂ = y
        · exact hz₂y ▸ (hboth z₁ hz₁ hz₁x hz₁y).2.symm
        · by_contra hnadj
          have h1 := hboth z₁ hz₁ hz₁x hz₁y
          have h2 := hboth z₂ hz₂ hz₂x hz₂y
          have hsub := commonNeighbors_subsingleton_of_forbidden hc4 hh1 hne hnadj
          have hx_mem : x ∈ G.commonNeighbors z₁ z₂ :=
            (G.mem_commonNeighbors).mpr ⟨h1.1.symm, h2.1.symm⟩
          have hy_mem : y ∈ G.commonNeighbors z₁ z₂ :=
            (G.mem_commonNeighbors).mpr ⟨h1.2.symm, h2.2.symm⟩
          exact hxy.ne (hsub hx_mem hy_mem)

private lemma adj_pendant_core_of_notMem {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) (hp5 : IsForbiddenSubgraph G (pathGraph 5))
    {u x y v : V} (hux : G.Adj u x) (hxy : G.Adj x y) (hyv : G.Adj y v)
    (hnuv : ¬ G.Adj u v)
    (hNu : G.neighborSet u = {x}) (hNv : G.neighborSet v = {y})
    {w : V} (hwC : w ∉ (G.neighborSet x ∪ G.neighborSet y) \ {u, v})
    (hwu : w ≠ u) (hwv : w ≠ v) :
    ∃ z ∈ (G.neighborSet x ∪ G.neighborSet y) \ {u, v}, G.Adj w z := by
  have : Nonempty V := hG.nonempty
  have hed : G.ediam ≠ ⊤ := G.connected_iff_ediam_ne_top.mp hG
  have hdiam : G.dist w u ≤ 3 :=
    (dist_le_diam hed).trans (Connected.diam_le_three_of_isForbiddenSubgraph hG hp5)
  obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist w u
  have hw_not_nx : ¬ G.Adj w x :=
    fun h ↦ hwC ⟨Or.inl ((G.mem_neighborSet x w).mpr h.symm), by simp [hwu, hwv]⟩
  have hw_not_nu : ¬ G.Adj w u := fun h ↦ by
    have hmem : w ∈ G.neighborSet u := (G.mem_neighborSet u w).mpr h.symm
    rw [hNu, Set.mem_singleton_iff] at hmem
    have hxu : x ≠ u := hux.ne.symm
    have hxv : x ≠ v := by rintro rfl; exact hnuv hux
    exact hwC ⟨Or.inr ((G.mem_neighborSet y w).mpr (hmem ▸ hxy.symm)), by simp [hmem, hxu, hxv]⟩
  have hlen_gt : 2 < p.length := by
    rcases Nat.lt_trichotomy p.length 2 with hlt | heq | hgt
    · rcases Nat.eq_zero_or_pos p.length with h0 | h1
      · exact absurd (Walk.eq_of_length_eq_zero h0) hwu
      · have h1' : p.length = 1 := by omega
        exact absurd (Walk.adj_of_length_eq_one h1') hw_not_nu
    · have hadj1 : G.Adj w (p.getVert 1) := by
        simpa using p.adj_getVert_succ (i := 0) (by omega)
      have hadj2 : G.Adj (p.getVert 1) u := by
        have h' := p.adj_getVert_succ (i := 1) (by omega)
        have h2 : p.getVert 2 = u := by
          have := p.getVert_length
          simpa [heq] using this
        exact (congrArg (G.Adj (p.getVert 1)) h2).mp h'
      have hmem : p.getVert 1 ∈ G.neighborSet u := (G.mem_neighborSet u _).mpr hadj2.symm
      rw [hNu, Set.mem_singleton_iff] at hmem
      rw [hmem] at hadj1
      exact absurd hadj1 hw_not_nx
    · exact hgt
  have hlen3 : p.length = 3 := by omega
  let z : V := p.getVert 1
  have hwz : G.Adj w z := by simpa [z] using p.adj_getVert_succ (i := 0) (by omega)
  have hzp : G.Adj z (p.getVert 2) := p.adj_getVert_succ (i := 1) (by omega)
  have hpu : G.Adj (p.getVert 2) u := by
    have h' := p.adj_getVert_succ (i := 2) (by omega)
    have h3 : p.getVert 3 = u := by
      have := p.getVert_length
      simpa [hlen3] using this
    exact (congrArg (G.Adj (p.getVert 2)) h3).mp h'
  have hp2 : p.getVert 2 = x := by
    have hmem : p.getVert 2 ∈ G.neighborSet u := (G.mem_neighborSet u _).mpr hpu.symm
    rwa [hNu, Set.mem_singleton_iff] at hmem
  rw [hp2] at hzp
  have hzu : z ≠ u := fun h ↦ hw_not_nu (h ▸ hwz)
  have hzv : z ≠ v := fun h ↦ by
    have hmem : x ∈ G.neighborSet v := (G.mem_neighborSet v x).mpr (h ▸ hzp)
    rw [hNv, Set.mem_singleton_iff] at hmem
    exact hxy.ne hmem
  exact ⟨z, ⟨Or.inl ((G.mem_neighborSet x z).mpr hzp.symm), by simp [hzu, hzv]⟩, hwz⟩

private lemma exists_unique_adj_pendant_core {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) (hc4 : IsForbiddenSubgraph G (cycleGraph 4))
    (hp5 : IsForbiddenSubgraph G (pathGraph 5)) (hh1 : IsForbiddenSubgraph G graphH1)
    (hh2 : IsForbiddenSubgraph G graphH2)
    {u x y v : V} (hux : G.Adj u x) (hxy : G.Adj x y) (hyv : G.Adj y v)
    (hnuy : ¬ G.Adj u y) (hnuv : ¬ G.Adj u v) (hnxv : ¬ G.Adj x v)
    (hNu : G.neighborSet u = {x}) (hNv : G.neighborSet v = {y})
    {w : V} (hwC : w ∉ (G.neighborSet x ∪ G.neighborSet y) \ {u, v}) :
    ∃! z ∈ (G.neighborSet x ∪ G.neighborSet y) \ {u, v}, G.Adj w z := by
  obtain ⟨hxC, hyC, hC_clique⟩ :=
    isClique_pendant_core hc4 hh1 hh2 hux hxy hyv hnuy hnuv hnxv hNu hNv
  by_cases hwu : w = u
  · refine ⟨x, ⟨hxC, hwu ▸ hux⟩, fun z ⟨_, hwz⟩ ↦ ?_⟩
    have hmem : z ∈ G.neighborSet u := (G.mem_neighborSet u z).mpr (hwu ▸ hwz)
    rwa [hNu, Set.mem_singleton_iff] at hmem
  · by_cases hwv : w = v
    · refine ⟨y, ⟨hyC, hwv ▸ hyv.symm⟩, fun z ⟨_, hwz⟩ ↦ ?_⟩
      have hmem : z ∈ G.neighborSet v := (G.mem_neighborSet v z).mpr (hwv ▸ hwz)
      rwa [hNv, Set.mem_singleton_iff] at hmem
    · obtain ⟨z, hzC, hwz⟩ :=
        adj_pendant_core_of_notMem hG hp5 hux hxy hyv hnuv hNu hNv hwC hwu hwv
      refine ⟨z, ⟨hzC, hwz⟩, fun z' ⟨hz'C, hwz'⟩ ↦ ?_⟩
      have hnwy : ¬ G.Adj w y :=
        fun h ↦ hwC ⟨Or.inr ((G.mem_neighborSet y w).mpr h.symm), by simp [hwu, hwv]⟩
      have hwy_ne : w ≠ y := fun h ↦ hwC (h ▸ hyC)
      have hsub := commonNeighbors_subsingleton_of_forbidden hc4 hh1 hwy_ne hnwy
      have hz_ne_y : z ≠ y := fun h ↦ hnwy (h ▸ hwz)
      have hz'_ne_y : z' ≠ y := fun h ↦ hnwy (h ▸ hwz')
      have hz_mem : z ∈ G.commonNeighbors w y :=
        (G.mem_commonNeighbors).mpr ⟨hwz, (hC_clique hzC hyC hz_ne_y).symm⟩
      have hz'_mem : z' ∈ G.commonNeighbors w y :=
        (G.mem_commonNeighbors).mpr ⟨hwz', (hC_clique hz'C hyC hz'_ne_y).symm⟩
      exact hsub hz'_mem hz_mem

private lemma inj_pendant_core_and_indep {V : Type*} {G : SimpleGraph V}
    (hc4 : IsForbiddenSubgraph G (cycleGraph 4))
    (hh2 : IsForbiddenSubgraph G graphH2) (hh3 : IsForbiddenSubgraph G graphH3)
    {u x y v : V} (hux : G.Adj u x) (hxy : G.Adj x y) (hyv : G.Adj y v)
    (hnuy : ¬ G.Adj u y) (hnuv : ¬ G.Adj u v) (hnxv : ¬ G.Adj x v)
    (hNu : G.neighborSet u = {x}) (hNv : G.neighborSet v = {y})
    {C₀ : Set V} (hC₀ : C₀ = (G.neighborSet x ∪ G.neighborSet y) \ {u, v})
    (hC_clique : G.IsClique C₀)
    (hC_ex : ∀ w ∉ C₀, ∃ z ∈ C₀, G.Adj w z) :
    (∀ w₁ ∉ C₀, ∀ w₂ ∉ C₀, ∀ z ∈ C₀, G.Adj w₁ z → G.Adj w₂ z → w₁ = w₂) ∧
      G.IsIndepSet C₀ᶜ := by
  have hxv : x ≠ v := by rintro rfl; exact hnuv hux
  have hxC : x ∈ C₀ := hC₀ ▸ ⟨Or.inr ((G.mem_neighborSet y x).mpr hxy.symm),
    by simp [hux.ne.symm, hxv]⟩
  have hNu_only : ∀ w ∉ C₀, G.Adj w x → w = u := by
    intro w hwC hwx
    by_contra hwu
    by_cases hwv : w = v
    · exact hnxv (hwv ▸ hwx.symm)
    · exact hwC (hC₀ ▸ ⟨Or.inl ((G.mem_neighborSet x w).mpr hwx.symm), by simp [hwu, hwv]⟩)
  have hNv_only : ∀ w ∉ C₀, G.Adj w y → w = v := by
    intro w hwC hwy
    by_contra hwv
    by_cases hwu : w = u
    · exact hnuy (hwu ▸ hwy)
    · exact hwC (hC₀ ▸ ⟨Or.inr ((G.mem_neighborSet y w).mpr hwy.symm), by simp [hwu, hwv]⟩)
  have hinj : ∀ w₁ ∉ C₀, ∀ w₂ ∉ C₀, ∀ z ∈ C₀, G.Adj w₁ z → G.Adj w₂ z → w₁ = w₂ := by
    intro w₁ hw₁ w₂ hw₂ z hz h1 h2
    by_contra hne
    by_cases hzx : z = x
    · rw [hzx] at h1 h2
      exact hne ((hNu_only w₁ hw₁ h1).trans (hNu_only w₂ hw₂ h2).symm)
    · by_cases hzy : z = y
      · rw [hzy] at h1 h2
        exact hne ((hNv_only w₁ hw₁ h1).trans (hNv_only w₂ hw₂ h2).symm)
      · have hzx_adj : G.Adj z x := hC_clique hz hxC hzx
        have hw₁x : ¬ G.Adj w₁ x := fun h ↦ by
          have hz_mem : z ∈ G.neighborSet u :=
            (G.mem_neighborSet u z).mpr ((hNu_only w₁ hw₁ h) ▸ h1)
          rw [hNu, Set.mem_singleton_iff] at hz_mem
          exact hzx hz_mem
        have hw₂x : ¬ G.Adj w₂ x := fun h ↦ by
          have hz_mem : z ∈ G.neighborSet u :=
            (G.mem_neighborSet u z).mpr ((hNu_only w₂ hw₂ h) ▸ h2)
          rw [hNu, Set.mem_singleton_iff] at hz_mem
          exact hzx hz_mem
        have hw₁u : ¬ G.Adj w₁ u := fun h ↦ by
          have hmem : w₁ ∈ G.neighborSet u := (G.mem_neighborSet u w₁).mpr h.symm
          rw [hNu, Set.mem_singleton_iff] at hmem
          exact hw₁ (hmem ▸ hxC)
        have hw₂u : ¬ G.Adj w₂ u := fun h ↦ by
          have hmem : w₂ ∈ G.neighborSet u := (G.mem_neighborSet u w₂).mpr h.symm
          rw [hNu, Set.mem_singleton_iff] at hmem
          exact hw₂ (hmem ▸ hxC)
        have hzu : ¬ G.Adj z u := fun h ↦ by
          have hmem : z ∈ G.neighborSet u := (G.mem_neighborSet u z).mpr h.symm
          rw [hNu, Set.mem_singleton_iff] at hmem
          exact hzx hmem
        by_cases h12 : G.Adj w₁ w₂
        · exact false_of_graphH3 hh3 h1 hzx_adj hux.symm h12 h2.symm
            hw₁x hw₁u hzu (fun h ↦ hw₂x h.symm) (fun h ↦ hw₂u h.symm)
        · exact false_of_graphH2 hh2 h1 hzx_adj hux.symm h2.symm
            hw₁x hw₁u h12 hzu (fun h ↦ hw₂x h.symm) (fun h ↦ hw₂u h.symm) hne
  refine ⟨hinj, ?_⟩
  intro w₁ hw₁ w₂ hw₂ hne hadj
  obtain ⟨z₁, hz₁, h1⟩ := hC_ex w₁ hw₁
  obtain ⟨z₂, hz₂, h2⟩ := hC_ex w₂ hw₂
  have hz_ne : z₁ ≠ z₂ := fun h ↦ hne (hinj w₁ hw₁ w₂ hw₂ z₁ hz₁ h1 (h ▸ h2))
  have hz₁₂ : G.Adj z₁ z₂ := hC_clique hz₁ hz₂ hz_ne
  have hw₁z₂ : ¬ G.Adj w₁ z₂ := fun h ↦ hne (hinj w₁ hw₁ w₂ hw₂ z₂ hz₂ h h2)
  have hw₂z₁ : ¬ G.Adj w₂ z₁ := fun h ↦ hne (hinj w₁ hw₁ w₂ hw₂ z₁ hz₁ h1 h)
  have hw₁_ne_z₂ : w₁ ≠ z₂ := fun h ↦ hw₁ (h ▸ hz₂)
  have hw₂_ne_z₁ : w₂ ≠ z₁ := fun h ↦ hw₂ (h ▸ hz₁)
  exact false_of_cycleGraph4 hc4 hadj h2 hz₁₂.symm h1.symm hw₁z₂ hw₂z₁
    hw₁_ne_z₂ hw₂_ne_z₁

private lemma build_cliquePendant_iso {V : Type*} [Finite V] {G : SimpleGraph V}
    (C₀ : Set V) (hC_clique : G.IsClique C₀) (hT_indep : G.IsIndepSet C₀ᶜ)
    (hC_uniq : ∀ w ∉ C₀, ∃! z ∈ C₀, G.Adj w z)
    (hinj : ∀ w₁ ∉ C₀, ∀ w₂ ∉ C₀, ∀ z ∈ C₀, G.Adj w₁ z → G.Adj w₂ z → w₁ = w₂)
    {u v : V} (huC : u ∉ C₀) (hvC : v ∉ C₀) (huv : u ≠ v) :
    InCliquePendantFamily G := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let Csub := {z : V // z ∈ C₀}
  let Tsub := {w : V // w ∉ C₀}
  let s : ℕ := Fintype.card Csub
  let t : ℕ := Fintype.card Tsub
  let φ : Tsub → Csub := fun w ↦ ⟨(hC_uniq w.1 w.2).choose, (hC_uniq w.1 w.2).choose_spec.1.1⟩
  have hφ_adj (w : Tsub) : G.Adj w.1 (φ w).1 := (hC_uniq w.1 w.2).choose_spec.1.2
  have hφ_inj : Function.Injective φ := fun w₁ w₂ h ↦ Subtype.ext <|
    hinj w₁.1 w₁.2 w₂.1 w₂.2 (φ w₁).1 (φ w₁).2 (hφ_adj w₁) (by rw [h]; exact hφ_adj w₂)
  have ht_le_s : t ≤ s := Fintype.card_le_of_injective φ hφ_inj
  have ht2 : 2 ≤ t := Fintype.one_lt_card_iff.mpr
    ⟨⟨u, huC⟩, ⟨v, hvC⟩, fun h ↦ huv (congrArg Subtype.val h)⟩
  let eT : Fin t ≃ Tsub := (Fintype.equivFin Tsub).symm
  let R : Finset Csub := Finset.univ.image (φ ∘ eT)
  have hR_card : R.card = t := by
    rw [Finset.card_image_of_injective _ (hφ_inj.comp eT.injective), Finset.card_fin]
  let RC := {c : Csub // c ∉ R}
  have hRC_card : Fintype.card RC = s - t := by
    have hcomp := Fintype.card_subtype_compl (α := Csub) (· ∈ R)
    have hR : Fintype.card {c : Csub // c ∈ R} = t := by
      simpa only [Fintype.card_coe] using hR_card
    exact hcomp.trans (congrArg (s - ·) hR)
  let eRC : Fin (s - t) ≃ RC := (finCongr hRC_card.symm).trans (Fintype.equivFin RC).symm
  let sumToC : Fin t ⊕ Fin (s - t) → Csub
    | .inl j => φ (eT j)
    | .inr k => (eRC k).1
  have hsum_inj : Function.Injective sumToC := by
    rintro (j₁ | k₁) (j₂ | k₂) h
    · exact congrArg Sum.inl (eT.injective (hφ_inj h))
    · exfalso
      have hmem : (eRC k₂).1 ∈ R := by
        change φ (eT j₁) = (eRC k₂).1 at h
        rw [← h]
        exact Finset.mem_image_of_mem _ (Finset.mem_univ j₁)
      exact (eRC k₂).2 hmem
    · exfalso
      have hmem : (eRC k₁).1 ∈ R := by
        change (eRC k₁).1 = φ (eT j₂) at h
        rw [h]
        exact Finset.mem_image_of_mem _ (Finset.mem_univ j₂)
      exact (eRC k₁).2 hmem
    · exact congrArg Sum.inr (eRC.injective (Subtype.ext h))
  have hsum_bij : Function.Bijective sumToC :=
    (Fintype.bijective_iff_injective_and_card sumToC).mpr ⟨hsum_inj, by
      rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]; omega⟩
  let eSum : Fin t ⊕ Fin (s - t) ≃ Csub := Equiv.ofBijective sumToC hsum_bij
  let castSum : Fin s ≃ Fin t ⊕ Fin (s - t) :=
    (finCongr (Nat.add_sub_of_le ht_le_s).symm).trans finSumFinEquiv.symm
  let eC : Fin s ≃ Csub := castSum.trans eSum
  have heC_castLE (j : Fin t) : eC (Fin.castLE ht_le_s j) = φ (eT j) := by
    have hcast : castSum (Fin.castLE ht_le_s j) = .inl j := by
      simp [castSum, Equiv.symm_apply_eq, finSumFinEquiv_apply_left, Fin.ext_iff]
    change eSum (castSum (Fin.castLE ht_le_s j)) = φ (eT j)
    rw [hcast]
    rfl
  let toFun (x : Fin s ⊕ Fin t) : V :=
    match x with
    | .inl i => (eC i).1
    | .inr j => (eT j).1
  have hto_bij : Function.Bijective toFun := by
    let eV : Fin s ⊕ Fin t ≃ V :=
      (Equiv.sumCongr eC eT).trans (Equiv.Set.sumCompl C₀)
    have hEq : toFun = eV := by
      funext x
      cases x <;> rfl
    rw [hEq]
    exact eV.bijective
  let iso : cliquePendantGraph s t ht_le_s ≃g G :=
    { toEquiv := Equiv.ofBijective toFun hto_bij
      map_rel_iff' := fun {a b} ↦ by
        rcases a with i₁ | j₁ <;> rcases b with i₂ | j₂
        · simp only [Equiv.ofBijective_apply, toFun, cliquePendantGraph_adj_inl_inl]
          refine ⟨fun hadj h ↦ hadj.ne (congrArg Subtype.val (congrArg eC h)), fun hne ↦ ?_⟩
          exact hC_clique (eC i₁).2 (eC i₂).2 (fun h ↦ hne (eC.injective (Subtype.ext h)))
        · simp only [Equiv.ofBijective_apply, toFun, cliquePendantGraph_adj_inl_inr]
          refine ⟨fun hadj ↦ ?_, fun h ↦ by
            rw [h, heC_castLE]
            exact (hφ_adj (eT j₂)).symm⟩
          have huniq := (hC_uniq (eT j₂).1 (eT j₂).2).unique
            ⟨(eC i₁).2, hadj.symm⟩ ⟨(φ (eT j₂)).2, hφ_adj (eT j₂)⟩
          exact eC.injective (Subtype.ext huniq |>.trans (heC_castLE j₂).symm)
        · simp only [Equiv.ofBijective_apply, toFun, cliquePendantGraph_adj_inr_inl]
          refine ⟨fun hadj ↦ ?_, fun h ↦ by
            rw [h, heC_castLE]
            exact hφ_adj (eT j₁)⟩
          have huniq := (hC_uniq (eT j₁).1 (eT j₁).2).unique
            ⟨(eC i₂).2, hadj⟩ ⟨(φ (eT j₁)).2, hφ_adj (eT j₁)⟩
          exact eC.injective (Subtype.ext huniq |>.trans (heC_castLE j₁).symm)
        · simp only [Equiv.ofBijective_apply, toFun, cliquePendantGraph_adj_inr_inr, iff_false]
          intro hadj
          have hne : (eT j₁).1 ≠ (eT j₂).1 := fun h ↦ hadj.ne h
          exact hT_indep (eT j₁).2 (eT j₂).2 hne hadj }
  exact ⟨s, t, ht_le_s, ht2, ⟨iso.symm⟩⟩

private lemma inCliquePendantFamily_of_empty_commonNeighbors {V : Type*} [Finite V]
    {G : SimpleGraph V} (hG : G.Connected)
    (hc4 : IsForbiddenSubgraph G (cycleGraph 4)) (hp5 : IsForbiddenSubgraph G (pathGraph 5))
    (hh1 : IsForbiddenSubgraph G graphH1) (hh2 : IsForbiddenSubgraph G graphH2)
    (hh3 : IsForbiddenSubgraph G graphH3)
    {u v : V} (huv : u ≠ v) (hnuv : ¬ G.Adj u v) (hcomm : G.commonNeighbors u v = ∅) :
    InCliquePendantFamily G := by
  classical
  have : Nonempty V := hG.nonempty
  have hed : G.ediam ≠ ⊤ := G.connected_iff_ediam_ne_top.mp hG
  have hdiam : G.dist u v ≤ 3 :=
    (dist_le_diam hed).trans (Connected.diam_le_three_of_isForbiddenSubgraph hG hp5)
  have h2lt : (2 : ℕ∞) < G.edist u v := two_lt_edist_iff.mpr ⟨huv, hnuv, hcomm⟩
  have hdist3 : G.dist u v = 3 := by
    rw [← (hG u v).coe_dist_eq_edist] at h2lt
    have hgt2 : 2 < G.dist u v := Nat.cast_lt.mp h2lt
    omega
  obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist u v
  have hp3 : p.length = 3 := hp.trans hdist3
  let x : V := p.getVert 1
  let y : V := p.getVert 2
  have hux : G.Adj u x := by simpa [x] using p.adj_getVert_succ (i := 0) (by omega)
  have hxy : G.Adj x y := p.adj_getVert_succ (i := 1) (by omega)
  have hyv : G.Adj y v := by
    have h' := p.adj_getVert_succ (i := 2) (by omega)
    have h3 : p.getVert 3 = v := by
      have := p.getVert_length
      simpa only [hp3] using this
    exact (congrArg (G.Adj y) h3).mp h'
  have hnuy : ¬ G.Adj u y := by
    simpa [y] using not_adj_of_length_eq_dist hp (i := 0) (j := 2) (by omega) (by omega)
  have hnxv : ¬ G.Adj x v := by
    have h' := not_adj_of_length_eq_dist hp (i := 1) (j := 3) (by omega) (by omega)
    have h3 : p.getVert 3 = v := by
      have := p.getVert_length
      simpa only [hp3] using this
    exact fun h ↦ h' (h3.symm ▸ h)
  have hNu : G.neighborSet u = {x} :=
    neighborSet_eq_singleton_of_dist_three hc4 hp5 hh1 hh3 hcomm hux hxy hyv hnuy hnuv hnxv
  have hNv : G.neighborSet v = {y} :=
    neighborSet_eq_singleton_of_dist_three hc4 hp5 hh1 hh3
      (by rw [commonNeighbors_symm]; exact hcomm) hyv.symm hxy.symm hux.symm
      (fun h ↦ hnxv h.symm) (fun h ↦ hnuv h.symm) (fun h ↦ hnuy h.symm)
  let C₀ : Set V := (G.neighborSet x ∪ G.neighborSet y) \ {u, v}
  obtain ⟨-, -, hC_clique⟩ := isClique_pendant_core hc4 hh1 hh2 hux hxy hyv hnuy hnuv hnxv hNu hNv
  have hC_uniq : ∀ w ∉ C₀, ∃! z ∈ C₀, G.Adj w z := fun _ hw ↦
    exists_unique_adj_pendant_core hG hc4 hp5 hh1 hh2 hux hxy hyv hnuy hnuv hnxv hNu hNv hw
  obtain ⟨hinj, hT_indep⟩ := inj_pendant_core_and_indep hc4 hh2 hh3 hux hxy hyv hnuy hnuv hnxv
    hNu hNv rfl hC_clique fun w hw ↦ let ⟨z, hz, hzadj⟩ := (hC_uniq w hw).exists; ⟨z, hz, hzadj⟩
  have huC : u ∉ C₀ := fun ⟨_, hu⟩ ↦ hu (Set.mem_insert u {v})
  have hvC : v ∉ C₀ := fun ⟨_, hv⟩ ↦ hv (Set.mem_insert_of_mem u (Set.mem_singleton v))
  exact build_cliquePendant_iso C₀ hC_clique hT_indep hC_uniq hinj huC hvC huv

end CaseOneCliquePendant

section CaseTwoConeCliques

private lemma adj_commonNeighbor_of_indepSet {V : Type*} {G : SimpleGraph V}
    (hc4 : IsForbiddenSubgraph G (cycleGraph 4)) (hc5 : IsForbiddenSubgraph G (cycleGraph 5))
    (hp5 : IsForbiddenSubgraph G (pathGraph 5)) (hh1 : IsForbiddenSubgraph G graphH1)
    (huni : ∀ a b : V, a ≠ b → ¬ G.Adj a b → ∃! w, G.Adj a w ∧ G.Adj b w)
    {S : Finset V} (hS : G.IsIndepSet (S : Set V)) {v₁ v₂ v s : V}
    (hv₁ : v₁ ∈ S) (hv₂ : v₂ ∈ S) (hs : s ∈ S) (h12 : v₁ ≠ v₂)
    (hv1 : G.Adj v₁ v) (hv2 : G.Adj v₂ v) :
    G.Adj v s := by
  by_contra hnvs
  have hsv1 : s ≠ v₁ := fun h ↦ hnvs (h ▸ hv1.symm)
  have hsv2 : s ≠ v₂ := fun h ↦ hnvs (h ▸ hv2.symm)
  have hn1s : ¬ G.Adj v₁ s := hS hv₁ hs hsv1.symm
  have hn2s : ¬ G.Adj v₂ s := hS hv₂ hs hsv2.symm
  obtain ⟨w₁, ⟨h1w1, hsw1⟩, _⟩ := huni v₁ s hsv1.symm hn1s
  obtain ⟨w₂, ⟨h2w2, hsw2⟩, _⟩ := huni v₂ s hsv2.symm hn2s
  have hw1_ne_v : w₁ ≠ v := fun h ↦ hnvs (h ▸ hsw1.symm)
  have hw2_ne_v : w₂ ≠ v := fun h ↦ hnvs (h ▸ hsw2.symm)
  have hn12 : ¬ G.Adj v₁ v₂ := hS hv₁ hv₂ h12
  have hnw1v2 : ¬ G.Adj w₁ v₂ := fun h ↦
    hw1_ne_v ((huni v₁ v₂ h12 hn12).unique ⟨h1w1, h.symm⟩ ⟨hv1, hv2⟩)
  have hnw2v1 : ¬ G.Adj w₂ v₁ := fun h ↦
    hw2_ne_v ((huni v₁ v₂ h12 hn12).unique ⟨h.symm, h2w2⟩ ⟨hv1, hv2⟩)
  have hw12_ne : w₁ ≠ w₂ := fun h ↦ hnw1v2 (h ▸ h2w2.symm)
  have hvs_ne : v ≠ s := fun h ↦ hn1s (h ▸ hv1)
  have hnot_both : ¬ (G.Adj w₁ v ∧ G.Adj w₂ v) := fun ⟨ha, hb⟩ ↦ by
    have hcomm := commonNeighbors_subsingleton_of_forbidden hc4 hh1 hvs_ne hnvs
    have hm1 : w₁ ∈ G.commonNeighbors v s := (G.mem_commonNeighbors).mpr ⟨ha.symm, hsw1⟩
    have hm2 : w₂ ∈ G.commonNeighbors v s := (G.mem_commonNeighbors).mpr ⟨hb.symm, hsw2⟩
    exact hw12_ne (hcomm hm1 hm2)
  by_cases hw1v : G.Adj w₁ v
  · have hnw2v : ¬ G.Adj w₂ v := fun h ↦ hnot_both ⟨hw1v, h⟩
    by_cases hw12 : G.Adj w₁ w₂
    · exact false_of_cycleGraph4 hc4 hv2.symm h2w2 hw12.symm hw1v
        (fun h ↦ hnw2v h.symm) (fun h ↦ hnw1v2 h.symm) hw2_ne_v.symm
        (fun h ↦ hn2s (h ▸ hsw1.symm))
    · exact false_of_cycleGraph5 hc5 hv2.symm h2w2 hsw2.symm hsw1 hw1v
        (fun h ↦ hnw2v h.symm) hnvs hn2s (fun h ↦ hnw1v2 h.symm) (fun h ↦ hw12 h.symm)
  · by_cases hw2v : G.Adj w₂ v
    · by_cases hw12 : G.Adj w₁ w₂
      · exact false_of_cycleGraph4 hc4 hv1.symm h1w1 hw12 hw2v
          (fun h ↦ hw1v h.symm) (fun h ↦ hnw2v1 h.symm) hw1_ne_v.symm
          (fun h ↦ hn1s (h ▸ hsw2.symm))
      · exact false_of_cycleGraph5 hc5 hv1.symm h1w1 hsw1.symm hsw2 hw2v
          (fun h ↦ hw1v h.symm) hnvs hn1s (fun h ↦ hnw2v1 h.symm) hw12
    · by_cases hw12 : G.Adj w₁ w₂
      · exact false_of_cycleGraph5 hc5 hv1.symm h1w1 hw12 h2w2.symm hv2
          (fun h ↦ hw1v h.symm) (fun h ↦ hw2v h.symm) (fun h ↦ hnw2v1 h.symm) hn12 hnw1v2
      · exact false_of_pathGraph5 hp5 h1w1 hsw1.symm hsw2 h2w2.symm
          hn1s (fun h ↦ hnw2v1 h.symm) hn12 hw12 hnw1v2 (fun h ↦ hn2s h.symm)

private lemma exists_unique_adj_indepSet_and_isUniversal {V : Type*} [Finite V]
    {G : SimpleGraph V}
    (hc4 : IsForbiddenSubgraph G (cycleGraph 4)) (hc5 : IsForbiddenSubgraph G (cycleGraph 5))
    (hh1 : IsForbiddenSubgraph G graphH1)
    (huni : ∀ a b : V, a ≠ b → ¬ G.Adj a b → ∃! w, G.Adj a w ∧ G.Adj b w)
    {S : Finset V} (hS : G.IsMaximumIndepSet S) (hS2 : 2 ≤ S.card)
    {v : V} (hvS : ∀ s ∈ S, G.Adj v s) :
    (∀ u : V, u ≠ v → u ∉ S → ∃! s ∈ S, G.Adj u s) ∧ G.IsUniversal v := by
  classical
  have huniqS : ∀ u : V, u ≠ v → u ∉ S → ∃! s ∈ S, G.Adj u s := by
    intro u huv huS
    have hex : ∃ s ∈ S, G.Adj u s := by
      by_contra hnone
      push Not at hnone
      have hind : G.IsIndepSet (insert u S : Finset V) := by
        rw [Finset.coe_insert, isIndepSet_iff, Set.pairwise_insert]
        exact ⟨hS.isIndepSet, fun s hs _ ↦ ⟨hnone s hs, fun h ↦ hnone s hs h.symm⟩⟩
      have hcard := hS.maximum (insert u S) hind
      rw [Finset.card_insert_of_notMem huS] at hcard
      omega
    obtain ⟨s, hs, hus⟩ := hex
    refine ⟨s, ⟨hs, hus⟩, fun s' ⟨hs', hus'⟩ ↦ ?_⟩
    by_contra hsne
    have hns : ¬ G.Adj s' s := hS.isIndepSet hs' hs hsne
    have hcomm := commonNeighbors_subsingleton_of_forbidden hc4 hh1 hsne hns
    have hv_mem : v ∈ G.commonNeighbors s' s :=
      (G.mem_commonNeighbors).mpr ⟨(hvS s' hs').symm, (hvS s hs).symm⟩
    have hu_mem : u ∈ G.commonNeighbors s' s :=
      (G.mem_commonNeighbors).mpr ⟨hus'.symm, hus.symm⟩
    exact huv (hcomm hv_mem hu_mem).symm
  refine ⟨huniqS, fun u huv ↦ ?_⟩
  by_cases huS : u ∈ S
  · exact hvS u huS
  · obtain ⟨s₁, ⟨hs₁, hus₁⟩, huniq⟩ := huniqS u huv.symm huS
    obtain ⟨s₂, hs₂, hsne⟩ : ∃ s₂ ∈ S, s₁ ≠ s₂ := by
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hS2
      by_cases hsa : s₁ = a
      · exact ⟨b, hb, hsa ▸ hab⟩
      · exact ⟨a, ha, hsa⟩
    have hn2u : ¬ G.Adj u s₂ := fun h ↦ hsne (huniq s₂ ⟨hs₂, h⟩).symm
    have hus2_ne : u ≠ s₂ := fun h ↦ huS (h ▸ hs₂)
    obtain ⟨w, ⟨huw, h2w⟩, _⟩ := huni u s₂ hus2_ne hn2u
    by_contra hnuv
    have hvw_ne : v ≠ w := fun h ↦ hnuv (h ▸ huw.symm)
    have h12n : ¬ G.Adj s₁ s₂ := hS.isIndepSet hs₁ hs₂ hsne
    have hnw1 : ¬ G.Adj w s₁ := fun h ↦ by
      have hv_eq := (huni s₁ s₂ hsne h12n).unique
        ⟨(hvS s₁ hs₁).symm, (hvS s₂ hs₂).symm⟩ ⟨h.symm, h2w⟩
      exact hvw_ne hv_eq
    by_cases hwv_adj : G.Adj w v
    · exact false_of_cycleGraph4 hc4 (hvS s₁ hs₁) hus₁.symm huw hwv_adj
        (fun h ↦ hnuv h) (fun h ↦ hnw1 h.symm) huv (fun h ↦ h12n (h ▸ h2w.symm))
    · exact false_of_cycleGraph5 hc5 (hvS s₁ hs₁) hus₁.symm huw h2w.symm (hvS s₂ hs₂).symm
        (fun h ↦ hnuv h) (fun h ↦ hwv_adj h.symm) (fun h ↦ hnw1 h.symm) h12n hn2u

private lemma inConeCliquesFamily_of_nonempty_commonNeighbors {V : Type*} [Finite V]
    {G : SimpleGraph V}
    (hc4 : IsForbiddenSubgraph G (cycleGraph 4)) (hc5 : IsForbiddenSubgraph G (cycleGraph 5))
    (hp5 : IsForbiddenSubgraph G (pathGraph 5)) (hh1 : IsForbiddenSubgraph G graphH1)
    (hne_top : G ≠ ⊤)
    (huni : ∀ a b : V, a ≠ b → ¬ G.Adj a b → ∃! w, G.Adj a w ∧ G.Adj b w) :
    InConeCliquesFamily G := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  obtain ⟨S, hS⟩ := G.maximumIndepSet_exists
  have hS2 : 2 ≤ S.card := by
    obtain ⟨a, b, hab, hnab⟩ := ne_top_iff_exists_not_adj.mp hne_top
    have hind : G.IsIndepSet (({a, b} : Finset V) : Set V) := by
      rw [Finset.coe_insert, Finset.coe_singleton, isIndepSet_iff, Set.pairwise_pair]
      exact fun _ ↦ ⟨hnab, fun h ↦ hnab h.symm⟩
    have hle := hS.maximum {a, b} hind
    rwa [Finset.card_pair hab] at hle
  obtain ⟨v₁, hv₁, v₂, hv₂, h12⟩ := Finset.one_lt_card.mp hS2
  obtain ⟨v, ⟨hv1, hv2⟩, _⟩ := huni v₁ v₂ h12 (hS.isIndepSet hv₁ hv₂ h12)
  have hvS : ∀ s ∈ S, G.Adj v s := fun s hs ↦
    adj_commonNeighbor_of_indepSet hc4 hc5 hp5 hh1 huni hS.isIndepSet hv₁ hv₂ hs h12 hv1 hv2
  obtain ⟨huniqS, huniv⟩ :=
    exists_unique_adj_indepSet_and_isUniversal hc4 hc5 hh1 huni hS hS2 hvS
  let k : ℕ := S.card
  let eS : Fin k ≃ S := (finCongr (Fintype.card_coe S).symm).trans (Fintype.equivFin S).symm
  let C : Fin k → Set V := fun i ↦ {w : V | w ≠ v ∧ (w = (eS i).1 ∨ G.Adj w (eS i).1)}
  refine (inConeCliquesFamily_iff_exists_universal_disjoint_cliques G).mpr
    ⟨v, k, C, hS2, huniv, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    have hne : (eS i).1 ≠ v := fun h ↦ (hvS (eS i).1 (eS i).2).ne.symm h
    exact ⟨(eS i).1, hne, Or.inl rfl⟩
  · intro i hmem
    exact hmem.1 rfl
  · intro w hw
    by_cases hwS : w ∈ S
    · exact ⟨eS.symm ⟨w, hwS⟩, hw, Or.inl (by simp)⟩
    · obtain ⟨s, ⟨hs, hws⟩, _⟩ := huniqS w hw hwS
      exact ⟨eS.symm ⟨s, hs⟩, hw, Or.inr (by simpa using hws)⟩
  · intro i j hij
    rw [Set.disjoint_left]
    rintro w ⟨hwv, hw1⟩ ⟨_, hw2⟩
    have hsi : (eS i).1 ≠ (eS j).1 := fun h ↦ hij (eS.injective (Subtype.ext h))
    rcases hw1 with rfl | hw1 <;> rcases hw2 with hwe | hw2
    · exact hsi hwe
    · exact hS.isIndepSet (eS i).2 (eS j).2 hsi hw2
    · exact hS.isIndepSet (eS i).2 (eS j).2 hsi (hwe ▸ hw1).symm
    · exact hsi ((huniqS w hwv (fun h ↦ hS.isIndepSet h (eS i).2 (fun he ↦ by
        rw [he] at hw1; exact hw1.ne rfl) hw1)).unique ⟨(eS i).2, hw1⟩ ⟨(eS j).2, hw2⟩)
  · intro i x hx y hy hxy
    by_contra hnadj
    have hx_ne : x ≠ (eS i).1 := by
      rintro rfl
      rcases hy.2 with rfl | hyi
      · exact hxy rfl
      · exact hnadj hyi.symm
    have hy_ne : y ≠ (eS i).1 := by
      rintro rfl
      rcases hx.2 with rfl | hxi
      · exact hxy rfl
      · exact hnadj hxi
    have hxi : G.Adj x (eS i).1 := hx.2.resolve_left hx_ne
    have hyi : G.Adj y (eS i).1 := hy.2.resolve_left hy_ne
    have hvi_ne : v ≠ (eS i).1 := fun h ↦ (hvS (eS i).1 (eS i).2).ne h
    have hcomm := commonNeighbors_subsingleton_of_forbidden hc4 hh1 hxy hnadj
    have hv_mem : v ∈ G.commonNeighbors x y :=
      (G.mem_commonNeighbors).mpr ⟨(huniv hx.1.symm).symm, (huniv hy.1.symm).symm⟩
    have hi_mem : (eS i).1 ∈ G.commonNeighbors x y :=
      (G.mem_commonNeighbors).mpr ⟨hxi, hyi⟩
    exact hvi_ne (hcomm hv_mem hi_mem)
  · intro i j hij x hx y hy hadj
    have hsi : (eS i).1 ≠ (eS j).1 := fun h ↦ hij (eS.injective (Subtype.ext h))
    have hnotboth : ¬ (x = (eS i).1 ∧ y = (eS j).1) := fun ⟨h1, h2⟩ ↦
      hS.isIndepSet (eS i).2 (eS j).2 hsi (h1 ▸ h2 ▸ hadj)
    have aux : ∀ {a b : V} {sa sb : S}, sa.1 ≠ sb.1 → a ≠ v → b ≠ v →
        (a = sa.1 ∨ G.Adj a sa.1) → (b = sb.1 ∨ G.Adj b sb.1) →
        a ≠ sa.1 → G.Adj a b → False := by
      intro a b sa sb hsab hav hbv ha hb hna hab
      have has : G.Adj a sa.1 := ha.resolve_left hna
      have hnb : ¬ G.Adj b sa.1 := by
        rcases hb with rfl | hbs
        · exact fun h ↦ hS.isIndepSet sb.2 sa.2 hsab.symm h
        · intro h
          have hbS : b ∉ S := fun hm ↦ hS.isIndepSet hm sb.2 (fun he ↦ hbs.ne (by rw [he])) hbs
          exact hsab ((huniqS b hbv hbS).unique ⟨sa.2, h⟩ ⟨sb.2, hbs⟩)
      have hbs_ne : b ≠ sa.1 := by
        rintro rfl
        rcases hb with h | h
        · exact hsab h
        · exact hS.isIndepSet sa.2 sb.2 hsab h
      exact false_of_graphH1 hh1 hab.symm has (hvS sa.1 sa.2).symm (huniv hbv.symm)
        (huniv hav.symm).symm hnb hbs_ne
    by_cases hxi : x = (eS i).1
    · have hyj : y ≠ (eS j).1 := fun h ↦ hnotboth ⟨hxi, h⟩
      exact aux hsi.symm hy.1 hx.1 hy.2 hx.2 hyj hadj.symm
    · exact aux hsi hx.1 hy.1 hx.2 hy.2 hxi hadj

end CaseTwoConeCliques

section Classification

/-- **Combinatorial classification (`G = ⊤` form)**: every finite connected simple graph
forbidding induced copies of `cycleGraph 4`, `cycleGraph 5`, `pathGraph 5`, `graphH1`,
`graphH2`, and `graphH3` is either complete (`⊤`), in
`Papers.arxiv_1504_04225.InCliquePendantFamily`, or in
`Papers.arxiv_1504_04225.InConeCliquesFamily`. -/
theorem Connected.eq_top_or_inCliquePendant_or_inConeCliques_of_forbidden {V : Type*} [Finite V]
    {G : SimpleGraph V} (hG : G.Connected)
    (hc4 : IsForbiddenSubgraph G (cycleGraph 4)) (hc5 : IsForbiddenSubgraph G (cycleGraph 5))
    (hp5 : IsForbiddenSubgraph G (pathGraph 5)) (hh1 : IsForbiddenSubgraph G graphH1)
    (hh2 : IsForbiddenSubgraph G graphH2) (hh3 : IsForbiddenSubgraph G graphH3) :
    G = ⊤ ∨ InCliquePendantFamily G ∨ InConeCliquesFamily G := by
  by_cases htop : G = ⊤
  · exact Or.inl htop
  · right
    by_cases hex : ∃ u v : V, u ≠ v ∧ ¬ G.Adj u v ∧ G.commonNeighbors u v = ∅
    · obtain ⟨u, v, huv, hnuv, hcomm⟩ := hex
      exact Or.inl (inCliquePendantFamily_of_empty_commonNeighbors hG hc4 hp5 hh1 hh2 hh3 huv hnuv
        hcomm)
    · push Not at hex
      refine Or.inr (inConeCliquesFamily_of_nonempty_commonNeighbors hc4 hc5 hp5 hh1 htop ?_)
      intro a b hab hnab
      obtain ⟨w, hw⟩ := hex a b hab hnab
      exact ⟨w, (G.mem_commonNeighbors).mp hw, fun w' hw' ↦
        commonNeighbors_subsingleton_of_forbidden hc4 hh1 hab hnab
          ((G.mem_commonNeighbors).mp hw') hw⟩

/-- **Combinatorial classification (`G ≃g ⊤` form)**: every finite connected simple graph
forbidding induced copies of `cycleGraph 4`, `cycleGraph 5`, `pathGraph 5`, `graphH1`,
`graphH2`, and `graphH3` is isomorphic to `⊤`, in
`Papers.arxiv_1504_04225.InCliquePendantFamily`, or in
`Papers.arxiv_1504_04225.InConeCliquesFamily`. -/
theorem Connected.iso_top_or_inCliquePendant_or_inConeCliques_of_forbidden {V : Type*} [Finite V]
    {G : SimpleGraph V} (hG : G.Connected)
    (hc4 : IsForbiddenSubgraph G (cycleGraph 4)) (hc5 : IsForbiddenSubgraph G (cycleGraph 5))
    (hp5 : IsForbiddenSubgraph G (pathGraph 5)) (hh1 : IsForbiddenSubgraph G graphH1)
    (hh2 : IsForbiddenSubgraph G graphH2) (hh3 : IsForbiddenSubgraph G graphH3) :
    Nonempty (G ≃g (⊤ : SimpleGraph V)) ∨ InCliquePendantFamily G ∨ InConeCliquesFamily G := by
  rcases Connected.eq_top_or_inCliquePendant_or_inConeCliques_of_forbidden hG hc4 hc5 hp5 hh1 hh2
    hh3 with
    rfl | h | h
  · exact Or.inl ⟨.refl⟩
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

/-- **Spectral classification (`G = ⊤` form)**: every connected finite simple graph `G` on `2 ≤ |V|`
vertices with `λ₂(D(G)) ≤ (17 - √329) / 2` satisfies `G = ⊤`, `InCliquePendantFamily G`, or
`InConeCliquesFamily G`. -/
theorem Connected.eq_top_or_inCliquePendant_or_inConeCliques_of_second_distEigenvalue_le
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} (hG : G.Connected)
    (hV : 2 ≤ Fintype.card V) (hle : distEigenvalues G ⟨1, hV⟩ ≤ secondDistThreshold) :
    G = ⊤ ∨ InCliquePendantFamily G ∨ InConeCliquesFamily G := by
  obtain ⟨hc4, hc5, hp5, hh1, hh2, hh3⟩ :=
    Connected.isForbiddenSubgraph_of_second_distEigenvalue_le hG hV hle
  exact Connected.eq_top_or_inCliquePendant_or_inConeCliques_of_forbidden hG hc4 hc5 hp5 hh1 hh2 hh3

/-- **Spectral classification (`G ≃g ⊤` form)**: every connected finite simple graph `G` on
`2 ≤ |V|` vertices with `λ₂(D(G)) ≤ (17 - √329) / 2` is isomorphic to `⊤`, in
`Papers.arxiv_1504_04225.InCliquePendantFamily`, or in
`Papers.arxiv_1504_04225.InConeCliquesFamily`. -/
theorem Connected.iso_top_or_inCliquePendant_or_inConeCliques_of_second_distEigenvalue_le
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} (hG : G.Connected)
    (hV : 2 ≤ Fintype.card V) (hle : distEigenvalues G ⟨1, hV⟩ ≤ secondDistThreshold) :
    Nonempty (G ≃g (⊤ : SimpleGraph V)) ∨ InCliquePendantFamily G ∨ InConeCliquesFamily G := by
  obtain ⟨hc4, hc5, hp5, hh1, hh2, hh3⟩ :=
    Connected.isForbiddenSubgraph_of_second_distEigenvalue_le hG hV hle
  exact Connected.iso_top_or_inCliquePendant_or_inConeCliques_of_forbidden hG hc4 hc5 hp5 hh1 hh2
    hh3

end Classification

end Papers.arxiv_1504_04225
