module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Lihua You, Yujie Shu, Pingzhi Yuan, "Sharp upper and lower bounds for the spectral radius of a
nonnegative irreducible matrix and its applications", arXiv:1507.07059 (v1),
https://arxiv.org/abs/1507.07059. Original paper copyright (c) 2015 Lihua You, Yujie Shu,
Pingzhi Yuan, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Combinatorics.SpectralGraph.Hofmeister
public import Papers.arxiv_1507_07059.GraphAdjacency

/-!
# Signless Laplacian Spectral Radius Bounds and Bipartite Scaling Resolution

This module formalizes Subsection 3.2 of Lihua You, Yujie Shu, and Pingzhi Yuan, *Sharp upper and
lower bounds for the spectral radius of a nonnegative irreducible matrix and its applications*
(`arXiv:1507.07059v1`), proving:

1. Das's characterization (`\label{lem310}`): $d_i + m_i$ is constant across all vertices of a
   finite connected simple graph on a nontrivial vertex type if and only if $G$ is regular or
   semi-regular bipartite.
2. Two-sided pairwise bounds on the signless Laplacian spectral radius $q(G)$ in terms of
   $g(i, j) = (d_i + d_j + \sqrt{(d_i - d_j)^2 + 4 m_i m_j}) / 2$ over adjacent pairs $i \sim j$,
   together with both the sharp two-case (`G.IsRegular ∨ G.IsSemiRegularBipartite`) and literal
   three-case equality characterizations (`\label{thm311}`, `\label{eq32}`, `\label{prop312}`), as
   well as the all-pairs upper bound and equality characterization over all vertex pairs $(i, j)$.
3. An affirmative resolution of the open question posed in `\begin{prob}` (lines 791–794): a
   connected bipartite graph satisfies the bipartite scaling balance $d_i + l m_i = d_j + m_j / l$
   for some $l > 0$ if and only if it is semi-regular bipartite (and any such $l$ equals $1$).

## Main declarations (in `namespace Papers.arxiv_1507_07059.Graph`)

- `degree_add_neighborAvgDegree_const_iff`
- `min_signlessLapPairBound_le_signlessLapSpectralRadius`
- `signlessLapSpectralRadius_le_max_signlessLapPairBound`
- `signlessLapSpectralRadius_eq_max_signlessLapPairBound_iff`
- `signlessLapSpectralRadius_eq_min_signlessLapPairBound_iff`
- `isSemiRegularBipartite_iff_exists_bipartite_scale`
- `signlessLapSpectralRadius_eq_max_signlessLapPairBound_iff_three_cases`
- `signlessLapSpectralRadius_eq_min_signlessLapPairBound_iff_three_cases`
- `signlessLapSpectralRadius_le_max_all_signlessLapPairBound`
- `signlessLapSpectralRadius_eq_max_all_signlessLapPairBound_iff`

## Source correspondence

- `main.tex` (`arXiv:1507.07059v1`, Section 3, Subsection 3.2):
  - `\label{lem310}`: `degree_add_neighborAvgDegree_const_iff`.
  - `\label{thm311}` (`\label{eq32}`) & `\label{prop312}`:
    `min_signlessLapPairBound_le_signlessLapSpectralRadius`,
    `signlessLapSpectralRadius_le_max_signlessLapPairBound`,
    `signlessLapSpectralRadius_eq_max_signlessLapPairBound_iff`,
    `signlessLapSpectralRadius_eq_min_signlessLapPairBound_iff`,
    `signlessLapSpectralRadius_eq_max_signlessLapPairBound_iff_three_cases`,
    `signlessLapSpectralRadius_eq_min_signlessLapPairBound_iff_three_cases`,
    `signlessLapSpectralRadius_le_max_all_signlessLapPairBound`,
    `signlessLapSpectralRadius_eq_max_all_signlessLapPairBound_iff`.
  - Question (`\begin{prob}`, lines 791–794):
    `isSemiRegularBipartite_iff_exists_bipartite_scale`.

## Formalization notes

See `README.md#formalization-notes` for the collapse of $l > 0$ to $l = 1$ in condition (3) of
`\label{thm311}` (refuting strict $l > 1$ / $l < 1$).
-/

public section

namespace Papers.arxiv_1507_07059.Graph

open Matrix SimpleGraph
open scoped Matrix

private lemma adjMatrix_diag_zero {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] (i : V) :
    G.adjMatrix ℝ i i = 0 := by
  simp [adjMatrix_apply]

section SignlessLaplacianBounds

variable {V : Type*} [Fintype V] [Nontrivial V]

/-- **Das's degree-plus-average-neighbor-degree characterization**: in a finite connected simple
graph on a nontrivial vertex type, `d_i + m_i` is constant across all vertices if and only if `G`
is regular or semi-regular bipartite. -/
theorem degree_add_neighborAvgDegree_const_iff {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) :
    (∀ i j : V, (G.degree i : ℝ) + G.neighborAvgDegree i =
        (G.degree j : ℝ) + G.neighborAvgDegree j) ↔
      G.IsRegular ∨ G.IsSemiRegularBipartite := by
  have hdeg_pos : ∀ v : V, 0 < G.degree v := fun v ↦ by
    have hpos := rowSum_pos_of_isIrreducible hG.isIrreducible_adjMatrix v
    rw [rowSum_adjMatrix] at hpos
    exact Nat.cast_pos.mp hpos
  constructor
  · intro hconst
    obtain ⟨vMax, _, hvMax⟩ :=
      Finset.exists_max_image Finset.univ (fun v ↦ G.degree v) Finset.univ_nonempty
    obtain ⟨vMin, _, hvMin⟩ :=
      Finset.exists_min_image Finset.univ (fun v ↦ G.degree v) Finset.univ_nonempty
    set D : ℕ := G.degree vMax
    set d : ℕ := G.degree vMin
    have hm_bounds : ∀ v : V,
        (d : ℝ) ≤ G.neighborAvgDegree v ∧ G.neighborAvgDegree v ≤ (D : ℝ) := by
      intro v
      have hdv : 0 < (G.degree v : ℝ) := Nat.cast_pos.mpr (hdeg_pos v)
      rw [neighborAvgDegree_def]
      constructor
      · rw [le_div_iff₀ hdv, ← card_neighborFinset_eq_degree, mul_comm, ← nsmul_eq_mul,
          ← Finset.sum_const]
        exact Finset.sum_le_sum fun w _ ↦ Nat.cast_le (α := ℝ).mpr (hvMin w (Finset.mem_univ w))
      · rw [div_le_iff₀ hdv, ← card_neighborFinset_eq_degree, mul_comm, ← nsmul_eq_mul,
          ← Finset.sum_const]
        exact Finset.sum_le_sum fun w _ ↦ Nat.cast_le (α := ℝ).mpr (hvMax w (Finset.mem_univ w))
    have heq_ext := hconst vMax vMin
    have hm_vMax : G.neighborAvgDegree vMax = (d : ℝ) := by
      linarith [(hm_bounds vMax).1, (hm_bounds vMin).2]
    have hconst_val : ∀ v : V,
        (G.degree v : ℝ) + G.neighborAvgDegree v = (D : ℝ) + (d : ℝ) := fun v ↦ by
      rw [hconst v vMax, hm_vMax]
    have hnbr_D : ∀ u w : V, G.degree u = D → G.Adj u w → G.degree w = d := by
      intro u w huD huw
      have hmu : G.neighborAvgDegree u = (d : ℝ) := by
        have := hconst_val u; rw [huD] at this; linarith
      have hsum : ∑ x ∈ G.neighborFinset u, (d : ℝ) =
          ∑ x ∈ G.neighborFinset u, (G.degree x : ℝ) := by
        rw [Finset.sum_const, card_neighborFinset_eq_degree, nsmul_eq_mul,
          ← degree_mul_neighborAvgDegree, hmu]
      have hle : ∀ x ∈ G.neighborFinset u, (d : ℝ) ≤ (G.degree x : ℝ) := fun x _ ↦
        Nat.cast_le.mpr (hvMin x (Finset.mem_univ x))
      have hw_eq := (Finset.sum_eq_sum_iff_of_le hle).mp hsum w ((mem_neighborFinset G u w).mpr huw)
      exact Nat.cast_inj.mp hw_eq.symm
    have hnbr_d : ∀ u w : V, G.degree u = d → G.Adj u w → G.degree w = D := by
      intro u w hud huw
      have hmu : G.neighborAvgDegree u = (D : ℝ) := by
        have := hconst_val u; rw [hud] at this; linarith
      have hsum : ∑ x ∈ G.neighborFinset u, (G.degree x : ℝ) =
          ∑ x ∈ G.neighborFinset u, (D : ℝ) := by
        rw [Finset.sum_const, card_neighborFinset_eq_degree, nsmul_eq_mul,
          ← degree_mul_neighborAvgDegree, hmu]
      have hle : ∀ x ∈ G.neighborFinset u, (G.degree x : ℝ) ≤ (D : ℝ) := fun x _ ↦
        Nat.cast_le.mpr (hvMax x (Finset.mem_univ x))
      have hw_eq := (Finset.sum_eq_sum_iff_of_le hle).mp hsum w ((mem_neighborFinset G u w).mpr huw)
      exact Nat.cast_inj.mp hw_eq
    have hwalk_deg_gen : ∀ {v u : V} (w : G.Walk v u),
        u = vMax → (Even w.length → G.degree v = D) ∧ (Odd w.length → G.degree v = d) := by
      intro v u w
      induction w with
      | nil => intro hu; subst hu; exact ⟨fun _ ↦ rfl, fun h ↦ by simp at h⟩
      | @cons a b _ hab w' ih =>
        intro hu
        have ih' := ih hu
        constructor
        · intro heven
          have hodd : Odd w'.length := by
            rcases heven with ⟨k, hk⟩
            rw [Walk.length_cons] at hk
            rcases k with _ | k
            · omega
            · exact ⟨k, by omega⟩
          exact hnbr_d b a (ih'.2 hodd) hab.symm
        · intro hodd
          have heven : Even w'.length := by
            rcases hodd with ⟨k, hk⟩
            rw [Walk.length_cons] at hk
            exact ⟨k, by omega⟩
          exact hnbr_D b a (ih'.1 heven) hab.symm
    have hwalk_deg : ∀ {v : V} (w : G.Walk v vMax),
        (Even w.length → G.degree v = D) ∧ (Odd w.length → G.degree v = d) :=
      fun w ↦ hwalk_deg_gen w rfl
    by_cases hDd : D = d
    · left
      refine ⟨D, fun v ↦ ?_⟩
      obtain ⟨w⟩ := hG v vMax
      rcases Nat.even_or_odd w.length with heven | hodd
      · exact (hwalk_deg w).1 heven
      · exact ((hwalk_deg w).2 hodd).trans hDd.symm
    · right
      set U : Set V := {v | G.degree v = D}
      set W : Set V := {v | G.degree v = d}
      have hU_ne : U.Nonempty := ⟨vMax, rfl⟩
      have hW_ne : W.Nonempty := ⟨vMin, rfl⟩
      have hdisj : Disjoint U W := Set.disjoint_left.mpr fun v hvU hvW ↦
        hDd (hvU.symm.trans hvW)
      have hunion : U ∪ W = Set.univ := by
        ext v
        simp only [Set.mem_union, Set.mem_univ, iff_true]
        obtain ⟨w⟩ := hG v vMax
        rcases Nat.even_or_odd w.length with heven | hodd
        · exact Or.inl ((hwalk_deg w).1 heven)
        · exact Or.inr ((hwalk_deg w).2 hodd)
      have hadj : ∀ u v, G.Adj u v → (u ∈ U ∧ v ∈ W) ∨ (u ∈ W ∧ v ∈ U) := by
        intro u v huv
        rcases (hunion.symm ▸ Set.mem_univ u : u ∈ U ∪ W) with huU | huW
        · exact Or.inl ⟨huU, hnbr_D u v huU huv⟩
        · exact Or.inr ⟨huW, hnbr_d u v huW huv⟩
      rw [isSemiRegularBipartite_iff]
      exact ⟨U, W, D, d, (isSemiRegularBipartiteWith_iff G U W D d).mpr
        ⟨hU_ne, hW_ne, hdisj, hunion, hadj, fun _ h ↦ h, fun _ h ↦ h⟩⟩
  · intro h
    rcases h with ⟨k, hreg⟩ | hsr
    · intro i j
      rw [hreg.degree_eq i, hreg.degree_eq j, neighborAvgDegree_eq_of_isRegularOfDegree hreg i,
        neighborAvgDegree_eq_of_isRegularOfDegree hreg j]
    · obtain ⟨U, W, d₁, d₂, hsrw⟩ := (isSemiRegularBipartite_iff G).mp hsr
      obtain ⟨_, _, hdisj, hunion, hadj, hdegU, hdegW⟩ :=
        (isSemiRegularBipartiteWith_iff G U W d₁ d₂).mp hsrw
      have hval : ∀ v : V, (G.degree v : ℝ) + G.neighborAvgDegree v = (d₁ : ℝ) + (d₂ : ℝ) := by
        intro v
        rcases (hunion.symm ▸ Set.mem_univ v : v ∈ U ∪ W) with hvU | hvW
        · have hm : G.neighborAvgDegree v = (d₂ : ℝ) := by
            rw [neighborAvgDegree_def]
            have hsum :
                ∑ w ∈ G.neighborFinset v, (G.degree w : ℝ) = (G.degree v : ℝ) * (d₂ : ℝ) := by
              have h1 : ∀ w ∈ G.neighborFinset v, (G.degree w : ℝ) = (d₂ : ℝ) := fun w hw ↦ by
                have hvw := (mem_neighborFinset G v w).mp hw
                rcases hadj v w hvw with ⟨_, hwW⟩ | ⟨hvW', _⟩
                · exact congrArg Nat.cast (hdegW w hwW)
                · exact absurd hvU (Set.disjoint_left.mp hdisj.symm hvW')
              rw [Finset.sum_congr rfl h1, Finset.sum_const, card_neighborFinset_eq_degree,
                nsmul_eq_mul]
            rw [hsum, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (hdeg_pos v).ne')]
          rw [hdegU v hvU, hm]
        · have hm : G.neighborAvgDegree v = (d₁ : ℝ) := by
            rw [neighborAvgDegree_def]
            have hsum :
                ∑ w ∈ G.neighborFinset v, (G.degree w : ℝ) = (G.degree v : ℝ) * (d₁ : ℝ) := by
              have h1 : ∀ w ∈ G.neighborFinset v, (G.degree w : ℝ) = (d₁ : ℝ) := fun w hw ↦ by
                have hvw := (mem_neighborFinset G v w).mp hw
                rcases hadj v w hvw with ⟨hvU', _⟩ | ⟨_, hwU⟩
                · exact absurd hvU' (Set.disjoint_left.mp hdisj.symm hvW)
                · exact congrArg Nat.cast (hdegU w hwU)
              rw [Finset.sum_congr rfl h1, Finset.sum_const, card_neighborFinset_eq_degree,
                nsmul_eq_mul]
            rw [hsum, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (hdeg_pos v).ne')]
          rw [hdegW v hvW, hm, add_comm]
      intro i j
      rw [hval i, hval j]

/-- Lower pairwise bound on the signless Laplacian spectral radius:
`min_{i ~ j} g(i, j) ≤ q(G)`. -/
theorem min_signlessLapPairBound_le_signlessLapSpectralRadius {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) :
    (adjPairs G).inf' (adjPairs_nonempty hG) (fun p ↦ signlessLapPairBound G p.1 p.2) ≤
      G.signlessLapSpectralRadius := by
  classical
  have h := min_rowSumShiftPairBound_le_realSpectralRadius hG.isIrreducible_adjMatrix
    (adjMatrix_diag_zero G)
  rw [adjMatrix_add_diagonal_rowSum, ← signlessLapSpectralRadius_def] at h
  refine le_trans ?_ h
  rw [Finset.le_inf'_iff]
  intro p hp
  rw [adjMatrix_diagShiftPairBound_deg hG p.1 p.2]
  exact Finset.inf'_le (f := fun e : V × V ↦ signlessLapPairBound G e.1 e.2)
    (by rwa [← adjMatrix_nonzeroEntryPairs])

/-- Upper pairwise bound on the signless Laplacian spectral radius:
`q(G) ≤ max_{i ~ j} g(i, j)`. -/
theorem signlessLapSpectralRadius_le_max_signlessLapPairBound {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) :
    G.signlessLapSpectralRadius ≤
      (adjPairs G).sup' (adjPairs_nonempty hG) (fun p ↦ signlessLapPairBound G p.1 p.2) := by
  classical
  have h := realSpectralRadius_le_max_rowSumShiftPairBound hG.isIrreducible_adjMatrix
    (adjMatrix_diag_zero G)
  rw [adjMatrix_add_diagonal_rowSum, ← signlessLapSpectralRadius_def] at h
  refine h.trans ?_
  rw [Finset.sup'_le_iff]
  intro p hp
  rw [adjMatrix_diagShiftPairBound_deg hG p.1 p.2]
  exact Finset.le_sup' (f := fun e : V × V ↦ signlessLapPairBound G e.1 e.2)
    (by rwa [← adjMatrix_nonzeroEntryPairs])

/-- Equality characterization for the upper pairwise signless Laplacian bound:
`q(G) = max_{i ~ j} g(i, j)` if and only if `G` is regular or semi-regular bipartite. -/
theorem signlessLapSpectralRadius_eq_max_signlessLapPairBound_iff {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) :
    G.signlessLapSpectralRadius =
        (adjPairs G).sup' (adjPairs_nonempty hG) (fun p ↦ signlessLapPairBound G p.1 p.2) ↔
      G.IsRegular ∨ G.IsSemiRegularBipartite := by
  classical
  have h := realSpectralRadius_eq_max_rowSumShiftPairBound_iff hG.isIrreducible_adjMatrix
    (adjMatrix_diag_zero G)
  rw [adjMatrix_add_diagonal_rowSum, ← signlessLapSpectralRadius_def] at h
  simp_rw [secondRowSum_div_rowSum_adjMatrix hG, rowSum_adjMatrix] at h
  rw [degree_add_neighborAvgDegree_const_iff hG] at h
  have hsup :
      (nonzeroEntryPairs (G.adjMatrix ℝ)).sup'
          (nonzeroEntryPairs_nonempty_of_isIrreducible hG.isIrreducible_adjMatrix)
          (fun p ↦ diagShiftPairBound (G.adjMatrix ℝ) (G.adjMatrix ℝ).rowSum p.1 p.2) =
        (adjPairs G).sup' (adjPairs_nonempty hG) (fun p ↦ signlessLapPairBound G p.1 p.2) := by
    refine le_antisymm ?_ ?_
    · rw [Finset.sup'_le_iff]
      intro p hp
      rw [adjMatrix_diagShiftPairBound_deg hG p.1 p.2]
      exact Finset.le_sup' (f := fun e : V × V ↦ signlessLapPairBound G e.1 e.2)
        (by rwa [← adjMatrix_nonzeroEntryPairs])
    · rw [Finset.sup'_le_iff]
      intro p hp
      rw [← adjMatrix_diagShiftPairBound_deg hG p.1 p.2]
      exact Finset.le_sup'
        (f := fun e : V × V ↦ diagShiftPairBound (G.adjMatrix ℝ) (G.adjMatrix ℝ).rowSum e.1 e.2)
        (by rwa [adjMatrix_nonzeroEntryPairs])
  rwa [← hsup]

/-- Equality characterization for the lower pairwise signless Laplacian bound:
`q(G) = min_{i ~ j} g(i, j)` if and only if `G` is regular or semi-regular bipartite. -/
theorem signlessLapSpectralRadius_eq_min_signlessLapPairBound_iff {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) :
    G.signlessLapSpectralRadius =
        (adjPairs G).inf' (adjPairs_nonempty hG) (fun p ↦ signlessLapPairBound G p.1 p.2) ↔
      G.IsRegular ∨ G.IsSemiRegularBipartite := by
  classical
  have h := realSpectralRadius_eq_min_rowSumShiftPairBound_iff hG.isIrreducible_adjMatrix
    (adjMatrix_diag_zero G)
  rw [adjMatrix_add_diagonal_rowSum, ← signlessLapSpectralRadius_def] at h
  simp_rw [secondRowSum_div_rowSum_adjMatrix hG, rowSum_adjMatrix] at h
  rw [degree_add_neighborAvgDegree_const_iff hG] at h
  have hinf :
      (nonzeroEntryPairs (G.adjMatrix ℝ)).inf'
          (nonzeroEntryPairs_nonempty_of_isIrreducible hG.isIrreducible_adjMatrix)
          (fun p ↦ diagShiftPairBound (G.adjMatrix ℝ) (G.adjMatrix ℝ).rowSum p.1 p.2) =
        (adjPairs G).inf' (adjPairs_nonempty hG) (fun p ↦ signlessLapPairBound G p.1 p.2) := by
    refine le_antisymm ?_ ?_
    · rw [Finset.le_inf'_iff]
      intro p hp
      rw [← adjMatrix_diagShiftPairBound_deg hG p.1 p.2]
      exact Finset.inf'_le
        (f := fun e : V × V ↦ diagShiftPairBound (G.adjMatrix ℝ) (G.adjMatrix ℝ).rowSum e.1 e.2)
        (by rwa [adjMatrix_nonzeroEntryPairs])
    · rw [Finset.le_inf'_iff]
      intro p hp
      rw [adjMatrix_diagShiftPairBound_deg hG p.1 p.2]
      exact Finset.inf'_le (f := fun e : V × V ↦ signlessLapPairBound G e.1 e.2)
        (by rwa [← adjMatrix_nonzeroEntryPairs])
  rwa [← hinf]

/-- Equivalence between semi-regular bipartiteness and existence of a bipartite scaling balance:
a finite connected simple graph `G` on a nontrivial vertex type is semi-regular bipartite if and
only if for some nonempty bipartition `(U, W)` of `G` there exist `l > 0` and `m` such that
`d_i + l * m_i = m` on `U` and `d_j + m_j / l = m` on `W` (and any such `l` equals `1`). -/
theorem isSemiRegularBipartite_iff_exists_bipartite_scale {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) :
    G.IsSemiRegularBipartite ↔
      ∃ U W : Set V, ∃ l : ℝ, 0 < l ∧
        U.Nonempty ∧ W.Nonempty ∧ Disjoint U W ∧ U ∪ W = Set.univ ∧
        (∀ u v, G.Adj u v → (u ∈ U ∧ v ∈ W) ∨ (u ∈ W ∧ v ∈ U)) ∧
        ∃ m : ℝ, (∀ u ∈ U, (G.degree u : ℝ) + l * G.neighborAvgDegree u = m) ∧
          (∀ w ∈ W, (G.degree w : ℝ) + G.neighborAvgDegree w / l = m) := by
  constructor
  · intro hsr
    obtain ⟨U, W, d₁, d₂, hsrw⟩ := (isSemiRegularBipartite_iff G).mp hsr
    obtain ⟨hU_ne, hW_ne, hdisj, hunion, hadj, _, _⟩ :=
      (isSemiRegularBipartiteWith_iff G U W d₁ d₂).mp hsrw
    have hconst : ∀ i j : V, (G.degree i : ℝ) + G.neighborAvgDegree i =
        (G.degree j : ℝ) + G.neighborAvgDegree j :=
      (degree_add_neighborAvgDegree_const_iff hG).mpr (Or.inr hsr)
    obtain ⟨u₀, hu₀⟩ := hU_ne
    refine ⟨U, W, 1, one_pos, ⟨u₀, hu₀⟩, hW_ne, hdisj, hunion, hadj,
      (G.degree u₀ : ℝ) + G.neighborAvgDegree u₀, fun u _ ↦ ?_, fun w _ ↦ ?_⟩
    · simpa using hconst u u₀
    · simpa using hconst w u₀
  · rintro ⟨U, W, l, hl, hU_ne, hW_ne, hdisj, hunion, hadj, m, hU, hW⟩
    have hbal : HasBipartiteDiagBalance (G.adjMatrix ℝ) (G.adjMatrix ℝ).rowSum U W l := by
      refine ⟨⟨hU_ne, hW_ne, hdisj, hunion, fun i j hij ↦ ?_⟩, hl, m, fun i hi ↦ ?_,
        fun j hj ↦ ?_⟩
      · apply hadj
        by_contra hnot
        exact hij (by simp [adjMatrix_apply, hnot])
      · rw [mul_div_assoc, secondRowSum_div_rowSum_adjMatrix hG i, rowSum_adjMatrix]
        exact hU i hi
      · have hr : secondRowSum (G.adjMatrix ℝ) j / (l * (G.adjMatrix ℝ).rowSum j) =
            G.neighborAvgDegree j / l := by
          rw [← secondRowSum_div_rowSum_adjMatrix hG j]; ring
        rw [hr, rowSum_adjMatrix]
        exact hW j hj
    have hl1 : l = 1 :=
      eq_one_of_hasBipartiteDiagBalance_rowSum hG.isIrreducible_adjMatrix hbal
    subst hl1
    have hconst : ∀ i j : V, (G.degree i : ℝ) + G.neighborAvgDegree i =
        (G.degree j : ℝ) + G.neighborAvgDegree j := by
      have hall : ∀ v : V, (G.degree v : ℝ) + G.neighborAvgDegree v = m := fun v ↦ by
        rcases (hunion.symm ▸ Set.mem_univ v : v ∈ U ∪ W) with hvU | hvW
        · simpa using hU v hvU
        · simpa using hW v hvW
      intro i j
      rw [hall i, hall j]
    rcases (degree_add_neighborAvgDegree_const_iff hG).mp hconst with ⟨k, hreg⟩ | hsr
    · rw [isSemiRegularBipartite_iff]
      exact ⟨U, W, k, k, (isSemiRegularBipartiteWith_iff G U W k k).mpr
        ⟨hU_ne, hW_ne, hdisj, hunion, hadj, fun u _ ↦ hreg.degree_eq u,
          fun w _ ↦ hreg.degree_eq w⟩⟩
    · exact hsr

/-- Three-case disjunctive equality characterization `(1) ∨ (2) ∨ (3)` for the upper pairwise
signless Laplacian bound: equality holds if and only if `G` is regular, semi-regular bipartite, or
bipartite with a positive scaling parameter `l > 0` balancing `d + l m` and `d + m / l`. -/
theorem signlessLapSpectralRadius_eq_max_signlessLapPairBound_iff_three_cases
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) :
    G.signlessLapSpectralRadius =
        (adjPairs G).sup' (adjPairs_nonempty hG) (fun p ↦ signlessLapPairBound G p.1 p.2) ↔
      G.IsRegular ∨ G.IsSemiRegularBipartite ∨
        ∃ U W : Set V, ∃ l : ℝ, 0 < l ∧
          U.Nonempty ∧ W.Nonempty ∧ Disjoint U W ∧ U ∪ W = Set.univ ∧
          (∀ u v, G.Adj u v → (u ∈ U ∧ v ∈ W) ∨ (u ∈ W ∧ v ∈ U)) ∧
          ∃ m : ℝ, (∀ u ∈ U, (G.degree u : ℝ) + l * G.neighborAvgDegree u = m) ∧
            (∀ w ∈ W, (G.degree w : ℝ) + G.neighborAvgDegree w / l = m) := by
  rw [signlessLapSpectralRadius_eq_max_signlessLapPairBound_iff hG,
    ← isSemiRegularBipartite_iff_exists_bipartite_scale hG, or_self]

/-- Three-case disjunctive equality characterization `(1) ∨ (2) ∨ (3)` for the lower pairwise
signless Laplacian bound: equality holds if and only if `G` is regular, semi-regular bipartite, or
bipartite with a positive scaling parameter `l > 0` balancing `d + l m` and `d + m / l`. -/
theorem signlessLapSpectralRadius_eq_min_signlessLapPairBound_iff_three_cases
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) :
    G.signlessLapSpectralRadius =
        (adjPairs G).inf' (adjPairs_nonempty hG) (fun p ↦ signlessLapPairBound G p.1 p.2) ↔
      G.IsRegular ∨ G.IsSemiRegularBipartite ∨
        ∃ U W : Set V, ∃ l : ℝ, 0 < l ∧
          U.Nonempty ∧ W.Nonempty ∧ Disjoint U W ∧ U ∪ W = Set.univ ∧
          (∀ u v, G.Adj u v → (u ∈ U ∧ v ∈ W) ∨ (u ∈ W ∧ v ∈ U)) ∧
          ∃ m : ℝ, (∀ u ∈ U, (G.degree u : ℝ) + l * G.neighborAvgDegree u = m) ∧
            (∀ w ∈ W, (G.degree w : ℝ) + G.neighborAvgDegree w / l = m) := by
  rw [signlessLapSpectralRadius_eq_min_signlessLapPairBound_iff hG,
    ← isSemiRegularBipartite_iff_exists_bipartite_scale hG, or_self]

/-- All-pairs upper bound on the signless Laplacian spectral radius:
`q(G) ≤ max_{i, j} g(i, j)`. -/
theorem signlessLapSpectralRadius_le_max_all_signlessLapPairBound {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) :
    G.signlessLapSpectralRadius ≤
      (Finset.univ : Finset (V × V)).sup' Finset.univ_nonempty
        (fun p ↦ signlessLapPairBound G p.1 p.2) := by
  classical
  have h := realSpectralRadius_le_max_all_rowSumShiftPairBound
    hG.isIrreducible_adjMatrix (adjMatrix_diag_zero G)
  rw [adjMatrix_add_diagonal_rowSum, ← signlessLapSpectralRadius_def] at h
  simpa only [adjMatrix_diagShiftPairBound_deg hG] using h

/-- Equality characterization for the all-pairs upper bound on the signless Laplacian spectral
radius: `q(G) = max_{i, j} g(i, j)` if and only if `G` is regular or semi-regular bipartite. -/
theorem signlessLapSpectralRadius_eq_max_all_signlessLapPairBound_iff {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) :
    G.signlessLapSpectralRadius =
        (Finset.univ : Finset (V × V)).sup' Finset.univ_nonempty
          (fun p ↦ signlessLapPairBound G p.1 p.2) ↔
      G.IsRegular ∨ G.IsSemiRegularBipartite := by
  classical
  have h := realSpectralRadius_eq_max_all_rowSumShiftPairBound_iff
    hG.isIrreducible_adjMatrix (adjMatrix_diag_zero G)
  rw [adjMatrix_add_diagonal_rowSum, ← signlessLapSpectralRadius_def] at h
  simp only [adjMatrix_diagShiftPairBound_deg hG] at h
  simp_rw [secondRowSum_div_rowSum_adjMatrix hG, rowSum_adjMatrix] at h
  rwa [degree_add_neighborAvgDegree_const_iff hG] at h

end SignlessLaplacianBounds

end Papers.arxiv_1507_07059.Graph
