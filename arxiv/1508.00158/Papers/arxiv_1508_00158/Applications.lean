module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Petros A. Petrosyan and Hayk H. Tepanyan,
"Interval edge-colorings of composition of graphs",
arXiv:1508.00158v1, https://arxiv.org/abs/1508.00158v1.
Original paper copyright (c) 2015 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_1508_00158.Composition
public import Papers.arxiv_1508_00158.Trees
import PaperLib.Combinatorics.IntervalEdgeColoring.CompleteEven

/-!
# Applications of Composition Interval Edge-Coloring Theorems

Formalization of Section 4 of Petrosyan and Tepanyan, *"Interval edge-colorings of composition of
graphs"* (`arXiv:1508.00158v1`), establishing interval colorability and extremal span bounds for
lexicographic products `G.lexProd H` (`G[H]`) whenever `G` is interval colorable and the second
factor `H` is a complete bipartite graph (Theorem 8), a complete graph of even order (Theorem 10),
an even cycle (Theorem 11), or an arbitrary finite tree (Corollary 13).

## Main declarations

- `Papers.arxiv_1508_00158.lexProd_completeBipartiteGraph_intervalColorable_and_bounds`,
  `Papers.arxiv_1508_00158.lexProd_completeBipartiteGraph_fin_intervalColorable_and_bounds`:
  Theorem 8 — for any finite interval-colorable graph `G` and nonempty finite parts `U₁, U₂`
  (`|U₁| = m`, `|U₂| = n`), `G.lexProd (completeBipartiteGraph U₁ U₂)` is interval colorable with
  `w(G[K_{m,n}]) ≤ (w(G) + 1)(m + n) - 1` and `(W(G) + 1)(m + n) - 1 ≤ W(G[K_{m,n}])`.
- `Papers.arxiv_1508_00158.lexProd_completeGraph_even_intervalColorable_and_bounds`,
  `Papers.arxiv_1508_00158.lexProd_completeGraph_fin_even_intervalColorable_and_bounds`:
  Theorem 10 — for any finite interval-colorable graph `G` and `2n`-vertex complete graph
  `completeGraph W` (`0 < n`), `G.lexProd (completeGraph W)` is interval colorable with
  `w(G[K_{2n}]) ≤ (2 w(G) + 2) n - 1` and `(2 W(G) + 3) n - 2 ≤ W(G[K_{2n}])`.
- `Papers.arxiv_1508_00158.exists_isNormalizedIntervalEdgeColoring_cycleGraph_even`,
  `Papers.arxiv_1508_00158.isIntervalColorable_cycleGraph_even`,
  `Papers.arxiv_1508_00158.lexProd_cycleGraph_even_intervalColorable_and_bounds`:
  Theorem 11 — for every `n ≥ 2`, the even cycle `cycleGraph (2 * n)` admits a `1`-normalized
  interval `(n + 1)`-coloring with continuous upper spectral edge `(2, 2, …, n + 1, n + 1)`, and
  `G.lexProd (cycleGraph (2 * n))` is interval colorable with
  `w(G[C_{2n}]) ≤ 2 (w(G) n + 1)` and `(2 W(G) + 1) n + 1 ≤ W(G[C_{2n}])`.
- `Papers.arxiv_1508_00158.IsIntervalColorable.lexProd_of_isTree`:
  Corollary 13 — for any finite interval-colorable graph `G` and any finite tree `T` (including the
  single-vertex tree `K₁`), `G.lexProd T` is interval colorable.
- `Papers.arxiv_1508_00158.isIntervalColorable_figOneGraph`,
  `Papers.arxiv_1508_00158.figOneGraph_lexProd_applications_witness`:
  concrete non-vacuity instantiation on the irregular `5`-vertex graph `figOneGraph` across
  `K_{2,3}`, `K₄`, `C₄`, `K_{1,3}`, and `K₁`.

## Source correspondence

Corresponds to `Article.tex` (`arXiv:1508.00158v1`), Section 4:
- Theorem 8 (`Article.tex:609–634`):
  `Papers.arxiv_1508_00158.lexProd_completeBipartiteGraph_intervalColorable_and_bounds`,
  `Papers.arxiv_1508_00158.lexProd_completeBipartiteGraph_fin_intervalColorable_and_bounds`.
- Theorem 9 (`Article.tex:640–647`): imported from
  `SimpleGraph.exists_twinEquiv_isNormalizedIntervalEdgeColoring_completeGraph_even` and
  `SimpleGraph.exists_isIntervalEdgeColoring_completeGraph_even`.
- Theorem 10 (`Article.tex:652–676`):
  `Papers.arxiv_1508_00158.lexProd_completeGraph_even_intervalColorable_and_bounds`,
  `Papers.arxiv_1508_00158.lexProd_completeGraph_fin_even_intervalColorable_and_bounds`.
- Theorem 11 (`Article.tex:680–705`, even cycles):
  `Papers.arxiv_1508_00158.exists_isNormalizedIntervalEdgeColoring_cycleGraph_even`,
  `Papers.arxiv_1508_00158.isIntervalColorable_cycleGraph_even`,
  `Papers.arxiv_1508_00158.lexProd_cycleGraph_even_intervalColorable_and_bounds`.
- Corollary 13 (`Article.tex:793–796`):
  `Papers.arxiv_1508_00158.IsIntervalColorable.lexProd_of_isTree`.

## Formalization notes

For Corollary 13, even for the single-vertex tree `K₁` (where `K₁` itself has empty edge set and is
not interval colorable), `G[K₁] ≃ G` remains interval colorable whenever `G` is interval colorable,
so `Papers.arxiv_1508_00158.IsIntervalColorable.lexProd_of_isTree` holds unconditionally for all
finite trees without requiring `[Nontrivial W]`.
-/

public section

namespace Papers.arxiv_1508_00158

open SimpleGraph

/-! ### Shared spectral-continuity helper -/

section SpectralHelper

private lemma isContinuousSeq_upperSpectralEdge_of_range_Icc {X : Type*} [Fintype X]
    [Nonempty X] {H : SimpleGraph X} {α : H.EdgeLabeling ℕ} {a b : ℕ}
    (hrange : Set.range α.maxIncidentColor = Set.Icc a b) :
    (α.upperSpectralEdge Finset.univ).IsContinuousSeq := by
  set L := α.upperSpectralEdge Finset.univ
  have hlen : 0 < L.length := by
    rw [EdgeLabeling.length_upperSpectralEdge, Finset.card_univ]
    exact Fintype.card_pos
  have hne : L ≠ [] := List.ne_nil_of_length_pos hlen
  refine List.isContinuousSeq_iff.mpr ⟨hne, α.pairwise_le_upperSpectralEdge Finset.univ, ?_⟩
  intro z hz_min hz_max
  obtain ⟨x_min, _, hx_min⟩ := EdgeLabeling.mem_upperSpectralEdge_iff.mp (List.seqMin_mem hne)
  obtain ⟨x_max, _, hx_max⟩ := EdgeLabeling.mem_upperSpectralEdge_iff.mp (List.seqMax_mem hne)
  have hmin_mem : L.seqMin ∈ Set.Icc a b := hrange ▸ ⟨x_min, hx_min⟩
  have hmax_mem : L.seqMax ∈ Set.Icc a b := hrange ▸ ⟨x_max, hx_max⟩
  have hz_mem : z ∈ Set.range α.maxIncidentColor := by
    rw [hrange, Set.mem_Icc]
    exact ⟨hmin_mem.1.trans hz_min, hz_max.trans hmax_mem.2⟩
  obtain ⟨x, hx⟩ := hz_mem
  exact EdgeLabeling.mem_upperSpectralEdge_iff.mpr ⟨x, Finset.mem_univ x, hx⟩

private lemma maxIncidentColor_eq_of_incidentColorSet_Icc {X : Type*} {H : SimpleGraph X}
    {C : H.EdgeLabeling ℕ} {x : X} {a b : ℕ} (hle : a ≤ b)
    (hinc : C.incidentColorSet x = Set.Icc a b) : C.maxIncidentColor x = b := by
  rw [EdgeLabeling.maxIncidentColor_def, hinc]
  exact le_antisymm (csSup_le ⟨b, hle, le_rfl⟩ fun _ hy ↦ hy.2)
    (le_csSup (Set.finite_Icc a b).bddAbove ⟨hle, le_rfl⟩)

end SpectralHelper

/-! ### Composition with complete bipartite graphs -/

section CompleteBipartiteApplication

/-- **Composition with complete bipartite graphs.** For any finite interval-colorable graph `G` and
nonempty finite vertex types `U₁, U₂`, the lexicographic product
`G.lexProd (completeBipartiteGraph U₁ U₂)` is interval colorable with
`w(G[K_{m,n}]) ≤ (w(G) + 1)(m + n) - 1` and `(W(G) + 1)(m + n) - 1 ≤ W(G[K_{m,n}])`, where
`m = Fintype.card U₁` and `n = Fintype.card U₂`. -/
theorem lexProd_completeBipartiteGraph_intervalColorable_and_bounds
    {V U₁ U₂ : Type*} [Finite V] [Fintype U₁] [Fintype U₂]
    [Nonempty U₁] [Nonempty U₂] {G : SimpleGraph V}
    (hG : G.IsIntervalColorable) :
    (G.lexProd (completeBipartiteGraph U₁ U₂)).IsIntervalColorable ∧
      (G.lexProd (completeBipartiteGraph U₁ U₂)).minIntervalColors ≤
        (G.minIntervalColors + 1) * (Fintype.card U₁ + Fintype.card U₂) - 1 ∧
      (G.maxIntervalColors + 1) * (Fintype.card U₁ + Fintype.card U₂) - 1 ≤
        (G.lexProd (completeBipartiteGraph U₁ U₂)).maxIntervalColors := by
  have hm : 0 < Fintype.card U₁ := Fintype.card_pos
  have hn : 0 < Fintype.card U₂ := Fintype.card_pos
  have htH : 0 < Fintype.card U₁ + Fintype.card U₂ - 1 := by omega
  have hres := lexProd_intervalColorable_and_bounds_of_isNormalized hG htH
    (isNormalizedIntervalEdgeColoring_completeBipartiteMaxColoring (U := U₁) (V := U₂))
    (isContinuousSeq_upperSpectralEdge_completeBipartiteMaxColoring (U := U₁) (V := U₂))
  rw [seqMax_upperSpectralEdge_completeBipartiteMaxColoring, Fintype.card_sum] at hres
  obtain ⟨hcol, hw_le, hW_ge⟩ := hres
  set s := Fintype.card U₁ + Fintype.card U₂
  have hs_min : G.minIntervalColors * s + (s - 1) = (G.minIntervalColors + 1) * s - 1 := by
    rw [add_one_mul]
    omega
  have hs_max : G.maxIntervalColors * s + (s - 1) = (G.maxIntervalColors + 1) * s - 1 := by
    rw [add_one_mul]
    omega
  exact ⟨hcol, hw_le.trans_eq hs_min, hs_max.symm.le.trans hW_ge⟩

/-- Specialization of `lexProd_completeBipartiteGraph_intervalColorable_and_bounds` to
`completeBipartiteGraph (Fin m) (Fin n)` (`0 < m`, `0 < n`). -/
theorem lexProd_completeBipartiteGraph_fin_intervalColorable_and_bounds
    {V : Type*} [Finite V] {G : SimpleGraph V} (hG : G.IsIntervalColorable)
    {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    (G.lexProd (completeBipartiteGraph (Fin m) (Fin n))).IsIntervalColorable ∧
      (G.lexProd (completeBipartiteGraph (Fin m) (Fin n))).minIntervalColors ≤
        (G.minIntervalColors + 1) * (m + n) - 1 ∧
      (G.maxIntervalColors + 1) * (m + n) - 1 ≤
        (G.lexProd (completeBipartiteGraph (Fin m) (Fin n))).maxIntervalColors := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  simpa using lexProd_completeBipartiteGraph_intervalColorable_and_bounds
    (U₁ := Fin m) (U₂ := Fin n) hG

end CompleteBipartiteApplication

/-! ### Composition with complete graphs of even order -/

section CompleteEvenApplication

/-- **Composition with even complete graphs.** For any finite interval-colorable graph `G` and
`2 * n`-vertex complete graph `completeGraph W` (`0 < n`), `G.lexProd (completeGraph W)` is
interval colorable with `w(G[K_{2n}]) ≤ (2 * w(G) + 2) * n - 1` and
`(2 * W(G) + 3) * n - 2 ≤ W(G[K_{2n}])`. -/
theorem lexProd_completeGraph_even_intervalColorable_and_bounds
    {V W : Type*} [Finite V] [Fintype W] {G : SimpleGraph V}
    (hG : G.IsIntervalColorable) {n : ℕ} (hn : 0 < n)
    (hW : Fintype.card W = 2 * n) :
    (G.lexProd (completeGraph W)).IsIntervalColorable ∧
      (G.lexProd (completeGraph W)).minIntervalColors ≤
        (2 * G.minIntervalColors + 2) * n - 1 ∧
      (2 * G.maxIntervalColors + 3) * n - 2 ≤
        (G.lexProd (completeGraph W)).maxIntervalColors := by
  classical
  have hcol_W : (completeGraph W).IsIntervalColorable :=
    isIntervalColorable_completeGraph_even hn hW
  have : Nonempty W := hcol_W.nontrivial.to_nonempty
  have hreg : (completeGraph W).IsRegularOfDegree (2 * n - 1) := by
    have hcard : Fintype.card W - 1 = 2 * n - 1 := by omega
    simpa [hcard] using (IsRegularOfDegree.top : (⊤ : SimpleGraph W).IsRegularOfDegree _)
  obtain ⟨hcol_lex, hw_le, _⟩ := lexProd_regular_intervalColorable_and_bounds hG hcol_W hreg
  obtain ⟨α, e, hα, he⟩ :=
    exists_twinEquiv_isNormalizedIntervalEdgeColoring_completeGraph_even hn hW
  have hrange_max : Set.range α.maxIncidentColor = Set.Icc (2 * n - 1) (3 * n - 2) := by
    ext c
    simp only [Set.mem_Icc]
    constructor
    · rintro ⟨w, rfl⟩
      have hw : w = e (e.symm w) := (e.apply_symm_apply w).symm
      rw [hw, (he (e.symm w).1 (e.symm w).2).2.2]
      have hi := (e.symm w).1.isLt
      omega
    · rintro ⟨hc1, hc2⟩
      let idx : Fin n := ⟨c - (2 * n - 1), by omega⟩
      refine ⟨e (idx, false), ?_⟩
      rw [(he idx false).2.2]
      dsimp only [idx]
      omega
  have hcont : (α.upperSpectralEdge Finset.univ).IsContinuousSeq :=
    isContinuousSeq_upperSpectralEdge_of_range_Icc hrange_max
  have htH : 0 < 3 * n - 2 := by omega
  obtain ⟨_, _, hW_ge⟩ := lexProd_intervalColorable_and_bounds_of_isNormalized hG htH hα hcont
  rw [EdgeLabeling.seqMax_upperSpectralEdge_univ_eq htH hα, hW] at hW_ge
  rw [hW] at hw_le
  have hw_eq : G.minIntervalColors * (2 * n) + (2 * n - 1) =
      (2 * G.minIntervalColors + 2) * n - 1 := by
    have hmul : (2 * G.minIntervalColors + 2) * n = G.minIntervalColors * (2 * n) + 2 * n := by
      ring
    omega
  have hW_eq : G.maxIntervalColors * (2 * n) + (3 * n - 2) =
      (2 * G.maxIntervalColors + 3) * n - 2 := by
    have hmul : (2 * G.maxIntervalColors + 3) * n = G.maxIntervalColors * (2 * n) + 3 * n := by
      ring
    omega
  exact ⟨hcol_lex, hw_le.trans_eq hw_eq, hW_eq.symm.le.trans hW_ge⟩

/-- Specialization of `lexProd_completeGraph_even_intervalColorable_and_bounds` to
`completeGraph (Fin (2 * n))` (`0 < n`). -/
theorem lexProd_completeGraph_fin_even_intervalColorable_and_bounds
    {V : Type*} [Finite V] {G : SimpleGraph V} (hG : G.IsIntervalColorable)
    {n : ℕ} (hn : 0 < n) :
    (G.lexProd (completeGraph (Fin (2 * n)))).IsIntervalColorable ∧
      (G.lexProd (completeGraph (Fin (2 * n)))).minIntervalColors ≤
        (2 * G.minIntervalColors + 2) * n - 1 ∧
      (2 * G.maxIntervalColors + 3) * n - 2 ≤
        (G.lexProd (completeGraph (Fin (2 * n)))).maxIntervalColors :=
  lexProd_completeGraph_even_intervalColorable_and_bounds hG hn (Fintype.card_fin (2 * n))

end CompleteEvenApplication

/-! ### Paired-spectrum interval colorings of even cycles and composition with even cycles -/

section EvenCycleApplication

private lemma val_sub_eq_one_iff {N : ℕ} (hN : 3 ≤ N) {a b : Fin N} :
    (a - b).val = 1 ↔ a.val = b.val + 1 ∨ (a.val = 0 ∧ b.val = N - 1) := by
  have ha := a.isLt
  have hb := b.isLt
  rcases le_or_gt b a with hle | hlt
  · have hle_val : b.val ≤ a.val := hle
    rw [Fin.sub_val_of_le hle]
    omega
  · have hlt_val : a.val < b.val := hlt
    rw [Fin.coe_sub_iff_lt.mpr hlt]
    omega

private lemma cycleGraph_adj_val_iff {N : ℕ} (hN : 3 ≤ N) {u v : Fin N} :
    (cycleGraph N).Adj u v ↔
      u.val = v.val + 1 ∨ v.val = u.val + 1 ∨
      (u.val = 0 ∧ v.val = N - 1) ∨ (v.val = 0 ∧ u.val = N - 1) := by
  rw [cycleGraph_adj', val_sub_eq_one_iff hN, val_sub_eq_one_iff hN]
  tauto

private def evenCycleEdgeColor (n : ℕ) (u v : Fin (2 * n)) : ℕ :=
  if min u.val v.val = 0 ∧ max u.val v.val = 2 * n - 1 then 1
  else min (min u.val v.val) (2 * n - 2 - min u.val v.val) + 2

private def evenCycleColoring (n : ℕ) : (cycleGraph (2 * n)).EdgeLabeling ℕ :=
  EdgeLabeling.mk (fun u v _ ↦ evenCycleEdgeColor n u v) (fun u v _ ↦ by
    simp only [evenCycleEdgeColor, min_comm v.val u.val, max_comm v.val u.val])

private lemma evenCycleColoring_get (n : ℕ) (u v : Fin (2 * n))
    (huv : (cycleGraph (2 * n)).Adj u v) :
    (evenCycleColoring n).get u v huv = evenCycleEdgeColor n u v := rfl

private lemma incidentColorSet_evenCycleColoring {n : ℕ} (hn : 2 ≤ n) (v : Fin (2 * n)) :
    (evenCycleColoring n).incidentColorSet v =
      Set.Icc (min v.val (2 * n - 1 - v.val) + 1) (min v.val (2 * n - 1 - v.val) + 2) := by
  have hv := v.isLt
  have hN : 3 ≤ 2 * n := by omega
  ext c
  simp only [EdgeLabeling.mem_incidentColorSet_iff, Set.mem_Icc]
  constructor
  · rintro ⟨w, hvw, rfl⟩
    have hw := w.isLt
    have hadj := (cycleGraph_adj_val_iff hN).mp hvw
    rw [evenCycleColoring_get]
    dsimp only [evenCycleEdgeColor]
    split_ifs <;> omega
  · rintro ⟨hc1, hc2⟩
    let w_prev : Fin (2 * n) :=
      ⟨if v.val = 0 then 2 * n - 1 else v.val - 1, by split_ifs <;> omega⟩
    let w_next : Fin (2 * n) :=
      ⟨if v.val = 2 * n - 1 then 0 else v.val + 1, by split_ifs <;> omega⟩
    have hadj_prev : (cycleGraph (2 * n)).Adj v w_prev := by
      rw [cycleGraph_adj_val_iff hN]
      dsimp only [w_prev]
      split_ifs <;> omega
    have hadj_next : (cycleGraph (2 * n)).Adj v w_next := by
      rw [cycleGraph_adj_val_iff hN]
      dsimp only [w_next]
      split_ifs <;> omega
    have hhit : evenCycleEdgeColor n v w_prev = c ∨ evenCycleEdgeColor n v w_next = c := by
      dsimp only [evenCycleEdgeColor, w_prev, w_next]
      split_ifs <;> omega
    rcases hhit with hprev | hnext
    · exact ⟨w_prev, hadj_prev, hprev⟩
    · exact ⟨w_next, hadj_next, hnext⟩

private lemma evenCycleColoring_props {n : ℕ} (hn : 2 ≤ n) :
    (cycleGraph (2 * n)).IsNormalizedIntervalEdgeColoring (n + 1) (evenCycleColoring n) ∧
    ((evenCycleColoring n).upperSpectralEdge Finset.univ).IsContinuousSeq ∧
    ((evenCycleColoring n).upperSpectralEdge Finset.univ).seqMax = n + 1 := by
  have hN : 3 ≤ 2 * n := by omega
  have : Nonempty (Fin (2 * n)) := ⟨⟨0, by omega⟩⟩
  let α := evenCycleColoring n
  have hmax_v : ∀ v : Fin (2 * n), α.maxIncidentColor v = min v.val (2 * n - 1 - v.val) + 2 :=
    fun v ↦ maxIncidentColor_eq_of_incidentColorSet_Icc (by omega)
      (incidentColorSet_evenCycleColoring hn v)
  have hrange_max : Set.range α.maxIncidentColor = Set.Icc 2 (n + 1) := by
    ext c
    simp only [Set.mem_Icc]
    constructor
    · rintro ⟨v, rfl⟩
      rw [hmax_v v]
      have hv := v.isLt
      omega
    · rintro ⟨hc1, hc2⟩
      let v : Fin (2 * n) := ⟨c - 2, by omega⟩
      refine ⟨v, ?_⟩
      rw [hmax_v v]
      dsimp only [v]
      omega
  have hα : (cycleGraph (2 * n)).IsNormalizedIntervalEdgeColoring (n + 1) α := by
    refine ⟨?_, ?_, fun v ↦ ?_⟩
    · rw [isProperEdgeColoring_iff_forall_adj]
      intro v w₁ w₂ h₁ h₂ hcol₀
      have hcol : evenCycleEdgeColor n v w₁ = evenCycleEdgeColor n v w₂ :=
        (α.get_eq v w₁ h₁).trans (hcol₀.trans (α.get_eq v w₂ h₂).symm)
      have hv := v.isLt
      have hw₁ := w₁.isLt
      have hw₂ := w₂.isLt
      have hadj₁ := (cycleGraph_adj_val_iff hN).mp h₁
      have hadj₂ := (cycleGraph_adj_val_iff hN).mp h₂
      dsimp only [evenCycleEdgeColor] at hcol
      apply Fin.ext
      split_ifs at hcol <;> omega
    · refine Set.Subset.antisymm ?_ ?_
      · rintro _ ⟨⟨e, he⟩, rfl⟩
        induction e using Sym2.ind with | _ u v =>
        have hadj : (cycleGraph (2 * n)).Adj u v := he
        have hmem : α.get u v hadj ∈ α.incidentColorSet u := α.mem_incidentColorSet_of_adj hadj
        rw [incidentColorSet_evenCycleColoring hn u, Set.mem_Icc, EdgeLabeling.get_eq] at hmem
        have hu := u.isLt
        rw [Set.mem_Ico]
        omega
      · intro c hc
        rw [Set.mem_Ico] at hc
        by_cases hc1 : c = 1
        · subst hc1
          have hmem : 1 ∈ α.incidentColorSet ⟨0, by omega⟩ := by
            rw [incidentColorSet_evenCycleColoring hn ⟨0, by omega⟩, Set.mem_Icc]
            simp
          obtain ⟨w, hw, hw_eq⟩ := EdgeLabeling.mem_incidentColorSet_iff.mp hmem
          exact ⟨⟨s(⟨0, by omega⟩, w), (cycleGraph (2 * n)).mem_edgeSet.mpr hw⟩,
            (α.get_eq ⟨0, by omega⟩ w hw).symm.trans hw_eq⟩
        · obtain ⟨v, hv⟩ : c ∈ Set.range α.maxIncidentColor := by
            rw [hrange_max, Set.mem_Icc]
            omega
          have hmem : c ∈ α.incidentColorSet v := by
            rw [← hv, incidentColorSet_evenCycleColoring hn v, hmax_v v, Set.mem_Icc]
            omega
          obtain ⟨w, hw, hw_eq⟩ := EdgeLabeling.mem_incidentColorSet_iff.mp hmem
          exact ⟨⟨s(v, w), (cycleGraph (2 * n)).mem_edgeSet.mpr hw⟩,
            (α.get_eq v w hw).symm.trans hw_eq⟩
    · rw [incidentColorSet_evenCycleColoring hn v]
      exact Set.ordConnected_Icc
  exact ⟨hα, isContinuousSeq_upperSpectralEdge_of_range_Icc hrange_max,
    EdgeLabeling.seqMax_upperSpectralEdge_univ_eq (by omega) hα⟩

/-- Every even cycle `cycleGraph (2 * n)` (`2 ≤ n`) admits a `1`-normalized interval
`(n + 1)`-coloring whose global upper spectral edge is continuous with `seqMax = n + 1`. -/
theorem exists_isNormalizedIntervalEdgeColoring_cycleGraph_even {n : ℕ} (hn : 2 ≤ n) :
    ∃ α : (cycleGraph (2 * n)).EdgeLabeling ℕ,
      (cycleGraph (2 * n)).IsNormalizedIntervalEdgeColoring (n + 1) α ∧
      (α.upperSpectralEdge Finset.univ).IsContinuousSeq ∧
      (α.upperSpectralEdge Finset.univ).seqMax = n + 1 :=
  ⟨evenCycleColoring n, evenCycleColoring_props hn⟩

/-- Every even cycle `cycleGraph (2 * n)` (`2 ≤ n`) is interval colorable. -/
theorem isIntervalColorable_cycleGraph_even {n : ℕ} (hn : 2 ≤ n) :
    (cycleGraph (2 * n)).IsIntervalColorable :=
  ⟨n + 1, by omega, evenCycleColoring n, (evenCycleColoring_props hn).1.isIntervalEdgeColoring⟩

private lemma isRegularOfDegree_two_cycleGraph_even {n : ℕ} (hn : 2 ≤ n) :
    (cycleGraph (2 * n)).IsRegularOfDegree 2 := by
  intro v
  have hdeg :=
    (evenCycleColoring_props hn).1.isIntervalEdgeColoring.ncard_incidentColorSet_eq_degree v
  rw [incidentColorSet_evenCycleColoring hn v, ← Finset.coe_Icc, Set.ncard_coe_finset,
    Nat.card_Icc] at hdeg
  omega

/-- **Composition with even cycles.** For any finite interval-colorable graph `G` and any integer
`n ≥ 2`, the lexicographic product `G.lexProd (cycleGraph (2 * n))` is interval colorable with
`w(G[C_{2n}]) ≤ 2 * (G.minIntervalColors * n + 1)` and
`(2 * G.maxIntervalColors + 1) * n + 1 ≤ W(G[C_{2n}])`. -/
theorem lexProd_cycleGraph_even_intervalColorable_and_bounds
    {V : Type*} [Finite V] {G : SimpleGraph V} (hG : G.IsIntervalColorable)
    {n : ℕ} (hn : 2 ≤ n) :
    (G.lexProd (cycleGraph (2 * n))).IsIntervalColorable ∧
      (G.lexProd (cycleGraph (2 * n))).minIntervalColors ≤
        2 * (G.minIntervalColors * n + 1) ∧
      (2 * G.maxIntervalColors + 1) * n + 1 ≤
        (G.lexProd (cycleGraph (2 * n))).maxIntervalColors := by
  obtain ⟨hcol_lex, hw_le, _⟩ := lexProd_regular_intervalColorable_and_bounds hG
    (isIntervalColorable_cycleGraph_even hn) (isRegularOfDegree_two_cycleGraph_even hn)
  obtain ⟨α, hα, hcont, hseqMax⟩ := exists_isNormalizedIntervalEdgeColoring_cycleGraph_even hn
  obtain ⟨_, _, hW_ge⟩ :=
    lexProd_intervalColorable_and_bounds_of_isNormalized hG (by omega) hα hcont
  rw [hseqMax, Fintype.card_fin] at hW_ge
  rw [Fintype.card_fin] at hw_le
  have hw_eq : G.minIntervalColors * (2 * n) + 2 = 2 * (G.minIntervalColors * n + 1) := by ring
  have hW_eq : G.maxIntervalColors * (2 * n) + (n + 1) =
      (2 * G.maxIntervalColors + 1) * n + 1 := by ring
  exact ⟨hcol_lex, hw_le.trans_eq hw_eq, hW_eq.symm.le.trans hW_ge⟩

end EvenCycleApplication

/-! ### Composition with arbitrary finite trees -/

section TreeApplication

/-- **Composition with finite trees.** If `G` is a finite interval-colorable simple graph and `T`
is any finite tree (including the single-vertex tree), then `G.lexProd T` is interval colorable. -/
theorem IsIntervalColorable.lexProd_of_isTree
    {V W : Type*} [Finite V] [Finite W] {G : SimpleGraph V} {T : SimpleGraph W}
    (hG : G.IsIntervalColorable) (hT : T.IsTree) :
    (G.lexProd T).IsIntervalColorable := by
  cases nonempty_fintype W
  have hne : Nonempty W := hT.connected.nonempty
  rcases subsingleton_or_nontrivial W with hsub | hnt
  · let _ : Unique W := _root_.uniqueOfSubsingleton hne.some
    exact (lexProdUniqueRightIso G T).isIntervalColorable_iff.mpr hG
  · obtain ⟨t, α, ht, hα, hcont⟩ :=
      IsTree.exists_isNormalizedIntervalEdgeColoring_continuous_use hT
    exact (lexProd_intervalColorable_and_bounds_of_isNormalized hG ht hα hcont).1

end TreeApplication

/-! ### Concrete non-vacuity witnesses on the irregular Figure 1 graph -/

section ConcreteWitnesses

/-- The irregular `5`-vertex graph `figOneGraph` (degrees `1, 2, 2, 2, 3`) is interval colorable. -/
theorem isIntervalColorable_figOneGraph : figOneGraph.IsIntervalColorable :=
  ⟨4, by decide, figOneColoring,
    isNormalizedIntervalEdgeColoring_figOneColoring.isIntervalEdgeColoring⟩

/-- Joint intended-domain witness instantiating the composition theorems on the irregular
`5`-vertex graph `figOneGraph` simultaneously with `K_{2,3}`, `K₄`, `C₄`, `K_{1,3}`, and `K₁`. -/
theorem figOneGraph_lexProd_applications_witness :
    (figOneGraph.lexProd (completeBipartiteGraph (Fin 2) (Fin 3))).IsIntervalColorable ∧
    (figOneGraph.lexProd (completeBipartiteGraph (Fin 2) (Fin 3))).minIntervalColors ≤
      (figOneGraph.minIntervalColors + 1) * 5 - 1 ∧
    (figOneGraph.maxIntervalColors + 1) * 5 - 1 ≤
      (figOneGraph.lexProd (completeBipartiteGraph (Fin 2) (Fin 3))).maxIntervalColors ∧
    (figOneGraph.lexProd (completeGraph (Fin 4))).IsIntervalColorable ∧
    (figOneGraph.lexProd (completeGraph (Fin 4))).minIntervalColors ≤
      (2 * figOneGraph.minIntervalColors + 2) * 2 - 1 ∧
    (2 * figOneGraph.maxIntervalColors + 3) * 2 - 2 ≤
      (figOneGraph.lexProd (completeGraph (Fin 4))).maxIntervalColors ∧
    (figOneGraph.lexProd (cycleGraph 4)).IsIntervalColorable ∧
    (figOneGraph.lexProd (cycleGraph 4)).minIntervalColors ≤
      2 * (figOneGraph.minIntervalColors * 2 + 1) ∧
    (2 * figOneGraph.maxIntervalColors + 1) * 2 + 1 ≤
      (figOneGraph.lexProd (cycleGraph 4)).maxIntervalColors ∧
    (figOneGraph.lexProd (starGraph (0 : Fin 4))).IsIntervalColorable ∧
    (figOneGraph.lexProd (⊥ : SimpleGraph (Fin 1))).IsIntervalColorable := by
  have hG := isIntervalColorable_figOneGraph
  obtain ⟨hbip_col, hbip_w, hbip_W⟩ :=
    lexProd_completeBipartiteGraph_fin_intervalColorable_and_bounds hG
      (by decide : 0 < 2) (by decide : 0 < 3)
  obtain ⟨heven_col, heven_w, heven_W⟩ :=
    lexProd_completeGraph_fin_even_intervalColorable_and_bounds hG (by decide : 0 < 2)
  obtain ⟨hcyc_col, hcyc_w, hcyc_W⟩ :=
    lexProd_cycleGraph_even_intervalColorable_and_bounds hG (by decide : 2 ≤ 2)
  have hstar : (figOneGraph.lexProd (starGraph (0 : Fin 4))).IsIntervalColorable :=
    IsIntervalColorable.lexProd_of_isTree hG (isTree_starGraph (0 : Fin 4))
  have hbot : (figOneGraph.lexProd (⊥ : SimpleGraph (Fin 1))).IsIntervalColorable :=
    IsIntervalColorable.lexProd_of_isTree hG isTree_bot_fin_one
  exact ⟨hbip_col, hbip_w, hbip_W, heven_col, heven_w, heven_W,
    hcyc_col, hcyc_w, hcyc_W, hstar, hbot⟩

end ConcreteWitnesses

end Papers.arxiv_1508_00158
