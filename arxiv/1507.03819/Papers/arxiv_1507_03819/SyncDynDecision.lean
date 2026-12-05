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
public import CslibFrontier.Foundations.Analysis.Asymptotics.CostBound
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_1507_03819.ParetoQueries
public import Papers.arxiv_1507_03819.SyncDynGraphHelpers
import Mathlib.Topology.Connected.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Faster `O(P³ T log P)` Synchronous Dynamic Decision Algorithm (`sec:small`, `thm:small`)

This module formalizes Section 4.4 (`sec:small`, `main.tex:542–585`) of
Buchin–Ophelders–Speckmann (`arXiv:1507.03819`):

* **Sparse transitive-closure graph `(V, E)`** (`syncDynDecideTimeM`): uses `E_0` grid links
  (including dummy obstacles), `O(P³ T)` border/strip edges, and `4` `ParetoGrid.queryTimeM`
  calls per obstacle (Section 4.5) to build a graph with `|E| = O(P³ T)` and exact transitive
  closure equivalent to `obsRelTrans` between `d` and `u`.
* **Theorem `thm:small`** (`main.tex:579`): `syncDynDecideTimeM_ret`,
  `syncDynDecideTimeM_time_le`, and `thm_small_costIsBigO` (`O(P³ T log P)` time for `Q ≤ P`).

## Main definitions

* `syncDynDecideTimeM`: `O(P³ T log P)` decision procedure for `syncDynFrechetDist A B ≤ ε`.

## Main results

* `syncDynDecideTimeM_spec`, `syncDynDecideTimeM_ret`, `syncDynDecideTimeM_time_le`,
  `thm_small_costIsBigO` (**Theorem `thm:small`**).

## References

* K. Buchin, T. Ophelders, B. Speckmann, *Computing the Similarity Between Moving Curves*,
  arXiv:1507.03819, Section 4.4 (`sec:small`), Theorem 7 (`thm:small`).
-/

public section

namespace Papers.arxiv_1507_03819

open Cslib.Algorithms.Lean Cslib.Algorithms.Lean.TimeM

section SparseDecision

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- Build `ParetoGrid` tables for all `T + 1` time slices. -/
private noncomputable def buildSliceGridsLoop {n m T : ℕ} (hm : 0 < m)
    (M : Fin (T + 1) → ℕ → ℕ → TKey) :
    ∀ k, k ≤ T + 1 → TimeM ℕ (Fin (T + 1) → ParetoGrid n m TKey)
  | 0, _ => return (fun _ => ⟨fun _ => .leaf 0 ⊤⟩)
  | k + 1, hk => do
    let prev ← buildSliceGridsLoop hm M k (Nat.le_of_succ_le hk)
    let g ← ParetoGrid.buildTimeM (n := n) hm (M ⟨k, hk⟩)
    return fun t => if t.1 < k then prev t else g

private theorem buildSliceGridsLoop_spec {n m T : ℕ} (hm : 0 < m)
    (M : Fin (T + 1) → ℕ → ℕ → TKey) :
    let res := buildSliceGridsLoop (n := n) hm M (T + 1) le_rfl
    (∀ t : Fin (T + 1), ParetoGrid.Valid (M t) (res.ret t)) ∧
    res.time ≤ 2 * (T + 1) * n * m := by
  have haux : ∀ k (hk : k ≤ T + 1),
      let res := buildSliceGridsLoop (n := n) hm M k hk
      (∀ t : Fin (T + 1), t.1 < k → ParetoGrid.Valid (M t) (res.ret t)) ∧
      res.time ≤ 2 * k * n * m := by
    intro k
    induction k with
    | zero =>
      intro _; dsimp only; unfold buildSliceGridsLoop
      rw [ret_pure, time_pure]; exact ⟨fun _ h => absurd h (Nat.not_lt_zero _), Nat.zero_le _⟩
    | succ k ih =>
      intro hk
      obtain ⟨ihv, iht⟩ := ih (Nat.le_of_succ_le hk)
      dsimp only [buildSliceGridsLoop]
      simp only [ret_bind, ret_pure, time_bind, time_pure, add_zero]
      obtain ⟨gv, gt⟩ := ParetoGrid.buildTimeM_spec (n := n) hm (M ⟨k, hk⟩)
      refine ⟨fun t ht => ?_, ?_⟩
      · by_cases hlt : t.1 < k
        · rw [ite_eq_left hlt]; exact ihv t hlt
        · rw [ite_eq_right hlt]
          have heq : t = ⟨k, hk⟩ := Fin.ext (by dsimp only; omega)
          rw [heq]; exact gv
      · have hdist : 2 * (k + 1) * n * m = 2 * k * n * m + 2 * n * m := by ring
        omega
  obtain ⟨hv, ht⟩ := haux (T + 1) le_rfl
  exact ⟨fun t => hv t t.2, ht⟩

/-- Neighbor indices within `[c - 2, min N (c + 2)]` (`≤ 5` entries). -/
private def window5 (N c : ℕ) : List (Fin (N + 1)) :=
  let lo := c - 2
  let hi := min N (c + 2)
  (List.range (hi + 1 - lo)).filterMap fun d =>
    if h : lo + d < N + 1 then some ⟨lo + d, h⟩ else none

private theorem window5_length_le (N c : ℕ) : (window5 N c).length ≤ 5 := by
  unfold window5; dsimp only
  exact (List.length_filterMap_le _ _).trans (by rw [List.length_range]; omega)

private theorem mem_window5_iff {N c : ℕ} (x : Fin (N + 1)) :
    x ∈ window5 N c ↔ c - 2 ≤ x.1 ∧ x.1 ≤ c + 2 := by
  unfold window5; dsimp only
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨d, hd, hsome⟩
    rw [List.mem_range] at hd
    split_ifs at hsome with hlt
    · cases hsome; dsimp only; omega
  · intro ⟨h1, h2⟩
    refine ⟨x.1 - (c - 2), ?_, ?_⟩
    · rw [List.mem_range]; omega
    · have hlt : c - 2 + (x.1 - (c - 2)) < N + 1 := by omega
      rw [dite_eq_left hlt]; congr 1; apply Fin.ext; dsimp only; omega

/-- Helper: map a `ParetoGrid` query on slice `k₂` into outgoing edges in `ObsNode P Q T`. -/
private noncomputable def paretoEdgesTimeM {P Q T : ℕ}
    (G : ParetoGrid (Q + 1) (P + 1) TKey) (thr : TKey)
    (i₁ : Fin (P + 1)) (j₁ : Fin (Q + 1)) (k₂ : Fin (T + 1)) :
    TimeM ℕ (List (ObsNode P Q T)) := do
  if i₁.1 + 3 ≤ P ∧ 3 ≤ j₁.1 then
    let pts ← G.queryTimeM thr (i₁.1 + 3) P (Q - (j₁.1 - 3)) Q
    TimeM.tick (pts.length + 1)
    return pts.filterMap fun p =>
      if h : p.1 < P + 1 ∧ p.2 < Q + 1 then
        some (.grid ⟨p.1, h.1⟩ ⟨Q - p.2, by omega⟩ k₂)
      else none
  else
    return []

private theorem paretoEdgesTimeM_spec {P Q T : ℕ}
    {M : ℕ → ℕ → TKey} {G : ParetoGrid (Q + 1) (P + 1) TKey} (hG : ParetoGrid.Valid M G)
    (thr : TKey) (i₁ : Fin (P + 1)) (j₁ : Fin (Q + 1)) (k₂ : Fin (T + 1)) :
    let res := paretoEdgesTimeM G thr i₁ j₁ k₂
    (∀ w ∈ res.ret, ∃ (i₂ : Fin (P + 1)) (j₂ : Fin (Q + 1)),
      w = .grid i₂ j₂ k₂ ∧ i₁.1 + 3 ≤ i₂.1 ∧ j₂.1 + 3 ≤ j₁.1 ∧ M (Q - j₂.1) i₂.1 ≤ thr) ∧
    (∀ (i₂ : Fin (P + 1)) (j₂ : Fin (Q + 1)),
      i₁.1 + 3 ≤ i₂.1 → j₂.1 + 3 ≤ j₁.1 → M (Q - j₂.1) i₂.1 ≤ thr →
      ∃ (i' : Fin (P + 1)) (j' : Fin (Q + 1)),
        .grid i' j' k₂ ∈ res.ret ∧ i'.1 ≤ i₂.1 ∧ j₂.1 ≤ j'.1) ∧
    res.ret.length ≤ Q + 1 ∧
    res.time ≤ (Q + 1) * (6 * Nat.clog 2 (P + 1) + 8) + 1 := by
  dsimp only; unfold paretoEdgesTimeM
  by_cases hbox : i₁.1 + 3 ≤ P ∧ 3 ≤ j₁.1
  · rw [ite_eq_left hbox]
    simp only [ret_bind, ret_pure, time_bind, time_tick, time_pure, add_zero]
    obtain ⟨hq1, hq2, _, hq4, hq5⟩ := G.queryTimeM_spec hG thr (i₁.1 + 3) P (Q - (j₁.1 - 3)) Q
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro w hw
      rw [List.mem_filterMap] at hw
      obtain ⟨p, hp, hsome⟩ := hw
      split_ifs at hsome with hlt
      · cases hsome
        obtain ⟨hx0, hx1, hxm, hy0, hy1, hyn, hM⟩ := hq1 p hp
        refine ⟨⟨p.1, hlt.1⟩, ⟨Q - p.2, by omega⟩, rfl, hx0, by dsimp only; omega, ?_⟩
        have hsub : Q - (Q - p.2) = p.2 := by omega
        rwa [hsub]
    · intro i₂ j₂ hi₂ hj₂ hM
      obtain ⟨p, hp, hp1, hp2⟩ := hq2 i₂.1 (Q - j₂.1) hi₂ (by omega) i₂.2 (by omega) (by omega)
        (by omega) hM
      obtain ⟨_, _, hxm, _, _, hyn, _⟩ := hq1 p hp
      refine ⟨⟨p.1, hxm⟩, ⟨Q - p.2, by omega⟩, ?_, hp1, by dsimp only; omega⟩
      rw [List.mem_filterMap]
      refine ⟨p, hp, ?_⟩
      rw [dite_eq_left ⟨hxm, hyn⟩]
    · exact (List.length_filterMap_le _ _).trans hq4
    · have hdist : (Q + 1) * (6 * Nat.clog 2 (P + 1) + 8) =
          (Q + 1) * (6 * Nat.clog 2 (P + 1) + 7) + (Q + 1) := by ring
      omega
  · rw [ite_eq_right hbox, ret_pure, time_pure]
    exact ⟨fun _ h => absurd h List.not_mem_nil, fun i₂ j₂ hi₂ hj₂ _ => by omega,
      Nat.zero_le _, Nat.zero_le _⟩

/-- Construct outgoing edges for a single grid node `(i₁, j₁, k₁)` in `O(P + Q log P)` time. -/
private noncomputable def gridNodeEdgesTimeM {P Q T : ℕ}
    (A : QuadMesh P T E) (B : QuadMesh Q T E) (ε : ℝ)
    (gridLo gridHi : Fin (T + 1) → ParetoGrid (Q + 1) (P + 1) TKey)
    (i₁ : Fin (P + 1)) (j₁ : Fin (Q + 1)) (k₁ : Fin (T + 1)) :
    TimeM ℕ (List (ObsNode P Q T)) :=
  let e0x : List (ObsNode P Q T) :=
    if h : i₁.1 + 1 < P + 1 then [.grid ⟨i₁.1 + 1, h⟩ j₁ k₁] else []
  let e0y : List (ObsNode P Q T) :=
    if _h : 0 < j₁.1 then [.grid i₁ ⟨j₁.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j₁.2⟩ k₁] else []
  let e0 := e0x ++ e0y
  @ite _ (((i₁ : ℝ), (j₁ : ℝ), (k₁ : ℝ)) ∈ freeSpace3D A B ε) (Classical.propDecidable _)
    (do
      TimeM.tick 3
      return e0)
    (do
      let oa := gridObstacle A B ε i₁ j₁ k₁
      let eu : List (ObsNode P Q T) :=
        @ite _ (obsRel oa (obsU P Q)) (Classical.propDecidable _) [.nodeU] []
      let ks := window5 T k₁.1
      let is := window5 P i₁.1
      let js := window5 Q j₁.1
      let stripX : List (ObsNode P Q T) :=
        ks.flatMap fun k₂ => is.flatMap fun i₂ => (List.finRange (Q + 1)).filterMap fun j₂ =>
          @ite _ (obsRel oa (gridObstacle A B ε i₂ j₂ k₂)) (Classical.propDecidable _)
            (some (.grid i₂ j₂ k₂)) none
      let stripY : List (ObsNode P Q T) :=
        ks.flatMap fun k₂ => js.flatMap fun j₂ => (List.finRange (P + 1)).filterMap fun i₂ =>
          @ite _ (obsRel oa (gridObstacle A B ε i₂ j₂ k₂)) (Classical.propDecidable _)
            (some (.grid i₂ j₂ k₂)) none
      TimeM.tick (25 * (P + Q + 2) + 4)
      let p1 ← (if h : k₁.1 + 1 < T + 1 then
        paretoEdgesTimeM (gridLo ⟨k₁.1 + 1, h⟩) (obsTHi oa) i₁ j₁ ⟨k₁.1 + 1, h⟩ else pure [])
      let p2 ← (if h : k₁.1 + 2 < T + 1 then
        paretoEdgesTimeM (gridLo ⟨k₁.1 + 2, h⟩) (obsTHi oa) i₁ j₁ ⟨k₁.1 + 2, h⟩ else pure [])
      let m1 ← (if _h : 1 ≤ k₁.1 then
        paretoEdgesTimeM (gridHi ⟨k₁.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k₁.2⟩)
          (obsNegTLo oa) i₁ j₁ ⟨k₁.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k₁.2⟩
        else pure [])
      let m2 ← (if _h : 2 ≤ k₁.1 then
        paretoEdgesTimeM (gridHi ⟨k₁.1 - 2, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k₁.2⟩)
          (obsNegTLo oa) i₁ j₁ ⟨k₁.1 - 2, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k₁.2⟩
        else pure [])
      return e0 ++ eu ++ stripX ++ stripY ++ p1 ++ p2 ++ m1 ++ m2)

private theorem list_flatMap_length_le' {α β : Type*} (L : List α) (f : α → List β) (k : ℕ)
    (hk : ∀ x ∈ L, (f x).length ≤ k) : (L.flatMap f).length ≤ L.length * k := by
  induction L with
  | nil => simp
  | cons a as ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    have h1 := hk a List.mem_cons_self
    have h2 := ih fun x hx => hk x (List.mem_cons_of_mem a hx)
    nlinarith

/-- Loop constructing the sparse adjacency function across `i`, `j`, `k`. -/
private noncomputable def buildGridAdjI {P Q T : ℕ}
    (A : QuadMesh P T E) (B : QuadMesh Q T E) (ε : ℝ)
    (gridLo gridHi : Fin (T + 1) → ParetoGrid (Q + 1) (P + 1) TKey)
    (k : Fin (T + 1)) (j : Fin (Q + 1)) :
    ∀ m, m ≤ P + 1 → TimeM ℕ (Fin (P + 1) → List (ObsNode P Q T))
  | 0, _ => return fun _ => []
  | m + 1, hm => do
    let prev ← buildGridAdjI A B ε gridLo gridHi k j m (Nat.le_of_succ_le hm)
    let es ← gridNodeEdgesTimeM A B ε gridLo gridHi ⟨m, hm⟩ j k
    return fun i => if i.1 < m then prev i else es

private noncomputable def buildGridAdjJ {P Q T : ℕ}
    (A : QuadMesh P T E) (B : QuadMesh Q T E) (ε : ℝ)
    (gridLo gridHi : Fin (T + 1) → ParetoGrid (Q + 1) (P + 1) TKey)
    (k : Fin (T + 1)) :
    ∀ m, m ≤ Q + 1 → TimeM ℕ (Fin (Q + 1) → Fin (P + 1) → List (ObsNode P Q T))
  | 0, _ => return fun _ _ => []
  | m + 1, hm => do
    let prev ← buildGridAdjJ A B ε gridLo gridHi k m (Nat.le_of_succ_le hm)
    let row ← buildGridAdjI A B ε gridLo gridHi k ⟨m, hm⟩ (P + 1) le_rfl
    return fun j => if j.1 < m then prev j else row

private noncomputable def buildGridAdjK {P Q T : ℕ}
    (A : QuadMesh P T E) (B : QuadMesh Q T E) (ε : ℝ)
    (gridLo gridHi : Fin (T + 1) → ParetoGrid (Q + 1) (P + 1) TKey) :
    ∀ m, m ≤ T + 1 →
      TimeM ℕ (Fin (T + 1) → Fin (Q + 1) → Fin (P + 1) → List (ObsNode P Q T))
  | 0, _ => return fun _ _ _ => []
  | m + 1, hm => do
    let prev ← buildGridAdjK A B ε gridLo gridHi m (Nat.le_of_succ_le hm)
    let sl ← buildGridAdjJ A B ε gridLo gridHi ⟨m, hm⟩ (Q + 1) le_rfl
    return fun k => if k.1 < m then prev k else sl

/-- Exact `O(P³ T log P)` synchronous dynamic decision algorithm (`sec:small`, `thm:small`).
Returns `true` iff `syncDynFrechetDist A B ≤ ε`. -/
noncomputable def syncDynDecideTimeM {P Q T : ℕ} (_hP : 0 < P) (_hQ : 0 < Q)
    (A : QuadMesh P T E) (B : QuadMesh Q T E) (ε : ℝ) : TimeM ℕ Bool :=
  let MLo : Fin (T + 1) → ℕ → ℕ → TKey := fun k row col =>
    if h : col < P + 1 ∧ row < Q + 1 then
      obsTLo (gridObstacle A B ε ⟨col, h.1⟩
        ⟨Q - row, Nat.lt_succ_of_le (Nat.sub_le Q row)⟩ k)
    else ⊤
  let MHi : Fin (T + 1) → ℕ → ℕ → TKey := fun k row col =>
    if h : col < P + 1 ∧ row < Q + 1 then
      obsNegTHi (gridObstacle A B ε ⟨col, h.1⟩
        ⟨Q - row, Nat.lt_succ_of_le (Nat.sub_le Q row)⟩ k)
    else ⊤
  do
    let gridLo ← buildSliceGridsLoop (n := Q + 1) (m := P + 1) (Nat.zero_lt_succ P) MLo (T + 1)
      le_rfl
    let gridHi ← buildSliceGridsLoop (n := Q + 1) (m := P + 1) (Nat.zero_lt_succ P) MHi (T + 1)
      le_rfl
    let dEdges : List (ObsNode P Q T) :=
      (List.finRange (P + 1)).flatMap fun i =>
        (List.finRange (Q + 1)).flatMap fun j =>
          (List.finRange (T + 1)).filterMap fun k =>
            @ite _ (obsRel (obsD P Q) (gridObstacle A B ε i j k)) (Classical.propDecidable _)
              (some (.grid i j k)) none
    TimeM.tick ((P + 1) * (Q + 1) * (T + 1) + 1)
    let gAdj ← buildGridAdjK A B ε gridLo gridHi (T + 1) le_rfl
    let adj : ObsNode P Q T → List (ObsNode P Q T) := fun v =>
      match v with
      | .nodeD => dEdges
      | .nodeU => []
      | .grid i j k => gAdj k j i
    let reached ← dfsTimeM adj .nodeU ∅ [.nodeD]
    return !reached

/-- Helper: `E_0` grid walk from `(i₁, j₁, k)` to `(i₂, j₂, k)` whenever `i₁ ≤ i₂` and `j₂ ≤ j₁`. -/
private theorem adjReachable_E0 {P Q T : ℕ} {adj : ObsNode P Q T → List (ObsNode P Q T)}
    (hx : ∀ (i : Fin (P + 1)) (j : Fin (Q + 1)) (k : Fin (T + 1)) (h : i.1 + 1 < P + 1),
      .grid ⟨i.1 + 1, h⟩ j k ∈ adj (.grid i j k))
    (hy : ∀ (i : Fin (P + 1)) (j : Fin (Q + 1)) (k : Fin (T + 1)) (h : 0 < j.1),
      .grid i ⟨j.1 - 1, by omega⟩ k ∈ adj (.grid i j k))
    {i₁ i₂ : Fin (P + 1)} {j₁ j₂ : Fin (Q + 1)} (k : Fin (T + 1))
    (hi : i₁.1 ≤ i₂.1) (hj : j₂.1 ≤ j₁.1) :
    AdjReachable adj (.grid i₁ j₁ k) (.grid i₂ j₂ k) := by
  have hstepX : ∀ d (i : Fin (P + 1)) (h : i.1 + d < P + 1),
      AdjReachable adj (.grid i j₁ k) (.grid ⟨i.1 + d, h⟩ j₁ k) := by
    intro d
    induction d with
    | zero => intro i _; exact AdjReachable.refl
    | succ d ih =>
      intro i h
      have h1 : i.1 + d < P + 1 := by omega
      have hprev := ih i h1
      have hnext := hx ⟨i.1 + d, h1⟩ j₁ k h
      exact hprev.tail hnext
  have hstepY : ∀ d (j : Fin (Q + 1)) (h : d ≤ j.1),
      AdjReachable adj (.grid i₂ j k) (.grid i₂ ⟨j.1 - d, by omega⟩ k) := by
    intro d
    induction d with
    | zero => intro j _; exact AdjReachable.refl
    | succ d ih =>
      intro j h
      have hprev := ih j (by omega)
      have hnext := hy i₂ ⟨j.1 - d, by omega⟩ k (by dsimp only; omega)
      have heq : (⟨j.1 - d - 1, by omega⟩ : Fin (Q + 1)) = ⟨j.1 - (d + 1), by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      rw [heq] at hnext
      exact hprev.tail hnext
  have h1 := hstepX (i₂.1 - i₁.1) i₁ (by omega)
  have heq1 : (⟨i₁.1 + (i₂.1 - i₁.1), by omega⟩ : Fin (P + 1)) = i₂ :=
    Fin.ext (by dsimp only; omega)
  rw [heq1] at h1
  have h2 := hstepY (j₁.1 - j₂.1) j₁ (by omega)
  have heq2 : (⟨j₁.1 - (j₁.1 - j₂.1), by omega⟩ : Fin (Q + 1)) = j₂ :=
    Fin.ext (by dsimp only; omega)
  rw [heq2] at h2
  exact h1.trans h2

private theorem gridObstacle_mem_nbhd_bounds {P Q T : ℕ} (A : QuadMesh P T E) (B : QuadMesh Q T E)
    (ε : ℝ) (i : Fin (P + 1)) (j : Fin (Q + 1)) (k : Fin (T + 1)) {p : ℝ × ℝ × ℝ}
    (hp : p ∈ gridObstacle A B ε i j k) :
    (p.1 ∈ Set.Icc (0 : ℝ) P ∧ p.2.1 ∈ Set.Icc (0 : ℝ) Q ∧ p.2.2 ∈ Set.Icc (0 : ℝ) T) ∧
    (p.1 ∈ Set.Icc ((i : ℝ) - 1) ((i : ℝ) + 1) ∧
      p.2.1 ∈ Set.Icc ((j : ℝ) - 1) ((j : ℝ) + 1) ∧
      p.2.2 ∈ Set.Icc ((k : ℝ) - 1) ((k : ℝ) + 1)) :=
  mem_gridObstacleNbhd_iff.mp (gridObstacle_subset_nbhd A B ε i j k hp).1

/-- Correctness and step bound of `syncDynDecideTimeM` (`sec:small`, `thm:small`). -/
theorem syncDynDecideTimeM_spec {P Q T : ℕ} (hP : 0 < P) (hQ : 0 < Q)
    (A : QuadMesh P T E) (B : QuadMesh Q T E) (ε : ℝ) :
    let res := syncDynDecideTimeM hP hQ A B ε
    (res.ret = true ↔ syncDynFrechetDist A B ≤ ε) ∧
    res.time ≤
      (P + 1) * (Q + 1) * (T + 1) *
        (100 * (P + 1) + (Q + 1) * (24 * Nat.clog 2 (P + 1) + 120)) + 10 := by
  classical
  set MLo : Fin (T + 1) → ℕ → ℕ → TKey := fun k row col =>
    if h : col < P + 1 ∧ row < Q + 1 then
      obsTLo (gridObstacle A B ε ⟨col, h.1⟩
        ⟨Q - row, Nat.lt_succ_of_le (Nat.sub_le Q row)⟩ k)
    else ⊤
  set MHi : Fin (T + 1) → ℕ → ℕ → TKey := fun k row col =>
    if h : col < P + 1 ∧ row < Q + 1 then
      obsNegTHi (gridObstacle A B ε ⟨col, h.1⟩
        ⟨Q - row, Nat.lt_succ_of_le (Nat.sub_le Q row)⟩ k)
    else ⊤
  have hLo_spec := buildSliceGridsLoop_spec (n := Q + 1) (m := P + 1) (Nat.zero_lt_succ P) MLo
  have hHi_spec := buildSliceGridsLoop_spec (n := Q + 1) (m := P + 1) (Nat.zero_lt_succ P) MHi
  set gridLo := (buildSliceGridsLoop (n := Q + 1) (m := P + 1) (Nat.zero_lt_succ P) MLo (T + 1)
    le_rfl).ret
  set gridHi := (buildSliceGridsLoop (n := Q + 1) (m := P + 1) (Nat.zero_lt_succ P) MHi (T + 1)
    le_rfl).ret
  have hEdgeStep : ∀ (i₁ : Fin (P + 1)) (j₁ : Fin (Q + 1)) (k₁ : Fin (T + 1)),
      let res := gridNodeEdgesTimeM A B ε gridLo gridHi i₁ j₁ k₁
      (∀ h : i₁.1 + 1 < P + 1, .grid ⟨i₁.1 + 1, h⟩ j₁ k₁ ∈ res.ret) ∧
      (∀ h : 0 < j₁.1, .grid i₁ ⟨j₁.1 - 1, by omega⟩ k₁ ∈ res.ret) ∧
      (∀ w ∈ res.ret,
        (∃ h : i₁.1 + 1 < P + 1, w = .grid ⟨i₁.1 + 1, h⟩ j₁ k₁) ∨
        (∃ h : 0 < j₁.1, w = .grid i₁ ⟨j₁.1 - 1, by omega⟩ k₁) ∨
        (((i₁ : ℝ), (j₁ : ℝ), (k₁ : ℝ)) ∉ freeSpace3D A B ε ∧
          w.isNonDummy A B ε ∧ obsRel (gridObstacle A B ε i₁ j₁ k₁) (w.toSet A B ε))) ∧
      (((i₁ : ℝ), (j₁ : ℝ), (k₁ : ℝ)) ∉ freeSpace3D A B ε →
        (obsRel (gridObstacle A B ε i₁ j₁ k₁) (obsU P Q) → .nodeU ∈ res.ret) ∧
        (∀ (i₂ : Fin (P + 1)) (j₂ : Fin (Q + 1)) (k₂ : Fin (T + 1)),
          obsRel (gridObstacle A B ε i₁ j₁ k₁) (gridObstacle A B ε i₂ j₂ k₂) →
          (k₂ = k₁ ∧ i₁.1 ≤ i₂.1 ∧ j₂.1 ≤ j₁.1) ∨
          (.grid i₂ j₂ k₂ ∈ res.ret) ∨
          (∃ (i' : Fin (P + 1)) (j' : Fin (Q + 1)),
            .grid i' j' k₂ ∈ res.ret ∧ i'.1 ≤ i₂.1 ∧ j₂.1 ≤ j'.1))) ∧
      res.ret.length ≤ 25 * (P + Q + 2) + 4 * (Q + 1) + 3 ∧
      res.time ≤ 25 * (P + Q + 2) + 4 * ((Q + 1) * (6 * Nat.clog 2 (P + 1) + 8) + 1) + 4 := by
    intro i₁ j₁ k₁
    dsimp only; unfold gridNodeEdgesTimeM
    set e0x : List (ObsNode P Q T) :=
      if h : i₁.1 + 1 < P + 1 then [.grid ⟨i₁.1 + 1, h⟩ j₁ k₁] else []
    set e0y : List (ObsNode P Q T) :=
      if h : 0 < j₁.1 then [.grid i₁ ⟨j₁.1 - 1, by omega⟩ k₁] else []
    have he0x_len : e0x.length ≤ 1 := by dsimp only [e0x]; split_ifs <;> simp
    have he0y_len : e0y.length ≤ 1 := by dsimp only [e0y]; split_ifs <;> simp
    by_cases hF : ((i₁ : ℝ), (j₁ : ℝ), (k₁ : ℝ)) ∈ freeSpace3D A B ε
    · rw [ite_eq_left hF]
      simp only [ret_bind, ret_pure, time_bind, time_tick, time_pure, add_zero]
      refine ⟨fun h => List.mem_append_left _ (by dsimp only [e0x]; rw [dite_eq_left h]; simp),
        fun h => List.mem_append_right _ (by dsimp only [e0y]; rw [dite_eq_left h]; simp),
        fun w hw => ?_, fun hnot => absurd hF hnot, ?_, ?_⟩
      · rcases List.mem_append.mp hw with hx | hy
        · left; dsimp only [e0x] at hx; split_ifs at hx with h
          · simp only [List.mem_singleton] at hx; exact ⟨h, hx⟩
          · cases hx
        · right; left; dsimp only [e0y] at hy; split_ifs at hy with h
          · simp only [List.mem_singleton] at hy; exact ⟨h, hy⟩
          · cases hy
      · rw [List.length_append]; omega
      · omega
    · rw [ite_eq_right hF]
      dsimp only
      simp only [ret_bind, ret_pure, time_bind, time_tick, time_pure, add_zero]
      set oa := gridObstacle A B ε i₁ j₁ k₁
      set eu : List (ObsNode P Q T) := if obsRel oa (obsU P Q) then [.nodeU] else []
      set stripX : List (ObsNode P Q T) :=
        (window5 T k₁.1).flatMap fun k₂ => (window5 P i₁.1).flatMap fun i₂ =>
          (List.finRange (Q + 1)).filterMap fun j₂ =>
            if obsRel oa (gridObstacle A B ε i₂ j₂ k₂) then some (.grid i₂ j₂ k₂) else none
      set stripY : List (ObsNode P Q T) :=
        (window5 T k₁.1).flatMap fun k₂ => (window5 Q j₁.1).flatMap fun j₂ =>
          (List.finRange (P + 1)).filterMap fun i₂ =>
            if obsRel oa (gridObstacle A B ε i₂ j₂ k₂) then some (.grid i₂ j₂ k₂) else none
      have hoa_bdd : ∀ p ∈ oa, p.2.2 ∈ Set.Icc (0 : ℝ) T := fun p hp =>
        (gridObstacle_mem_nbhd_bounds A B ε i₁ j₁ k₁ hp).1.2.2
      have hob_bdd : ∀ (i₂ : Fin (P + 1)) (j₂ : Fin (Q + 1)) (k₂ : Fin (T + 1)),
          ∀ q ∈ gridObstacle A B ε i₂ j₂ k₂, q.2.2 ∈ Set.Icc (0 : ℝ) T := fun i₂ j₂ k₂ q hq =>
        (gridObstacle_mem_nbhd_bounds A B ε i₂ j₂ k₂ hq).1.2.2
      have hta_mem : (k₁.1 : ℝ) ∈ (fun p : ℝ × ℝ × ℝ => p.2.2) '' oa :=
        ⟨((i₁ : ℝ), (j₁ : ℝ), (k₁ : ℝ)), mem_gridObstacle_self A B ε i₁ j₁ k₁ hF, rfl⟩
      have htb_mem : ∀ (i₂ : Fin (P + 1)) (j₂ : Fin (Q + 1)) (k₂ : Fin (T + 1)),
          (gridObstacle A B ε i₂ j₂ k₂).Nonempty →
          (k₂.1 : ℝ) ∈ (fun p : ℝ × ℝ × ℝ => p.2.2) '' gridObstacle A B ε i₂ j₂ k₂ :=
        fun i₂ j₂ k₂ hne => by
          have hnotF := (gridObstacle_nonempty_iff A B ε i₂ j₂ k₂).mp hne
          exact ⟨((i₂ : ℝ), (j₂ : ℝ), (k₂ : ℝ)), mem_gridObstacle_self A B ε i₂ j₂ k₂ hnotF, rfl⟩
      have hParetoSoundLo : ∀ (k₂ : Fin (T + 1)) (hk12 : k₁.1 < k₂.1),
          let res := paretoEdgesTimeM (gridLo k₂) (obsTHi oa) i₁ j₁ k₂
          (∀ w ∈ res.ret, w.isNonDummy A B ε ∧ obsRel oa (w.toSet A B ε)) ∧
          (∀ (i₂ : Fin (P + 1)) (j₂ : Fin (Q + 1)),
            i₁.1 + 3 ≤ i₂.1 → j₂.1 + 3 ≤ j₁.1 →
            obsRel oa (gridObstacle A B ε i₂ j₂ k₂) →
            ∃ (i' : Fin (P + 1)) (j' : Fin (Q + 1)),
              .grid i' j' k₂ ∈ res.ret ∧ i'.1 ≤ i₂.1 ∧ j₂.1 ≤ j'.1) ∧
          res.ret.length ≤ Q + 1 ∧
          res.time ≤ (Q + 1) * (6 * Nat.clog 2 (P + 1) + 8) + 1 := by
        intro k₂ hk12
        obtain ⟨hp1, hp2, hp3, hp4⟩ :=
          paretoEdgesTimeM_spec (hLo_spec.1 k₂) (obsTHi oa) i₁ j₁ k₂
        refine ⟨fun w hw => ?_, fun i₂ j₂ hi₂ hj₂ hrel => ?_, hp3, hp4⟩
        · obtain ⟨i₂, j₂, rfl, hi₂, hj₂, hM⟩ := hp1 w hw
          have hMj : MLo k₂ (Q - j₂.1) i₂.1 = obsTLo (gridObstacle A B ε i₂ j₂ k₂) := by
            dsimp only [MLo]
            rw [dite_eq_left ⟨i₂.2, by omega⟩]
            have hsub : (⟨Q - (Q - j₂.1), by omega⟩ : Fin (Q + 1)) = j₂ :=
              Fin.ext (by dsimp only; omega)
            rw [hsub]
          rw [hMj] at hM
          have htk : (k₁.1 : ℝ) < (k₂.1 : ℝ) := by exact_mod_cast hk12
          obtain ⟨p, hp, q, hq, hpq⟩ := (tOverlap_iff_obsTLo_le_obsTHi
            (isPreconnected_gridObstacle A B ε i₁ j₁ k₁)
            (isPreconnected_gridObstacle A B ε i₂ j₂ k₂) hoa_bdd (hob_bdd i₂ j₂ k₂)
            hta_mem (htb_mem i₂ j₂ k₂) htk).mpr hM
          have hpb := (gridObstacle_mem_nbhd_bounds A B ε i₁ j₁ k₁ hp).2
          have hqb := (gridObstacle_mem_nbhd_bounds A B ε i₂ j₂ k₂ hq).2
          have hix : (i₁.1 : ℝ) + 3 ≤ (i₂.1 : ℝ) := by exact_mod_cast hi₂
          have hjy : (j₂.1 : ℝ) + 3 ≤ (j₁.1 : ℝ) := by exact_mod_cast hj₂
          refine ⟨(ObsNode.isNonDummy_iff_nonempty A B ε (.grid i₂ j₂ k₂)).mpr
              (by rw [ObsNode.toSet_grid]; exact ⟨q, hq⟩),
            by rw [ObsNode.toSet_grid]
               exact obsRel_iff.mpr (Or.inr ⟨p, hp, q, hq, by linarith [hpb.1.2, hqb.1.1],
                by linarith [hpb.2.1.1, hqb.2.1.2], hpq⟩)⟩
        · have htk : (k₁.1 : ℝ) < (k₂.1 : ℝ) := by exact_mod_cast hk12
          have hov : ∃ p ∈ oa, ∃ q ∈ gridObstacle A B ε i₂ j₂ k₂, p.2.2 = q.2.2 := by
            rcases obsRel_iff.mp hrel with ⟨hane, hbne, hconn⟩ | ⟨p, hp, q, hq, _, _, hpq⟩
            · exfalso
              have hix : (i₁.1 : ℝ) + 3 ≤ (i₂.1 : ℝ) := by exact_mod_cast hi₂
              have hU1 : IsOpen {p : ℝ × ℝ × ℝ | p.1 < (i₁.1 : ℝ) + 3 / 2} :=
                isOpen_Iio.preimage continuous_fst
              have hU2 : IsOpen {p : ℝ × ℝ × ℝ | (i₁.1 : ℝ) + 3 / 2 < p.1} :=
                isOpen_Ioi.preimage continuous_fst
              have hsub : oa ∪ gridObstacle A B ε i₂ j₂ k₂ ⊆
                  {p | p.1 < (i₁.1 : ℝ) + 3 / 2} ∪ {p | (i₁.1 : ℝ) + 3 / 2 < p.1} := by
                rintro p (hp | hq)
                · left; change p.1 < _
                  linarith [(gridObstacle_mem_nbhd_bounds A B ε i₁ j₁ k₁ hp).2.1.2]
                · right; change _ < p.1
                  linarith [(gridObstacle_mem_nbhd_bounds A B ε i₂ j₂ k₂ hq).2.1.1]
              obtain ⟨p₀, hp₀⟩ := hane; obtain ⟨q₀, hq₀⟩ := hbne
              obtain ⟨z, _, hz1, hz2⟩ := hconn _ _ hU1 hU2 hsub
                ⟨p₀, Or.inl hp₀, by
                  change p₀.1 < _
                  linarith [(gridObstacle_mem_nbhd_bounds A B ε i₁ j₁ k₁ hp₀).2.1.2]⟩
                ⟨q₀, Or.inr hq₀, by
                  change _ < q₀.1
                  linarith [(gridObstacle_mem_nbhd_bounds A B ε i₂ j₂ k₂ hq₀).2.1.1]⟩
              exact lt_asymm (show z.1 < (i₁.1 : ℝ) + 3 / 2 from hz1)
                (show (i₁.1 : ℝ) + 3 / 2 < z.1 from hz2)
            · exact ⟨p, hp, q, hq, hpq⟩
          have hM : MLo k₂ (Q - j₂.1) i₂.1 ≤ obsTHi oa := by
            dsimp only [MLo]; rw [dite_eq_left ⟨i₂.2, by omega⟩]
            have hsub : (⟨Q - (Q - j₂.1), by omega⟩ : Fin (Q + 1)) = j₂ :=
              Fin.ext (by dsimp only; omega)
            rw [hsub]
            exact (tOverlap_iff_obsTLo_le_obsTHi
              (isPreconnected_gridObstacle A B ε i₁ j₁ k₁)
              (isPreconnected_gridObstacle A B ε i₂ j₂ k₂) hoa_bdd (hob_bdd i₂ j₂ k₂)
              hta_mem (htb_mem i₂ j₂ k₂) htk).mp hov
          exact hp2 i₂ j₂ hi₂ hj₂ hM
      have hParetoSoundHi : ∀ (k₂ : Fin (T + 1)) (hk21 : k₂.1 < k₁.1),
          let res := paretoEdgesTimeM (gridHi k₂) (obsNegTLo oa) i₁ j₁ k₂
          (∀ w ∈ res.ret, w.isNonDummy A B ε ∧ obsRel oa (w.toSet A B ε)) ∧
          (∀ (i₂ : Fin (P + 1)) (j₂ : Fin (Q + 1)),
            i₁.1 + 3 ≤ i₂.1 → j₂.1 + 3 ≤ j₁.1 →
            obsRel oa (gridObstacle A B ε i₂ j₂ k₂) →
            ∃ (i' : Fin (P + 1)) (j' : Fin (Q + 1)),
              .grid i' j' k₂ ∈ res.ret ∧ i'.1 ≤ i₂.1 ∧ j₂.1 ≤ j'.1) ∧
          res.ret.length ≤ Q + 1 ∧
          res.time ≤ (Q + 1) * (6 * Nat.clog 2 (P + 1) + 8) + 1 := by
        intro k₂ hk21
        obtain ⟨hp1, hp2, hp3, hp4⟩ :=
          paretoEdgesTimeM_spec (hHi_spec.1 k₂) (obsNegTLo oa) i₁ j₁ k₂
        refine ⟨fun w hw => ?_, fun i₂ j₂ hi₂ hj₂ hrel => ?_, hp3, hp4⟩
        · obtain ⟨i₂, j₂, rfl, hi₂, hj₂, hM⟩ := hp1 w hw
          have hMj : MHi k₂ (Q - j₂.1) i₂.1 = obsNegTHi (gridObstacle A B ε i₂ j₂ k₂) := by
            dsimp only [MHi]
            rw [dite_eq_left ⟨i₂.2, by omega⟩]
            have hsub : (⟨Q - (Q - j₂.1), by omega⟩ : Fin (Q + 1)) = j₂ :=
              Fin.ext (by dsimp only; omega)
            rw [hsub]
          rw [hMj] at hM
          have htk : (k₂.1 : ℝ) < (k₁.1 : ℝ) := by exact_mod_cast hk21
          obtain ⟨p, hp, q, hq, hpq⟩ := (tOverlap_iff_obsNegTHi_le_obsNegTLo
            (isPreconnected_gridObstacle A B ε i₁ j₁ k₁)
            (isPreconnected_gridObstacle A B ε i₂ j₂ k₂) hoa_bdd (hob_bdd i₂ j₂ k₂)
            hta_mem (htb_mem i₂ j₂ k₂) htk).mpr hM
          have hpb := (gridObstacle_mem_nbhd_bounds A B ε i₁ j₁ k₁ hp).2
          have hqb := (gridObstacle_mem_nbhd_bounds A B ε i₂ j₂ k₂ hq).2
          have hix : (i₁.1 : ℝ) + 3 ≤ (i₂.1 : ℝ) := by exact_mod_cast hi₂
          have hjy : (j₂.1 : ℝ) + 3 ≤ (j₁.1 : ℝ) := by exact_mod_cast hj₂
          refine ⟨(ObsNode.isNonDummy_iff_nonempty A B ε (.grid i₂ j₂ k₂)).mpr
              (by rw [ObsNode.toSet_grid]; exact ⟨q, hq⟩),
            by rw [ObsNode.toSet_grid]
               exact obsRel_iff.mpr (Or.inr ⟨p, hp, q, hq, by linarith [hpb.1.2, hqb.1.1],
                by linarith [hpb.2.1.1, hqb.2.1.2], hpq⟩)⟩
        · have htk : (k₂.1 : ℝ) < (k₁.1 : ℝ) := by exact_mod_cast hk21
          have hov : ∃ p ∈ oa, ∃ q ∈ gridObstacle A B ε i₂ j₂ k₂, p.2.2 = q.2.2 := by
            rcases obsRel_iff.mp hrel with ⟨hane, hbne, hconn⟩ | ⟨p, hp, q, hq, _, _, hpq⟩
            · exfalso
              have hix : (i₁.1 : ℝ) + 3 ≤ (i₂.1 : ℝ) := by exact_mod_cast hi₂
              have hU1 : IsOpen {p : ℝ × ℝ × ℝ | p.1 < (i₁.1 : ℝ) + 3 / 2} :=
                isOpen_Iio.preimage continuous_fst
              have hU2 : IsOpen {p : ℝ × ℝ × ℝ | (i₁.1 : ℝ) + 3 / 2 < p.1} :=
                isOpen_Ioi.preimage continuous_fst
              have hsub : oa ∪ gridObstacle A B ε i₂ j₂ k₂ ⊆
                  {p | p.1 < (i₁.1 : ℝ) + 3 / 2} ∪ {p | (i₁.1 : ℝ) + 3 / 2 < p.1} := by
                rintro p (hp | hq)
                · left; change p.1 < _
                  linarith [(gridObstacle_mem_nbhd_bounds A B ε i₁ j₁ k₁ hp).2.1.2]
                · right; change _ < p.1
                  linarith [(gridObstacle_mem_nbhd_bounds A B ε i₂ j₂ k₂ hq).2.1.1]
              obtain ⟨p₀, hp₀⟩ := hane; obtain ⟨q₀, hq₀⟩ := hbne
              obtain ⟨z, _, hz1, hz2⟩ := hconn _ _ hU1 hU2 hsub
                ⟨p₀, Or.inl hp₀, by
                  change p₀.1 < _
                  linarith [(gridObstacle_mem_nbhd_bounds A B ε i₁ j₁ k₁ hp₀).2.1.2]⟩
                ⟨q₀, Or.inr hq₀, by
                  change _ < q₀.1
                  linarith [(gridObstacle_mem_nbhd_bounds A B ε i₂ j₂ k₂ hq₀).2.1.1]⟩
              exact lt_asymm (show z.1 < (i₁.1 : ℝ) + 3 / 2 from hz1)
                (show (i₁.1 : ℝ) + 3 / 2 < z.1 from hz2)
            · exact ⟨p, hp, q, hq, hpq⟩
          have hM : MHi k₂ (Q - j₂.1) i₂.1 ≤ obsNegTLo oa := by
            dsimp only [MHi]; rw [dite_eq_left ⟨i₂.2, by omega⟩]
            have hsub : (⟨Q - (Q - j₂.1), by omega⟩ : Fin (Q + 1)) = j₂ :=
              Fin.ext (by dsimp only; omega)
            rw [hsub]
            exact (tOverlap_iff_obsNegTHi_le_obsNegTLo
              (isPreconnected_gridObstacle A B ε i₁ j₁ k₁)
              (isPreconnected_gridObstacle A B ε i₂ j₂ k₂) hoa_bdd (hob_bdd i₂ j₂ k₂)
              hta_mem (htb_mem i₂ j₂ k₂) htk).mp hov
          exact hp2 i₂ j₂ hi₂ hj₂ hM
      set P1 : TimeM ℕ (List (ObsNode P Q T)) := if h : k₁.1 + 1 < T + 1 then
        paretoEdgesTimeM (gridLo ⟨k₁.1 + 1, h⟩) (obsTHi oa) i₁ j₁ ⟨k₁.1 + 1, h⟩ else pure []
      set P2 : TimeM ℕ (List (ObsNode P Q T)) := if h : k₁.1 + 2 < T + 1 then
        paretoEdgesTimeM (gridLo ⟨k₁.1 + 2, h⟩) (obsTHi oa) i₁ j₁ ⟨k₁.1 + 2, h⟩ else pure []
      set M1 : TimeM ℕ (List (ObsNode P Q T)) := if _h : 1 ≤ k₁.1 then
        paretoEdgesTimeM (gridHi ⟨k₁.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k₁.2⟩)
          (obsNegTLo oa) i₁ j₁ ⟨k₁.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k₁.2⟩
        else pure []
      set M2 : TimeM ℕ (List (ObsNode P Q T)) := if _h : 2 ≤ k₁.1 then
        paretoEdgesTimeM (gridHi ⟨k₁.1 - 2, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k₁.2⟩)
          (obsNegTLo oa) i₁ j₁ ⟨k₁.1 - 2, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k₁.2⟩
        else pure []
      have hP1_len : P1.ret.length ≤ Q + 1 ∧
          P1.time ≤ (Q + 1) * (6 * Nat.clog 2 (P + 1) + 8) + 1 := by
        dsimp only [P1]; split_ifs with h
        · have hs := hParetoSoundLo ⟨k₁.1 + 1, h⟩ (by dsimp only; omega)
          exact ⟨hs.2.2.1, hs.2.2.2⟩
        · simp
      have hP2_len : P2.ret.length ≤ Q + 1 ∧
          P2.time ≤ (Q + 1) * (6 * Nat.clog 2 (P + 1) + 8) + 1 := by
        dsimp only [P2]; split_ifs with h
        · have hs := hParetoSoundLo ⟨k₁.1 + 2, h⟩ (by dsimp only; omega)
          exact ⟨hs.2.2.1, hs.2.2.2⟩
        · simp
      have hM1_len : M1.ret.length ≤ Q + 1 ∧
          M1.time ≤ (Q + 1) * (6 * Nat.clog 2 (P + 1) + 8) + 1 := by
        dsimp only [M1]; split_ifs with h
        · have hs := hParetoSoundHi ⟨k₁.1 - 1, by omega⟩ (by dsimp only; omega)
          exact ⟨hs.2.2.1, hs.2.2.2⟩
        · simp
      have hM2_len : M2.ret.length ≤ Q + 1 ∧
          M2.time ≤ (Q + 1) * (6 * Nat.clog 2 (P + 1) + 8) + 1 := by
        dsimp only [M2]; split_ifs with h
        · have hs := hParetoSoundHi ⟨k₁.1 - 2, by omega⟩ (by dsimp only; omega)
          exact ⟨hs.2.2.1, hs.2.2.2⟩
        · simp
      have hstripX_len : stripX.length ≤ 25 * (Q + 1) := by
        have h1 : ∀ k₂ ∈ window5 T k₁.1,
            ((window5 P i₁.1).flatMap fun i₂ => (List.finRange (Q + 1)).filterMap fun j₂ =>
              if obsRel oa (gridObstacle A B ε i₂ j₂ k₂) then some (ObsNode.grid i₂ j₂ k₂)
              else none).length ≤ 5 * (Q + 1) := fun k₂ _ =>
          (list_flatMap_length_le' (window5 P i₁.1) _ (Q + 1) fun i₂ _ =>
            (List.length_filterMap_le _ _).trans (by rw [List.length_finRange])).trans
            (Nat.mul_le_mul_right _ (window5_length_le P i₁.1))
        exact (list_flatMap_length_le' (window5 T k₁.1) _ (5 * (Q + 1)) h1).trans
          ((Nat.mul_le_mul_right _ (window5_length_le T k₁.1)).trans (by omega))
      have hstripY_len : stripY.length ≤ 25 * (P + 1) := by
        have h1 : ∀ k₂ ∈ window5 T k₁.1,
            ((window5 Q j₁.1).flatMap fun j₂ => (List.finRange (P + 1)).filterMap fun i₂ =>
              if obsRel oa (gridObstacle A B ε i₂ j₂ k₂) then some (ObsNode.grid i₂ j₂ k₂)
              else none).length ≤ 5 * (P + 1) := fun k₂ _ =>
          (list_flatMap_length_le' (window5 Q j₁.1) _ (P + 1) fun j₂ _ =>
            (List.length_filterMap_le _ _).trans (by rw [List.length_finRange])).trans
            (Nat.mul_le_mul_right _ (window5_length_le Q j₁.1))
        exact (list_flatMap_length_le' (window5 T k₁.1) _ (5 * (P + 1)) h1).trans
          ((Nat.mul_le_mul_right _ (window5_length_le T k₁.1)).trans (by omega))
      have heu_len : eu.length ≤ 1 := by dsimp only [eu]; split_ifs <;> simp
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro h
        simp only [List.mem_append]; left; left; left; left; left; left; left; left
        dsimp only [e0x]; rw [dite_eq_left h]; simp
      · intro h
        simp only [List.mem_append]; left; left; left; left; left; left; left; right
        dsimp only [e0y]; rw [dite_eq_left h]; simp
      · intro w hw
        simp only [List.mem_append] at hw
        rcases hw with (((((((hx | hy) | hxu) | hsX) | hsY) | hp1) | hp2) | hm1) | hm2
        · left; dsimp only [e0x] at hx; split_ifs at hx with h
          · simp only [List.mem_singleton] at hx; exact ⟨h, hx⟩
          · cases hx
        · right; left; dsimp only [e0y] at hy; split_ifs at hy with h
          · simp only [List.mem_singleton] at hy; exact ⟨h, hy⟩
          · cases hy
        · right; right; dsimp only [eu] at hxu; split_ifs at hxu with hr
          · simp only [List.mem_singleton] at hxu; subst hxu
            rw [ObsNode.toSet_nodeU]; exact ⟨hF, ObsNode.isNonDummy_nodeU A B ε, hr⟩
          · cases hxu
        · right; right
          rw [List.mem_flatMap] at hsX; obtain ⟨k₂, _, hsX⟩ := hsX
          rw [List.mem_flatMap] at hsX; obtain ⟨i₂, _, hsX⟩ := hsX
          rw [List.mem_filterMap] at hsX; obtain ⟨j₂, _, hsome⟩ := hsX
          split_ifs at hsome with hr
          · cases hsome
            exact ⟨hF, (ObsNode.isNonDummy_iff_nonempty A B ε (.grid i₂ j₂ k₂)).mpr
              (by rw [ObsNode.toSet_grid]; exact (obsRel_nonempty hr).2),
              by rw [ObsNode.toSet_grid]; exact hr⟩
        · right; right
          rw [List.mem_flatMap] at hsY; obtain ⟨k₂, _, hsY⟩ := hsY
          rw [List.mem_flatMap] at hsY; obtain ⟨j₂, _, hsY⟩ := hsY
          rw [List.mem_filterMap] at hsY; obtain ⟨i₂, _, hsome⟩ := hsY
          split_ifs at hsome with hr
          · cases hsome
            exact ⟨hF, (ObsNode.isNonDummy_iff_nonempty A B ε (.grid i₂ j₂ k₂)).mpr
              (by rw [ObsNode.toSet_grid]; exact (obsRel_nonempty hr).2),
              by rw [ObsNode.toSet_grid]; exact hr⟩
        · right; right; dsimp only [P1] at hp1; split_ifs at hp1 with h
          · exact ⟨hF, (hParetoSoundLo ⟨k₁.1 + 1, h⟩ (by dsimp only; omega)).1 w hp1⟩
          · simp at hp1
        · right; right; dsimp only [P2] at hp2; split_ifs at hp2 with h
          · exact ⟨hF, (hParetoSoundLo ⟨k₁.1 + 2, h⟩ (by dsimp only; omega)).1 w hp2⟩
          · simp at hp2
        · right; right; dsimp only [M1] at hm1; split_ifs at hm1 with h
          · exact ⟨hF, (hParetoSoundHi ⟨k₁.1 - 1, by omega⟩ (by dsimp only; omega)).1 w hm1⟩
          · simp at hm1
        · right; right; dsimp only [M2] at hm2; split_ifs at hm2 with h
          · exact ⟨hF, (hParetoSoundHi ⟨k₁.1 - 2, by omega⟩ (by dsimp only; omega)).1 w hm2⟩
          · simp at hm2
      · intro _
        refine ⟨fun hr => by
            simp only [List.mem_append]; left; left; left; left; left; left; right
            dsimp only [eu]; rw [ite_eq_left hr]; simp,
          fun i₂ j₂ k₂ hr => ?_⟩
        have hbounds :
            k₁.1 - 2 ≤ k₂.1 ∧ k₂.1 ≤ k₁.1 + 2 ∧ i₁.1 - 2 ≤ i₂.1 ∧ j₂.1 ≤ j₁.1 + 2 := by
          have hsep : ∀ (f : ℝ × ℝ × ℝ → ℝ) (hf : Continuous f) (c : ℝ),
              (∀ p ∈ oa, f p ≤ c) → (∀ q ∈ gridObstacle A B ε i₂ j₂ k₂, c + 1 ≤ f q) →
              ∀ (_ : oa.Nonempty) (_ : (gridObstacle A B ε i₂ j₂ k₂).Nonempty),
              ¬IsPreconnected (oa ∪ gridObstacle A B ε i₂ j₂ k₂) := by
            intro f hf c h1 h2 ⟨p₀, hp₀⟩ ⟨q₀, hq₀⟩ hconn
            have hsub : oa ∪ gridObstacle A B ε i₂ j₂ k₂ ⊆
                {p | f p < c + 1 / 2} ∪ {p | c + 1 / 2 < f p} := by
              rintro p (hp | hq)
              · left; change f p < _; linarith [h1 p hp]
              · right; change _ < f p; linarith [h2 p hq]
            obtain ⟨z, _, hz1, hz2⟩ := hconn _ _ (isOpen_Iio.preimage hf) (isOpen_Ioi.preimage hf)
              hsub ⟨p₀, Or.inl hp₀, by change f p₀ < _; linarith [h1 p₀ hp₀]⟩
              ⟨q₀, Or.inr hq₀, by change _ < f q₀; linarith [h2 q₀ hq₀]⟩
            exact lt_asymm (show f z < c + 1 / 2 from hz1) (show c + 1 / 2 < f z from hz2)
          have hkt : |(k₁.1 : ℝ) - (k₂.1 : ℝ)| ≤ 2 := by
            rcases obsRel_iff.mp hr with ⟨ha, hb, hconn⟩ | ⟨p, hp, q, hq, _, _, hpq⟩
            · rw [abs_le]; constructor <;> by_contra hlt <;> push Not at hlt
              · exact hsep (fun p => p.2.2) (continuous_snd.comp continuous_snd) ((k₁.1 : ℝ) + 1)
                  (fun p hp => (gridObstacle_mem_nbhd_bounds A B ε i₁ j₁ k₁ hp).2.2.2.2)
                  (fun q hq => by
                    have h1 := (gridObstacle_mem_nbhd_bounds A B ε i₂ j₂ k₂ hq).2.2.2.1
                    have hnat : k₁.1 + 3 ≤ k₂.1 := by
                      have : (k₁.1 : ℝ) + 2 < (k₂.1 : ℝ) := by linarith
                      exact_mod_cast (show (k₁.1 + 2 : ℕ) < k₂.1 by exact_mod_cast this)
                    have : (k₁.1 : ℝ) + 3 ≤ (k₂.1 : ℝ) := by exact_mod_cast hnat
                    linarith) ha hb hconn
              · have hconn' : IsPreconnected (gridObstacle A B ε i₂ j₂ k₂ ∪ oa) := by
                  rwa [Set.union_comm]
                have hsep' : ¬IsPreconnected (gridObstacle A B ε i₂ j₂ k₂ ∪ oa) := by
                  intro hc
                  have hnat : k₂.1 + 3 ≤ k₁.1 := by
                    have : (k₂.1 : ℝ) + 2 < (k₁.1 : ℝ) := by linarith
                    exact_mod_cast (show (k₂.1 + 2 : ℕ) < k₁.1 by exact_mod_cast this)
                  have hk3 : (k₂.1 : ℝ) + 3 ≤ (k₁.1 : ℝ) := by exact_mod_cast hnat
                  have hsub : gridObstacle A B ε i₂ j₂ k₂ ∪ oa ⊆
                      {p : ℝ × ℝ × ℝ | p.2.2 < (k₂.1 : ℝ) + 3 / 2} ∪
                      {p : ℝ × ℝ × ℝ | (k₂.1 : ℝ) + 3 / 2 < p.2.2} := by
                    rintro p (hq | hp)
                    · left; change p.2.2 < _
                      linarith [(gridObstacle_mem_nbhd_bounds A B ε i₂ j₂ k₂ hq).2.2.2.2]
                    · right; change _ < p.2.2
                      linarith [(gridObstacle_mem_nbhd_bounds A B ε i₁ j₁ k₁ hp).2.2.2.1]
                  obtain ⟨p₀, hp₀⟩ := ha; obtain ⟨q₀, hq₀⟩ := hb
                  obtain ⟨z, _, hz1, hz2⟩ := hc _ _
                    (isOpen_Iio.preimage (continuous_snd.comp continuous_snd))
                    (isOpen_Ioi.preimage (continuous_snd.comp continuous_snd)) hsub
                    ⟨q₀, Or.inl hq₀, by
                      change q₀.2.2 < _
                      linarith [(gridObstacle_mem_nbhd_bounds A B ε i₂ j₂ k₂ hq₀).2.2.2.2]⟩
                    ⟨p₀, Or.inr hp₀, by
                      change _ < p₀.2.2
                      linarith [(gridObstacle_mem_nbhd_bounds A B ε i₁ j₁ k₁ hp₀).2.2.2.1]⟩
                  exact lt_asymm (show z.2.2 < (k₂.1 : ℝ) + 3 / 2 from hz1)
                    (show (k₂.1 : ℝ) + 3 / 2 < z.2.2 from hz2)
                exact hsep' hconn'
            · have hp1 := (gridObstacle_mem_nbhd_bounds A B ε i₁ j₁ k₁ hp).2.2.2
              have hq1 := (gridObstacle_mem_nbhd_bounds A B ε i₂ j₂ k₂ hq).2.2.2
              exact abs_le.mpr ⟨by linarith [hp1.2, hq1.1, hpq], by linarith [hp1.1, hq1.2, hpq]⟩
          have hix : (i₁.1 : ℝ) - 2 ≤ (i₂.1 : ℝ) := by
            rcases obsRel_iff.mp hr with ⟨ha, hb, hconn⟩ | ⟨p, hp, q, hq, hpx, _, _⟩
            · by_contra hlt; push Not at hlt
              have hnat : i₂.1 + 3 ≤ i₁.1 := by
                have : (i₂.1 : ℝ) + 2 < (i₁.1 : ℝ) := by linarith
                exact_mod_cast (show (i₂.1 + 2 : ℕ) < i₁.1 by exact_mod_cast this)
              have hi3 : (i₂.1 : ℝ) + 3 ≤ (i₁.1 : ℝ) := by exact_mod_cast hnat
              have hsub : oa ∪ gridObstacle A B ε i₂ j₂ k₂ ⊆
                  {p : ℝ × ℝ × ℝ | (i₂.1 : ℝ) + 3 / 2 < p.1} ∪
                  {p : ℝ × ℝ × ℝ | p.1 < (i₂.1 : ℝ) + 3 / 2} := by
                rintro p (hp | hq)
                · left; change _ < p.1
                  linarith [(gridObstacle_mem_nbhd_bounds A B ε i₁ j₁ k₁ hp).2.1.1]
                · right; change p.1 < _
                  linarith [(gridObstacle_mem_nbhd_bounds A B ε i₂ j₂ k₂ hq).2.1.2]
              obtain ⟨p₀, hp₀⟩ := ha; obtain ⟨q₀, hq₀⟩ := hb
              obtain ⟨z, _, hz1, hz2⟩ := hconn _ _ (isOpen_Ioi.preimage continuous_fst)
                (isOpen_Iio.preimage continuous_fst) hsub
                ⟨p₀, Or.inl hp₀,
                  by change _ < p₀.1
                     linarith [(gridObstacle_mem_nbhd_bounds A B ε i₁ j₁ k₁ hp₀).2.1.1]⟩
                ⟨q₀, Or.inr hq₀,
                  by change q₀.1 < _
                     linarith [(gridObstacle_mem_nbhd_bounds A B ε i₂ j₂ k₂ hq₀).2.1.2]⟩
              exact lt_asymm (show (i₂.1 : ℝ) + 3 / 2 < z.1 from hz1)
                (show z.1 < (i₂.1 : ℝ) + 3 / 2 from hz2)
            · have hp1 := (gridObstacle_mem_nbhd_bounds A B ε i₁ j₁ k₁ hp).2.1.1
              have hq1 := (gridObstacle_mem_nbhd_bounds A B ε i₂ j₂ k₂ hq).2.1.2
              linarith
          have hjy : (j₂.1 : ℝ) ≤ (j₁.1 : ℝ) + 2 := by
            rcases obsRel_iff.mp hr with ⟨ha, hb, hconn⟩ | ⟨p, hp, q, hq, _, hpy, _⟩
            · by_contra hlt; push Not at hlt
              have hnat : j₁.1 + 3 ≤ j₂.1 := by
                have : (j₁.1 : ℝ) + 2 < (j₂.1 : ℝ) := by linarith
                exact_mod_cast (show (j₁.1 + 2 : ℕ) < j₂.1 by exact_mod_cast this)
              have hj3 : (j₁.1 : ℝ) + 3 ≤ (j₂.1 : ℝ) := by exact_mod_cast hnat
              exact hsep (fun p => p.2.1) (continuous_fst.comp continuous_snd) ((j₁.1 : ℝ) + 1)
                (fun p hp => (gridObstacle_mem_nbhd_bounds A B ε i₁ j₁ k₁ hp).2.2.1.2)
                (fun q hq => by
                  linarith [(gridObstacle_mem_nbhd_bounds A B ε i₂ j₂ k₂ hq).2.2.1.1])
                ha hb hconn
            · have hp1 := (gridObstacle_mem_nbhd_bounds A B ε i₁ j₁ k₁ hp).2.2.1.2
              have hq1 := (gridObstacle_mem_nbhd_bounds A B ε i₂ j₂ k₂ hq).2.2.1.1
              linarith
          have hk1 : (k₁.1 : ℝ) - 2 ≤ (k₂.1 : ℝ) := by linarith [(abs_le.mp hkt).2]
          have hk2 : (k₂.1 : ℝ) ≤ (k₁.1 : ℝ) + 2 := by linarith [(abs_le.mp hkt).1]
          have hk1n : k₁.1 - 2 ≤ k₂.1 := by
            by_cases h : 2 ≤ k₁.1
            · have : ((k₁.1 - 2 : ℕ) : ℝ) ≤ (k₂.1 : ℝ) := by
                rw [Nat.cast_sub h, Nat.cast_ofNat]; exact hk1
              exact_mod_cast this
            · omega
          have hk2n : k₂.1 ≤ k₁.1 + 2 := by
            exact_mod_cast (show (k₂.1 : ℝ) ≤ ((k₁.1 + 2 : ℕ) : ℝ) by push_cast; exact hk2)
          have hixn : i₁.1 - 2 ≤ i₂.1 := by
            by_cases h : 2 ≤ i₁.1
            · have : ((i₁.1 - 2 : ℕ) : ℝ) ≤ (i₂.1 : ℝ) := by
                rw [Nat.cast_sub h, Nat.cast_ofNat]; exact hix
              exact_mod_cast this
            · omega
          have hjyn : j₂.1 ≤ j₁.1 + 2 := by
            exact_mod_cast (show (j₂.1 : ℝ) ≤ ((j₁.1 + 2 : ℕ) : ℝ) by push_cast; exact hjy)
          exact ⟨hk1n, hk2n, hixn, hjyn⟩
        by_cases hstripX : i₂.1 ≤ i₁.1 + 2
        · right; left
          simp only [List.mem_append]; left; left; left; left; left; right
          rw [List.mem_flatMap]; refine ⟨k₂, (mem_window5_iff k₂).mpr ⟨hbounds.1, hbounds.2.1⟩, ?_⟩
          rw [List.mem_flatMap]; refine ⟨i₂, (mem_window5_iff i₂).mpr ⟨hbounds.2.2.1, hstripX⟩, ?_⟩
          rw [List.mem_filterMap]; refine ⟨j₂, List.mem_finRange j₂, ?_⟩
          rw [ite_eq_left hr]
        · by_cases hstripY : j₁.1 - 2 ≤ j₂.1
          · right; left
            simp only [List.mem_append]; left; left; left; left; right
            rw [List.mem_flatMap]
            refine ⟨k₂, (mem_window5_iff k₂).mpr ⟨hbounds.1, hbounds.2.1⟩, ?_⟩
            rw [List.mem_flatMap]
            refine ⟨j₂, (mem_window5_iff j₂).mpr ⟨hstripY, hbounds.2.2.2⟩, ?_⟩
            rw [List.mem_filterMap]; refine ⟨i₂, List.mem_finRange i₂, ?_⟩
            rw [ite_eq_left hr]
          · have hi3 : i₁.1 + 3 ≤ i₂.1 := by omega
            have hj3 : j₂.1 + 3 ≤ j₁.1 := by omega
            by_cases hk0 : k₂ = k₁
            · left; exact ⟨hk0, by omega, by omega⟩
            · right; right
              have hkne : k₂.1 ≠ k₁.1 := fun h => hk0 (Fin.ext h)
              have hcases : k₂.1 = k₁.1 + 1 ∨ k₂.1 = k₁.1 + 2 ∨
                  (1 ≤ k₁.1 ∧ k₂.1 = k₁.1 - 1) ∨ (2 ≤ k₁.1 ∧ k₂.1 = k₁.1 - 2) := by omega
              rcases hcases with h1 | h2 | ⟨hge1, h3⟩ | ⟨hge2, h4⟩
              · have hklt : k₁.1 + 1 < T + 1 := by omega
                have hkeq : k₂ = ⟨k₁.1 + 1, hklt⟩ := Fin.ext h1
                subst hkeq
                obtain ⟨i', j', hmem, hi', hj'⟩ :=
                  (hParetoSoundLo ⟨k₁.1 + 1, hklt⟩ (by dsimp only; omega)).2.1 i₂ j₂ hi3 hj3 hr
                refine ⟨i', j', ?_, hi', hj'⟩
                simp only [List.mem_append]; left; left; left; right
                dsimp only [P1]; rw [dite_eq_left hklt]; exact hmem
              · have hklt : k₁.1 + 2 < T + 1 := by omega
                have hkeq : k₂ = ⟨k₁.1 + 2, hklt⟩ := Fin.ext h2
                subst hkeq
                obtain ⟨i', j', hmem, hi', hj'⟩ :=
                  (hParetoSoundLo ⟨k₁.1 + 2, hklt⟩ (by dsimp only; omega)).2.1 i₂ j₂ hi3 hj3 hr
                refine ⟨i', j', ?_, hi', hj'⟩
                simp only [List.mem_append]; left; left; right
                dsimp only [P2]; rw [dite_eq_left hklt]; exact hmem
              · have hkeq : k₂ = ⟨k₁.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k₁.2⟩ :=
                  Fin.ext (by dsimp only; omega)
                rw [hkeq] at hr ⊢
                obtain ⟨i', j', hmem, hi', hj'⟩ :=
                  (hParetoSoundHi ⟨k₁.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k₁.2⟩
                    (by dsimp only; omega)).2.1 i₂ j₂ hi3 hj3 hr
                refine ⟨i', j', ?_, hi', hj'⟩
                simp only [List.mem_append]; left; right
                dsimp only [M1]; rw [dite_eq_left hge1]; exact hmem
              · have hkeq : k₂ = ⟨k₁.1 - 2, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k₁.2⟩ :=
                  Fin.ext (by dsimp only; omega)
                rw [hkeq] at hr ⊢
                obtain ⟨i', j', hmem, hi', hj'⟩ :=
                  (hParetoSoundHi ⟨k₁.1 - 2, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k₁.2⟩
                    (by dsimp only; omega)).2.1 i₂ j₂ hi3 hj3 hr
                refine ⟨i', j', ?_, hi', hj'⟩
                simp only [List.mem_append]; right
                dsimp only [M2]; rw [dite_eq_left hge2]; exact hmem
      · simp only [List.length_append]
        have hP1 := hP1_len.1; have hP2 := hP2_len.1; have hM1 := hM1_len.1; have hM2 := hM2_len.1
        omega
      · have hP1 := hP1_len.2; have hP2 := hP2_len.2; have hM1 := hM1_len.2; have hM2 := hM2_len.2
        omega
  -- Aggregate `buildGridAdjK` spec
  set B_time := 25 * (P + Q + 2) + 4 * ((Q + 1) * (6 * Nat.clog 2 (P + 1) + 8) + 1) + 4
  have hAdjI : ∀ k j m (hm : m ≤ P + 1),
      (∀ (i : Fin (P + 1)), i.1 < m →
        (buildGridAdjI A B ε gridLo gridHi k j m hm).ret i =
          (gridNodeEdgesTimeM A B ε gridLo gridHi i j k).ret) ∧
      (buildGridAdjI A B ε gridLo gridHi k j m hm).time ≤ m * B_time := by
    intro k j m
    induction m with
    | zero => intro _; simp [buildGridAdjI]
    | succ m ih =>
      intro hm
      obtain ⟨ih1, ih2⟩ := ih (Nat.le_of_succ_le hm)
      dsimp only [buildGridAdjI]
      simp only [ret_bind, ret_pure, time_bind, time_pure, add_zero]
      have hst := (hEdgeStep ⟨m, hm⟩ j k).2.2.2.2.2
      refine ⟨fun i hi => ?_, ?_⟩
      · by_cases hlt : i.1 < m
        · rw [ite_eq_left hlt]; exact ih1 i hlt
        · rw [ite_eq_right hlt]
          have heq : i = ⟨m, hm⟩ := Fin.ext (by dsimp only; omega); rw [heq]
      · have hdist : (m + 1) * B_time = m * B_time + B_time := by ring
        omega
  have hAdjJ : ∀ k m (hm : m ≤ Q + 1),
      (∀ (j : Fin (Q + 1)) (i : Fin (P + 1)), j.1 < m →
        (buildGridAdjJ A B ε gridLo gridHi k m hm).ret j i =
          (gridNodeEdgesTimeM A B ε gridLo gridHi i j k).ret) ∧
      (buildGridAdjJ A B ε gridLo gridHi k m hm).time ≤ m * ((P + 1) * B_time) := by
    intro k m
    induction m with
    | zero => intro _; simp [buildGridAdjJ]
    | succ m ih =>
      intro hm
      obtain ⟨ih1, ih2⟩ := ih (Nat.le_of_succ_le hm)
      dsimp only [buildGridAdjJ]
      simp only [ret_bind, ret_pure, time_bind, time_pure, add_zero]
      obtain ⟨hr1, hr2⟩ := hAdjI k ⟨m, hm⟩ (P + 1) le_rfl
      refine ⟨fun j i hj => ?_, ?_⟩
      · by_cases hlt : j.1 < m
        · rw [ite_eq_left hlt]; exact ih1 j i hlt
        · rw [ite_eq_right hlt]
          have heq : j = ⟨m, hm⟩ := Fin.ext (by dsimp only; omega); rw [heq]; exact hr1 i i.2
      · have hdist : (m + 1) * ((P + 1) * B_time) = m * ((P + 1) * B_time) + (P + 1) * B_time := by
          ring
        omega
  have hAdjK : ∀ m (hm : m ≤ T + 1),
      (∀ (k : Fin (T + 1)) (j : Fin (Q + 1)) (i : Fin (P + 1)), k.1 < m →
        (buildGridAdjK A B ε gridLo gridHi m hm).ret k j i =
          (gridNodeEdgesTimeM A B ε gridLo gridHi i j k).ret) ∧
      (buildGridAdjK A B ε gridLo gridHi m hm).time ≤ m * ((Q + 1) * ((P + 1) * B_time)) := by
    intro m
    induction m with
    | zero => intro _; simp [buildGridAdjK]
    | succ m ih =>
      intro hm
      obtain ⟨ih1, ih2⟩ := ih (Nat.le_of_succ_le hm)
      dsimp only [buildGridAdjK]
      simp only [ret_bind, ret_pure, time_bind, time_pure, add_zero]
      obtain ⟨hr1, hr2⟩ := hAdjJ ⟨m, hm⟩ (Q + 1) le_rfl
      refine ⟨fun k j i hk => ?_, ?_⟩
      · by_cases hlt : k.1 < m
        · rw [ite_eq_left hlt]; exact ih1 k j i hlt
        · rw [ite_eq_right hlt]
          have heq : k = ⟨m, hm⟩ := Fin.ext (by dsimp only; omega); rw [heq]; exact hr1 j i j.2
      · have hdist : (m + 1) * ((Q + 1) * ((P + 1) * B_time)) =
            m * ((Q + 1) * ((P + 1) * B_time)) + (Q + 1) * ((P + 1) * B_time) := by ring
        omega
  obtain ⟨hgAdj_eq, hgAdj_time⟩ := hAdjK (T + 1) le_rfl
  set dEdges : List (ObsNode P Q T) :=
    (List.finRange (P + 1)).flatMap fun i =>
      (List.finRange (Q + 1)).flatMap fun j =>
        (List.finRange (T + 1)).filterMap fun k =>
          if obsRel (obsD P Q) (gridObstacle A B ε i j k) then some (.grid i j k) else none
  set gAdj := (buildGridAdjK A B ε gridLo gridHi (T + 1) le_rfl).ret
  set adj : ObsNode P Q T → List (ObsNode P Q T) := fun v =>
    match v with
    | .nodeD => dEdges
    | .nodeU => []
    | .grid i j k => gAdj k j i
  have hAdj_grid : ∀ i j k,
      adj (.grid i j k) = (gridNodeEdgesTimeM A B ε gridLo gridHi i j k).ret :=
    fun i j k => hgAdj_eq k j i k.2
  -- Graph reachability equivalence: `AdjReachable adj .nodeD .nodeU ↔ obsRelTrans C.all d u`
  set C := gridObstacleCover A B ε
  have hreach_iff : AdjReachable adj .nodeD .nodeU ↔ obsRelTrans C.all (obsD P Q) (obsU P Q) := by
    constructor
    · -- Soundness via the dummy-tracking invariant
      let SInv (v : ObsNode P Q T) : Prop :=
        v = .nodeD ∨
        (v.isNonDummy A B ε ∧ obsRelTrans C.all (obsD P Q) (v.toSet A B ε)) ∨
        ∃ (i₀ i : Fin (P + 1)) (j₀ j : Fin (Q + 1)) (k : Fin (T + 1)),
          v = .grid i j k ∧ i₀.1 ≤ i.1 ∧ j.1 ≤ j₀.1 ∧
          ((i₀ : ℝ), (j₀ : ℝ), (k : ℝ)) ∉ freeSpace3D A B ε ∧
          obsRelTrans C.all (obsD P Q) (gridObstacle A B ε i₀ j₀ k)
      have hpres : ∀ u v, SInv u → v ∈ adj u → SInv v := by
        intro u v hu huv
        cases u with
        | nodeD =>
          dsimp only [adj, dEdges] at huv
          rw [List.mem_flatMap] at huv; obtain ⟨i, _, huv⟩ := huv
          rw [List.mem_flatMap] at huv; obtain ⟨j, _, huv⟩ := huv
          rw [List.mem_filterMap] at huv; obtain ⟨k, _, hsome⟩ := huv
          split_ifs at hsome with hr
          · cases hsome
            right; left
            refine ⟨(ObsNode.isNonDummy_iff_nonempty A B ε (.grid i j k)).mpr
              (by rw [ObsNode.toSet_grid]; exact (obsRel_nonempty hr).2),
              by rw [ObsNode.toSet_grid]
                 exact obsRelTrans_single (obsRelOn_iff.mpr
                  ⟨by simpa only [ObsNode.toSet_nodeD] using ObsNode.toSet_mem_all A B ε .nodeD,
                    by simpa only [ObsNode.toSet_grid] using
                      ObsNode.toSet_mem_all A B ε (.grid i j k), hr⟩)⟩
        | nodeU => cases huv
        | grid i j k =>
          rw [hAdj_grid] at huv
          have hstep := (hEdgeStep i j k).2.2.1 v huv
          have hE0_step : ∀ (i' : Fin (P + 1)) (j' : Fin (Q + 1)),
              i.1 ≤ i'.1 → j'.1 ≤ j.1 → v = .grid i' j' k → SInv v := by
            intro i' j' hi' hj' hv
            subst hv
            have hanc : ∃ (i₀ : Fin (P + 1)) (j₀ : Fin (Q + 1)),
                i₀.1 ≤ i'.1 ∧ j'.1 ≤ j₀.1 ∧
                ((i₀ : ℝ), (j₀ : ℝ), (k : ℝ)) ∉ freeSpace3D A B ε ∧
                obsRelTrans C.all (obsD P Q) (gridObstacle A B ε i₀ j₀ k) := by
              rcases hu with hD | ⟨hnd, htr⟩ | ⟨i₀, i'', j₀, j'', k'', heq, h1, h2, hnd, htr⟩
              · cases hD
              · rw [ObsNode.isNonDummy_grid] at hnd
                rw [ObsNode.toSet_grid] at htr
                exact ⟨i, j, hi', hj', hnd, htr⟩
              · cases heq; exact ⟨i₀, j₀, h1.trans hi', hj'.trans h2, hnd, htr⟩
            obtain ⟨i₀, j₀, hi₀, hj₀, hnd₀, htr₀⟩ := hanc
            by_cases hnd' : ((i' : ℝ), (j' : ℝ), (k : ℝ)) ∉ freeSpace3D A B ε
            · right; left
              refine ⟨(ObsNode.isNonDummy_grid A B ε i' j' k).mpr hnd', ?_⟩
              rw [ObsNode.toSet_grid]
              have hrel0 : obsRel (gridObstacle A B ε i₀ j₀ k) (gridObstacle A B ε i' j' k) :=
                obsRel_iff.mpr (Or.inr ⟨((i₀ : ℝ), (j₀ : ℝ), (k : ℝ)),
                  mem_gridObstacle_self A B ε i₀ j₀ k hnd₀,
                  ((i' : ℝ), (j' : ℝ), (k : ℝ)), mem_gridObstacle_self A B ε i' j' k hnd',
                  Nat.cast_le.mpr hi₀, Nat.cast_le.mpr hj₀, rfl⟩)
              exact obsRelTrans_tail htr₀ (obsRelOn_iff.mpr
                ⟨by simpa only [ObsNode.toSet_grid] using
                    ObsNode.toSet_mem_all A B ε (.grid i₀ j₀ k),
                  by simpa only [ObsNode.toSet_grid] using
                    ObsNode.toSet_mem_all A B ε (.grid i' j' k), hrel0⟩)
            · right; right; exact ⟨i₀, i', j₀, j', k, rfl, hi₀, hj₀, hnd₀, htr₀⟩
          rcases hstep with ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨hnd_u, hnd_v, hr⟩
          · exact hE0_step ⟨i.1 + 1, h⟩ j (Nat.le_succ _) le_rfl rfl
          · exact hE0_step i ⟨j.1 - 1, by omega⟩ le_rfl (by dsimp only; omega) rfl
          · right; left
            refine ⟨hnd_v, ?_⟩
            have htr_u : obsRelTrans C.all (obsD P Q) (gridObstacle A B ε i j k) := by
              rcases hu with hD | ⟨_, htr⟩ | ⟨i₀, _, j₀, _, _, heq, hi₀, hj₀, hnd₀, htr₀⟩
              · cases hD
              · rwa [ObsNode.toSet_grid] at htr
              · cases heq
                have hrel0 : obsRel (gridObstacle A B ε i₀ j₀ k) (gridObstacle A B ε i j k) :=
                  obsRel_iff.mpr (Or.inr ⟨((i₀ : ℝ), (j₀ : ℝ), (k : ℝ)),
                    mem_gridObstacle_self A B ε i₀ j₀ k hnd₀,
                    ((i : ℝ), (j : ℝ), (k : ℝ)), mem_gridObstacle_self A B ε i j k hnd_u,
                    Nat.cast_le.mpr hi₀, Nat.cast_le.mpr hj₀, rfl⟩)
                exact obsRelTrans_tail htr₀ (obsRelOn_iff.mpr
                  ⟨by simpa only [ObsNode.toSet_grid] using
                      ObsNode.toSet_mem_all A B ε (.grid i₀ j₀ k),
                    by simpa only [ObsNode.toSet_grid] using
                      ObsNode.toSet_mem_all A B ε (.grid i j k), hrel0⟩)
            exact obsRelTrans_tail htr_u (obsRelOn_iff.mpr
              ⟨by simpa only [ObsNode.toSet_grid] using ObsNode.toSet_mem_all A B ε (.grid i j k),
                ObsNode.toSet_mem_all A B ε v, hr⟩)
      intro hreach
      have hU : SInv .nodeU :=
        hreach.tail_induction_on (Or.inl rfl) (fun huv ih => hpres _ _ ih huv)
      rcases hU with h1 | ⟨_, htr⟩ | ⟨_, _, _, _, _, h2, _⟩
      · cases h1
      · rwa [ObsNode.toSet_nodeU] at htr
      · cases h2
    · -- Completeness: every `obsRelTrans` chain from `d` lifts to a path in `adj`
      have hE0_all : ∀ {i₁ i₂ : Fin (P + 1)} {j₁ j₂ : Fin (Q + 1)} (k : Fin (T + 1)),
          i₁.1 ≤ i₂.1 → j₂.1 ≤ j₁.1 →
          AdjReachable adj (.grid i₁ j₁ k) (.grid i₂ j₂ k) :=
        fun k hi hj => adjReachable_E0
          (fun i j k h => by rw [hAdj_grid]; exact (hEdgeStep i j k).1 h)
          (fun i j k h => by rw [hAdj_grid]; exact (hEdgeStep i j k).2.1 h) k hi hj
      have hmem_dEdges : ∀ (i : Fin (P + 1)) (j : Fin (Q + 1)) (k : Fin (T + 1)),
          obsRel (obsD P Q) (gridObstacle A B ε i j k) → .grid i j k ∈ adj .nodeD := by
        intro i j k hr
        dsimp only [adj, dEdges]
        rw [List.mem_flatMap]; refine ⟨i, List.mem_finRange i, ?_⟩
        rw [List.mem_flatMap]; refine ⟨j, List.mem_finRange j, ?_⟩
        rw [List.mem_filterMap]; refine ⟨k, List.mem_finRange k, ?_⟩
        rw [ite_eq_left hr]
      intro htr
      have hind : (∃ v : ObsNode P Q T, v.toSet A B ε = obsU P Q ∧ AdjReachable adj .nodeD v) ∨
          AdjReachable adj .nodeD .nodeU := by
        refine obsRelTrans_tail_induction_on
          (P := fun b =>
            (∃ v : ObsNode P Q T, v.toSet A B ε = b ∧ AdjReachable adj .nodeD v) ∨
            AdjReachable adj .nodeD .nodeU) htr ?_ ?_
        · intro y h1
          rcases obsRelOn_iff.mp h1 with ⟨_, hy_all, hrel⟩
          rw [C.mem_all_iff, gridObstacleCover_inner_eq] at hy_all
          rcases hy_all with rfl | rfl | ⟨⟨i, j, k⟩, rfl⟩
          · exact absurd hrel (not_obsRel_obsD_obsU P Q)
          · exact Or.inl ⟨.nodeD, ObsNode.toSet_nodeD A B ε, AdjReachable.refl⟩
          · exact Or.inl ⟨.grid i j k, ObsNode.toSet_grid A B ε i j k,
              AdjReachable.single (hmem_dEdges i j k hrel)⟩
        · intro y z _ hyz ih
          rcases ih with ⟨u, rfl, hDu⟩ | hU
          · rcases obsRelOn_iff.mp hyz with ⟨_, hz_all, hrel⟩
            rw [C.mem_all_iff, gridObstacleCover_inner_eq] at hz_all
            cases u with
            | nodeU => exact Or.inr hDu
            | nodeD =>
              rw [ObsNode.toSet_nodeD] at hrel
              rcases hz_all with rfl | rfl | ⟨⟨i, j, k⟩, rfl⟩
              · exact absurd hrel (not_obsRel_obsD_obsU P Q)
              · exact Or.inl ⟨.nodeD, ObsNode.toSet_nodeD A B ε, AdjReachable.refl⟩
              · exact Or.inl ⟨.grid i j k, ObsNode.toSet_grid A B ε i j k,
                  AdjReachable.single (hmem_dEdges i j k hrel)⟩
            | grid i₁ j₁ k₁ =>
              rw [ObsNode.toSet_grid] at hrel
              have hnd₁ : ((i₁ : ℝ), (j₁ : ℝ), (k₁ : ℝ)) ∉ freeSpace3D A B ε :=
                (gridObstacle_nonempty_iff A B ε i₁ j₁ k₁).mp (obsRel_nonempty hrel).1
              rcases hz_all with rfl | rfl | ⟨⟨i₂, j₂, k₂⟩, rfl⟩
              · right
                have hmemU : .nodeU ∈ adj (.grid i₁ j₁ k₁) := by
                  rw [hAdj_grid]; exact ((hEdgeStep i₁ j₁ k₁).2.2.2.1 hnd₁).1 hrel
                exact hDu.tail hmemU
              · exact Or.inl ⟨.nodeD, ObsNode.toSet_nodeD A B ε, AdjReachable.refl⟩
              · left
                refine ⟨.grid i₂ j₂ k₂, ObsNode.toSet_grid A B ε i₂ j₂ k₂, ?_⟩
                rcases ((hEdgeStep i₁ j₁ k₁).2.2.2.1 hnd₁).2 i₂ j₂ k₂ hrel with
                  ⟨rfl, hi, hj⟩ | hmem | ⟨i', j', hmem, hi', hj'⟩
                · exact hDu.trans (hE0_all k₂ hi hj)
                · rw [← hAdj_grid] at hmem; exact hDu.tail hmem
                · rw [← hAdj_grid] at hmem
                  exact (hDu.tail hmem).trans (hE0_all k₂ hi' hj')
          · exact Or.inr hU
      rcases hind with ⟨v, hv, hDv⟩ | hU
      · rw [ObsNode.eq_nodeU_of_toSet_eq_obsU A B ε hv] at hDv; exact hDv
      · exact hU
  -- Combine correctness and time bound
  have h_dfs := dfsTimeM_spec adj .nodeD .nodeU
  have hdEdges_len : dEdges.length ≤ (P + 1) * (Q + 1) * (T + 1) := by
    have h1 : ∀ i ∈ List.finRange (P + 1),
        ((List.finRange (Q + 1)).flatMap fun j => (List.finRange (T + 1)).filterMap fun k =>
          if obsRel (obsD P Q) (gridObstacle A B ε i j k) then some (ObsNode.grid i j k)
          else none).length ≤ (Q + 1) * (T + 1) := fun i _ =>
      (list_flatMap_length_le' (List.finRange (Q + 1)) _ (T + 1) fun j _ =>
        (List.length_filterMap_le _ _).trans (by rw [List.length_finRange])).trans
        (by rw [List.length_finRange])
    exact (list_flatMap_length_le' (List.finRange (P + 1)) _ ((Q + 1) * (T + 1)) h1).trans
      (by rw [List.length_finRange]; exact le_of_eq (mul_assoc _ _ _).symm)
  have h_dfs_sum : ∑ v : ObsNode P Q T, (2 * (adj v).length + 1) ≤
      2 * ((P + 1) * (Q + 1) * (T + 1)) + 2 +
        (P + 1) * (Q + 1) * (T + 1) * (50 * (P + 1) + 58 * (Q + 1) + 7) := by
    rw [ObsNode.sum_eq]
    have hgrid_sum : ∑ p : Fin (P + 1) × Fin (Q + 1) × Fin (T + 1),
        (2 * (adj (.grid p.1 p.2.1 p.2.2)).length + 1) ≤
        (P + 1) * (Q + 1) * (T + 1) * (50 * (P + 1) + 58 * (Q + 1) + 7) := by
      calc ∑ p : Fin (P + 1) × Fin (Q + 1) × Fin (T + 1),
            (2 * (adj (.grid p.1 p.2.1 p.2.2)).length + 1)
          ≤ ∑ _p : Fin (P + 1) × Fin (Q + 1) × Fin (T + 1),
              (50 * (P + 1) + 58 * (Q + 1) + 7) := by
            refine Finset.sum_le_sum fun p _ => ?_
            rw [hAdj_grid]
            have hlen := (hEdgeStep p.1 p.2.1 p.2.2).2.2.2.2.1
            omega
        _ = (P + 1) * (Q + 1) * (T + 1) * (50 * (P + 1) + 58 * (Q + 1) + 7) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
              smul_eq_mul]
            ring
    have hD : adj .nodeD = dEdges := rfl
    have hU : adj .nodeU = [] := rfl
    rw [hD, hU, List.length_nil]
    omega
  dsimp only; unfold syncDynDecideTimeM; dsimp only
  simp only [ret_bind, ret_pure, time_bind, time_tick, time_pure, add_zero]
  constructor
  · change ((!(dfsTimeM adj .nodeU ∅ [.nodeD]).ret) = true) ↔ syncDynFrechetDist A B ≤ ε
    rw [Bool.not_eq_true', Bool.eq_false_iff]
    exact (not_congr (h_dfs.1.trans (hreach_iff.trans (thm_fdrel hP hQ C).symm))).trans not_lt
  · set N := (P + 1) * (Q + 1) * (T + 1)
    have hLo_t : (buildSliceGridsLoop (n := Q + 1) (m := P + 1) (Nat.zero_lt_succ P) MLo (T + 1)
        le_rfl).time ≤ 2 * N := by
      have h := hLo_spec.2
      have heq : 2 * (T + 1) * (Q + 1) * (P + 1) = 2 * N := by dsimp only [N]; ring
      omega
    have hHi_t : (buildSliceGridsLoop (n := Q + 1) (m := P + 1) (Nat.zero_lt_succ P) MHi (T + 1)
        le_rfl).time ≤ 2 * N := by
      have h := hHi_spec.2
      have heq : 2 * (T + 1) * (Q + 1) * (P + 1) = 2 * N := by dsimp only [N]; ring
      omega
    have hAdj_t : (buildGridAdjK A B ε gridLo gridHi (T + 1) le_rfl).time ≤ N * B_time := by
      have heq : (T + 1) * ((Q + 1) * ((P + 1) * B_time)) = N * B_time := by dsimp only [N]; ring
      omega
    have hB_le : B_time ≤ 25 * (P + 1) + (Q + 1) * (24 * Nat.clog 2 (P + 1) + 57) + 8 := by
      dsimp only [B_time]; ring_nf; omega
    have hstep_comb :
        2 * N + 2 * N + (N + 1) + N * B_time +
          (1 + (2 * N + 2 + N * (50 * (P + 1) + 58 * (Q + 1) + 7))) ≤
        N * (100 * (P + 1) + (Q + 1) * (24 * Nat.clog 2 (P + 1) + 120)) + 10 := by
      have hB_mul : N * B_time ≤
          N * (25 * (P + 1) + (Q + 1) * (24 * Nat.clog 2 (P + 1) + 57) + 8) :=
        Nat.mul_le_mul_left N hB_le
      have hinner : 75 * (P + 1) + (Q + 1) * (24 * Nat.clog 2 (P + 1) + 115) + 22 ≤
          100 * (P + 1) + (Q + 1) * (24 * Nat.clog 2 (P + 1) + 120) := by
        have : 22 ≤ 25 * (P + 1) := by omega
        have : (Q + 1) * (24 * Nat.clog 2 (P + 1) + 115) ≤
            (Q + 1) * (24 * Nat.clog 2 (P + 1) + 120) :=
          Nat.mul_le_mul_left (Q + 1) (by omega)
        omega
      have hmul := Nat.mul_le_mul_left N hinner
      have hrew : 2 * N + 2 * N + (N + 1) +
            N * (25 * (P + 1) + (Q + 1) * (24 * Nat.clog 2 (P + 1) + 57) + 8) +
            (1 + (2 * N + 2 + N * (50 * (P + 1) + 58 * (Q + 1) + 7))) =
          N * (75 * (P + 1) + (Q + 1) * (24 * Nat.clog 2 (P + 1) + 115) + 22) + 4 := by ring
      omega
    have hdfs_t := h_dfs.2
    change (buildSliceGridsLoop (n := Q + 1) (m := P + 1) (Nat.zero_lt_succ P) MLo (T + 1)
        le_rfl).time +
      ((buildSliceGridsLoop (n := Q + 1) (m := P + 1) (Nat.zero_lt_succ P) MHi (T + 1)
        le_rfl).time +
      ((N + 1) + ((buildGridAdjK A B ε gridLo gridHi (T + 1) le_rfl).time +
      (dfsTimeM adj .nodeU ∅ [.nodeD]).time))) ≤ _
    omega

theorem syncDynDecideTimeM_ret {P Q T : ℕ} (hP : 0 < P) (hQ : 0 < Q)
    (A : QuadMesh P T E) (B : QuadMesh Q T E) (ε : ℝ) :
    (syncDynDecideTimeM hP hQ A B ε).ret = true ↔ syncDynFrechetDist A B ≤ ε :=
  (syncDynDecideTimeM_spec hP hQ A B ε).1

theorem syncDynDecideTimeM_time_le {P Q T : ℕ} (hP : 0 < P) (hQ : 0 < Q)
    (A : QuadMesh P T E) (B : QuadMesh Q T E) (ε : ℝ) :
    (syncDynDecideTimeM hP hQ A B ε).time ≤
      (P + 1) * (Q + 1) * (T + 1) *
        (100 * (P + 1) + (Q + 1) * (24 * Nat.clog 2 (P + 1) + 120)) + 10 :=
  (syncDynDecideTimeM_spec hP hQ A B ε).2

private theorem clog_two_cast_le {m : ℕ} (hm : 2 ≤ m) :
    (Nat.clog 2 m : ℝ) ≤ Real.log (m : ℝ) / Real.log 2 + 1 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hc_pos : 1 ≤ Nat.clog 2 m := by
    have : 0 < Nat.clog 2 m := Nat.clog_pos one_lt_two (by omega)
    omega
  have hlt : 2 ^ (Nat.clog 2 m - 1) < m :=
    (Nat.lt_clog_iff_pow_lt one_lt_two).mp (by omega)
  have hltR : ((2 : ℝ) ^ (Nat.clog 2 m - 1)) ≤ (m : ℝ) := by
    exact_mod_cast hlt.le
  have hlog := Real.log_le_log (by positivity) hltR
  rw [Real.log_pow] at hlog
  have hsub : ((Nat.clog 2 m - 1 : ℕ) : ℝ) = (Nat.clog 2 m : ℝ) - 1 := by
    rw [Nat.cast_sub hc_pos, Nat.cast_one]
  rw [hsub] at hlog
  have hdiv : (Nat.clog 2 m : ℝ) - 1 ≤ Real.log (m : ℝ) / Real.log 2 :=
    (le_div_iff₀ hlog2).mpr hlog
  linarith

/-- **Theorem `thm:small` (`main.tex:579`)**: For `Q ≤ P`, `syncDynDecideTimeM` decides whether
`syncDynFrechetDist A B ≤ ε` in `O(P³ T log P)` time. -/
theorem thm_small_costIsBigO :
    Cslib.CostIsBigO Filter.atTop
      (fun n : ℕ × ℕ => (n.1 : ℝ) ^ 3 * (n.2 : ℝ) * Real.log (n.1 : ℝ))
      (fun x : Σ p : ℕ × ℕ,
        Σ Q : ℕ, PLift (0 < p.1 ∧ 0 < Q ∧ Q ≤ p.1) ×
          QuadMesh p.1 p.2 E × QuadMesh Q p.2 E × ℝ => x.1)
      (fun x => (syncDynDecideTimeM x.2.2.1.down.1 x.2.2.1.down.2.1
        x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2).time) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine Cslib.CostIsBigO.of_le_nat
    (F := fun n : ℕ × ℕ =>
      (n.1 + 1) * (n.1 + 1) * (n.2 + 1) *
        (100 * (n.1 + 1) + (n.1 + 1) * (24 * Nat.clog 2 (n.1 + 1) + 120)) + 10)
    ?_ ?_ ?_
  · intro a b hab
    have h1 : a.1 ≤ b.1 := hab.1
    have h2 : a.2 ≤ b.2 := hab.2
    dsimp only
    have hclog := Nat.clog_monotone 2 (Nat.add_le_add_right h1 1)
    gcongr
  · refine Asymptotics.IsBigO.of_bound (4700 / Real.log 2) ?_
    filter_upwards [Filter.eventually_ge_atTop ((2, 1) : ℕ × ℕ)] with n hn
    have hP : 2 ≤ n.1 := hn.1
    have hT : 1 ≤ n.2 := hn.2
    have hlogP_ge : Real.log 2 ≤ Real.log (n.1 : ℝ) :=
      Real.log_le_log (by positivity) (by exact_mod_cast hP)
    have hlogP_nn : 0 ≤ Real.log (n.1 : ℝ) := by linarith
    have hP_ge2 : (2 : ℝ) ≤ (n.1 : ℝ) := by exact_mod_cast hP
    have hT_ge1 : (1 : ℝ) ≤ (n.2 : ℝ) := by exact_mod_cast hT
    have hclog := clog_two_cast_le (m := n.1 + 1) (by omega)
    have hlogP1 : Real.log ((n.1 + 1 : ℕ) : ℝ) ≤ Real.log (n.1 : ℝ) + Real.log 2 := by
      have hle : ((n.1 + 1 : ℕ) : ℝ) ≤ 2 * (n.1 : ℝ) := by push_cast; linarith
      have h := Real.log_le_log (by positivity) hle
      rw [Real.log_mul (by positivity) (by positivity)] at h
      linarith
    have hclog_bd : (Nat.clog 2 (n.1 + 1) : ℝ) ≤ (3 / Real.log 2) * Real.log (n.1 : ℝ) := by
      have h1 : Real.log ((n.1 + 1 : ℕ) : ℝ) / Real.log 2 ≤
          Real.log (n.1 : ℝ) / Real.log 2 + 1 := by
        rw [div_le_iff₀ hlog2]
        have heq : (Real.log (n.1 : ℝ) / Real.log 2 + 1) * Real.log 2 =
            Real.log (n.1 : ℝ) + Real.log 2 := by field_simp [hlog2.ne']
        linarith
      have h2 : (1 : ℝ) ≤ Real.log (n.1 : ℝ) / Real.log 2 :=
        (le_div_iff₀ hlog2).mpr (by linarith)
      have h3 : (3 / Real.log 2) * Real.log (n.1 : ℝ) =
          3 * (Real.log (n.1 : ℝ) / Real.log 2) := by ring
      linarith
    have h1_le_ratio : (1 : ℝ) ≤ (1 / Real.log 2) * Real.log (n.1 : ℝ) := by
      have h := (le_div_iff₀ hlog2).mpr (by linarith : 1 * Real.log 2 ≤ Real.log (n.1 : ℝ))
      have heq : (1 / Real.log 2) * Real.log (n.1 : ℝ) = Real.log (n.1 : ℝ) / Real.log 2 := by ring
      linarith
    have hP1_le : (n.1 : ℝ) + 1 ≤ 2 * (n.1 : ℝ) := by linarith
    have hT1_le : (n.2 : ℝ) + 1 ≤ 2 * (n.2 : ℝ) := by linarith
    rw [Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg (mul_nonneg (by positivity) hlogP_nn)]
    push_cast
    have hinner : 100 * ((n.1 : ℝ) + 1) + ((n.1 : ℝ) + 1) *
        (24 * (Nat.clog 2 (n.1 + 1) : ℝ) + 120) ≤
        ((n.1 : ℝ) + 1) * ((292 / Real.log 2) * Real.log (n.1 : ℝ)) := by
      have hc : 100 + (24 * (Nat.clog 2 (n.1 + 1) : ℝ) + 120) ≤
          (292 / Real.log 2) * Real.log (n.1 : ℝ) := by
        have h220 : (220 : ℝ) ≤ (220 / Real.log 2) * Real.log (n.1 : ℝ) := by
          have hmul := mul_le_mul_of_nonneg_left h1_le_ratio (by norm_num : (0 : ℝ) ≤ 220)
          have hr : (220 : ℝ) * (1 / Real.log 2 * Real.log (n.1 : ℝ)) =
              (220 / Real.log 2) * Real.log (n.1 : ℝ) := by ring
          linarith
        have heq : (292 / Real.log 2) * Real.log (n.1 : ℝ) =
            24 * ((3 / Real.log 2) * Real.log (n.1 : ℝ)) +
              (220 / Real.log 2) * Real.log (n.1 : ℝ) := by ring
        linarith
      have hmul := mul_le_mul_of_nonneg_left hc (by positivity : (0 : ℝ) ≤ (n.1 : ℝ) + 1)
      linarith
    have hcube : ((n.1 : ℝ) + 1) ^ 3 * ((n.2 : ℝ) + 1) ≤ 16 * (n.1 : ℝ) ^ 3 * (n.2 : ℝ) := by
      have hc3 : ((n.1 : ℝ) + 1) ^ 3 ≤ (2 * (n.1 : ℝ)) ^ 3 := by gcongr
      have hm := mul_le_mul hc3 hT1_le (by positivity) (by positivity)
      linarith
    have hmain : ((n.1 : ℝ) + 1) * ((n.1 : ℝ) + 1) * ((n.2 : ℝ) + 1) *
        (100 * ((n.1 : ℝ) + 1) + ((n.1 : ℝ) + 1) * (24 * (Nat.clog 2 (n.1 + 1) : ℝ) + 120)) ≤
        (16 * (n.1 : ℝ) ^ 3 * (n.2 : ℝ)) * ((292 / Real.log 2) * Real.log (n.1 : ℝ)) := by
      calc ((n.1 : ℝ) + 1) * ((n.1 : ℝ) + 1) * ((n.2 : ℝ) + 1) *
            (100 * ((n.1 : ℝ) + 1) + ((n.1 : ℝ) + 1) * (24 * (Nat.clog 2 (n.1 + 1) : ℝ) + 120))
          ≤ ((n.1 : ℝ) + 1) * ((n.1 : ℝ) + 1) * ((n.2 : ℝ) + 1) *
            (((n.1 : ℝ) + 1) * ((292 / Real.log 2) * Real.log (n.1 : ℝ))) :=
            mul_le_mul_of_nonneg_left hinner (by positivity)
        _ = (((n.1 : ℝ) + 1) ^ 3 * ((n.2 : ℝ) + 1)) *
            ((292 / Real.log 2) * Real.log (n.1 : ℝ)) := by ring
        _ ≤ (16 * (n.1 : ℝ) ^ 3 * (n.2 : ℝ)) *
            ((292 / Real.log 2) * Real.log (n.1 : ℝ)) :=
            mul_le_mul_of_nonneg_right hcube (by positivity)
    have h10 : (10 : ℝ) ≤ (10 / Real.log 2) * ((n.1 : ℝ) ^ 3 * (n.2 : ℝ) * Real.log (n.1 : ℝ)) := by
      have hp3 : (1 : ℝ) ≤ (n.1 : ℝ) ^ 3 := by nlinarith
      have hge1 : (1 : ℝ) ≤ (n.1 : ℝ) ^ 3 * (n.2 : ℝ) := by nlinarith
      have h1 := mul_le_mul hge1 h1_le_ratio (by norm_num) (by positivity)
      have h2 := mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 10)
      have hr : (10 : ℝ) * ((n.1 : ℝ) ^ 3 * (n.2 : ℝ) * (1 / Real.log 2 * Real.log (n.1 : ℝ))) =
          (10 / Real.log 2) * ((n.1 : ℝ) ^ 3 * (n.2 : ℝ) * Real.log (n.1 : ℝ)) := by ring
      linarith
    have hcomb : (16 * (n.1 : ℝ) ^ 3 * (n.2 : ℝ)) * ((292 / Real.log 2) * Real.log (n.1 : ℝ)) +
        (10 / Real.log 2) * ((n.1 : ℝ) ^ 3 * (n.2 : ℝ) * Real.log (n.1 : ℝ)) =
        (4682 / Real.log 2) * ((n.1 : ℝ) ^ 3 * (n.2 : ℝ) * Real.log (n.1 : ℝ)) := by ring
    have hterm_nn : 0 ≤ ((n.1 : ℝ) ^ 3 * (n.2 : ℝ) * Real.log (n.1 : ℝ)) / Real.log 2 := by
      positivity
    have h4682 : (4682 / Real.log 2) * ((n.1 : ℝ) ^ 3 * (n.2 : ℝ) * Real.log (n.1 : ℝ)) ≤
        (4700 / Real.log 2) * ((n.1 : ℝ) ^ 3 * (n.2 : ℝ) * Real.log (n.1 : ℝ)) := by
      have h1 : (4682 / Real.log 2) * ((n.1 : ℝ) ^ 3 * (n.2 : ℝ) * Real.log (n.1 : ℝ)) =
          4682 * (((n.1 : ℝ) ^ 3 * (n.2 : ℝ) * Real.log (n.1 : ℝ)) / Real.log 2) := by ring
      have h2 : (4700 / Real.log 2) * ((n.1 : ℝ) ^ 3 * (n.2 : ℝ) * Real.log (n.1 : ℝ)) =
          4700 * (((n.1 : ℝ) ^ 3 * (n.2 : ℝ) * Real.log (n.1 : ℝ)) / Real.log 2) := by ring
      linarith
    linarith [hmain, h10, hcomb, h4682]
  · intro x
    have hQle : x.2.1 ≤ x.1.1 := x.2.2.1.down.2.2
    have ht := syncDynDecideTimeM_time_le x.2.2.1.down.1 x.2.2.1.down.2.1
      x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2
    have hQ1 : x.2.1 + 1 ≤ x.1.1 + 1 := Nat.add_le_add_right hQle 1
    exact ht.trans (by gcongr)

end SparseDecision

end Papers.arxiv_1507_03819
