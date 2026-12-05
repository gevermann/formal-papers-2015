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
public import Papers.arxiv_1507_03819.IdentityAndConvexity

/-!
# Synchronous Constant Decision Algorithm (`O(P Q T)` / `O(P^2 T)`)

This module formalizes the `O(P Q T)` / `O(P^2 T)` Alt–Godau dynamic-programming decision
algorithm for the synchronous constant Fréchet distance in Section 3 (`sec:constant`,
`main.tex:326–334` and Remark 1, `main.tex:357–361`) of Buchin–Ophelders–Speckmann
(`arXiv:1507.03819`):

* `ClosedIccOpt`: optional closed bounded real interval arithmetic (intersection, monotone
  propagation across convex cells, and Cantor-intersection right-continuity).
* `horizLayerIcc`, `vertLayerIcc`, `horizFree2DTimeM`, `vertFree2DTimeM`: layer and 2D free-space
  edge intervals computed in `O(T)` time per edge via Lemma `thm:convexSnap`.
* `syncConstReachPair`, `syncConstReachH`, `syncConstReachV`, `syncConstDecideTimeM`: Alt–Godau
  dynamic program for 2D free-space reachability in `O(P Q T)` time (`O(P^2 T)` for equal-size
  `P × T` meshes).

## Main definitions

* `ClosedIccOpt`: optional closed bounded real interval `[lo, hi]` with `lo ≤ hi`.
* `horizFree2DTimeM`, `vertFree2DTimeM`: `O(T)` edge-interval computations for `F^{2D}_ε`.
* `syncConstDecideTimeM`: `O(P Q T)` time-tracked decision algorithm for `syncConstFrechetDist`.

## Main results

* `toSet_horizFree2D`, `toSet_vertFree2D`: exactness of 2D edge intervals via `thm:convexSnap`.
* `syncConstDecideTimeM_ret_iff`: equivalence between `syncConstDecideTimeM` and the DP spec.
* `syncConstDecide_costIsBigO`: `O(P^2 T)` time bound for equal-size meshes (`main.tex:333`).
* `syncConstDecide_costIsBigO_rect`: `O(P Q T)` time bound for rectangular meshes (Remark 1).

## References

* K. Buchin, T. Ophelders, B. Speckmann, *Computing the Similarity Between Moving Curves*,
  arXiv:1507.03819, Section 3 (`sec:constant`).
-/

public section

namespace Papers.arxiv_1507_03819

open Cslib.Algorithms.Lean

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-! ### Closed Bounded Interval Arithmetic -/

/-- Either the empty set or a nonempty closed interval `[lo, hi]` with `lo ≤ hi`. -/
inductive ClosedIccOpt where
  /-- The empty interval `∅`. -/
  | empty : ClosedIccOpt
  /-- A nonempty closed interval `[lo, hi]` with `lo ≤ hi`. -/
  | interval (lo hi : ℝ) (hle : lo ≤ hi) : ClosedIccOpt

namespace ClosedIccOpt

/-- Underlying subset of `ℝ` represented by a `ClosedIccOpt`. -/
def toSet : ClosedIccOpt → Set ℝ
  | .empty => ∅
  | .interval lo hi _ => Set.Icc lo hi

@[simp]
theorem toSet_empty : ClosedIccOpt.empty.toSet = ∅ := by
  rw [toSet]

@[simp]
theorem toSet_interval (lo hi : ℝ) (hle : lo ≤ hi) :
    (ClosedIccOpt.interval lo hi hle).toSet = Set.Icc lo hi := by
  rw [toSet]

/-- Every `ClosedIccOpt` represents a closed set. -/
theorem isClosed_toSet (I : ClosedIccOpt) : IsClosed I.toSet := by
  cases I with
  | empty => simp [toSet]
  | interval lo hi _ => simp [toSet, isClosed_Icc]

/-- Every `ClosedIccOpt` represents a compact set. -/
theorem isCompact_toSet (I : ClosedIccOpt) : IsCompact I.toSet := by
  cases I with
  | empty => simp [toSet]
  | interval lo hi _ => simp [toSet, isCompact_Icc]

/-- `I.toSet` is nonempty iff `I ≠ .empty`. -/
theorem toSet_nonempty_iff (I : ClosedIccOpt) : I.toSet.Nonempty ↔ I ≠ .empty := by
  cases I with
  | empty => simp [toSet]
  | interval lo hi hle =>
    simp only [toSet, ne_eq, reduceCtorEq, not_false_eq_true, iff_true]
    exact ⟨lo, le_rfl, hle⟩

/-- Extensionality for `ClosedIccOpt` via `toSet`. -/
theorem ext_toSet {I J : ClosedIccOpt} (h : I.toSet = J.toSet) : I = J := by
  cases I with
  | empty =>
    cases J with
    | empty => rfl
    | interval lo hi hle =>
      have hne : (Set.Icc lo hi).Nonempty := ⟨lo, le_rfl, hle⟩
      simp only [toSet] at h
      exact absurd h.symm hne.ne_empty
  | interval lo₁ hi₁ hle₁ =>
    cases J with
    | empty =>
      have hne : (Set.Icc lo₁ hi₁).Nonempty := ⟨lo₁, le_rfl, hle₁⟩
      simp only [toSet] at h
      exact absurd h hne.ne_empty
    | interval lo₂ hi₂ hle₂ =>
      simp only [toSet] at h
      have h1 : lo₁ = lo₂ := by
        have h12 : lo₁ ∈ Set.Icc lo₂ hi₂ := h ▸ ⟨le_rfl, hle₁⟩
        have h21 : lo₂ ∈ Set.Icc lo₁ hi₁ := h.symm ▸ ⟨le_rfl, hle₂⟩
        exact le_antisymm h21.1 h12.1
      have h2 : hi₁ = hi₂ := by
        have h12 : hi₁ ∈ Set.Icc lo₂ hi₂ := h ▸ ⟨hle₁, le_rfl⟩
        have h21 : hi₂ ∈ Set.Icc lo₁ hi₁ := h.symm ▸ ⟨hle₂, le_rfl⟩
        exact le_antisymm h12.2 h21.2
      subst h1; subst h2; rfl

/-- Intersection of two `ClosedIccOpt` intervals. -/
noncomputable def inter (I J : ClosedIccOpt) : ClosedIccOpt :=
  match I, J with
  | .empty, _ => .empty
  | _, .empty => .empty
  | .interval a b _, .interval c d _ =>
    if h : max a c ≤ min b d then .interval (max a c) (min b d) h else .empty

/-- Exact set semantics of `ClosedIccOpt.inter`. -/
@[simp]
theorem toSet_inter (I J : ClosedIccOpt) : (I.inter J).toSet = I.toSet ∩ J.toSet := by
  cases I with
  | empty => simp [inter, toSet]
  | interval a b hab =>
    cases J with
    | empty => simp [inter, toSet]
    | interval c d hcd =>
      dsimp only [inter]
      split_ifs with h
      · ext x
        simp only [toSet, Set.mem_Icc, Set.mem_inter_iff, max_le_iff, le_min_iff]
        tauto
      · ext x
        simp only [toSet, Set.mem_empty_iff_false, Set.mem_inter_iff, Set.mem_Icc, false_iff]
        rintro ⟨⟨hax, hxb⟩, ⟨hcx, hxd⟩⟩
        exact h (max_le (le_min (hax.trans hxb) (hax.trans hxd))
          (le_min (hcx.trans hxb) (hcx.trans hxd)))

/-- Restrict `target` to points `x ≥ lo` where `lo` is the lower endpoint of `source` (empty if
`source` is empty). -/
noncomputable def clampBelow (target source : ClosedIccOpt) : ClosedIccOpt :=
  match source, target with
  | .empty, _ => .empty
  | _, .empty => .empty
  | .interval x₀ _ _, .interval a b _ =>
    if h : max a x₀ ≤ b then .interval (max a x₀) b h else .empty

@[simp]
theorem clampBelow_empty_right (target : ClosedIccOpt) : target.clampBelow .empty = .empty := by
  rw [clampBelow]

@[simp]
theorem clampBelow_empty_left (source : ClosedIccOpt) :
    ClosedIccOpt.empty.clampBelow source = .empty := by
  cases source <;> simp [clampBelow]

theorem clampBelow_interval (a b : ℝ) (hab : a ≤ b) (x₀ y₀ : ℝ) (hxy : x₀ ≤ y₀) :
    (ClosedIccOpt.interval a b hab).clampBelow (.interval x₀ y₀ hxy) =
      if h : max a x₀ ≤ b then .interval (max a x₀) b h else .empty := by
  rw [clampBelow]

/-- Membership characterization for `clampBelow`. -/
theorem mem_toSet_clampBelow (target source : ClosedIccOpt) (x : ℝ) :
    x ∈ (target.clampBelow source).toSet ↔
      x ∈ target.toSet ∧ ∃ x₀ ∈ source.toSet, x₀ ≤ x := by
  cases source with
  | empty => simp [clampBelow, toSet]
  | interval x₀ y₀ hxy =>
    cases target with
    | empty => simp [clampBelow, toSet]
    | interval a b hab =>
      dsimp only [clampBelow]
      split_ifs with h
      · simp only [toSet, Set.mem_Icc, max_le_iff]
        constructor
        · rintro ⟨⟨hax, hx₀x⟩, hxb⟩
          exact ⟨⟨hax, hxb⟩, x₀, ⟨le_rfl, hxy⟩, hx₀x⟩
        · rintro ⟨⟨hax, hxb⟩, u, ⟨hx₀u, _⟩, hux⟩
          exact ⟨⟨hax, hx₀u.trans hux⟩, hxb⟩
      · simp only [toSet, Set.mem_empty_iff_false, Set.mem_Icc, false_iff, not_and, not_exists]
        intro ⟨hax, hxb⟩ u ⟨hx₀u, _⟩ hux
        exact h (max_le (hax.trans hxb) (hx₀u.trans (hux.trans hxb)))

/-- Alt–Godau edge propagation across a convex cell: if the orthogonal incoming edge `side` is
nonempty then all of `target` is reachable; otherwise points of `target` above the lower endpoint
of the parallel incoming edge `parallel` are reachable. -/
noncomputable def propagateEdge (target side parallel : ClosedIccOpt) : ClosedIccOpt :=
  match side with
  | .interval _ _ _ => target
  | .empty => target.clampBelow parallel

@[simp]
theorem propagateEdge_interval (target : ClosedIccOpt) (a b : ℝ) (h : a ≤ b)
    (parallel : ClosedIccOpt) :
    propagateEdge target (.interval a b h) parallel = target := by
  rw [propagateEdge]

@[simp]
theorem propagateEdge_empty (target parallel : ClosedIccOpt) :
    propagateEdge target .empty parallel = target.clampBelow parallel := by
  rw [propagateEdge]

/-- Membership characterization for `propagateEdge`. -/
theorem mem_toSet_propagateEdge (target side parallel : ClosedIccOpt) (x : ℝ) :
    x ∈ (propagateEdge target side parallel).toSet ↔
      x ∈ target.toSet ∧ (side.toSet.Nonempty ∨ ∃ x₀ ∈ parallel.toSet, x₀ ≤ x) := by
  cases side with
  | empty =>
    simp only [propagateEdge, toSet_empty, Set.not_nonempty_empty, false_or]
    exact mem_toSet_clampBelow target parallel x
  | interval a b hab =>
    simp only [propagateEdge, toSet_interval]
    have hne : (Set.Icc a b).Nonempty := ⟨a, le_rfl, hab⟩
    simp [hne]

/-- Monotonicity of `propagateEdge` in all three arguments. -/
theorem propagateEdge_mono {t₁ t₂ s₁ s₂ p₁ p₂ : ClosedIccOpt}
    (ht : t₁.toSet ⊆ t₂.toSet) (hs : s₁.toSet ⊆ s₂.toSet) (hp : p₁.toSet ⊆ p₂.toSet) :
    (propagateEdge t₁ s₁ p₁).toSet ⊆ (propagateEdge t₂ s₂ p₂).toSet := by
  intro x hx
  rw [mem_toSet_propagateEdge] at hx ⊢
  refine ⟨ht hx.1, hx.2.imp (fun h => h.mono hs) (fun ⟨x₀, hx₀, hle⟩ => ⟨x₀, hp hx₀, hle⟩)⟩

/-- Any nonempty closed, bounded, convex subset of `ℝ` equals `[sInf S, sSup S]`. -/
theorem convex_closed_bdd_eq_Icc {S : Set ℝ} (hconv : Convex ℝ S) (hclosed : IsClosed S)
    (hbddB : BddBelow S) (hbddA : BddAbove S) (hne : S.Nonempty) :
    S = Set.Icc (sInf S) (sSup S) := by
  apply Set.Subset.antisymm
  · exact fun x hx => ⟨csInf_le hbddB hx, le_csSup hbddA hx⟩
  · exact hconv.ordConnected.out (hclosed.csInf_mem hne hbddB) (hclosed.csSup_mem hne hbddA)

/-- Convert any closed, bounded, convex subset of `ℝ` into a `ClosedIccOpt` with identical
`toSet`. -/
noncomputable def ofConvexClosedBdd (S : Set ℝ) (_hconv : Convex ℝ S) (_hclosed : IsClosed S)
    (hbddB : BddBelow S) (hbddA : BddAbove S) : ClosedIccOpt :=
  let _ := Classical.propDecidable
  if h : S.Nonempty then
    .interval (sInf S) (sSup S) ((csInf_le hbddB h.some_mem).trans (le_csSup hbddA h.some_mem))
  else
    .empty

/-- `ofConvexClosedBdd` preserves the exact underlying set. -/
theorem toSet_ofConvexClosedBdd (S : Set ℝ) (hconv : Convex ℝ S) (hclosed : IsClosed S)
    (hbddB : BddBelow S) (hbddA : BddAbove S) :
    (ofConvexClosedBdd S hconv hclosed hbddB hbddA).toSet = S := by
  unfold ofConvexClosedBdd
  split_ifs with h
  · exact (convex_closed_bdd_eq_Icc hconv hclosed hbddB hbddA h).symm
  · rw [toSet_empty, Set.not_nonempty_iff_eq_empty.mp h]

/-- Cantor right-continuity for nonemptiness of a decreasing sequence of `ClosedIccOpt`s. -/
theorem nonempty_iInter_of_antitone {I : ℕ → ClosedIccOpt}
    (hanti : Antitone (fun n => (I n).toSet)) :
    (⋂ n, (I n).toSet).Nonempty ↔ ∀ n, (I n).toSet.Nonempty := by
  constructor
  · rintro ⟨x, hx⟩ n
    exact ⟨x, Set.mem_iInter.mp hx n⟩
  · intro hne
    exact IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      (fun n => (I n).toSet) (fun n => hanti (Nat.le_succ n)) hne
      (I 0).isCompact_toSet (fun n => (I n).isClosed_toSet)

/-- Cantor right-continuity for `propagateEdge` along decreasing sequences of `ClosedIccOpt`s. -/
theorem iInter_propagateEdge {T S P : ℕ → ClosedIccOpt} {t s p : ClosedIccOpt}
    (_hTa : Antitone (fun n => (T n).toSet)) (hSa : Antitone (fun n => (S n).toSet))
    (hPa : Antitone (fun n => (P n).toSet))
    (hT : t.toSet = ⋂ n, (T n).toSet) (hS : s.toSet = ⋂ n, (S n).toSet)
    (hP : p.toSet = ⋂ n, (P n).toSet) :
    (propagateEdge t s p).toSet = ⋂ n, (propagateEdge (T n) (S n) (P n)).toSet := by
  ext x
  rw [mem_toSet_propagateEdge, Set.mem_iInter]
  simp_rw [mem_toSet_propagateEdge]
  constructor
  · rintro ⟨hxt, hsp⟩ n
    rw [hT] at hxt
    refine ⟨Set.mem_iInter.mp hxt n, ?_⟩
    rcases hsp with ⟨y, hys⟩ | ⟨x₀, hx₀, hle⟩
    · rw [hS] at hys
      exact Or.inl ⟨y, Set.mem_iInter.mp hys n⟩
    · rw [hP] at hx₀
      exact Or.inr ⟨x₀, Set.mem_iInter.mp hx₀ n, hle⟩
  · intro h
    refine ⟨by rw [hT]; exact Set.mem_iInter.mpr fun n => (h n).1, ?_⟩
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨hSempty, hPempty⟩
    have hS0 : ¬∀ n, (S n).toSet.Nonempty := by
      intro hall
      exact ((hS.symm ▸ (nonempty_iInter_of_antitone hSa).mpr hall).ne_empty) hSempty
    push Not at hS0
    obtain ⟨n₁, hn₁⟩ := hS0
    have hPI : (⋂ n, ((P n).toSet ∩ Set.Iic x)).Nonempty ↔
        ∀ n, ((P n).toSet ∩ Set.Iic x).Nonempty := by
      constructor
      · rintro ⟨y, hy⟩ n; exact ⟨y, Set.mem_iInter.mp hy n⟩
      · intro hall
        exact IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
          (fun n => (P n).toSet ∩ Set.Iic x)
          (fun n => Set.inter_subset_inter_left _ (hPa (Nat.le_succ n))) hall
          ((P 0).isCompact_toSet.inter_right isClosed_Iic)
          (fun n => (P n).isClosed_toSet.inter isClosed_Iic)
    have hP0 : ¬∀ n, ((P n).toSet ∩ Set.Iic x).Nonempty := by
      intro hall
      obtain ⟨x₀, hx₀⟩ := hPI.mpr hall
      have hx₀P : x₀ ∈ p.toSet := by
        rw [hP]; exact Set.mem_iInter.mpr fun n => (Set.mem_iInter.mp hx₀ n).1
      have hx₀le : x₀ ≤ x := (Set.mem_iInter.mp hx₀ 0).2
      exact absurd hx₀le (not_le.mpr (hPempty x₀ hx₀P))
    push Not at hP0
    obtain ⟨n₂, hn₂⟩ := hP0
    set N := max n₁ n₂
    rcases (h N).2 with hSN | ⟨x₀, hx₀N, hx₀le⟩
    · exact (hSN.mono (hSa (le_max_left n₁ n₂))).ne_empty hn₁
    · have hne : ((P n₂).toSet ∩ Set.Iic x).Nonempty := ⟨x₀, hPa (le_max_right n₁ n₂) hx₀N, hx₀le⟩
      exact hne.ne_empty hn₂

end ClosedIccOpt

/-! ### 2D Free-Space Edge Intervals (`horizFree2D`, `vertFree2D`) -/

/-- Horizontal edge free set on `[i, i + 1] × {j}` at integer timestamp `t`. -/
def horizLayerSet {P Q T : ℕ} (A : QuadMesh P T E) (B : QuadMesh Q T E) (ε : ℝ)
    (i j : ℕ) (t : Fin (T + 1)) : Set ℝ :=
  {x : ℝ | x ∈ Set.Icc (i : ℝ) ((i : ℝ) + 1) ∧ ‖A.eval x (t : ℝ) - B.eval (j : ℝ) (t : ℝ)‖ ≤ ε}

/-- Vertical edge free set on `{i} × [j, j + 1]` at integer timestamp `t`. -/
def vertLayerSet {P Q T : ℕ} (A : QuadMesh P T E) (B : QuadMesh Q T E) (ε : ℝ)
    (i j : ℕ) (t : Fin (T + 1)) : Set ℝ :=
  {y : ℝ | y ∈ Set.Icc (j : ℝ) ((j : ℝ) + 1) ∧ ‖A.eval (i : ℝ) (t : ℝ) - B.eval y (t : ℝ)‖ ≤ ε}

/-- Membership characterization for `horizLayerSet`. -/
theorem mem_horizLayerSet_iff {P Q T : ℕ} (A : QuadMesh P T E) (B : QuadMesh Q T E) (ε : ℝ)
    (i j : ℕ) (t : Fin (T + 1)) (x : ℝ) :
    x ∈ horizLayerSet A B ε i j t ↔
      x ∈ Set.Icc (i : ℝ) ((i : ℝ) + 1) ∧ ‖A.eval x (t : ℝ) - B.eval (j : ℝ) (t : ℝ)‖ ≤ ε :=
  Iff.rfl

/-- Membership characterization for `vertLayerSet`. -/
theorem mem_vertLayerSet_iff {P Q T : ℕ} (A : QuadMesh P T E) (B : QuadMesh Q T E) (ε : ℝ)
    (i j : ℕ) (t : Fin (T + 1)) (y : ℝ) :
    y ∈ vertLayerSet A B ε i j t ↔
      y ∈ Set.Icc (j : ℝ) ((j : ℝ) + 1) ∧ ‖A.eval (i : ℝ) (t : ℝ) - B.eval y (t : ℝ)‖ ≤ ε :=
  Iff.rfl

/-- `horizLayerSet` is convex when `i < P`. -/
theorem convex_horizLayerSet {P Q T i j : ℕ} (hi : i < P)
    (A : QuadMesh P T E) (B : QuadMesh Q T E) (ε : ℝ) (t : Fin (T + 1)) :
    Convex ℝ (horizLayerSet A B ε i j t) := by
  intro x₁ h₁ x₂ h₂ a b ha hb hab
  rcases h₁ with ⟨hx₁, hn₁⟩
  rcases h₂ with ⟨hx₂, hn₂⟩
  simp only [horizLayerSet, Set.mem_ofPred_eq, smul_eq_mul]
  refine ⟨⟨by nlinarith [hx₁.1, hx₂.1], by nlinarith [hx₁.2, hx₂.2]⟩, ?_⟩
  rw [A.eval_affine_x hi (t : ℝ) hx₁.1 hx₁.2 hx₂.1 hx₂.2 ha hb hab]
  have hB : B.eval (j : ℝ) (t : ℝ) = a • B.eval (j : ℝ) (t : ℝ) + b • B.eval (j : ℝ) (t : ℝ) := by
    rw [← add_smul, hab, one_smul]
  rw [hB]
  have hlin : (a • A.eval x₁ t + b • A.eval x₂ t) -
      (a • B.eval (j : ℝ) t + b • B.eval (j : ℝ) t) =
      a • (A.eval x₁ t - B.eval (j : ℝ) t) + b • (A.eval x₂ t - B.eval (j : ℝ) t) := by
    rw [smul_sub, smul_sub]; abel
  rw [hlin]
  calc ‖a • (A.eval x₁ t - B.eval (j : ℝ) t) + b • (A.eval x₂ t - B.eval (j : ℝ) t)‖
      ≤ ‖a • (A.eval x₁ t - B.eval (j : ℝ) t)‖ + ‖b • (A.eval x₂ t - B.eval (j : ℝ) t)‖ :=
        norm_add_le _ _
    _ = a * ‖A.eval x₁ t - B.eval (j : ℝ) t‖ + b * ‖A.eval x₂ t - B.eval (j : ℝ) t‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    _ ≤ a * ε + b * ε := by gcongr
    _ = ε := by rw [← add_mul, hab, one_mul]

/-- `vertLayerSet` is convex when `j < Q`. -/
theorem convex_vertLayerSet {P Q T i j : ℕ} (hj : j < Q)
    (A : QuadMesh P T E) (B : QuadMesh Q T E) (ε : ℝ) (t : Fin (T + 1)) :
    Convex ℝ (vertLayerSet A B ε i j t) := by
  intro y₁ h₁ y₂ h₂ a b ha hb hab
  rcases h₁ with ⟨hy₁, hn₁⟩
  rcases h₂ with ⟨hy₂, hn₂⟩
  simp only [vertLayerSet, Set.mem_ofPred_eq, smul_eq_mul]
  refine ⟨⟨by nlinarith [hy₁.1, hy₂.1], by nlinarith [hy₁.2, hy₂.2]⟩, ?_⟩
  rw [B.eval_affine_x hj (t : ℝ) hy₁.1 hy₁.2 hy₂.1 hy₂.2 ha hb hab]
  have hA : A.eval (i : ℝ) (t : ℝ) = a • A.eval (i : ℝ) (t : ℝ) + b • A.eval (i : ℝ) (t : ℝ) := by
    rw [← add_smul, hab, one_smul]
  rw [hA]
  have hlin : (a • A.eval (i : ℝ) t + b • A.eval (i : ℝ) t) -
      (a • B.eval y₁ t + b • B.eval y₂ t) =
      a • (A.eval (i : ℝ) t - B.eval y₁ t) + b • (A.eval (i : ℝ) t - B.eval y₂ t) := by
    rw [smul_sub, smul_sub]; abel
  rw [hlin]
  calc ‖a • (A.eval (i : ℝ) t - B.eval y₁ t) + b • (A.eval (i : ℝ) t - B.eval y₂ t)‖
      ≤ ‖a • (A.eval (i : ℝ) t - B.eval y₁ t)‖ + ‖b • (A.eval (i : ℝ) t - B.eval y₂ t)‖ :=
        norm_add_le _ _
    _ = a * ‖A.eval (i : ℝ) t - B.eval y₁ t‖ + b * ‖A.eval (i : ℝ) t - B.eval y₂ t‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    _ ≤ a * ε + b * ε := by gcongr
    _ = ε := by rw [← add_mul, hab, one_mul]

/-- `horizLayerSet` is closed. -/
theorem isClosed_horizLayerSet {P Q T : ℕ} (A : QuadMesh P T E) (B : QuadMesh Q T E) (ε : ℝ)
    (i j : ℕ) (t : Fin (T + 1)) : IsClosed (horizLayerSet A B ε i j t) := by
  have h1 : IsClosed (Set.Icc (i : ℝ) ((i : ℝ) + 1)) := isClosed_Icc
  have h2 : IsClosed {x : ℝ | ‖A.eval x (t : ℝ) - B.eval (j : ℝ) (t : ℝ)‖ ≤ ε} :=
    isClosed_Iic.preimage ((A.continuous_eval_left (t : ℝ)).sub continuous_const).norm
  exact h1.inter h2

/-- `vertLayerSet` is closed. -/
theorem isClosed_vertLayerSet {P Q T : ℕ} (A : QuadMesh P T E) (B : QuadMesh Q T E) (ε : ℝ)
    (i j : ℕ) (t : Fin (T + 1)) : IsClosed (vertLayerSet A B ε i j t) := by
  have h1 : IsClosed (Set.Icc (j : ℝ) ((j : ℝ) + 1)) := isClosed_Icc
  have h2 : IsClosed {y : ℝ | ‖A.eval (i : ℝ) (t : ℝ) - B.eval y (t : ℝ)‖ ≤ ε} :=
    isClosed_Iic.preimage (continuous_const.sub (B.continuous_eval_left (t : ℝ))).norm
  exact h1.inter h2

/-- Closed interval of free `x ∈ [i, i + 1]` at fixed `y = j` and integer layer `t`. -/
noncomputable def horizLayerIcc {P Q T : ℕ} (A : QuadMesh P T E) (B : QuadMesh Q T E) (ε : ℝ)
    (i j : ℕ) (hi : i < P) (t : Fin (T + 1)) : ClosedIccOpt :=
  ClosedIccOpt.ofConvexClosedBdd (horizLayerSet A B ε i j t)
    (convex_horizLayerSet hi A B ε t) (isClosed_horizLayerSet A B ε i j t)
    ⟨(i : ℝ), fun _ hx => hx.1.1⟩ ⟨(i : ℝ) + 1, fun _ hx => hx.1.2⟩

/-- Closed interval of free `y ∈ [j, j + 1]` at fixed `x = i` and integer layer `t`. -/
noncomputable def vertLayerIcc {P Q T : ℕ} (A : QuadMesh P T E) (B : QuadMesh Q T E) (ε : ℝ)
    (i j : ℕ) (hj : j < Q) (t : Fin (T + 1)) : ClosedIccOpt :=
  ClosedIccOpt.ofConvexClosedBdd (vertLayerSet A B ε i j t)
    (convex_vertLayerSet hj A B ε t) (isClosed_vertLayerSet A B ε i j t)
    ⟨(j : ℝ), fun _ hy => hy.1.1⟩ ⟨(j : ℝ) + 1, fun _ hy => hy.1.2⟩

/-- Exact set equality for `horizLayerIcc`. -/
theorem toSet_horizLayerIcc {P Q T : ℕ} (A : QuadMesh P T E) (B : QuadMesh Q T E) (ε : ℝ)
    (i j : ℕ) (hi : i < P) (t : Fin (T + 1)) :
    (horizLayerIcc A B ε i j hi t).toSet = horizLayerSet A B ε i j t :=
  ClosedIccOpt.toSet_ofConvexClosedBdd _ _ _ _ _

/-- Exact set equality for `vertLayerIcc`. -/
theorem toSet_vertLayerIcc {P Q T : ℕ} (A : QuadMesh P T E) (B : QuadMesh Q T E) (ε : ℝ)
    (i j : ℕ) (hj : j < Q) (t : Fin (T + 1)) :
    (vertLayerIcc A B ε i j hj t).toSet = vertLayerSet A B ε i j t :=
  ClosedIccOpt.toSet_ofConvexClosedBdd _ _ _ _ _

/-- Auxiliary timed fold intersecting `n` layer intervals from `Fin n`. -/
private noncomputable def interLayersAux (base : ClosedIccOpt) :
    ∀ {n : ℕ}, (Fin n → ClosedIccOpt) → TimeM ℕ ClosedIccOpt
  | 0, _ => pure base
  | _ + 1, f => do
    let acc ← interLayersAux base (fun k => f k.castSucc)
    TimeM.tick 1
    pure (acc.inter (f (Fin.last _)))

private theorem interLayersAux_time (base : ClosedIccOpt) :
    ∀ {n : ℕ} (f : Fin n → ClosedIccOpt), (interLayersAux base f).time = n
  | 0, _ => rfl
  | n + 1, f => by
    simp only [interLayersAux, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero,
      interLayersAux_time]

private theorem toSet_interLayersAux (base : ClosedIccOpt) :
    ∀ {n : ℕ} (f : Fin n → ClosedIccOpt),
      (interLayersAux base f).ret.toSet = base.toSet ∩ ⋂ k : Fin n, (f k).toSet
  | 0, _ => by
    simp [interLayersAux]
  | n + 1, f => by
    simp only [interLayersAux, TimeM.ret_bind, TimeM.ret_pure,
      ClosedIccOpt.toSet_inter, toSet_interLayersAux]
    ext x
    simp only [Set.mem_inter_iff, Set.mem_iInter]
    constructor
    · rintro ⟨⟨hb, hk⟩, hlast⟩
      refine ⟨hb, fun k => ?_⟩
      refine Fin.lastCases ?_ ?_ k
      · exact hlast
      · exact hk
    · rintro ⟨hb, hk⟩
      exact ⟨⟨hb, fun k => hk k.castSucc⟩, hk (Fin.last n)⟩

/-- `O(T)` time-tracked computation of the 2D free-space horizontal edge interval
`{x ∈ [i, i + 1] | (x, j) ∈ F^{2D}_ε}` via Lemma `thm:convexSnap`. -/
noncomputable def horizFree2DTimeM {P Q T : ℕ} (A : QuadMesh P T E) (B : QuadMesh Q T E) (ε : ℝ)
    (i j : ℕ) (hi : i < P) : TimeM ℕ ClosedIccOpt :=
  interLayersAux (.interval (i : ℝ) ((i : ℝ) + 1) (by linarith))
    (fun t : Fin (T + 1) => horizLayerIcc A B ε i j hi t)

/-- `O(T)` time-tracked computation of the 2D free-space vertical edge interval
`{y ∈ [j, j + 1] | (i, y) ∈ F^{2D}_ε}` via Lemma `thm:convexSnap`. -/
noncomputable def vertFree2DTimeM {P Q T : ℕ} (A : QuadMesh P T E) (B : QuadMesh Q T E) (ε : ℝ)
    (i j : ℕ) (hj : j < Q) : TimeM ℕ ClosedIccOpt :=
  interLayersAux (.interval (j : ℝ) ((j : ℝ) + 1) (by linarith))
    (fun t : Fin (T + 1) => vertLayerIcc A B ε i j hj t)

/-- Pure 2D free-space horizontal edge interval on `[i, i + 1] × {j}`. -/
noncomputable def horizFree2D {P Q T : ℕ} (A : QuadMesh P T E) (B : QuadMesh Q T E) (ε : ℝ)
    (i j : ℕ) (hi : i < P) : ClosedIccOpt :=
  (horizFree2DTimeM A B ε i j hi).ret

/-- Pure 2D free-space vertical edge interval on `{i} × [j, j + 1]`. -/
noncomputable def vertFree2D {P Q T : ℕ} (A : QuadMesh P T E) (B : QuadMesh Q T E) (ε : ℝ)
    (i j : ℕ) (hj : j < Q) : ClosedIccOpt :=
  (vertFree2DTimeM A B ε i j hj).ret

/-- Exact time bound `T + 1` for `horizFree2DTimeM`. -/
theorem horizFree2DTimeM_time {P Q T : ℕ} (A : QuadMesh P T E) (B : QuadMesh Q T E) (ε : ℝ)
    (i j : ℕ) (hi : i < P) : (horizFree2DTimeM A B ε i j hi).time = T + 1 :=
  interLayersAux_time _ _

/-- Exact time bound `T + 1` for `vertFree2DTimeM`. -/
theorem vertFree2DTimeM_time {P Q T : ℕ} (A : QuadMesh P T E) (B : QuadMesh Q T E) (ε : ℝ)
    (i j : ℕ) (hj : j < Q) : (vertFree2DTimeM A B ε i j hj).time = T + 1 :=
  interLayersAux_time _ _

/-- Exact set semantics of `horizFree2D` (using Lemma `thm:convexSnap`). -/
theorem toSet_horizFree2D {P Q T : ℕ} (A : QuadMesh P T E) (B : QuadMesh Q T E) (ε : ℝ)
    {i j : ℕ} (hi : i < P) (hj : j ≤ Q) :
    (horizFree2D A B ε i j hi).toSet =
      {x : ℝ | x ∈ Set.Icc (i : ℝ) ((i : ℝ) + 1) ∧ (x, (j : ℝ)) ∈ freeSpace2D A B ε} := by
  rw [horizFree2D, horizFree2DTimeM, toSet_interLayersAux]
  ext x
  rw [freeSpace2D_eq_iInter_nat]
  simp only [ClosedIccOpt.toSet_interval, Set.mem_inter_iff, Set.mem_iInter,
    toSet_horizLayerIcc, horizLayerSet, Set.mem_ofPred_eq]
  have hiP : (i : ℝ) + 1 ≤ (P : ℝ) := by exact_mod_cast hi
  have hjQ : (j : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hj
  constructor
  · rintro ⟨hx, ht⟩
    refine ⟨hx, fun t => ⟨⟨le_trans (Nat.cast_nonneg i) hx.1, hx.2.trans hiP⟩,
      ⟨Nat.cast_nonneg j, hjQ⟩, (ht t).2⟩⟩
  · rintro ⟨hx, ht⟩
    exact ⟨hx, fun t => ⟨hx, (ht t).2.2⟩⟩

/-- Exact set semantics of `vertFree2D` (using Lemma `thm:convexSnap`). -/
theorem toSet_vertFree2D {P Q T : ℕ} (A : QuadMesh P T E) (B : QuadMesh Q T E) (ε : ℝ)
    {i j : ℕ} (hi : i ≤ P) (hj : j < Q) :
    (vertFree2D A B ε i j hj).toSet =
      {y : ℝ | y ∈ Set.Icc (j : ℝ) ((j : ℝ) + 1) ∧ ((i : ℝ), y) ∈ freeSpace2D A B ε} := by
  rw [vertFree2D, vertFree2DTimeM, toSet_interLayersAux]
  ext y
  rw [freeSpace2D_eq_iInter_nat]
  simp only [ClosedIccOpt.toSet_interval, Set.mem_inter_iff, Set.mem_iInter,
    toSet_vertLayerIcc, vertLayerSet, Set.mem_ofPred_eq]
  have hiP : (i : ℝ) ≤ (P : ℝ) := by exact_mod_cast hi
  have hjQ : (j : ℝ) + 1 ≤ (Q : ℝ) := by exact_mod_cast hj
  constructor
  · rintro ⟨hy, ht⟩
    refine ⟨hy, fun t => ⟨⟨Nat.cast_nonneg i, hiP⟩,
      ⟨le_trans (Nat.cast_nonneg j) hy.1, hy.2.trans hjQ⟩, (ht t).2⟩⟩
  · rintro ⟨hy, ht⟩
    exact ⟨hy, fun t => ⟨hy, (ht t).2.2⟩⟩

/-! ### Alt–Godau 2D Reachability Dynamic Program -/

/-- Pure specification of the reachable horizontal interval on `[i, i + 1] × {j}` (`i < P`, `j ≤ Q`)
and vertical interval on `{i} × [j, j + 1]` (`i ≤ P`, `j < Q`). -/
noncomputable def syncConstReachPair {P Q T : ℕ} (A : QuadMesh P T E) (B : QuadMesh Q T E)
    (ε : ℝ) : ℕ → ℕ → ClosedIccOpt × ClosedIccOpt
  | 0, 0 =>
    let _ := Classical.propDecidable
    let h0 := if hi : 0 < P then
        if (0, 0) ∈ freeSpace2D A B ε then horizFree2D A B ε 0 0 hi else .empty
      else .empty
    let v0 := if hj : 0 < Q then
        if (0, 0) ∈ freeSpace2D A B ε then vertFree2D A B ε 0 0 hj else .empty
      else .empty
    (h0, v0)
  | i + 1, 0 =>
    let _ := Classical.propDecidable
    let prev := syncConstReachPair A B ε i 0
    let h := if hi : i + 1 < P then
        if ((i + 1 : ℕ) : ℝ) ∈ prev.1.toSet then horizFree2D A B ε (i + 1) 0 hi else .empty
      else .empty
    let v := if hj : 0 < Q then
        ClosedIccOpt.propagateEdge (vertFree2D A B ε (i + 1) 0 hj) prev.1 prev.2
      else .empty
    (h, v)
  | 0, j + 1 =>
    let _ := Classical.propDecidable
    let prev := syncConstReachPair A B ε 0 j
    let h := if hi : 0 < P then
        ClosedIccOpt.propagateEdge (horizFree2D A B ε 0 (j + 1) hi) prev.2 prev.1
      else .empty
    let v := if hj : j + 1 < Q then
        if ((j + 1 : ℕ) : ℝ) ∈ prev.2.toSet then vertFree2D A B ε 0 (j + 1) hj else .empty
      else .empty
    (h, v)
  | i + 1, j + 1 =>
    let below := syncConstReachPair A B ε (i + 1) j
    let left := syncConstReachPair A B ε i (j + 1)
    let h := if hi : i + 1 < P then
        ClosedIccOpt.propagateEdge (horizFree2D A B ε (i + 1) (j + 1) hi) below.2 below.1
      else .empty
    let v := if hj : j + 1 < Q then
        ClosedIccOpt.propagateEdge (vertFree2D A B ε (i + 1) (j + 1) hj) left.1 left.2
      else .empty
    (h, v)

/-- Reachable interval on horizontal edge `[i, i + 1] × {j}`. -/
noncomputable def syncConstReachH {P Q T : ℕ} (A : QuadMesh P T E) (B : QuadMesh Q T E)
    (ε : ℝ) (i j : ℕ) : ClosedIccOpt :=
  (syncConstReachPair A B ε i j).1

/-- Reachable interval on vertical edge `{i} × [j, j + 1]`. -/
noncomputable def syncConstReachV {P Q T : ℕ} (A : QuadMesh P T E) (B : QuadMesh Q T E)
    (ε : ℝ) (i j : ℕ) : ClosedIccOpt :=
  (syncConstReachPair A B ε i j).2

/-- Recurrence for `syncConstReachH` at `(0, 0)`. -/
theorem syncConstReachH_zero_zero {P Q T : ℕ} (A : QuadMesh P T E) (B : QuadMesh Q T E) (ε : ℝ)
    (hP : 0 < P) :
    syncConstReachH A B ε 0 0 =
      let _ := Classical.propDecidable
      if (0, 0) ∈ freeSpace2D A B ε then horizFree2D A B ε 0 0 hP else .empty := by
  simp only [syncConstReachH, syncConstReachPair, hP, ↓reduceDIte]

/-- Recurrence for `syncConstReachV` at `(0, 0)`. -/
theorem syncConstReachV_zero_zero {P Q T : ℕ} (A : QuadMesh P T E) (B : QuadMesh Q T E) (ε : ℝ)
    (hQ : 0 < Q) :
    syncConstReachV A B ε 0 0 =
      let _ := Classical.propDecidable
      if (0, 0) ∈ freeSpace2D A B ε then vertFree2D A B ε 0 0 hQ else .empty := by
  simp only [syncConstReachV, syncConstReachPair, hQ, ↓reduceDIte]

/-- Recurrence for `syncConstReachH` along bottom boundary `(i + 1, 0)`. -/
theorem syncConstReachH_succ_zero {P Q T : ℕ} (A : QuadMesh P T E) (B : QuadMesh Q T E) (ε : ℝ)
    {i : ℕ} (hi : i + 1 < P) :
    syncConstReachH A B ε (i + 1) 0 =
      let _ := Classical.propDecidable
      if ((i + 1 : ℕ) : ℝ) ∈ (syncConstReachH A B ε i 0).toSet then
        horizFree2D A B ε (i + 1) 0 hi
      else .empty := by
  simp only [syncConstReachH, syncConstReachPair, hi, ↓reduceDIte]
  rfl

/-- Recurrence for `syncConstReachV` along left boundary `(0, j + 1)`. -/
theorem syncConstReachV_zero_succ {P Q T : ℕ} (A : QuadMesh P T E) (B : QuadMesh Q T E) (ε : ℝ)
    {j : ℕ} (hj : j + 1 < Q) :
    syncConstReachV A B ε 0 (j + 1) =
      let _ := Classical.propDecidable
      if ((j + 1 : ℕ) : ℝ) ∈ (syncConstReachV A B ε 0 j).toSet then
        vertFree2D A B ε 0 (j + 1) hj
      else .empty := by
  simp only [syncConstReachV, syncConstReachPair, hj, ↓reduceDIte]
  rfl

/-- Recurrence for `syncConstReachH` across cell `(i, j)` onto top edge `(i, j + 1)`. -/
theorem syncConstReachH_succ_right {P Q T : ℕ} (A : QuadMesh P T E) (B : QuadMesh Q T E) (ε : ℝ)
    {i : ℕ} (hi : i < P) (j : ℕ) :
    syncConstReachH A B ε i (j + 1) =
      ClosedIccOpt.propagateEdge (horizFree2D A B ε i (j + 1) hi)
        (syncConstReachV A B ε i j) (syncConstReachH A B ε i j) := by
  cases i <;> simp only [syncConstReachH, syncConstReachV, syncConstReachPair, hi, ↓reduceDIte]

/-- Recurrence for `syncConstReachV` across cell `(i, j)` onto right edge `(i + 1, j)`. -/
theorem syncConstReachV_succ_left {P Q T : ℕ} (A : QuadMesh P T E) (B : QuadMesh Q T E) (ε : ℝ)
    (i : ℕ) {j : ℕ} (hj : j < Q) :
    syncConstReachV A B ε (i + 1) j =
      ClosedIccOpt.propagateEdge (vertFree2D A B ε (i + 1) j hj)
        (syncConstReachH A B ε i j) (syncConstReachV A B ε i j) := by
  cases j <;> simp only [syncConstReachH, syncConstReachV, syncConstReachPair, hj, ↓reduceDIte]

/-- Time-tracked table-filling helper for computing `horizFree2D` on all `m` horizontal edges in
row `j`, charging `T + 1` per edge. -/
private noncomputable def computeHorizRowTimeM {P Q T : ℕ} (A : QuadMesh P T E)
    (B : QuadMesh Q T E) (ε : ℝ) (j : ℕ) :
    (m : ℕ) → m ≤ P → TimeM ℕ (∀ i : ℕ, i < m → ClosedIccOpt)
  | 0, _ => pure fun _ hi => absurd hi (Nat.not_lt_zero _)
  | m + 1, hm => do
    let prev ← computeHorizRowTimeM A B ε j m (Nat.le_of_succ_le hm)
    let cur ← horizFree2DTimeM A B ε m j hm
    pure fun i _hi => if h : i < m then prev i h else cur

private theorem computeHorizRowTimeM_time {P Q T : ℕ} (A : QuadMesh P T E) (B : QuadMesh Q T E)
    (ε : ℝ) (j : ℕ) :
    ∀ (m : ℕ) (hm : m ≤ P), (computeHorizRowTimeM A B ε j m hm).time = m * (T + 1)
  | 0, _ => by simp [computeHorizRowTimeM]
  | m + 1, hm => by
    simp only [computeHorizRowTimeM, TimeM.time_bind, TimeM.time_pure, add_zero,
      computeHorizRowTimeM_time, horizFree2DTimeM_time]
    ring

private theorem computeHorizRowTimeM_ret {P Q T : ℕ} (A : QuadMesh P T E) (B : QuadMesh Q T E)
    (ε : ℝ) (j : ℕ) :
    ∀ (m : ℕ) (hm : m ≤ P) (i : ℕ) (hi : i < m),
      (computeHorizRowTimeM A B ε j m hm).ret i hi =
        horizFree2D A B ε i j (lt_of_lt_of_le hi hm)
  | 0, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | m + 1, hm, i, hi => by
    simp only [computeHorizRowTimeM, TimeM.ret_bind, TimeM.ret_pure]
    split_ifs with h
    · exact computeHorizRowTimeM_ret A B ε j m (Nat.le_of_succ_le hm) i h
    · have him : i = m := by omega
      subst him
      rfl

/-- Time-tracked table-filling helper for computing `vertFree2D` on all `m` vertical edges in
row `j`, charging `T + 1` per edge. -/
private noncomputable def computeVertRowTimeM {P Q T : ℕ} (A : QuadMesh P T E)
    (B : QuadMesh Q T E) (ε : ℝ) (j : ℕ) (hj : j < Q) :
    (m : ℕ) → TimeM ℕ (ℕ → ClosedIccOpt)
  | 0 => pure fun _ => .empty
  | m + 1 => do
    let prev ← computeVertRowTimeM A B ε j hj m
    let cur ← vertFree2DTimeM A B ε m j hj
    pure fun i => if i < m then prev i else if i = m then cur else .empty

private theorem computeVertRowTimeM_time {P Q T : ℕ} (A : QuadMesh P T E) (B : QuadMesh Q T E)
    (ε : ℝ) (j : ℕ) (hj : j < Q) :
    ∀ m : ℕ, (computeVertRowTimeM A B ε j hj m).time = m * (T + 1)
  | 0 => by simp [computeVertRowTimeM]
  | m + 1 => by
    simp only [computeVertRowTimeM, TimeM.time_bind, TimeM.time_pure, add_zero,
      computeVertRowTimeM_time, vertFree2DTimeM_time]
    ring

private theorem computeVertRowTimeM_ret {P Q T : ℕ} (A : QuadMesh P T E) (B : QuadMesh Q T E)
    (ε : ℝ) (j : ℕ) (hj : j < Q) :
    ∀ (m i : ℕ), i < m → (computeVertRowTimeM A B ε j hj m).ret i = vertFree2D A B ε i j hj
  | 0, _, hi => absurd hi (Nat.not_lt_zero _)
  | m + 1, i, hi => by
    simp only [computeVertRowTimeM, TimeM.ret_bind, TimeM.ret_pure]
    split_ifs with h1 h2
    · exact computeVertRowTimeM_ret A B ε j hj m i h1
    · subst h2; rfl
    · omega

/-- Time-tracked row-by-row DP sweep over `m` columns in row `j`, charging `1` tick per cell. -/
private noncomputable def dpRowSweepTimeM {P Q T : ℕ} (A : QuadMesh P T E) (B : QuadMesh Q T E)
    (ε : ℝ) (j : ℕ) (hRow : ∀ i : ℕ, i < P → ClosedIccOpt) (vRow : ℕ → ClosedIccOpt)
    (prevRow : ℕ → ClosedIccOpt × ClosedIccOpt) :
    (m : ℕ) → TimeM ℕ (ℕ → ClosedIccOpt × ClosedIccOpt)
  | 0 => pure fun _ => (.empty, .empty)
  | m + 1 =>
    let _ := Classical.propDecidable
    do
    let leftRow ← dpRowSweepTimeM A B ε j hRow vRow prevRow m
    let cell : ClosedIccOpt × ClosedIccOpt :=
      match m, j with
      | 0, 0 =>
        let h0 := if hi : 0 < P then
            if (0, 0) ∈ freeSpace2D A B ε then hRow 0 hi else .empty
          else .empty
        let v0 := if 0 < Q then
            if (0, 0) ∈ freeSpace2D A B ε then vRow 0 else .empty
          else .empty
        (h0, v0)
      | i + 1, 0 =>
        let prev := leftRow i
        let h := if hi : i + 1 < P then
            if ((i + 1 : ℕ) : ℝ) ∈ prev.1.toSet then hRow (i + 1) hi else .empty
          else .empty
        let v := if 0 < Q then
            ClosedIccOpt.propagateEdge (vRow (i + 1)) prev.1 prev.2
          else .empty
        (h, v)
      | 0, _ + 1 =>
        let below := prevRow 0
        let h := if hi : 0 < P then
            ClosedIccOpt.propagateEdge (hRow 0 hi) below.2 below.1
          else .empty
        let v := if j < Q then
            if (j : ℝ) ∈ below.2.toSet then vRow 0 else .empty
          else .empty
        (h, v)
      | i + 1, _ + 1 =>
        let below := prevRow (i + 1)
        let left := leftRow i
        let h := if hi : i + 1 < P then
            ClosedIccOpt.propagateEdge (hRow (i + 1) hi) below.2 below.1
          else .empty
        let v := if j < Q then
            ClosedIccOpt.propagateEdge (vRow (i + 1)) left.1 left.2
          else .empty
        (h, v)
    TimeM.tick 1
    pure fun i => if i < m then leftRow i else if i = m then cell else (.empty, .empty)

private theorem dpRowSweepTimeM_time {P Q T : ℕ} (A : QuadMesh P T E) (B : QuadMesh Q T E)
    (ε : ℝ) (j : ℕ) (hRow : ∀ i : ℕ, i < P → ClosedIccOpt) (vRow : ℕ → ClosedIccOpt)
    (prevRow : ℕ → ClosedIccOpt × ClosedIccOpt) :
    ∀ m : ℕ, (dpRowSweepTimeM A B ε j hRow vRow prevRow m).time = m
  | 0 => rfl
  | m + 1 => by
    simp only [dpRowSweepTimeM, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero,
      dpRowSweepTimeM_time]

private theorem dpRowSweepTimeM_ret {P Q T : ℕ} (A : QuadMesh P T E) (B : QuadMesh Q T E)
    (ε : ℝ) (j : ℕ) (hRow : ∀ i : ℕ, i < P → ClosedIccOpt) (vRow : ℕ → ClosedIccOpt)
    (prevRow : ℕ → ClosedIccOpt × ClosedIccOpt)
    (hh : ∀ i (hi : i < P), hRow i hi = horizFree2D A B ε i j hi)
    (hv : ∀ (hj : j < Q) (i : ℕ), i ≤ P → vRow i = vertFree2D A B ε i j hj)
    (hprev : ∀ j', j = j' + 1 → ∀ i, i ≤ P → prevRow i = syncConstReachPair A B ε i j') :
    ∀ (m : ℕ), m ≤ P + 1 → ∀ i, i < m →
      (dpRowSweepTimeM A B ε j hRow vRow prevRow m).ret i = syncConstReachPair A B ε i j
  | 0, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | m + 1, hm, i, hi => by
    simp only [dpRowSweepTimeM, TimeM.ret_bind, TimeM.ret_pure]
    by_cases h1 : i < m
    · simp only [h1, ↓reduceIte]
      exact dpRowSweepTimeM_ret A B ε j hRow vRow prevRow hh hv hprev m
        (Nat.le_of_succ_le hm) i h1
    · have h2 : i = m := by omega
      subst h2
      simp only [h1, ↓reduceIte]
      have hiP : i ≤ P := by omega
      cases i with
      | zero =>
        cases j with
        | zero =>
          simp only [syncConstReachPair]
          congr 1
          · by_cases hP : 0 < P
            · simp only [hP, ↓reduceDIte]; split_ifs <;> simp [hh]
            · simp only [hP, ↓reduceDIte]
          · by_cases hQ : 0 < Q
            · simp only [hQ, ↓reduceDIte, ↓reduceIte]; split_ifs <;> [exact hv hQ 0 hiP; rfl]
            · simp only [hQ, ↓reduceDIte, ↓reduceIte]
        | succ j' =>
          have hp0 := hprev j' rfl 0 (Nat.zero_le P)
          simp only [syncConstReachPair, hp0]
          congr 1
          · by_cases hP : 0 < P
            · simp only [hP, ↓reduceDIte, hh]
            · simp only [hP, ↓reduceDIte]
          · by_cases hQ : j' + 1 < Q
            · simp only [hQ, ↓reduceDIte, ↓reduceIte, hv hQ 0 hiP]
              rw [hp0]
            · simp only [hQ, ↓reduceDIte, ↓reduceIte]
      | succ i' =>
        have hleft := dpRowSweepTimeM_ret A B ε j hRow vRow prevRow hh hv hprev (i' + 1)
          (Nat.le_of_succ_le hm) i' (Nat.lt_succ_self i')
        cases j with
        | zero =>
          simp only [syncConstReachPair, hleft]
          congr 1
          · by_cases hP : i' + 1 < P
            · simp only [hP, ↓reduceDIte, hh (i' + 1) hP]
              rw [hleft]
            · simp only [hP, ↓reduceDIte]
          · by_cases hQ : 0 < Q
            · simp only [hQ, ↓reduceDIte, ↓reduceIte, hv hQ (i' + 1) hiP]
            · simp only [hQ, ↓reduceDIte, ↓reduceIte]
        | succ j' =>
          have hbelow := hprev j' rfl (i' + 1) hiP
          simp only [syncConstReachPair, hleft, hbelow]
          congr 1
          · by_cases hP : i' + 1 < P
            · simp only [hP, ↓reduceDIte, hh]
            · simp only [hP, ↓reduceDIte]
          · by_cases hQ : j' + 1 < Q
            · simp only [hQ, ↓reduceDIte, ↓reduceIte, hv hQ (i' + 1) hiP]
            · simp only [hQ, ↓reduceDIte, ↓reduceIte]

/-- Full time-tracked Alt–Godau dynamic program computing rows `0, ..., r` (`r ≤ Q`). -/
private noncomputable def dpRowsTimeM {P Q T : ℕ} (A : QuadMesh P T E) (B : QuadMesh Q T E)
    (ε : ℝ) : (r : ℕ) → r ≤ Q → TimeM ℕ (ℕ → ClosedIccOpt × ClosedIccOpt)
  | 0, _ => do
    let hRow ← computeHorizRowTimeM A B ε 0 P le_rfl
    let vRow ← if hj : 0 < Q then computeVertRowTimeM A B ε 0 hj (P + 1)
               else pure fun _ => .empty
    dpRowSweepTimeM A B ε 0 hRow vRow (fun _ => (.empty, .empty)) (P + 1)
  | r + 1, hr => do
    let prev ← dpRowsTimeM A B ε r (Nat.le_of_succ_le hr)
    let hRow ← computeHorizRowTimeM A B ε (r + 1) P le_rfl
    let vRow ← if hj : r + 1 < Q then computeVertRowTimeM A B ε (r + 1) hj (P + 1)
               else pure fun _ => .empty
    dpRowSweepTimeM A B ε (r + 1) hRow vRow prev (P + 1)

private theorem dpRowsTimeM_time_le {P Q T : ℕ} (A : QuadMesh P T E) (B : QuadMesh Q T E)
    (ε : ℝ) :
    ∀ (r : ℕ) (hr : r ≤ Q),
      (dpRowsTimeM A B ε r hr).time ≤ (r + 1) * ((2 * P + 1) * (T + 1) + (P + 1))
  | 0, _ => by
    simp only [dpRowsTimeM, TimeM.time_bind, computeHorizRowTimeM_time]
    split_ifs with hj
    · simp only [TimeM.time_bind, computeVertRowTimeM_time, dpRowSweepTimeM_time]
      have heq : P * (T + 1) + ((P + 1) * (T + 1) + (P + 1)) =
          (0 + 1) * ((2 * P + 1) * (T + 1) + (P + 1)) := by ring
      omega
    · simp only [TimeM.time_bind, TimeM.time_pure, dpRowSweepTimeM_time]
      have h1 : P * (T + 1) ≤ (2 * P + 1) * (T + 1) := Nat.mul_le_mul_right _ (by omega)
      omega
  | r + 1, hr => by
    simp only [dpRowsTimeM, TimeM.time_bind, computeHorizRowTimeM_time]
    have ih := dpRowsTimeM_time_le A B ε r (Nat.le_of_succ_le hr)
    split_ifs with hj
    · simp only [TimeM.time_bind, computeVertRowTimeM_time, dpRowSweepTimeM_time]
      calc (dpRowsTimeM A B ε r _).time + (P * (T + 1) + ((P + 1) * (T + 1) + (P + 1)))
          ≤ (r + 1) * ((2 * P + 1) * (T + 1) + (P + 1)) +
              (P * (T + 1) + ((P + 1) * (T + 1) + (P + 1))) := Nat.add_le_add_right ih _
        _ = (r + 1 + 1) * ((2 * P + 1) * (T + 1) + (P + 1)) := by ring
    · simp only [TimeM.time_bind, TimeM.time_pure, dpRowSweepTimeM_time]
      have hsub : P * (T + 1) + (0 + (P + 1)) ≤ (2 * P + 1) * (T + 1) + (P + 1) := by
        have : P * (T + 1) ≤ (2 * P + 1) * (T + 1) := Nat.mul_le_mul_right _ (by omega)
        omega
      calc (dpRowsTimeM A B ε r _).time + (P * (T + 1) + (0 + (P + 1)))
          ≤ (r + 1) * ((2 * P + 1) * (T + 1) + (P + 1)) +
              ((2 * P + 1) * (T + 1) + (P + 1)) := Nat.add_le_add ih hsub
        _ = (r + 1 + 1) * ((2 * P + 1) * (T + 1) + (P + 1)) := by ring

private theorem dpRowsTimeM_ret {P Q T : ℕ} (A : QuadMesh P T E) (B : QuadMesh Q T E) (ε : ℝ) :
    ∀ (r : ℕ) (hr : r ≤ Q) (i : ℕ), i ≤ P →
      (dpRowsTimeM A B ε r hr).ret i = syncConstReachPair A B ε i r
  | 0, _, i, hi => by
    simp only [dpRowsTimeM, TimeM.ret_bind]
    split_ifs with hj
    · simp only [TimeM.ret_bind]
      exact dpRowSweepTimeM_ret A B ε 0 _ _ _
        (fun k hk => computeHorizRowTimeM_ret A B ε 0 P le_rfl k hk)
        (fun _ k hk => computeVertRowTimeM_ret A B ε 0 hj (P + 1) k (Nat.lt_succ_of_le hk))
        (fun _ h => absurd h (Nat.succ_ne_zero _).symm)
        (P + 1) le_rfl i (Nat.lt_succ_of_le hi)
    · simp only [TimeM.ret_bind, TimeM.ret_pure]
      exact dpRowSweepTimeM_ret A B ε 0 _ _ _
        (fun k hk => computeHorizRowTimeM_ret A B ε 0 P le_rfl k hk)
        (fun hj' _ _ => absurd hj' hj)
        (fun _ h => absurd h (Nat.succ_ne_zero _).symm)
        (P + 1) le_rfl i (Nat.lt_succ_of_le hi)
  | r + 1, hr, i, hi => by
    simp only [dpRowsTimeM, TimeM.ret_bind]
    split_ifs with hj
    · simp only [TimeM.ret_bind]
      exact dpRowSweepTimeM_ret A B ε (r + 1) _ _ _
        (fun k hk => computeHorizRowTimeM_ret A B ε (r + 1) P le_rfl k hk)
        (fun _ k hk => computeVertRowTimeM_ret A B ε (r + 1) hj (P + 1) k (Nat.lt_succ_of_le hk))
        (fun j' hj' k hk => by
          rcases Nat.succ.inj hj' with rfl
          exact dpRowsTimeM_ret A B ε r (Nat.le_of_succ_le hr) k hk)
        (P + 1) le_rfl i (Nat.lt_succ_of_le hi)
    · simp only [TimeM.ret_bind, TimeM.ret_pure]
      exact dpRowSweepTimeM_ret A B ε (r + 1) _ _ _
        (fun k hk => computeHorizRowTimeM_ret A B ε (r + 1) P le_rfl k hk)
        (fun hj' _ _ => absurd hj' hj)
        (fun j' hj' k hk => by
          rcases Nat.succ.inj hj' with rfl
          exact dpRowsTimeM_ret A B ε r (Nat.le_of_succ_le hr) k hk)
        (P + 1) le_rfl i (Nat.lt_succ_of_le hi)

/-- **Section 3 (`main.tex:333`)**: Explicit `O(P Q T)` time-tracked Alt–Godau decision algorithm
for the synchronous constant Fréchet distance between a `P × T` mesh `A` and a `Q × T` mesh `B`. -/
noncomputable def syncConstDecideTimeM {P Q T : ℕ} (_hP : 0 < P) (_hQ : 0 < Q)
    (A : QuadMesh P T E) (B : QuadMesh Q T E) (ε : ℝ) : TimeM ℕ Bool :=
  let _ := Classical.propDecidable
  do
  let topRow ← dpRowsTimeM A B ε Q le_rfl
  TimeM.tick 1
  pure (decide ((P : ℝ) ∈ (topRow (P - 1)).1.toSet))

/-- Exact return specification of `syncConstDecideTimeM`. -/
theorem syncConstDecideTimeM_ret_iff {P Q T : ℕ} (hP : 0 < P) (hQ : 0 < Q)
    (A : QuadMesh P T E) (B : QuadMesh Q T E) (ε : ℝ) :
    (syncConstDecideTimeM hP hQ A B ε).ret = true ↔
      (P : ℝ) ∈ (syncConstReachH A B ε (P - 1) Q).toSet := by
  simp only [syncConstDecideTimeM, TimeM.ret_bind, TimeM.ret_pure, decide_eq_true_eq]
  rw [dpRowsTimeM_ret A B ε Q le_rfl (P - 1) (Nat.sub_le P 1)]
  rfl

/-- Concrete polynomial step bound for `syncConstDecideTimeM`. -/
theorem syncConstDecideTimeM_time_le {P Q T : ℕ} (hP : 0 < P) (hQ : 0 < Q)
    (A : QuadMesh P T E) (B : QuadMesh Q T E) (ε : ℝ) :
    (syncConstDecideTimeM hP hQ A B ε).time ≤
      (Q + 1) * ((2 * P + 1) * (T + 1) + (P + 1)) + 1 := by
  simp only [syncConstDecideTimeM, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero]
  exact Nat.add_le_add_right (dpRowsTimeM_time_le A B ε Q le_rfl) 1

/-- **Section 3, Remark 1 (`main.tex:360`)**: The synchronous constant decision problem for
rectangular `P × T` and `Q × T` meshes is solved in `O(P Q T)` time. -/
theorem syncConstDecide_costIsBigO_rect :
    Cslib.CostIsBigO Filter.atTop (fun n : ℕ × ℕ × ℕ => (n.1 : ℝ) * (n.2.1 : ℝ) * (n.2.2 : ℝ))
      (fun x : Σ p : ℕ × ℕ × ℕ,
        PLift (0 < p.1 ∧ 0 < p.2.1) × QuadMesh p.1 p.2.2 E ×
          QuadMesh p.2.1 p.2.2 E × ℝ => x.1)
      (fun x =>
        (syncConstDecideTimeM x.2.1.down.1 x.2.1.down.2 x.2.2.1 x.2.2.2.1 x.2.2.2.2).time) := by
  refine Cslib.CostIsBigO.of_le_nat
    (F := fun n : ℕ × ℕ × ℕ => (n.2.1 + 1) * ((2 * n.1 + 1) * (n.2.2 + 1) + (n.1 + 1)) + 1)
    ?_ ?_ ?_
  · intro a b hab
    have h1 : a.1 ≤ b.1 := hab.1
    have h2 : a.2.1 ≤ b.2.1 := hab.2.1
    have h3 : a.2.2 ≤ b.2.2 := hab.2.2
    dsimp only
    gcongr
  · refine Asymptotics.IsBigO.of_bound 20 ?_
    filter_upwards [Filter.eventually_ge_atTop ((1, 1, 1) : ℕ × ℕ × ℕ)] with n hn
    have hP : (1 : ℝ) ≤ (n.1 : ℝ) := by exact_mod_cast hn.1
    have hQ : (1 : ℝ) ≤ (n.2.1 : ℝ) := by exact_mod_cast hn.2.1
    have hT : (1 : ℝ) ≤ (n.2.2 : ℝ) := by exact_mod_cast hn.2.2
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    push_cast
    nlinarith [mul_nonneg (sub_nonneg.mpr hP) (sub_nonneg.mpr hQ),
      mul_nonneg (sub_nonneg.mpr hP) (sub_nonneg.mpr hT),
      mul_nonneg (sub_nonneg.mpr hQ) (sub_nonneg.mpr hT),
      mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ n.1) (by linarith : (0 : ℝ) ≤ n.2.1))
        (sub_nonneg.mpr hT)]
  · intro x
    exact syncConstDecideTimeM_time_le x.2.1.down.1 x.2.1.down.2 x.2.2.1 x.2.2.2.1 x.2.2.2.2

/-- **Section 3 (`main.tex:333`)**: The synchronous constant decision problem for equal-size
`P × T` meshes is solved in `O(P^2 T)` time. -/
theorem syncConstDecide_costIsBigO :
    Cslib.CostIsBigO Filter.atTop (fun n : ℕ × ℕ => (n.1 : ℝ) ^ 2 * (n.2 : ℝ))
      (fun x : Σ p : ℕ × ℕ, PLift (0 < p.1) × QuadMesh p.1 p.2 E × QuadMesh p.1 p.2 E × ℝ => x.1)
      (fun x => (syncConstDecideTimeM x.2.1.down x.2.1.down x.2.2.1 x.2.2.2.1 x.2.2.2.2).time) := by
  refine Cslib.CostIsBigO.of_le_nat
    (F := fun n : ℕ × ℕ => (n.1 + 1) * ((2 * n.1 + 1) * (n.2 + 1) + (n.1 + 1)) + 1) ?_ ?_ ?_
  · intro a b hab
    have h1 : a.1 ≤ b.1 := hab.1
    have h2 : a.2 ≤ b.2 := hab.2
    dsimp only
    gcongr
  · refine Asymptotics.IsBigO.of_bound 20 ?_
    filter_upwards [Filter.eventually_ge_atTop ((1, 1) : ℕ × ℕ)] with n hn
    have hP : (1 : ℝ) ≤ (n.1 : ℝ) := by exact_mod_cast hn.1
    have hT : (1 : ℝ) ≤ (n.2 : ℝ) := by exact_mod_cast hn.2
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    push_cast
    nlinarith [mul_nonneg (sub_nonneg.mpr hP) (sub_nonneg.mpr hP),
      mul_nonneg (sub_nonneg.mpr hP) (sub_nonneg.mpr hT),
      mul_nonneg (sq_nonneg (n.1 : ℝ)) (sub_nonneg.mpr hT)]
  · intro x
    exact syncConstDecideTimeM_time_le x.2.1.down x.2.1.down x.2.2.1 x.2.2.2.1 x.2.2.2.2

end Papers.arxiv_1507_03819
