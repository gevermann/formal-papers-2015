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

public import PaperLib.Combinatorics.IntervalEdgeColoring.Basic
public import PaperLib.Combinatorics.IntervalEdgeColoring.CompleteBipartite
public import Mathlib.Combinatorics.SimpleGraph.CompleteMultipartite

/-!
# Non-Continuity of Upper Spectral Edges on Complete Tripartite Graphs

This module formalizes complete tripartite graphs $K_{m,n,l}$
(`Papers.arxiv_1508_00158.completeTripartiteGraph`) and the concluding remarks on $K_{1,1,2n}$ from
Petrosyan and Tepanyan (`arXiv:1508.00158v1`):

1. For every $n \ge 1$, $K_{1,1,2n}$ admits a $1$-normalized interval $(2n + 1)$-coloring, and is
   therefore interval colorable.
2. At $n = 1$, $K_{1,1,2}$ admits an interval $3$-coloring whose global upper spectral edge on
   $V(K_{1,1,2})$ is a continuous sequence, witnessing sharpness of the threshold $n \ge 2$.
3. For every $n \ge 2$ and every interval $t$-coloring $\alpha$ ($t \ge 1$) of $K_{1,1,2n}$, the
   global upper spectral edge $\mathrm{USE}(V(K_{1,1,2n}), \alpha)$ is not continuous. Consequently,
   the sufficient condition on continuous upper spectral edges for interval colorability of
   lexicographic products $G[H]$ does not extend to all interval-colorable second factors $H$.

## Main declarations (in `Papers.arxiv_1508_00158`)

- `TripartitePart`, `instFintypeTripartitePart`, `instDecidableEqTripartitePart`,
  `completeTripartiteGraph`, `isCompleteMultipartite_completeTripartiteGraph`: canonical complete
  tripartite graph $K_{m,n,l}$ built on `SimpleGraph.completeMultipartiteGraph`.
- `exists_isNormalizedIntervalEdgeColoring_completeTripartiteGraph_one_one_two_mul`,
  `isIntervalColorable_completeTripartiteGraph_one_one_two_mul`: explicit normalized interval
  $(2n + 1)$-coloring of $K_{1,1,2n}$ and interval colorability for all $n \ge 1$.
- `exists_continuous_use_completeTripartiteGraph_one_one_two`: sharpness witness at $n = 1$
  exhibiting an interval coloring of $K_{1,1,2}$ with continuous global upper spectral edge.
- `not_isContinuousSeq_upperSpectralEdge_completeTripartiteGraph_one_one_two_mul`: every interval
  $t$-coloring ($t > 0$) of $K_{1,1,2n}$ with $n \ge 2$ has non-continuous global upper spectral
  edge.

## Source correspondence

- Section 2 (`Article.tex:213–219`): complete tripartite graph notation $K_{m,n,l}$, formalized by
  `Papers.arxiv_1508_00158.TripartitePart` and `Papers.arxiv_1508_00158.completeTripartiteGraph`.
- Section 5, Concluding Remarks (`Article.tex:800–813`): interval colorability of $K_{1,1,2n}$
  (`isIntervalColorable_completeTripartiteGraph_one_one_two_mul`), sharpness of $n \ge 2$ at
  $K_{1,1,2}$ (`exists_continuous_use_completeTripartiteGraph_one_one_two`), and non-continuity of
  $\mathrm{USE}(V(K_{1,1,2n}), \alpha)$ for every interval coloring $\alpha$ when $n \ge 2$
  (`not_isContinuousSeq_upperSpectralEdge_completeTripartiteGraph_one_one_two_mul`).
-/

public section

open scoped BigOperators

namespace Papers.arxiv_1508_00158

open SimpleGraph

/-! ### Complete tripartite graphs `K_{m,n,l}` -/

/-- Indexed family of vertex parts `Fin m`, `Fin n`, and `Fin l` of the complete tripartite graph
`K_{m,n,l}`. -/
abbrev TripartitePart (m n l : ℕ) : Fin 3 → Type
  | 0 => Fin m
  | 1 => Fin n
  | 2 => Fin l

/-- Each part `TripartitePart m n l i` (`i : Fin 3`) carries its canonical `Fintype` instance. -/
scoped instance instFintypeTripartitePart (m n l : ℕ) :
    (i : Fin 3) → Fintype (TripartitePart m n l i)
  | 0 => inferInstanceAs (Fintype (Fin m))
  | 1 => inferInstanceAs (Fintype (Fin n))
  | 2 => inferInstanceAs (Fintype (Fin l))

/-- Equality on each part `TripartitePart m n l i` (`i : Fin 3`) is decidable. -/
scoped instance instDecidableEqTripartitePart (m n l : ℕ) :
    (i : Fin 3) → DecidableEq (TripartitePart m n l i)
  | 0 => inferInstanceAs (DecidableEq (Fin m))
  | 1 => inferInstanceAs (DecidableEq (Fin n))
  | 2 => inferInstanceAs (DecidableEq (Fin l))

/-- The complete tripartite graph `K_{m,n,l}` with vertex parts of sizes `m`, `n`, and `l`, realized
as `SimpleGraph.completeMultipartiteGraph` on `TripartitePart m n l`. -/
abbrev completeTripartiteGraph (m n l : ℕ) :
    SimpleGraph (Σ i : Fin 3, TripartitePart m n l i) :=
  completeMultipartiteGraph (TripartitePart m n l)

/-- Every complete tripartite graph `completeTripartiteGraph m n l` is complete multipartite. -/
theorem isCompleteMultipartite_completeTripartiteGraph (m n l : ℕ) :
    (completeTripartiteGraph m n l).IsCompleteMultipartite :=
  completeMultipartiteGraph.isCompleteMultipartite (TripartitePart m n l)

/-! ### Vertex structure of `K_{1,1,l}` -/

section OneOnePartHelpers

private def triVertA (l : ℕ) : Σ i : Fin 3, TripartitePart 1 1 l i :=
  ⟨0, ⟨0, Nat.one_pos⟩⟩

private def triVertB (l : ℕ) : Σ i : Fin 3, TripartitePart 1 1 l i :=
  ⟨1, ⟨0, Nat.one_pos⟩⟩

private def triVertC {l : ℕ} (k : Fin l) : Σ i : Fin 3, TripartitePart 1 1 l i :=
  ⟨2, k⟩

private lemma triVert_cases {l : ℕ} (v : Σ i : Fin 3, TripartitePart 1 1 l i) :
    v = triVertA l ∨ v = triVertB l ∨ ∃ k : Fin l, v = triVertC k := by
  rcases v with ⟨⟨i, hi⟩, x⟩
  match i, hi with
  | 0, _ => exact Or.inl (congrArg (Sigma.mk 0) (Subsingleton.elim x _))
  | 1, _ => exact Or.inr (Or.inl (congrArg (Sigma.mk 1) (Subsingleton.elim x _)))
  | 2, _ => exact Or.inr (Or.inr ⟨x, rfl⟩)

private lemma triVertA_ne_triVertB {l : ℕ} : triVertA l ≠ triVertB l := fun h ↦ by
  have hfst : (0 : Fin 3) = 1 := congrArg Sigma.fst h
  exact absurd hfst (by decide)

private lemma triVertA_ne_triVertC {l : ℕ} (k : Fin l) : triVertA l ≠ triVertC k := fun h ↦ by
  have hfst : (0 : Fin 3) = 2 := congrArg Sigma.fst h
  exact absurd hfst (by decide)

private lemma triVertB_ne_triVertC {l : ℕ} (k : Fin l) : triVertB l ≠ triVertC k := fun h ↦ by
  have hfst : (1 : Fin 3) = 2 := congrArg Sigma.fst h
  exact absurd hfst (by decide)

private lemma adj_triVertA_triVertB (l : ℕ) :
    (completeTripartiteGraph 1 1 l).Adj (triVertA l) (triVertB l) := by
  change (0 : Fin 3) ≠ 1
  decide

private lemma adj_triVertA_triVertC {l : ℕ} (k : Fin l) :
    (completeTripartiteGraph 1 1 l).Adj (triVertA l) (triVertC k) := by
  change (0 : Fin 3) ≠ 2
  decide

private lemma adj_triVertB_triVertC {l : ℕ} (k : Fin l) :
    (completeTripartiteGraph 1 1 l).Adj (triVertB l) (triVertC k) := by
  change (1 : Fin 3) ≠ 2
  decide

private lemma adj_triVertA_iff {l : ℕ} (v : Σ i : Fin 3, TripartitePart 1 1 l i) :
    (completeTripartiteGraph 1 1 l).Adj (triVertA l) v ↔
      v = triVertB l ∨ ∃ k : Fin l, v = triVertC k := by
  rcases triVert_cases v with rfl | rfl | ⟨k, rfl⟩
  · exact ⟨fun h ↦ False.elim ((completeTripartiteGraph 1 1 l).loopless.irrefl _ h),
      by rintro (h | ⟨k, h⟩); exacts [False.elim (triVertA_ne_triVertB h),
        False.elim (triVertA_ne_triVertC k h)]⟩
  · exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ adj_triVertA_triVertB l⟩
  · exact ⟨fun _ ↦ Or.inr ⟨k, rfl⟩, fun _ ↦ adj_triVertA_triVertC k⟩

private lemma adj_triVertB_iff {l : ℕ} (v : Σ i : Fin 3, TripartitePart 1 1 l i) :
    (completeTripartiteGraph 1 1 l).Adj (triVertB l) v ↔
      v = triVertA l ∨ ∃ k : Fin l, v = triVertC k := by
  rcases triVert_cases v with rfl | rfl | ⟨k, rfl⟩
  · exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ (adj_triVertA_triVertB l).symm⟩
  · exact ⟨fun h ↦ False.elim ((completeTripartiteGraph 1 1 l).loopless.irrefl _ h),
      by rintro (h | ⟨k, h⟩); exacts [False.elim (triVertA_ne_triVertB h.symm),
        False.elim (triVertB_ne_triVertC k h)]⟩
  · exact ⟨fun _ ↦ Or.inr ⟨k, rfl⟩, fun _ ↦ adj_triVertB_triVertC k⟩

private lemma adj_triVertC_iff {l : ℕ} (k : Fin l) (v : Σ i : Fin 3, TripartitePart 1 1 l i) :
    (completeTripartiteGraph 1 1 l).Adj (triVertC k) v ↔
      v = triVertA l ∨ v = triVertB l := by
  rcases triVert_cases v with rfl | rfl | ⟨k', rfl⟩
  · exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ (adj_triVertA_triVertC k).symm⟩
  · exact ⟨fun _ ↦ Or.inr rfl, fun _ ↦ (adj_triVertB_triVertC k).symm⟩
  · refine ⟨fun h ↦ ?_, ?_⟩
    · have h2 : (2 : Fin 3) ≠ 2 := h
      exact False.elim (h2 rfl)
    · rintro (h | h)
      · exact False.elim (triVertA_ne_triVertC k' h.symm)
      · exact False.elim (triVertB_ne_triVertC k' h.symm)

private lemma not_isIsolated_triVertA (l : ℕ) :
    ¬ (completeTripartiteGraph 1 1 l).IsIsolated (triVertA l) :=
  fun h ↦ h (triVertB l) (adj_triVertA_triVertB l)

private lemma not_isIsolated_triVertB (l : ℕ) :
    ¬ (completeTripartiteGraph 1 1 l).IsIsolated (triVertB l) :=
  fun h ↦ h (triVertA l) (adj_triVertA_triVertB l).symm

private lemma not_isIsolated_triVertC {l : ℕ} (k : Fin l) :
    ¬ (completeTripartiteGraph 1 1 l).IsIsolated (triVertC k) :=
  fun h ↦ h (triVertA l) (adj_triVertA_triVertC k).symm

end OneOnePartHelpers

/-! ### Explicit interval `(2n + 1)`-coloring of `K_{1,1,2n}` and sharpness at `n = 1` -/

section ExplicitColoring

private def pairPartner {n : ℕ} (k : Fin (2 * n)) : Fin (2 * n) :=
  if hk : k.val % 2 = 0 then
    ⟨k.val + 1, by have := k.isLt; omega⟩
  else
    ⟨k.val - 1, by have := k.isLt; omega⟩

private lemma pairPartner_val {n : ℕ} (k : Fin (2 * n)) :
    (pairPartner k).val = if k.val % 2 = 0 then k.val + 1 else k.val - 1 := by
  dsimp only [pairPartner]
  split_ifs <;> rfl

private lemma pairPartner_involutive {n : ℕ} : Function.Involutive (@pairPartner n) := by
  intro k
  apply Fin.ext
  simp only [pairPartner_val]
  split_ifs <;> omega

private lemma pairPartner_val_ne {n : ℕ} (k : Fin (2 * n)) : (pairPartner k).val ≠ k.val := by
  rw [pairPartner_val]
  split_ifs <;> omega

private def triColorFun {n : ℕ}
    (u v : Σ i : Fin 3, TripartitePart 1 1 (2 * n) i) : ℕ :=
  match u, v with
  | ⟨0, _⟩, ⟨1, _⟩ => 1
  | ⟨1, _⟩, ⟨0, _⟩ => 1
  | ⟨0, _⟩, ⟨2, k⟩ => k.val + 2
  | ⟨2, k⟩, ⟨0, _⟩ => k.val + 2
  | ⟨1, _⟩, ⟨2, k⟩ => (pairPartner k).val + 2
  | ⟨2, k⟩, ⟨1, _⟩ => (pairPartner k).val + 2
  | _, _ => 0

private lemma triColorFun_symm {n : ℕ}
    (u v : Σ i : Fin 3, TripartitePart 1 1 (2 * n) i) :
    triColorFun v u = triColorFun u v := by
  rcases u with ⟨⟨i, hi⟩, x⟩
  rcases v with ⟨⟨j, hj⟩, y⟩
  match i, hi, j, hj with
  | 0, _, 0, _ | 0, _, 1, _ | 0, _, 2, _
  | 1, _, 0, _ | 1, _, 1, _ | 1, _, 2, _
  | 2, _, 0, _ | 2, _, 1, _ | 2, _, 2, _ => rfl

private def triStandardColoring (n : ℕ) :
    (completeTripartiteGraph 1 1 (2 * n)).EdgeLabeling ℕ :=
  EdgeLabeling.mk (fun u v _ ↦ triColorFun u v) (fun u v _ ↦ triColorFun_symm u v)

private lemma incidentColorSet_triStandardColoring_A (n : ℕ) :
    (triStandardColoring n).incidentColorSet (triVertA (2 * n)) =
      Set.Ico 1 (1 + (2 * n + 1)) := by
  ext c
  simp only [EdgeLabeling.mem_incidentColorSet_iff, Set.mem_Ico]
  constructor
  · rintro ⟨w, hw, rfl⟩
    rcases (adj_triVertA_iff w).mp hw with rfl | ⟨k, rfl⟩
    · change 1 ≤ 1 ∧ 1 < 1 + (2 * n + 1)
      omega
    · change 1 ≤ k.val + 2 ∧ k.val + 2 < 1 + (2 * n + 1)
      have hk := k.isLt
      omega
  · rintro ⟨hc1, hc2⟩
    rcases eq_or_lt_of_le hc1 with rfl | hlt
    · exact ⟨triVertB (2 * n), adj_triVertA_triVertB (2 * n), rfl⟩
    · refine ⟨triVertC ⟨c - 2, by omega⟩, adj_triVertA_triVertC _, ?_⟩
      change (c - 2) + 2 = c
      omega

private lemma incidentColorSet_triStandardColoring_B (n : ℕ) :
    (triStandardColoring n).incidentColorSet (triVertB (2 * n)) =
      Set.Ico 1 (1 + (2 * n + 1)) := by
  ext c
  simp only [EdgeLabeling.mem_incidentColorSet_iff, Set.mem_Ico]
  constructor
  · rintro ⟨w, hw, rfl⟩
    rcases (adj_triVertB_iff w).mp hw with rfl | ⟨k, rfl⟩
    · change 1 ≤ 1 ∧ 1 < 1 + (2 * n + 1)
      omega
    · change 1 ≤ (pairPartner k).val + 2 ∧ (pairPartner k).val + 2 < 1 + (2 * n + 1)
      have hk := (pairPartner k).isLt
      omega
  · rintro ⟨hc1, hc2⟩
    rcases eq_or_lt_of_le hc1 with rfl | hlt
    · exact ⟨triVertA (2 * n), (adj_triVertA_triVertB (2 * n)).symm, rfl⟩
    · let k₀ : Fin (2 * n) := ⟨c - 2, by omega⟩
      refine ⟨triVertC (pairPartner k₀), adj_triVertB_triVertC _, ?_⟩
      change (pairPartner (pairPartner k₀)).val + 2 = c
      rw [pairPartner_involutive k₀]
      change (c - 2) + 2 = c
      omega

private lemma incidentColorSet_triStandardColoring_C {n : ℕ} (k : Fin (2 * n)) :
    (triStandardColoring n).incidentColorSet (triVertC k) =
      Set.Icc (2 * (k.val / 2) + 2) (2 * (k.val / 2) + 3) := by
  ext c
  simp only [EdgeLabeling.mem_incidentColorSet_iff, Set.mem_Icc]
  constructor
  · rintro ⟨w, hw, rfl⟩
    rcases (adj_triVertC_iff k w).mp hw with rfl | rfl
    · change 2 * (k.val / 2) + 2 ≤ k.val + 2 ∧ k.val + 2 ≤ 2 * (k.val / 2) + 3
      omega
    · change 2 * (k.val / 2) + 2 ≤ (pairPartner k).val + 2 ∧
        (pairPartner k).val + 2 ≤ 2 * (k.val / 2) + 3
      rw [pairPartner_val]
      split_ifs <;> omega
  · rintro ⟨hc1, hc2⟩
    by_cases hk : k.val % 2 = 0
    · rcases eq_or_lt_of_le hc1 with rfl | hlt
      · refine ⟨triVertA (2 * n), (adj_triVertA_triVertC k).symm, ?_⟩
        change k.val + 2 = 2 * (k.val / 2) + 2
        omega
      · refine ⟨triVertB (2 * n), (adj_triVertB_triVertC k).symm, ?_⟩
        change (pairPartner k).val + 2 = c
        simp only [pairPartner_val, hk, ↓reduceIte]
        omega
    · rcases eq_or_lt_of_le hc1 with rfl | hlt
      · refine ⟨triVertB (2 * n), (adj_triVertB_triVertC k).symm, ?_⟩
        change (pairPartner k).val + 2 = 2 * (k.val / 2) + 2
        simp only [pairPartner_val, hk, ↓reduceIte]
        omega
      · refine ⟨triVertA (2 * n), (adj_triVertA_triVertC k).symm, ?_⟩
        change k.val + 2 = c
        omega

private lemma isNormalizedIntervalEdgeColoring_triStandardColoring (n : ℕ) :
    (completeTripartiteGraph 1 1 (2 * n)).IsNormalizedIntervalEdgeColoring
      (2 * n + 1) (triStandardColoring n) := by
  rw [isNormalizedIntervalEdgeColoring_iff]
  refine ⟨?_, ?_, ?_⟩
  · rw [isProperEdgeColoring_iff_forall_adj]
    intro v w₁ w₂ h₁ h₂ hcol
    change (triStandardColoring n).get v w₁ h₁ = (triStandardColoring n).get v w₂ h₂ at hcol
    rcases triVert_cases v with rfl | rfl | ⟨k, rfl⟩
    · rcases (adj_triVertA_iff w₁).mp h₁ with rfl | ⟨k₁, rfl⟩ <;>
        rcases (adj_triVertA_iff w₂).mp h₂ with rfl | ⟨k₂, rfl⟩
      · rfl
      · change 1 = k₂.val + 2 at hcol; omega
      · change k₁.val + 2 = 1 at hcol; omega
      · change k₁.val + 2 = k₂.val + 2 at hcol
        exact congrArg triVertC (Fin.ext (by omega))
    · rcases (adj_triVertB_iff w₁).mp h₁ with rfl | ⟨k₁, rfl⟩ <;>
        rcases (adj_triVertB_iff w₂).mp h₂ with rfl | ⟨k₂, rfl⟩
      · rfl
      · change 1 = (pairPartner k₂).val + 2 at hcol; omega
      · change (pairPartner k₁).val + 2 = 1 at hcol; omega
      · change (pairPartner k₁).val + 2 = (pairPartner k₂).val + 2 at hcol
        have hp : pairPartner k₁ = pairPartner k₂ := Fin.ext (by omega)
        exact congrArg triVertC (pairPartner_involutive.injective hp)
    · rcases (adj_triVertC_iff k w₁).mp h₁ with rfl | rfl <;>
        rcases (adj_triVertC_iff k w₂).mp h₂ with rfl | rfl
      · rfl
      · change k.val + 2 = (pairPartner k).val + 2 at hcol
        exact False.elim (pairPartner_val_ne k (by omega))
      · change (pairPartner k).val + 2 = k.val + 2 at hcol
        exact False.elim (pairPartner_val_ne k (by omega))
      · rfl
  · ext c
    constructor
    · rintro ⟨⟨s, hs⟩, rfl⟩
      induction s using Sym2.ind with | _ u w =>
      change (triStandardColoring n).get u w hs ∈ Set.Ico 1 (1 + (2 * n + 1))
      have hmem : (triStandardColoring n).get u w hs ∈
          (triStandardColoring n).incidentColorSet u :=
        (triStandardColoring n).mem_incidentColorSet_of_adj hs
      rcases triVert_cases u with rfl | rfl | ⟨k, rfl⟩
      · rwa [incidentColorSet_triStandardColoring_A] at hmem
      · rwa [incidentColorSet_triStandardColoring_B] at hmem
      · rw [incidentColorSet_triStandardColoring_C, Set.mem_Icc] at hmem
        rw [Set.mem_Ico]
        have hk := k.isLt
        omega
    · intro hc
      have hmem : c ∈ (triStandardColoring n).incidentColorSet (triVertA (2 * n)) := by
        rwa [incidentColorSet_triStandardColoring_A]
      obtain ⟨w, hw, rfl⟩ := EdgeLabeling.mem_incidentColorSet_iff.mp hmem
      exact ⟨⟨s(triVertA (2 * n), w), hw⟩, rfl⟩
  · intro v
    rcases triVert_cases v with rfl | rfl | ⟨k, rfl⟩
    · rw [incidentColorSet_triStandardColoring_A]
      exact Set.ordConnected_Ico
    · rw [incidentColorSet_triStandardColoring_B]
      exact Set.ordConnected_Ico
    · rw [incidentColorSet_triStandardColoring_C]
      exact Set.ordConnected_Icc

/-- For every `n : ℕ`, the complete tripartite graph `K_{1,1,2n}` admits a normalized (`1`-based)
interval `(2 * n + 1)`-coloring. -/
theorem exists_isNormalizedIntervalEdgeColoring_completeTripartiteGraph_one_one_two_mul (n : ℕ) :
    ∃ α : (completeTripartiteGraph 1 1 (2 * n)).EdgeLabeling ℕ,
      (completeTripartiteGraph 1 1 (2 * n)).IsNormalizedIntervalEdgeColoring (2 * n + 1) α :=
  ⟨triStandardColoring n, isNormalizedIntervalEdgeColoring_triStandardColoring n⟩

/-- For every `0 < n`, the complete tripartite graph `K_{1,1,2n}` is interval colorable. -/
theorem isIntervalColorable_completeTripartiteGraph_one_one_two_mul {n : ℕ} (hn : 0 < n) :
    (completeTripartiteGraph 1 1 (2 * n)).IsIntervalColorable :=
  isIntervalColorable_iff.mpr
    ⟨2 * n + 1, Nat.lt_succ_of_lt (Nat.mul_pos Nat.two_pos hn), triStandardColoring n,
      (isNormalizedIntervalEdgeColoring_triStandardColoring n).isIntervalEdgeColoring⟩

/-- Hypothesis-sharpness witness at `n = 1`: `K_{1,1,2}` admits an interval `3`-coloring whose
global upper spectral edge `α.upperSpectralEdge Finset.univ` is a continuous sequence, showing that
the bound `2 ≤ n` in
`not_isContinuousSeq_upperSpectralEdge_completeTripartiteGraph_one_one_two_mul` cannot be lowered
to `1 ≤ n`. -/
theorem exists_continuous_use_completeTripartiteGraph_one_one_two :
    ∃ (t : ℕ) (α : (completeTripartiteGraph 1 1 2).EdgeLabeling ℕ),
      0 < t ∧ (completeTripartiteGraph 1 1 2).IsIntervalEdgeColoring t α ∧
        (α.upperSpectralEdge Finset.univ).IsContinuousSeq := by
  let α : (completeTripartiteGraph 1 1 2).EdgeLabeling ℕ := triStandardColoring 1
  have hnorm : (completeTripartiteGraph 1 1 2).IsNormalizedIntervalEdgeColoring 3 α :=
    isNormalizedIntervalEdgeColoring_triStandardColoring 1
  have hint : (completeTripartiteGraph 1 1 2).IsIntervalEdgeColoring 3 α :=
    hnorm.isIntervalEdgeColoring
  have hmax_all : ∀ v : Σ i : Fin 3, TripartitePart 1 1 2 i, α.maxIncidentColor v = 3 := by
    intro v
    have hsSup : ∀ a : ℕ, a ≤ 3 → sSup (Set.Icc a 3) = 3 := fun a ha ↦
      le_antisymm
        (csSup_le ⟨3, ha, le_rfl⟩ fun _ hx ↦ hx.2)
        (le_csSup (Set.finite_Icc a 3).bddAbove ⟨ha, le_rfl⟩)
    have hIco : Set.Ico 1 (1 + (2 * 1 + 1)) = Set.Icc 1 3 := by
      ext c; simp only [Set.mem_Ico, Set.mem_Icc]; omega
    rcases triVert_cases v with rfl | rfl | ⟨k, rfl⟩
    · rw [EdgeLabeling.maxIncidentColor_def, incidentColorSet_triStandardColoring_A 1, hIco]
      exact hsSup 1 (by omega)
    · rw [EdgeLabeling.maxIncidentColor_def, incidentColorSet_triStandardColoring_B 1, hIco]
      exact hsSup 1 (by omega)
    · rw [EdgeLabeling.maxIncidentColor_def]
      change sSup ((triStandardColoring 1).incidentColorSet (triVertC k)) = 3
      rw [incidentColorSet_triStandardColoring_C (n := 1) k]
      have hk : k.val / 2 = 0 := by have := k.isLt; omega
      rw [hk]
      exact hsSup 2 (by omega)
  refine ⟨3, α, by omega, hint, ?_⟩
  set L := α.upperSpectralEdge Finset.univ
  have h3_mem : 3 ∈ L := EdgeLabeling.mem_upperSpectralEdge_iff.mpr
    ⟨triVertA 2, Finset.mem_univ _, hmax_all _⟩
  have hne : L ≠ [] := List.ne_nil_of_mem h3_mem
  have hall_eq : ∀ z ∈ L, z = 3 := by
    intro z hz
    obtain ⟨v, _, rfl⟩ := EdgeLabeling.mem_upperSpectralEdge_iff.mp hz
    exact hmax_all v
  rw [List.isContinuousSeq_iff]
  refine ⟨hne, α.pairwise_le_upperSpectralEdge Finset.univ, fun x hx1 hx2 ↦ ?_⟩
  have hmin : L.seqMin = 3 := hall_eq _ (List.seqMin_mem hne)
  have hmax : L.seqMax = 3 := hall_eq _ (List.seqMax_mem hne)
  obtain rfl : x = 3 := by omega
  exact h3_mem

end ExplicitColoring

/-! ### Non-continuity of `USE(V(K_{1,1,2n}), α)` for `n ≥ 2` -/

section Obstruction

private lemma sum_Icc_add (l m : ℕ) :
    ∑ z ∈ Finset.Icc l (l + m), z = (m + 1) * l + ∑ i ∈ Finset.range (m + 1), i := by
  have hmap : Finset.Icc l (l + m) = (Finset.range (m + 1)).image (fun i ↦ l + i) := by
    ext z
    simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨z - l, by omega, by omega⟩,
      fun ⟨i, hi, hzi⟩ ↦ ⟨by omega, by omega⟩⟩
  rw [hmap, Finset.sum_image (fun _ _ _ _ h ↦ add_left_cancel h), Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_range, smul_eq_mul]

private lemma erase_two_image_eq_Ico {α : Type*} [DecidableEq α] {S : Finset α} {f : α → ℕ}
    {p m' : ℕ} {k₁ k₂ : α} (hf_inj : Set.InjOn f S)
    (hf_img : S.image f = Finset.Ico p (p + (m' + 2)))
    (hk₁ : k₁ ∈ S) (hk₂ : k₂ ∈ S)
    (hfk : (f k₁ = p ∧ f k₂ = p + 1) ∨ (f k₁ = p + 1 ∧ f k₂ = p)) :
    ((S.erase k₁).erase k₂).image f = Finset.Ico (p + 2) ((p + 2) + m') := by
  ext z
  simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_Ico]
  constructor
  · rintro ⟨k, ⟨hk2, hk1, hkS⟩, rfl⟩
    have hmem : f k ∈ Finset.Ico p (p + (m' + 2)) := hf_img ▸ Finset.mem_image_of_mem f hkS
    have hne1 : f k ≠ f k₁ := fun h ↦ hk1 (hf_inj hkS hk₁ h)
    have hne2 : f k ≠ f k₂ := fun h ↦ hk2 (hf_inj hkS hk₂ h)
    have hb := Finset.mem_Ico.mp hmem
    rcases hfk with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  · rintro ⟨hz1, hz2⟩
    have hmem : z ∈ Finset.Ico p (p + (m' + 2)) := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    obtain ⟨k, hkS, rfl⟩ := Finset.mem_image.mp (hf_img.symm ▸ hmem)
    refine ⟨k, ⟨?_, ?_, hkS⟩, rfl⟩
    · rintro rfl; rcases hfk with ⟨_, h2⟩ | ⟨_, h2⟩ <;> omega
    · rintro rfl; rcases hfk with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega

private lemma even_and_image_max_of_adj_image_Ico {α : Type*} (m : ℕ) {p : ℕ} {S : Finset α}
    {x y : α → ℕ} (hx_inj : Set.InjOn x S) (hy_inj : Set.InjOn y S)
    (hx_img : S.image x = Finset.Ico p (p + m))
    (hy_img : S.image y = Finset.Ico p (p + m))
    (hadj : ∀ k ∈ S, y k = x k + 1 ∨ x k = y k + 1) :
    ∃ q : ℕ, m = 2 * q ∧
      S.image (fun k ↦ max (x k) (y k)) =
        (Finset.range q).image (fun r ↦ p + 2 * r + 1) := by
  classical
  induction m using Nat.strong_induction_on generalizing p S with
  | ind m ih =>
    match m with
    | 0 =>
      have hS : S = ∅ := (Finset.image_eq_empty (f := x)).mp (by simpa using hx_img)
      exact ⟨0, rfl, by simp [hS]⟩
    | 1 =>
      have hp_mem : p ∈ Finset.Ico p (p + 1) := Finset.mem_Ico.mpr ⟨le_rfl, Nat.lt_succ_self p⟩
      obtain ⟨k, hkS, hxk⟩ := Finset.mem_image.mp (hx_img.symm ▸ hp_mem)
      have hyk := Finset.mem_Ico.mp (hy_img ▸ Finset.mem_image_of_mem y hkS)
      have hk_adj := hadj k hkS
      omega
    | m' + 2 =>
      have hp_mem : p ∈ Finset.Ico p (p + (m' + 2)) :=
        Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩
      obtain ⟨k₁, hk₁S, hxk₁⟩ := Finset.mem_image.mp (hx_img.symm ▸ hp_mem)
      have hyk₁_bds := Finset.mem_Ico.mp (hy_img ▸ Finset.mem_image_of_mem y hk₁S)
      have hyk₁ : y k₁ = p + 1 := by have := hadj k₁ hk₁S; omega
      obtain ⟨k₂, hk₂S, hyk₂⟩ := Finset.mem_image.mp (hy_img.symm ▸ hp_mem)
      have hxk₂_bds := Finset.mem_Ico.mp (hx_img ▸ Finset.mem_image_of_mem x hk₂S)
      have hxk₂ : x k₂ = p + 1 := by have := hadj k₂ hk₂S; omega
      let S' : Finset α := (S.erase k₁).erase k₂
      have hS'_sub : S' ⊆ S := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
      have hx'_img : S'.image x = Finset.Ico (p + 2) ((p + 2) + m') :=
        erase_two_image_eq_Ico hx_inj hx_img hk₁S hk₂S (Or.inl ⟨hxk₁, hxk₂⟩)
      have hy'_img : S'.image y = Finset.Ico (p + 2) ((p + 2) + m') :=
        erase_two_image_eq_Ico hy_inj hy_img hk₁S hk₂S (Or.inr ⟨hyk₁, hyk₂⟩)
      obtain ⟨q', hm'_eq, hmax_S'⟩ := ih m' (by omega) (hx_inj.mono hS'_sub) (hy_inj.mono hS'_sub)
        hx'_img hy'_img (fun k hk ↦ hadj k (hS'_sub hk))
      refine ⟨q' + 1, by omega, ?_⟩
      have hS_decomp : S = insert k₁ (insert k₂ S') := by
        ext k
        simp only [S', Finset.mem_insert, Finset.mem_erase]
        exact ⟨fun hk ↦ by
          by_cases h1 : k = k₁; · exact Or.inl h1
          by_cases h2 : k = k₂; · exact Or.inr (Or.inl h2)
          exact Or.inr (Or.inr ⟨h2, h1, hk⟩),
          by rintro (rfl | rfl | ⟨_, _, hk⟩) <;> assumption⟩
      rw [hS_decomp, Finset.image_insert, Finset.image_insert, hmax_S']
      have hg₁ : max (x k₁) (y k₁) = p + 1 := by omega
      have hg₂ : max (x k₂) (y k₂) = p + 1 := by omega
      rw [hg₁, hg₂, Finset.insert_idem]
      ext z
      simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_range]
      constructor
      · rintro (rfl | ⟨r', hr', rfl⟩)
        · exact ⟨0, Nat.succ_pos q', by omega⟩
        · exact ⟨r' + 1, Nat.succ_lt_succ hr', by omega⟩
      · rintro ⟨r, hr, rfl⟩
        rcases r with _ | r'
        · exact Or.inl (by omega)
        · exact Or.inr ⟨r', by omega, by omega⟩

private lemma apex_spectrum_props {n t : ℕ}
    {α : (completeTripartiteGraph 1 1 (2 * n)).EdgeLabeling ℕ}
    (hα : (completeTripartiteGraph 1 1 (2 * n)).IsIntervalEdgeColoring t α)
    {u w : Σ i : Fin 3, TripartitePart 1 1 (2 * n) i}
    (hu_not_iso : ¬ (completeTripartiteGraph 1 1 (2 * n)).IsIsolated u)
    (huw : (completeTripartiteGraph 1 1 (2 * n)).Adj u w)
    (hadj_iff : ∀ v, (completeTripartiteGraph 1 1 (2 * n)).Adj u v ↔
      v = w ∨ ∃ k : Fin (2 * n), v = triVertC k)
    (hw_ne_C : ∀ k : Fin (2 * n), triVertC k ≠ w) :
    let f : Fin (2 * n) → ℕ := fun k ↦ α.get u (triVertC k) ((hadj_iff _).mpr (Or.inr ⟨k, rfl⟩))
    let c₀ : ℕ := α.get u w huw
    let l : ℕ := α.minIncidentColor u
    Function.Injective f ∧
      α.maxIncidentColor u = l + 2 * n ∧
      c₀ ∈ Finset.Icc l (l + 2 * n) ∧
      insert c₀ (Finset.univ.image f) = Finset.Icc l (l + 2 * n) ∧
      c₀ ∉ Finset.univ.image f := by
  intro f c₀ l
  have hprop := isProperEdgeColoring_iff_forall_adj.mp hα.isProperEdgeColoring
  have hf_inj : Function.Injective f := by
    intro k₁ k₂ heq
    have hC : triVertC k₁ = triVertC k₂ := hprop u (triVertC k₁) (triVertC k₂)
      ((hadj_iff _).mpr (Or.inr ⟨k₁, rfl⟩)) ((hadj_iff _).mpr (Or.inr ⟨k₂, rfl⟩)) heq
    exact Sigma.mk.inj_iff.mp hC |>.2 |> eq_of_heq
  have hc₀_notMem : c₀ ∉ Finset.univ.image f := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    intro k hk
    exact hw_ne_C k (hprop u (triVertC k) w ((hadj_iff _).mpr (Or.inr ⟨k, rfl⟩)) huw hk)
  let S : Finset ℕ := insert c₀ (Finset.univ.image f)
  have hS_coe : (S : Set ℕ) = α.incidentColorSet u := by
    ext z
    simp only [S, Finset.coe_insert, Finset.coe_image, Finset.coe_univ, Set.image_univ,
      Set.mem_insert_iff, Set.mem_range, EdgeLabeling.mem_incidentColorSet_iff]
    constructor
    · rintro (rfl | ⟨k, rfl⟩)
      · exact ⟨w, huw, rfl⟩
      · exact ⟨triVertC k, (hadj_iff _).mpr (Or.inr ⟨k, rfl⟩), rfl⟩
    · rintro ⟨v, hv, rfl⟩
      rcases (hadj_iff v).mp hv with rfl | ⟨k, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨k, rfl⟩
  have hIcc_eq : S = Finset.Icc l (α.maxIncidentColor u) := by
    apply Finset.coe_inj.mp
    rw [hS_coe, Finset.coe_Icc]
    exact hα.incidentColorSet_eq_Icc hu_not_iso
  have hS_card : S.card = 2 * n + 1 := by
    rw [Finset.card_insert_of_notMem hc₀_notMem, Finset.card_image_of_injective _ hf_inj,
      Finset.card_univ, Fintype.card_fin]
  have hle : l ≤ α.maxIncidentColor u :=
    α.minIncidentColor_le_maxIncidentColor (hα.finite_incidentColorSet u)
  have hcard_Icc : (Finset.Icc l (α.maxIncidentColor u)).card = 2 * n + 1 :=
    hIcc_eq ▸ hS_card
  rw [Nat.card_Icc] at hcard_Icc
  have hmax_eq : α.maxIncidentColor u = l + 2 * n := by omega
  rw [hmax_eq] at hIcc_eq
  exact ⟨hf_inj, hmax_eq, hIcc_eq ▸ Finset.mem_insert_self c₀ _, hIcc_eq, hc₀_notMem⟩

/-- For every `n ≥ 2` and every interval `t`-coloring `α` (`0 < t`) of `K_{1,1,2n}`, the global
upper spectral edge `α.upperSpectralEdge Finset.univ` is not a continuous sequence. -/
theorem not_isContinuousSeq_upperSpectralEdge_completeTripartiteGraph_one_one_two_mul
    {n t : ℕ} (hn : 2 ≤ n) (ht : 0 < t)
    {α : (completeTripartiteGraph 1 1 (2 * n)).EdgeLabeling ℕ}
    (hα : (completeTripartiteGraph 1 1 (2 * n)).IsIntervalEdgeColoring t α) :
    ¬ (α.upperSpectralEdge Finset.univ).IsContinuousSeq := by
  let a := triVertA (2 * n)
  let b := triVertB (2 * n)
  have hab : (completeTripartiteGraph 1 1 (2 * n)).Adj a b := adj_triVertA_triVertB (2 * n)
  let x : Fin (2 * n) → ℕ := fun k ↦ α.get a (triVertC k) (adj_triVertA_triVertC k)
  let y : Fin (2 * n) → ℕ := fun k ↦ α.get b (triVertC k) (adj_triVertB_triVertC k)
  obtain ⟨hx_inj, hmax_a, hcab_a, hins_a, hcab_not_x⟩ := apex_spectrum_props hα
    (not_isIsolated_triVertA (2 * n)) hab adj_triVertA_iff
    (fun k ↦ (triVertB_ne_triVertC k).symm)
  obtain ⟨hy_inj, hmax_b, hcab_b', hins_b', hcab_not_y'⟩ := apex_spectrum_props hα
    (not_isIsolated_triVertB (2 * n)) hab.symm adj_triVertB_iff
    (fun k ↦ (triVertA_ne_triVertC k).symm)
  set cab : ℕ := α.get a b hab
  set la : ℕ := α.minIncidentColor a
  set lb : ℕ := α.minIncidentColor b
  have hcab_ba : α.get b a hab.symm = cab := EdgeLabeling.get_comm a b hab.symm
  rw [hcab_ba] at hcab_b' hins_b' hcab_not_y'
  change insert cab (Finset.univ.image x) = Finset.Icc la (la + 2 * n) at hins_a
  change cab ∉ Finset.univ.image x at hcab_not_x
  change insert cab (Finset.univ.image y) = Finset.Icc lb (lb + 2 * n) at hins_b'
  change cab ∉ Finset.univ.image y at hcab_not_y'
  have hinc_c : ∀ k : Fin (2 * n), α.incidentColorSet (triVertC k) = {x k, y k} := by
    intro k
    ext z
    simp only [EdgeLabeling.mem_incidentColorSet_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨w, hw, rfl⟩
      rcases (adj_triVertC_iff k w).mp hw with rfl | rfl
      · exact Or.inl (EdgeLabeling.get_comm a (triVertC k) hw)
      · exact Or.inr (EdgeLabeling.get_comm b (triVertC k) hw)
    · rintro (rfl | rfl)
      · exact ⟨a, (adj_triVertA_triVertC k).symm,
          EdgeLabeling.get_comm a (triVertC k) (adj_triVertA_triVertC k).symm⟩
      · exact ⟨b, (adj_triVertB_triVertC k).symm,
          EdgeLabeling.get_comm b (triVertC k) (adj_triVertB_triVertC k).symm⟩
  have hadj_xy : ∀ k : Fin (2 * n), y k = x k + 1 ∨ x k = y k + 1 := by
    intro k
    have hprop := isProperEdgeColoring_iff_forall_adj.mp hα.isProperEdgeColoring
    have hxy_ne : x k ≠ y k := by
      intro heq
      have hcomm : α.get (triVertC k) a (adj_triVertA_triVertC k).symm =
          α.get (triVertC k) b (adj_triVertB_triVertC k).symm := by
        rw [EdgeLabeling.get_comm a (triVertC k), EdgeLabeling.get_comm b (triVertC k)]
        exact heq
      exact triVertA_ne_triVertB (hprop (triVertC k) a b _ _ hcomm)
    have hord := hα.ordConnected_incidentColorSet (triVertC k)
    rw [hinc_c k] at hord
    rcases lt_or_gt_of_ne hxy_ne with hlt | hgt
    · by_contra hnot
      have hmid : x k + 1 ∈ ({x k, y k} : Set ℕ) :=
        hord.out (Set.mem_insert _ _) (Set.mem_insert_of_mem _ rfl) ⟨by omega, by omega⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmid
      omega
    · by_contra hnot
      have hmid : y k + 1 ∈ ({x k, y k} : Set ℕ) :=
        hord.out (Set.mem_insert_of_mem _ rfl) (Set.mem_insert _ _) ⟨by omega, by omega⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmid
      omega
  have hmax_c : ∀ k : Fin (2 * n), α.maxIncidentColor (triVertC k) = max (x k) (y k) := by
    intro k
    have hIcc := hα.incidentColorSet_eq_Icc (not_isIsolated_triVertC k)
    rw [hinc_c k] at hIcc
    have hx_mem : x k ∈ Set.Icc (α.minIncidentColor (triVertC k))
        (α.maxIncidentColor (triVertC k)) := hIcc ▸ Set.mem_insert _ _
    have hy_mem : y k ∈ Set.Icc (α.minIncidentColor (triVertC k))
        (α.maxIncidentColor (triVertC k)) := hIcc ▸ Set.mem_insert_of_mem _ rfl
    have hmax_mem : α.maxIncidentColor (triVertC k) ∈ ({x k, y k} : Set ℕ) := by
      rw [hIcc]
      exact ⟨α.minIncidentColor_le_maxIncidentColor (hα.finite_incidentColorSet _), le_rfl⟩
    simp only [Set.mem_Icc, Set.mem_insert_iff, Set.mem_singleton_iff] at hx_mem hy_mem hmax_mem
    omega
  -- Step 1: Show `la = lb` by comparing sums over `Fin (2 * n)`.
  have hsum_x : cab + ∑ k : Fin (2 * n), x k =
      (2 * n + 1) * la + ∑ i ∈ Finset.range (2 * n + 1), i := by
    have hs := congrArg (fun s : Finset ℕ ↦ ∑ z ∈ s, z) hins_a
    rw [Finset.sum_insert hcab_not_x, Finset.sum_image (fun _ _ _ _ h ↦ hx_inj h),
      sum_Icc_add] at hs
    exact hs
  have hsum_y : cab + ∑ k : Fin (2 * n), y k =
      (2 * n + 1) * lb + ∑ i ∈ Finset.range (2 * n + 1), i := by
    have hs := congrArg (fun s : Finset ℕ ↦ ∑ z ∈ s, z) hins_b'
    rw [Finset.sum_insert hcab_not_y', Finset.sum_image (fun _ _ _ _ h ↦ hy_inj h),
      sum_Icc_add] at hs
    exact hs
  have hxy_le : ∑ k : Fin (2 * n), x k ≤ (∑ k : Fin (2 * n), y k) + 2 * n := by
    calc ∑ k : Fin (2 * n), x k
        ≤ ∑ k : Fin (2 * n), (y k + 1) :=
          Finset.sum_le_sum fun k _ ↦ by have := hadj_xy k; omega
      _ = (∑ k : Fin (2 * n), y k) + 2 * n := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            smul_eq_mul, mul_one]
  have hyx_le : ∑ k : Fin (2 * n), y k ≤ (∑ k : Fin (2 * n), x k) + 2 * n := by
    calc ∑ k : Fin (2 * n), y k
        ≤ ∑ k : Fin (2 * n), (x k + 1) :=
          Finset.sum_le_sum fun k _ ↦ by have := hadj_xy k; omega
      _ = (∑ k : Fin (2 * n), x k) + 2 * n := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            smul_eq_mul, mul_one]
  have hla_eq_lb : la = lb := by
    rcases lt_trichotomy la lb with hlt | heq | hgt
    · have hmul : (2 * n + 1) * (la + 1) ≤ (2 * n + 1) * lb := Nat.mul_le_mul_left _ hlt
      rw [Nat.mul_add, Nat.mul_one] at hmul
      omega
    · exact heq
    · have hmul : (2 * n + 1) * (lb + 1) ≤ (2 * n + 1) * la := Nat.mul_le_mul_left _ hgt
      rw [Nat.mul_add, Nat.mul_one] at hmul
      omega
  -- Step 2: Parity and gap analysis on `[la, cab)` and `(cab, la + 2n]`.
  rw [← hla_eq_lb] at hmax_b hins_b'
  have hx_sdiff : Finset.univ.image x = Finset.Icc la (la + 2 * n) \ {cab} := by
    ext z
    simp only [Finset.mem_sdiff, Finset.mem_singleton]
    rw [← hins_a, Finset.mem_insert]
    exact ⟨fun hz ↦ ⟨Or.inr hz, fun h ↦ hcab_not_x (h ▸ hz)⟩,
      fun ⟨h1, h2⟩ ↦ h1.resolve_left h2⟩
  have hy_sdiff : Finset.univ.image y = Finset.Icc la (la + 2 * n) \ {cab} := by
    ext z
    simp only [Finset.mem_sdiff, Finset.mem_singleton]
    rw [← hins_b', Finset.mem_insert]
    exact ⟨fun hz ↦ ⟨Or.inr hz, fun h ↦ hcab_not_y' (h ▸ hz)⟩,
      fun ⟨h1, h2⟩ ↦ h1.resolve_left h2⟩
  have hx_mem_R : ∀ k : Fin (2 * n), (la ≤ x k ∧ x k ≤ la + 2 * n) ∧ x k ≠ cab := by
    intro k
    have hm : x k ∈ Finset.Icc la (la + 2 * n) \ {cab} :=
      hx_sdiff ▸ Finset.mem_image_of_mem x (Finset.mem_univ k)
    simpa [Finset.mem_sdiff, Finset.mem_Icc] using hm
  have hy_mem_R : ∀ k : Fin (2 * n), (la ≤ y k ∧ y k ≤ la + 2 * n) ∧ y k ≠ cab := by
    intro k
    have hm : y k ∈ Finset.Icc la (la + 2 * n) \ {cab} :=
      hy_sdiff ▸ Finset.mem_image_of_mem y (Finset.mem_univ k)
    simpa [Finset.mem_sdiff, Finset.mem_Icc] using hm
  let S₁ : Finset (Fin (2 * n)) := Finset.univ.filter (fun k ↦ x k < cab)
  let S₂ : Finset (Fin (2 * n)) := Finset.univ.filter (fun k ↦ cab < x k)
  have hcab_bds := Finset.mem_Icc.mp hcab_a
  have hS₁_x : S₁.image x = Finset.Ico la (la + (cab - la)) := by
    ext z
    simp only [S₁, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico]
    constructor
    · rintro ⟨k, hlt, rfl⟩
      have hk := hx_mem_R k
      omega
    · rintro ⟨hz1, hz2⟩
      have hmem : z ∈ Finset.Icc la (la + 2 * n) \ {cab} := by
        simp only [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_singleton]
        omega
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp (hx_sdiff.symm ▸ hmem)
      exact ⟨k, by omega, rfl⟩
  have hS₁_y : S₁.image y = Finset.Ico la (la + (cab - la)) := by
    ext z
    simp only [S₁, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico]
    constructor
    · rintro ⟨k, hlt, rfl⟩
      have hxk := hx_mem_R k; have hyk := hy_mem_R k; have hadj := hadj_xy k
      omega
    · rintro ⟨hz1, hz2⟩
      have hmem : z ∈ Finset.Icc la (la + 2 * n) \ {cab} := by
        simp only [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_singleton]
        omega
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp (hy_sdiff.symm ▸ hmem)
      have hxk := hx_mem_R k; have hadj := hadj_xy k
      exact ⟨k, by omega, rfl⟩
  have hS₂_x : S₂.image x = Finset.Ico (cab + 1) ((cab + 1) + (la + 2 * n - cab)) := by
    ext z
    simp only [S₂, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico]
    constructor
    · rintro ⟨k, hgt, rfl⟩
      have hk := hx_mem_R k
      omega
    · rintro ⟨hz1, hz2⟩
      have hmem : z ∈ Finset.Icc la (la + 2 * n) \ {cab} := by
        simp only [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_singleton]
        omega
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp (hx_sdiff.symm ▸ hmem)
      exact ⟨k, by omega, rfl⟩
  have hS₂_y : S₂.image y = Finset.Ico (cab + 1) ((cab + 1) + (la + 2 * n - cab)) := by
    ext z
    simp only [S₂, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico]
    constructor
    · rintro ⟨k, hgt, rfl⟩
      have hxk := hx_mem_R k; have hyk := hy_mem_R k; have hadj := hadj_xy k
      omega
    · rintro ⟨hz1, hz2⟩
      have hmem : z ∈ Finset.Icc la (la + 2 * n) \ {cab} := by
        simp only [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_singleton]
        omega
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp (hy_sdiff.symm ▸ hmem)
      have hxk := hx_mem_R k; have hadj := hadj_xy k
      exact ⟨k, by omega, rfl⟩
  obtain ⟨q₁, hq₁_eq, hS₁_max⟩ := even_and_image_max_of_adj_image_Ico (cab - la)
    hx_inj.injOn hy_inj.injOn hS₁_x hS₁_y (fun k _ ↦ hadj_xy k)
  obtain ⟨q₂, hq₂_eq, hS₂_max⟩ := even_and_image_max_of_adj_image_Ico (la + 2 * n - cab)
    hx_inj.injOn hy_inj.injOn hS₂_x hS₂_y (fun k _ ↦ hadj_xy k)
  -- Establish `la + 2 * n ≤ L.seqMax` via the palette span `t > 0`.
  set L := α.upperSpectralEdge Finset.univ
  obtain ⟨c₁, hc₁⟩ := hα.exists_range_eq_Ico
  have htop_mem : c₁ + t - 1 ∈ Set.range α := by
    rw [hc₁]
    exact ⟨Nat.le_sub_one_of_lt (Nat.lt_add_of_pos_right ht),
      Nat.sub_lt (Nat.add_pos_right c₁ ht) Nat.one_pos⟩
  obtain ⟨⟨s_top, hs_top⟩, hs_top_col⟩ := htop_mem
  have hc₁t_le_seqMax : c₁ + t - 1 ≤ L.seqMax := by
    induction s_top using Sym2.ind with | _ u_top w_top =>
    have hu_le : c₁ + t - 1 ≤ α.maxIncidentColor u_top :=
      hs_top_col.symm.le.trans (α.le_maxIncidentColor_of_adj hs_top
        (hα.finite_incidentColorSet u_top))
    exact hu_le.trans (List.le_seqMax_of_mem
      (EdgeLabeling.mem_upperSpectralEdge_iff.mpr ⟨u_top, Finset.mem_univ u_top, rfl⟩))
  have ha_max_range : la + 2 * n ∈ Set.range α := by
    obtain ⟨w_a, hw_a, hget_a⟩ := EdgeLabeling.mem_incidentColorSet_iff.mp
      (hmax_a ▸ α.maxIncidentColor_mem_of_not_isIsolated (not_isIsolated_triVertA (2 * n))
        (hα.finite_incidentColorSet a))
    exact ⟨⟨s(a, w_a), hw_a⟩, hget_a⟩
  have ha_le_c₁t : la + 2 * n ≤ c₁ + t - 1 := by
    have hm : la + 2 * n ∈ Set.Ico c₁ (c₁ + t) := hc₁ ▸ ha_max_range
    rw [Set.mem_Ico] at hm
    omega
  have hla2n_le_seqMax : la + 2 * n ≤ L.seqMax := ha_le_c₁t.trans hc₁t_le_seqMax
  intro hcont
  have hbetween := (List.isContinuousSeq_iff.mp hcont).2.2
  rcases Nat.eq_zero_or_pos q₁ with rfl | hq₁_pos
  · have hq₂_pos : 0 < q₂ := by omega
    have hl2_img : la + 2 ∈ S₂.image (fun k ↦ max (x k) (y k)) := by
      rw [hS₂_max, Finset.mem_image]
      exact ⟨0, Finset.mem_range.mpr hq₂_pos, by omega⟩
    obtain ⟨k₀, _, hk₀_eq⟩ := Finset.mem_image.mp hl2_img
    have hl2_mem : la + 2 ∈ L := EdgeLabeling.mem_upperSpectralEdge_iff.mpr
      ⟨triVertC k₀, Finset.mem_univ _, (hmax_c k₀).trans hk₀_eq⟩
    have hl3_mem : la + 3 ∈ L := hbetween (la + 3)
      ((List.seqMin_le_of_mem hl2_mem).trans (by omega))
      ((show la + 3 ≤ la + 2 * n by omega).trans hla2n_le_seqMax)
    obtain ⟨v, _, hv_eq⟩ := EdgeLabeling.mem_upperSpectralEdge_iff.mp hl3_mem
    rcases triVert_cases v with rfl | rfl | ⟨k, rfl⟩
    · omega
    · omega
    · rw [hmax_c k] at hv_eq
      rcases lt_or_gt_of_ne (hx_mem_R k).2 with hlt | hgt
      · have hmem1 : la + 3 ∈ (Finset.range 0).image (fun r ↦ la + 2 * r + 1) :=
          hS₁_max ▸ hv_eq ▸ Finset.mem_image_of_mem _
            (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hlt⟩)
        simp at hmem1
      · have hmem2 : la + 3 ∈ (Finset.range q₂).image (fun r ↦ (cab + 1) + 2 * r + 1) :=
          hS₂_max ▸ hv_eq ▸ Finset.mem_image_of_mem _
            (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hgt⟩)
        obtain ⟨r, _, hr_eq⟩ := Finset.mem_image.mp hmem2
        omega
  · have hl1_img : la + 1 ∈ S₁.image (fun k ↦ max (x k) (y k)) := by
      rw [hS₁_max, Finset.mem_image]
      exact ⟨0, Finset.mem_range.mpr hq₁_pos, by omega⟩
    obtain ⟨k₀, _, hk₀_eq⟩ := Finset.mem_image.mp hl1_img
    have hl1_mem : la + 1 ∈ L := EdgeLabeling.mem_upperSpectralEdge_iff.mpr
      ⟨triVertC k₀, Finset.mem_univ _, (hmax_c k₀).trans hk₀_eq⟩
    have hl2_mem : la + 2 ∈ L := hbetween (la + 2)
      ((List.seqMin_le_of_mem hl1_mem).trans (by omega))
      ((show la + 2 ≤ la + 2 * n by omega).trans hla2n_le_seqMax)
    obtain ⟨v, _, hv_eq⟩ := EdgeLabeling.mem_upperSpectralEdge_iff.mp hl2_mem
    rcases triVert_cases v with rfl | rfl | ⟨k, rfl⟩
    · omega
    · omega
    · rw [hmax_c k] at hv_eq
      rcases lt_or_gt_of_ne (hx_mem_R k).2 with hlt | hgt
      · have hmem1 : la + 2 ∈ (Finset.range q₁).image (fun r ↦ la + 2 * r + 1) :=
          hS₁_max ▸ hv_eq ▸ Finset.mem_image_of_mem _
            (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hlt⟩)
        obtain ⟨r, _, hr_eq⟩ := Finset.mem_image.mp hmem1
        omega
      · have hmem2 : la + 2 ∈ (Finset.range q₂).image (fun r ↦ (cab + 1) + 2 * r + 1) :=
          hS₂_max ▸ hv_eq ▸ Finset.mem_image_of_mem _
            (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hgt⟩)
        obtain ⟨r, _, hr_eq⟩ := Finset.mem_image.mp hmem2
        omega

end Obstruction

end Papers.arxiv_1508_00158
