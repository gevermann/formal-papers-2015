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

public import PaperLib.Combinatorics.SimpleGraph.EquitableChromaticNumber
public import PaperLib.Combinatorics.SimpleGraph.EquitableColoring
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Core Definitions for Strong Equitable Vertex Arboricity (`arXiv:1506.00132`)

Formalizes the Section 1 definitions and immediate observations from Yaping Mao, Zhiwei Guo,
Hong-Jian Lai, and Haixing Zhao, *On the Equitable Vertex Arboricity of Graphs*
(`arXiv:1506.00132` v1, `main.tex`).

## Main declarations

- **Equitable vertex colorings**: `Papers.arxiv_1506_00132.IsEquitableColoring`,
  `Papers.arxiv_1506_00132.isEquitableColoring_def`,
  `Papers.arxiv_1506_00132.isEquitableColoring_iff`,
  `Papers.arxiv_1506_00132.isEquitableColoring_iff_ncard`,
  `Papers.arxiv_1506_00132.isEquitableColoring_iff_card_filter`,
  `Papers.arxiv_1506_00132.isEquitableColoring_iff_equitableOn_univ`,
  `Papers.arxiv_1506_00132.card_div_le_card_filter_of_isEquitableColoring`,
  `Papers.arxiv_1506_00132.card_filter_le_of_isEquitableColoring`,
  `Papers.arxiv_1506_00132.card_filter_eq_or_eq_add_one_of_isEquitableColoring`,
  `Papers.arxiv_1506_00132.card_filter_eq_div_of_isEquitableColoring_of_dvd`,
  `Papers.arxiv_1506_00132.coloring_isEquitable_iff_isEquitableColoring`,
  `Papers.arxiv_1506_00132.exists_coloring_fiber_card_eq`,
  `Papers.arxiv_1506_00132.exists_isEquitableColoring`.
- **$(t, k)$-tree-colorings and equitable $(t, k)$-tree-colorings**:
  `Papers.arxiv_1506_00132.IsTreeColoring`,
  `Papers.arxiv_1506_00132.isTreeColoring_def`,
  `Papers.arxiv_1506_00132.isTreeColoring_iff`,
  `Papers.arxiv_1506_00132.isTreeColoring_iff_connectedComponent_isTree`,
  `Papers.arxiv_1506_00132.isTreeColoring_coe_iff_maxDegree`,
  `Papers.arxiv_1506_00132.isTreeColoring_zero_iff`,
  `Papers.arxiv_1506_00132.isTreeColoring_of_encard_le_one`,
  `Papers.arxiv_1506_00132.isTreeColoring_of_encard_le_two`,
  `Papers.arxiv_1506_00132.isTreeColoring_of_isBipartite_of_encard_le_three`,
  `Papers.arxiv_1506_00132.IsEquitableTreeColoring`,
  `Papers.arxiv_1506_00132.EquitablyTreeColorable`,
  `Papers.arxiv_1506_00132.equitablyTreeColorable_zero_iff`.
- **Equitable vertex arboricity and chromatic threshold**:
  `Papers.arxiv_1506_00132.equitableVertexArboricity`,
  `Papers.arxiv_1506_00132.strongEquitableVertexArboricity`,
  `Papers.arxiv_1506_00132.equitableChromaticThreshold`,
  `Papers.arxiv_1506_00132.equitableVertexArboricity_zero_eq`,
  `Papers.arxiv_1506_00132.coe_equitableVertexArboricity_zero_eq`,
  `Papers.arxiv_1506_00132.strongEquitableVertexArboricity_zero_eq`,
  `Papers.arxiv_1506_00132.one_le_strongEquitableVertexArboricity`,
  `Papers.arxiv_1506_00132.strongEquitableVertexArboricity_le_iff`,
  `Papers.arxiv_1506_00132.le_strongEquitableVertexArboricity_of_not_equitablyTreeColorable`.
- **Section 1 observations and witnesses**:
  `Papers.arxiv_1506_00132.strongEquitableVertexArboricity_mono` (Observation 1.1),
  `Papers.arxiv_1506_00132.equitablyTreeColorable_of_ceil_half_le` (Observation 1.2),
  `Papers.arxiv_1506_00132.not_equitablyTreeColorable_completeGraph_two_one_zero`,
  `Papers.arxiv_1506_00132.strongEquitableVertexArboricity_completeGraph_three_one`,
  `Papers.arxiv_1506_00132.strongEquitableVertexArboricity_cycleGraph_four_two`.

## Source correspondence

- `main.tex`, Section 1 (lines 125–198):
  - Equitable $t$-coloring, $\chi^=(G)$, $\chi^\equiv(G)$ (lines 125–158):
    `IsEquitableColoring`, `SimpleGraph.equitableChromaticNumber` (reused from
    `PaperLib.Combinatorics.SimpleGraph.EquitableChromaticNumber`),
    `equitableChromaticThreshold`.
  - Equitable $(t, k)$-tree-coloring, ${va_k}^=(G)$, ${va_k}^\equiv(G)$, and
    ${va_0}^=(G) = \chi^=(G)$, ${va_0}^\equiv(G) = \chi^\equiv(G)$ (lines 173–186):
    `IsTreeColoring`, `IsEquitableTreeColoring`, `EquitablyTreeColorable`,
    `equitableVertexArboricity`, `strongEquitableVertexArboricity`,
    `equitableVertexArboricity_zero_eq`, `coe_equitableVertexArboricity_zero_eq`,
    `strongEquitableVertexArboricity_zero_eq`.
  - Observation 1.1 (lines 191–194): `strongEquitableVertexArboricity_mono`.
  - Observation 1.2 (lines 195–198):
    `equitablyTreeColorable_of_ceil_half_le` and
    `not_equitablyTreeColorable_completeGraph_two_one_zero`.

## Formalization Notes

- **Observation 1.2 (lines 195–198) requires `1 ≤ k`**: at `k = 0`, classes of
  size `2` need not be independent; for example, `K₂` (`⊤ : SimpleGraph (Fin 2)`) has no
  equitable `(1, 0)`-tree-coloring
  (`not_equitablyTreeColorable_completeGraph_two_one_zero`).
-/

@[expose] public section

open scoped Finset

namespace Papers.arxiv_1506_00132

open SimpleGraph

/-! ### 1. Equitable Vertex Colorings (Not Necessarily Proper) -/

section EquitableColoring

variable {V W α β : Type*}

/-- A (not necessarily proper) vertex coloring `c : V → α` is *equitable* if any two color
classes differ in extended cardinality by at most `1`. -/
def IsEquitableColoring (c : V → α) : Prop :=
  ∀ i j : α, {v : V | c v = i}.encard ≤ {v : V | c v = j}.encard + 1

/-- Definitional unfolding of `IsEquitableColoring`. -/
lemma isEquitableColoring_def (c : V → α) :
    IsEquitableColoring c =
      (∀ i j : α, {v : V | c v = i}.encard ≤ {v : V | c v = j}.encard + 1) := rfl

@[simp, grind =]
theorem isEquitableColoring_iff {c : V → α} :
    IsEquitableColoring c ↔
      ∀ i j : α, {v : V | c v = i}.encard ≤ {v : V | c v = j}.encard + 1 := Iff.rfl

/-- A proper coloring `c : G.Coloring α` is equitable in the sense of `Coloring.IsEquitable` if
and only if its underlying map is an `IsEquitableColoring`. -/
theorem coloring_isEquitable_iff_isEquitableColoring {G : SimpleGraph V} {c : G.Coloring α} :
    c.IsEquitable ↔ IsEquitableColoring (c : V → α) := Iff.rfl

/-- On a finite vertex type, `IsEquitableColoring c` holds iff all color-class `Set.ncard` sizes
differ by at most `1`. -/
theorem isEquitableColoring_iff_ncard [Finite V] {c : V → α} :
    IsEquitableColoring c ↔
      ∀ i j : α, {v : V | c v = i}.ncard ≤ {v : V | c v = j}.ncard + 1 := by
  rw [isEquitableColoring_iff]
  refine forall_congr' fun i ↦ forall_congr' fun j ↦ ?_
  rw [← (Set.toFinite _).cast_ncard_eq, ← (Set.toFinite _).cast_ncard_eq,
    ← ENat.natCast_one, ← ENat.natCast_add, Nat.cast_le]

/-- On a `Fintype` vertex type with decidable color equality, `IsEquitableColoring c` holds iff
the fiber `Finset` cardinalities `#{v : V | c v = i}` differ by at most `1`. -/
theorem isEquitableColoring_iff_card_filter [Fintype V] [DecidableEq α] {c : V → α} :
    IsEquitableColoring c ↔
      ∀ i j : α, #{v : V | c v = i} ≤ #{v : V | c v = j} + 1 := by
  have hcard : ∀ i : α, ({v : V | c v = i} : Set V).ncard = #{v : V | c v = i} := fun i ↦ by
    rw [← Set.ncard_coe_finset]; congr 1; ext v; simp
  simp_rw [isEquitableColoring_iff_ncard, hcard]

/-- Equivalence between `IsEquitableColoring c` and `Set.EquitableOn` on `Set.univ`. -/
theorem isEquitableColoring_iff_equitableOn_univ [Fintype V] [DecidableEq α] {c : V → α} :
    IsEquitableColoring c ↔
      Set.EquitableOn (Set.univ : Set α) (fun i : α ↦ #{v : V | c v = i}) := by
  rw [isEquitableColoring_iff_card_filter]
  exact ⟨fun h _ _ _ _ ↦ h _ _, fun h i j ↦ h (Set.mem_univ i) (Set.mem_univ j)⟩

private lemma sum_card_filter_eq_univ [Fintype V] [Fintype α] [DecidableEq α] (c : V → α) :
    (∑ i : α, #{v : V | c v = i}) = Fintype.card V := by
  rw [← Finset.card_univ,
    Finset.card_eq_sum_card_fiberwise (f := c) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]

/-- Lower fiber bound for an equitable vertex coloring: every color class has size at least
`Fintype.card V / Fintype.card α`. -/
theorem card_div_le_card_filter_of_isEquitableColoring [Fintype V] [Fintype α] [DecidableEq α]
    {c : V → α} (hc : IsEquitableColoring c) (i : α) :
    Fintype.card V / Fintype.card α ≤ #{v : V | c v = i} := by
  have heq : Set.EquitableOn ((Finset.univ : Finset α) : Set α) (fun j ↦ #{v : V | c v = j}) := by
    simpa using isEquitableColoring_iff_equitableOn_univ.mp hc
  simpa only [sum_card_filter_eq_univ, Finset.card_univ] using
    Finset.EquitableOn.le heq (Finset.mem_univ i)

/-- Upper fiber bound for an equitable vertex coloring: every color class has size at most
`Fintype.card V / Fintype.card α + 1`. -/
theorem card_filter_le_of_isEquitableColoring [Fintype V] [Fintype α] [DecidableEq α]
    {c : V → α} (hc : IsEquitableColoring c) (i : α) :
    #{v : V | c v = i} ≤ Fintype.card V / Fintype.card α + 1 := by
  have heq : Set.EquitableOn ((Finset.univ : Finset α) : Set α) (fun j ↦ #{v : V | c v = j}) := by
    simpa using isEquitableColoring_iff_equitableOn_univ.mp hc
  simpa only [sum_card_filter_eq_univ, Finset.card_univ] using
    Finset.EquitableOn.le_add_one heq (Finset.mem_univ i)

/-- Every color class of an equitable coloring on finite sets has size `⌊|V| / |α|⌋` or
`⌊|V| / |α|⌋ + 1`. -/
theorem card_filter_eq_or_eq_add_one_of_isEquitableColoring [Fintype V] [Fintype α] [DecidableEq α]
    {c : V → α} (hc : IsEquitableColoring c) (i : α) :
    #{v : V | c v = i} = Fintype.card V / Fintype.card α ∨
      #{v : V | c v = i} = Fintype.card V / Fintype.card α + 1 :=
  Nat.le_and_le_add_one_iff.mp
    ⟨card_div_le_card_filter_of_isEquitableColoring hc i,
      card_filter_le_of_isEquitableColoring hc i⟩

/-- When `Fintype.card α` divides `Fintype.card V`, every color class of an equitable coloring has
exact size `Fintype.card V / Fintype.card α`. -/
theorem card_filter_eq_div_of_isEquitableColoring_of_dvd [Fintype V] [Fintype α] [DecidableEq α]
    {c : V → α} (hc : IsEquitableColoring c) (hdvd : Fintype.card α ∣ Fintype.card V) (i : α) :
    #{v : V | c v = i} = Fintype.card V / Fintype.card α := by
  set q := Fintype.card V / Fintype.card α
  have hsum : ∑ j : α, #{v : V | c v = j} = ∑ _j : α, q := by
    rw [sum_card_filter_eq_univ, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    exact (Nat.mul_div_cancel' hdvd).symm
  have hge : ∀ j ∈ (Finset.univ : Finset α), q ≤ #{v : V | c v = j} :=
    fun j _ ↦ card_div_le_card_filter_of_isEquitableColoring hc j
  exact ((Finset.sum_eq_sum_iff_of_le hge).mp hsum.symm i (Finset.mem_univ i)).symm

/-- Reindexing vertices and colors along equivalences preserves `IsEquitableColoring`. -/
theorem isEquitableColoring_comp_equiv (e : W ≃ V) (g : α ≃ β) {c : V → α} :
    IsEquitableColoring (fun w : W ↦ g (c (e w))) ↔ IsEquitableColoring c := by
  have hfiber : ∀ b : β, {w : W | g (c (e w)) = b}.encard = {v : V | c v = g.symm b}.encard := by
    intro b
    rw [← e.injective.encard_image]
    congr 1; ext v
    simp only [Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact (g.symm_apply_eq.mpr hw.symm).symm
    · intro hv
      exact ⟨e.symm v, by simp [hv], e.apply_symm_apply v⟩
  simp only [isEquitableColoring_iff, hfiber]
  exact ⟨fun h i j ↦ by simpa using h (g i) (g j), fun h b₁ b₂ ↦ h (g.symm b₁) (g.symm b₂)⟩

/-- Partitioning a finite vertex set into color classes of prescribed sizes `s : Fin q → ℕ`
summing to `Fintype.card V`. -/
theorem exists_coloring_fiber_card_eq [Fintype V] {q : ℕ} (s : Fin q → ℕ)
    (hsum : ∑ i : Fin q, s i = Fintype.card V) :
    ∃ c : V → Fin q, ∀ i : Fin q, #{v : V | c v = i} = s i := by
  classical
  let eSig : Sigma (fun i : Fin q ↦ Fin (s i)) ≃ V :=
    Fintype.equivOfCardEq (by simp [Fintype.card_sigma, hsum])
  refine ⟨fun v ↦ (eSig.symm v).1, fun i ↦ ?_⟩
  have hinj : Function.Injective (fun j : Fin (s i) ↦ eSig ⟨i, j⟩) :=
    eSig.injective.comp fun _ _ h ↦ by simpa using h
  have himg : Finset.univ.image (fun j : Fin (s i) ↦ eSig ⟨i, j⟩) =
      Finset.univ.filter fun v : V ↦ (eSig.symm v).1 = i := by
    ext v
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
    constructor
    · rintro ⟨j, rfl⟩
      simp
    · intro hv
      refine ⟨cast (congrArg Fin (congrArg s hv)) (eSig.symm v).2, ?_⟩
      apply eSig.symm.injective
      rw [eSig.symm_apply_apply]
      exact Sigma.ext hv.symm (by simp)
  rw [← himg, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]

/-- Any finite vertex set admits an equitable `q`-coloring for every `q ≥ 1`. -/
theorem exists_isEquitableColoring [Finite V] {q : ℕ} (hq : 1 ≤ q) :
    ∃ c : V → Fin q, IsEquitableColoring c := by
  classical
  cases nonempty_fintype V
  set n := Fintype.card V
  let r := n % q
  let a := n / q
  let s : Fin q → ℕ := fun i ↦ if i.val < r then a + 1 else a
  have hr : r < q := Nat.mod_lt n hq
  have hsum : ∑ i : Fin q, s i = n := by
    have hsplit : (∑ i : Fin q, s i) =
        ∑ i : Fin q, (a + if i.val < r then 1 else 0) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp [s]; split_ifs <;> omega
    rw [hsplit, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul]
    have hcnt : (∑ i : Fin q, if i.val < r then 1 else 0) = r := by
      have hcard : #{i : Fin q | i.val < r} = r := by
        have hinj : Function.Injective (fun j : Fin r ↦ (⟨j.val, j.isLt.trans hr⟩ : Fin q)) :=
          fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)
        have himg : Finset.univ.image (fun j : Fin r ↦ (⟨j.val, j.isLt.trans hr⟩ : Fin q)) =
            Finset.univ.filter fun i : Fin q ↦ i.val < r := by
          ext i
          simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
          exact ⟨fun ⟨j, hj⟩ ↦ hj ▸ j.isLt, fun hi ↦ ⟨⟨i.val, hi⟩, Fin.ext rfl⟩⟩
        rw [← himg, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
      rw [Finset.sum_boole, hcard]; simp
    rw [hcnt]; exact Nat.div_add_mod n q
  obtain ⟨c, hc⟩ := exists_coloring_fiber_card_eq s hsum
  refine ⟨c, isEquitableColoring_iff_card_filter.mpr fun i j ↦ ?_⟩
  rw [hc i, hc j]
  dsimp [s]; split_ifs <;> omega

end EquitableColoring

/-! ### 2. $(t, k)$-Tree-Colorings and Equitable $(t, k)$-Tree-Colorings -/

section TreeColoring

variable {V W α β : Type*}

/-- A coloring `c : V → α` of `G` is an `α`-indexed *`k`-tree-coloring* (`k : ℕ∞`) if every
color class induces an acyclic graph (forest) whose vertices have degree at most `k` inside that
color class. When `k = ⊤`, this is an `(α, ∞)`-tree-coloring (`t`-tree-coloring). -/
def IsTreeColoring (G : SimpleGraph V) (k : ℕ∞) (c : V → α) : Prop :=
  ∀ i : α, (G.induce {v : V | c v = i}).IsAcyclic ∧
    ∀ v : {v : V | c v = i}, ((G.induce {v : V | c v = i}).neighborSet v).encard ≤ k

/-- Definitional unfolding of `IsTreeColoring`. -/
lemma isTreeColoring_def (G : SimpleGraph V) (k : ℕ∞) (c : V → α) :
    IsTreeColoring G k c = (∀ i : α, (G.induce {v : V | c v = i}).IsAcyclic ∧
      ∀ v : {v : V | c v = i}, ((G.induce {v : V | c v = i}).neighborSet v).encard ≤ k) := rfl

@[simp, grind =]
theorem isTreeColoring_iff {G : SimpleGraph V} {k : ℕ∞} {c : V → α} :
    IsTreeColoring G k c ↔ ∀ i : α, (G.induce {v : V | c v = i}).IsAcyclic ∧
      ∀ v : {v : V | c v = i}, ((G.induce {v : V | c v = i}).neighborSet v).encard ≤ k := Iff.rfl

private def walkToComp {H : SimpleGraph W} (C : H.ConnectedComponent) :
    ∀ {u v : W} (_hu : u ∈ C) (_hv : v ∈ C), H.Walk u v → C.toSimpleGraph.Walk ⟨u, ‹_›⟩ ⟨v, ‹_›⟩
  | _, _, _, _, .nil => .nil
  | _, _, hu, hv, .cons (v := w) hadj p =>
    have hw : w ∈ C := C.mem_supp_of_adj_mem_supp hu hadj
    .cons ((C.toSimpleGraph_adj hu hw).mpr hadj) (walkToComp C hw hv p)

private lemma walkToComp_support {H : SimpleGraph W} (C : H.ConnectedComponent) :
    ∀ {u v : W} (hu : u ∈ C) (hv : v ∈ C) (p : H.Walk u v),
      (walkToComp C hu hv p).support.map Subtype.val = p.support
  | _, _, _, _, .nil => rfl
  | _, _, hu, hv, .cons (v := w) hadj p => by
    simp [walkToComp, walkToComp_support C (C.mem_supp_of_adj_mem_supp hu hadj) hv p]

private lemma walkToComp_edges {H : SimpleGraph W} (C : H.ConnectedComponent) :
    ∀ {u v : W} (hu : u ∈ C) (hv : v ∈ C) (p : H.Walk u v),
      (walkToComp C hu hv p).edges.map (Sym2.map Subtype.val) = p.edges
  | _, _, _, _, .nil => rfl
  | _, _, hu, hv, .cons (v := w) hadj p => by
    simp [walkToComp, walkToComp_edges C (C.mem_supp_of_adj_mem_supp hu hadj) hv p]

private lemma walkToComp_isCycle {H : SimpleGraph W} (C : H.ConnectedComponent) {v : W}
    (hv : v ∈ C) {p : H.Walk v v} (hp : p.IsCycle) :
    (walkToComp C hv hv p).IsCycle := by
  have hsupp : (walkToComp C hv hv p).support.tail.Nodup := by
    have hmap : ((walkToComp C hv hv p).support.tail).map Subtype.val = p.support.tail := by
      rw [List.map_tail, walkToComp_support]
    exact List.Nodup.of_map Subtype.val (hmap ▸ hp.support_nodup)
  have hne : walkToComp C hv hv p ≠ .nil := by
    cases p with
    | nil => exact (hp.ne_nil rfl).elim
    | cons _ _ => simp [walkToComp]
  have hedg : (walkToComp C hv hv p).IsTrail := by
    refine ⟨List.Nodup.of_map (Sym2.map Subtype.val) ?_⟩
    rw [walkToComp_edges]
    exact hp.edges_nodup
  exact ⟨⟨hedg, hne⟩, hsupp⟩

/-- Componentwise tree characterization matching the paper definition: each connected component of
`G[V_i]` is a tree of maximum degree at most `k`. -/
theorem isTreeColoring_iff_connectedComponent_isTree {G : SimpleGraph V} {k : ℕ∞} {c : V → α} :
    IsTreeColoring G k c ↔
      ∀ i : α, (∀ C : (G.induce {v : V | c v = i}).ConnectedComponent, C.toSimpleGraph.IsTree) ∧
        ∀ v : {v : V | c v = i}, ((G.induce {v : V | c v = i}).neighborSet v).encard ≤ k := by
  refine forall_congr' fun i ↦ and_congr_left' ⟨fun h C ↦ h.isTree_connectedComponent C, ?_⟩
  intro h u p hp
  let C := (G.induce {v : V | c v = i}).connectedComponentMk u
  have huC : u ∈ C := rfl
  exact (h C).isAcyclic (walkToComp C huC huC p) (walkToComp_isCycle C huC hp)

/-- On a finite graph with finite `k : ℕ`, `IsTreeColoring G (k : ℕ∞) c` holds iff each color
class induces an acyclic graph with `maxDegree ≤ k`. -/
theorem isTreeColoring_coe_iff_maxDegree [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {k : ℕ} {c : V → α} [DecidableEq α] :
    IsTreeColoring G (k : ℕ∞) c ↔
      ∀ i : α, (G.induce {v : V | c v = i}).IsAcyclic ∧
        (G.induce {v : V | c v = i}).maxDegree ≤ k := by
  refine forall_congr' fun i ↦ and_congr_right' ?_
  have hdeg : ∀ v : {v : V | c v = i},
      ((G.induce {v : V | c v = i}).neighborSet v).encard =
        (((G.induce {v : V | c v = i}).degree v : ℕ) : ℕ∞) := fun v ↦ by
    rw [← ncard_neighborSet, (Set.toFinite _).cast_ncard_eq]
  simp_rw [hdeg, Nat.cast_le]
  exact ⟨fun h ↦ maxDegree_le_of_forall_degree_le _ k h,
    fun h v ↦ (degree_le_maxDegree _ v).trans h⟩

/-- A `(t, 0)`-tree-coloring is precisely a proper `t`-coloring. -/
theorem isTreeColoring_zero_iff {G : SimpleGraph V} {c : V → α} :
    IsTreeColoring G 0 c ↔ ∀ ⦃u v : V⦄, G.Adj u v → c u ≠ c v := by
  constructor
  · intro h u v huv hcol
    have hdeg := (h (c u)).2 ⟨u, rfl⟩
    have hmem : (⟨v, hcol.symm⟩ : {x : V | c x = c u}) ∈
        (G.induce {x : V | c x = c u}).neighborSet ⟨u, rfl⟩ := huv
    have hpos : 0 < ((G.induce {x : V | c x = c u}).neighborSet ⟨u, rfl⟩).encard :=
      Set.encard_pos.mpr ⟨_, hmem⟩
    exact absurd (lt_of_lt_of_le hpos hdeg) (lt_irrefl 0)
  · intro h i
    have hbot : G.induce {v : V | c v = i} = ⊥ := by
      ext ⟨u, hu⟩ ⟨v, hv⟩
      simp only [induce_adj, bot_adj]
      exact ⟨fun hadj ↦ h hadj (hu.trans hv.symm), False.elim⟩
    refine ⟨hbot ▸ isAcyclic_bot, fun v ↦ ?_⟩
    rw [hbot]; simp

/-- Monotonicity of `IsTreeColoring` under spanning subgraphs `H ≤ G`. -/
theorem IsTreeColoring.anti_graph {H G : SimpleGraph V} (hHG : H ≤ G) {k : ℕ∞} {c : V → α}
    (hc : IsTreeColoring G k c) : IsTreeColoring H k c := by
  intro i
  obtain ⟨hacyc, hdeg⟩ := hc i
  have hle : H.induce {v : V | c v = i} ≤ G.induce {v : V | c v = i} :=
    fun _ _ hadj ↦ hHG hadj
  refine ⟨hacyc.anti hle, fun v ↦ le_trans ?_ (hdeg v)⟩
  exact Set.encard_mono fun w hw ↦ hHG hw

/-- Monotonicity of `IsTreeColoring` in `k`. -/
theorem IsTreeColoring.mono_k {G : SimpleGraph V} {k₁ k₂ : ℕ∞} (hk : k₁ ≤ k₂) {c : V → α}
    (hc : IsTreeColoring G k₁ c) : IsTreeColoring G k₂ c :=
  fun i ↦ ⟨(hc i).1, fun v ↦ (hc i).2 v |>.trans hk⟩

/-- Pullback of a tree-coloring along an injective graph homomorphism and color equivalence. -/
theorem IsTreeColoring.comap {H : SimpleGraph W} {G : SimpleGraph V} (f : H →g G)
    (hf : Function.Injective f) (g : β ≃ α) {k : ℕ∞} {c : V → α}
    (hc : IsTreeColoring G k c) : IsTreeColoring H k (fun w ↦ g.symm (c (f w))) := by
  intro j
  let S : Set W := {w : W | g.symm (c (f w)) = j}
  let T : Set V := {v : V | c v = g j}
  have hmap : ∀ w : S, f w.1 ∈ T := fun w ↦ g.symm_apply_eq.mp w.2
  let emb : H.induce S →g G.induce T :=
    ⟨fun w ↦ ⟨f w.1, hmap w⟩, fun hadj ↦ f.map_rel hadj⟩
  have hemb_inj : Function.Injective emb := fun _ _ h ↦
    Subtype.ext (hf (congrArg Subtype.val h))
  refine ⟨(hc (g j)).1.comap emb hemb_inj, fun w ↦ ?_⟩
  have himg : emb '' (H.induce S).neighborSet w ⊆ (G.induce T).neighborSet (emb w) := by
    rintro _ ⟨w', hw', rfl⟩
    exact f.map_rel hw'
  calc
    ((H.induce S).neighborSet w).encard
        = (emb '' (H.induce S).neighborSet w).encard := (hemb_inj.encard_image _).symm
    _ ≤ ((G.induce T).neighborSet (emb w)).encard := Set.encard_mono himg
    _ ≤ k := (hc (g j)).2 (emb w)

/-- If every color class has `encard ≤ 1`, `c` is a `k`-tree-coloring for every `k : ℕ∞`. -/
theorem isTreeColoring_of_encard_le_one {G : SimpleGraph V} (k : ℕ∞) {c : V → α}
    (h1 : ∀ i : α, {v : V | c v = i}.encard ≤ 1) : IsTreeColoring G k c := by
  intro i
  have hsub : Subsingleton {v : V | c v = i} :=
    (Set.encard_le_one_iff_subsingleton.mp (h1 i)).coe_sort
  refine ⟨IsAcyclic.of_subsingleton, fun v ↦ ?_⟩
  have hemp : (G.induce {v : V | c v = i}).neighborSet v = ∅ := by
    ext w
    simp only [mem_neighborSet, induce_adj, Set.mem_empty_iff_false, iff_false]
    intro hadj
    exact hadj.ne (congrArg Subtype.val (Subsingleton.elim v w))
  rw [hemp, Set.encard_empty]
  exact bot_le

private lemma encard_neighborSet_induce_le {G : SimpleGraph V} {S : Set V} {m : ℕ}
    (hS : S.encard ≤ ((m + 1 : ℕ) : ℕ∞)) (v : S) :
    ((G.induce S).neighborSet v).encard ≤ m := by
  have hfin : S.Finite := Set.finite_of_encard_le_coe hS
  have hfinS : Finite S := hfin.to_subtype
  have hsub : (G.induce S).neighborSet v ⊆ ({v} : Set S)ᶜ := fun w hw hmem ↦ by
    rw [Set.mem_singleton_iff] at hmem
    exact hw.ne (congrArg Subtype.val hmem.symm)
  have hdisj : Disjoint ((G.induce S).neighborSet v) ({v} : Set S) :=
    disjoint_compl_left.mono_left hsub
  have hnc_union : (((G.induce S).neighborSet v) ∪ ({v} : Set S)).ncard ≤ S.ncard := by
    calc (((G.induce S).neighborSet v) ∪ ({v} : Set S)).ncard
        ≤ (Set.univ : Set S).ncard := Set.ncard_le_ncard (Set.subset_univ _)
      _ = S.ncard := by
        rw [Set.ncard_univ, Nat.card_coe_set_eq]
  rw [Set.ncard_union_eq hdisj, Set.ncard_singleton] at hnc_union
  have hSnc : S.ncard ≤ m + 1 := by
    rw [← hfin.cast_ncard_eq] at hS
    exact_mod_cast hS
  have hdeg_nc : ((G.induce S).neighborSet v).ncard ≤ m := by omega
  have hfin_nbr : ((G.induce S).neighborSet v).Finite := Set.toFinite _
  rw [← hfin_nbr.cast_ncard_eq]
  exact_mod_cast hdeg_nc

/-- If every color class has `encard ≤ 2` and `1 ≤ k`, then `c` is a `k`-tree-coloring. -/
theorem isTreeColoring_of_encard_le_two {G : SimpleGraph V} {k : ℕ∞} (hk : 1 ≤ k) {c : V → α}
    (h2 : ∀ i : α, {v : V | c v = i}.encard ≤ 2) : IsTreeColoring G k c := fun i ↦
  ⟨IsAcyclic.of_card_le_two (by simpa [ENat.card_coe_set_eq] using h2 i), fun v ↦
    (encard_neighborSet_induce_le (by simpa using h2 i : _ ≤ ((1 + 1 : ℕ) : ℕ∞)) v).trans hk⟩

/-- In a bipartite graph, if every color class has `encard ≤ 3` and `2 ≤ k`, then `c` is a
`k`-tree-coloring. -/
theorem isTreeColoring_of_isBipartite_of_encard_le_three {G : SimpleGraph V} (hG : G.IsBipartite)
    {k : ℕ∞} (hk : 2 ≤ k) {c : V → α} (h3 : ∀ i : α, {v : V | c v = i}.encard ≤ 3) :
    IsTreeColoring G k c := by
  intro i
  refine ⟨fun v w hw ↦ ?_, fun v ↦
    (encard_neighborSet_induce_le (by simpa using h3 i : _ ≤ ((2 + 1 : ℕ) : ℕ∞)) v).trans hk⟩
  have hlen3 : w.length = 3 := by
    have hge3 : 3 ≤ w.length := hw.three_le_length
    have hnodup : w.support.tail.length ≤ 3 := by
      have := hw.support_nodup.length_le_enatCard
      rw [ENat.card_coe_set_eq] at this
      exact Nat.cast_le.mp (this.trans (h3 i))
    rw [List.length_tail, w.length_support] at hnodup
    omega
  have hbip : (G.induce {v : V | c v = i}).IsBipartite :=
    ⟨hG.some.comp ⟨Subtype.val, fun hadj ↦ hadj⟩⟩
  obtain ⟨col⟩ := hbip
  let u₀ := w.getVert 0
  let u₁ := w.getVert 1
  let u₂ := w.getVert 2
  have h01 : (G.induce {v : V | c v = i}).Adj u₀ u₁ := w.adj_getVert_succ (by omega)
  have h12 : (G.induce {v : V | c v = i}).Adj u₁ u₂ := w.adj_getVert_succ (by omega)
  have h20 : (G.induce {v : V | c v = i}).Adj u₂ u₀ := by
    have hadj := w.adj_getVert_succ (i := 2) (by omega)
    have h3eq : w.getVert 3 = u₀ := by
      calc w.getVert 3 = w.getVert w.length := by rw [hlen3]
        _ = v := w.getVert_length
        _ = w.getVert 0 := w.getVert_zero.symm
    rwa [h3eq] at hadj
  have hc01 : (col u₀).val ≠ (col u₁).val := Fin.val_ne_of_ne (col.valid h01)
  have hc12 : (col u₁).val ≠ (col u₂).val := Fin.val_ne_of_ne (col.valid h12)
  have hc20 : (col u₂).val ≠ (col u₀).val := Fin.val_ne_of_ne (col.valid h20)
  have hlt0 : (col u₀).val < 2 := (col u₀).isLt
  have hlt1 : (col u₁).val < 2 := (col u₁).isLt
  have hlt2 : (col u₂).val < 2 := (col u₂).isLt
  omega

/-- An *equitable `(α, k)`-tree-coloring* of `G` is a coloring `c : V → α` that is both equitable
and a `k`-tree-coloring. -/
def IsEquitableTreeColoring (G : SimpleGraph V) (k : ℕ∞) (c : V → α) : Prop :=
  IsEquitableColoring c ∧ IsTreeColoring G k c

/-- Definitional unfolding of `IsEquitableTreeColoring`. -/
lemma isEquitableTreeColoring_def (G : SimpleGraph V) (k : ℕ∞) (c : V → α) :
    IsEquitableTreeColoring G k c = (IsEquitableColoring c ∧ IsTreeColoring G k c) := rfl

@[simp, grind =]
theorem isEquitableTreeColoring_iff {G : SimpleGraph V} {k : ℕ∞} {c : V → α} :
    IsEquitableTreeColoring G k c ↔ IsEquitableColoring c ∧ IsTreeColoring G k c := Iff.rfl

/-- A graph `G` admits an *equitable `(t, k)`-tree-coloring* if there exists an equitable
`k`-tree-coloring `c : V → Fin t`. -/
def EquitablyTreeColorable (G : SimpleGraph V) (t : ℕ) (k : ℕ∞) : Prop :=
  ∃ c : V → Fin t, IsEquitableTreeColoring G k c

/-- Definitional unfolding of `EquitablyTreeColorable`. -/
lemma equitablyTreeColorable_def (G : SimpleGraph V) (t : ℕ) (k : ℕ∞) :
    EquitablyTreeColorable G t k = (∃ c : V → Fin t, IsEquitableTreeColoring G k c) := rfl

@[simp, grind =]
theorem equitablyTreeColorable_iff {G : SimpleGraph V} {t : ℕ} {k : ℕ∞} :
    EquitablyTreeColorable G t k ↔ ∃ c : V → Fin t, IsEquitableTreeColoring G k c := Iff.rfl

/-- Spanning-subgraph monotonicity of `EquitablyTreeColorable`: if `H ≤ G`, then any equitable
`(t, k)`-tree-coloring of `G` is also an equitable `(t, k)`-tree-coloring of `H`. -/
theorem EquitablyTreeColorable.anti_graph {H G : SimpleGraph V} (hHG : H ≤ G) {t : ℕ} {k : ℕ∞}
    (hG : EquitablyTreeColorable G t k) : EquitablyTreeColorable H t k :=
  let ⟨c, heq, htree⟩ := hG; ⟨c, heq, htree.anti_graph hHG⟩

/-- Monotonicity of `EquitablyTreeColorable` in `k`. -/
theorem EquitablyTreeColorable.mono_k {G : SimpleGraph V} {t : ℕ} {k₁ k₂ : ℕ∞} (hk : k₁ ≤ k₂)
    (h : EquitablyTreeColorable G t k₁) : EquitablyTreeColorable G t k₂ :=
  let ⟨c, heq, htree⟩ := h; ⟨c, heq, htree.mono_k hk⟩

/-- Graph isomorphisms preserve `EquitablyTreeColorable`. -/
theorem iso_equitablyTreeColorable_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {t : ℕ} {k : ℕ∞} : EquitablyTreeColorable G t k ↔ EquitablyTreeColorable H t k := by
  constructor
  · rintro ⟨c, heq, htree⟩
    refine ⟨fun w ↦ c (e.symm w), ?_, htree.comap e.symm.toHom e.symm.injective (Equiv.refl _)⟩
    exact (isEquitableColoring_comp_equiv e.symm.toEquiv (Equiv.refl _)).mpr heq
  · rintro ⟨c, heq, htree⟩
    refine ⟨fun v ↦ c (e v), ?_, htree.comap e.toHom e.injective (Equiv.refl _)⟩
    exact (isEquitableColoring_comp_equiv e.toEquiv (Equiv.refl _)).mpr heq

/-- Equitable `(t, 0)`-tree-colorability coincides with proper equitable `t`-colorability. -/
theorem equitablyTreeColorable_zero_iff {G : SimpleGraph V} {t : ℕ} :
    EquitablyTreeColorable G t 0 ↔ G.EquitablyColorable t := by
  constructor
  · rintro ⟨c, heq, htree⟩
    rw [isTreeColoring_zero_iff] at htree
    exact ⟨Coloring.mk c @htree, heq⟩
  · rintro ⟨c, heq⟩
    exact ⟨c, heq, isTreeColoring_zero_iff.mpr fun _ _ hadj ↦ c.valid hadj⟩

end TreeColoring

/-! ### 3. Equitable Vertex Arboricity, Strong Equitable Vertex Arboricity, and Observations -/

section ArboricityParameters

variable {V W : Type*}

/-- The *equitable vertex `k`-arboricity* ${va_k}^=(G)$: the smallest positive integer `t ≥ 1`
such that `G` has an equitable `(t, k)`-tree-coloring. -/
noncomputable def equitableVertexArboricity (G : SimpleGraph V) (k : ℕ∞) : ℕ :=
  sInf {t : ℕ | 1 ≤ t ∧ EquitablyTreeColorable G t k}

/-- Definitional unfolding of `equitableVertexArboricity`. -/
lemma equitableVertexArboricity_def (G : SimpleGraph V) (k : ℕ∞) :
    equitableVertexArboricity G k = sInf {t : ℕ | 1 ≤ t ∧ EquitablyTreeColorable G t k} := rfl

/-- The *strong equitable vertex `k`-arboricity* ${va_k}^\equiv(G)$: the smallest positive integer
`t ≥ 1` such that `G` has an equitable `(t', k)`-tree-coloring for every `t' ≥ t`. -/
noncomputable def strongEquitableVertexArboricity (G : SimpleGraph V) (k : ℕ∞) : ℕ :=
  sInf {t : ℕ | 1 ≤ t ∧ ∀ t' ≥ t, EquitablyTreeColorable G t' k}

/-- Definitional unfolding of `strongEquitableVertexArboricity`. -/
lemma strongEquitableVertexArboricity_def (G : SimpleGraph V) (k : ℕ∞) :
    strongEquitableVertexArboricity G k =
      sInf {t : ℕ | 1 ≤ t ∧ ∀ t' ≥ t, EquitablyTreeColorable G t' k} := rfl

/-- The *equitable chromatic threshold* $\chi^\equiv(G)$: the smallest positive integer `t ≥ 1`
such that `G` is properly equitably `t'`-colorable for every `t' ≥ t`. -/
noncomputable def equitableChromaticThreshold (G : SimpleGraph V) : ℕ :=
  sInf {t : ℕ | 1 ≤ t ∧ ∀ t' ≥ t, G.EquitablyColorable t'}

/-- For `k = 0` on a nonempty graph, the equitable vertex `0`-arboricity equals the canonical
equitable chromatic number `${va_0}^=(G) = \chi^=(G).toNat`. -/
theorem equitableVertexArboricity_zero_eq [Nonempty V] (G : SimpleGraph V) :
    equitableVertexArboricity G 0 = G.equitableChromaticNumber.toNat := by
  simp only [equitableVertexArboricity, equitablyTreeColorable_zero_iff]
  by_cases htop : G.equitableChromaticNumber = ⊤
  · have hno : ¬ ∃ n, G.EquitablyColorable n :=
      mt G.equitableChromaticNumber_ne_top_iff.mpr (not_not.mpr htop)
    have hset : {t : ℕ | 1 ≤ t ∧ G.EquitablyColorable t} = ∅ :=
      Set.eq_empty_of_forall_notMem fun t ht ↦ hno ⟨t, ht.2⟩
    rw [hset, htop]
    simp
  · set n := G.equitableChromaticNumber.toNat
    have hcoe : G.equitableChromaticNumber = (n : ℕ∞) := (ENat.natCast_toNat htop).symm
    obtain ⟨hcol, hmin⟩ := SimpleGraph.equitableChromaticNumber_eq_natCast_iff.mp hcoe
    have hn0 : n ≠ 0 := fun h0 ↦ not_isEmpty_of_nonempty V
      (SimpleGraph.equitablyColorable_zero_iff.mp (h0 ▸ hcol))
    refine le_antisymm (Nat.sInf_le ⟨Nat.pos_of_ne_zero hn0, hcol⟩) ?_
    refine le_csInf ⟨n, Nat.pos_of_ne_zero hn0, hcol⟩ fun m hm ↦ ?_
    exact not_lt.mp fun hlt ↦ hmin m hlt hm.2

/-- For `k = 0` on a nonempty finite graph, casting `equitableVertexArboricity G 0` to `ℕ∞`
recovers `G.equitableChromaticNumber`. -/
theorem coe_equitableVertexArboricity_zero_eq [Finite V] [Nonempty V] (G : SimpleGraph V) :
    (equitableVertexArboricity G 0 : ℕ∞) = G.equitableChromaticNumber := by
  rw [equitableVertexArboricity_zero_eq, G.coe_toNat_equitableChromaticNumber]

/-- For `k = 0`, the strong equitable vertex `0`-arboricity equals the equitable chromatic
threshold ${va_0}^\equiv(G) = \chi^\equiv(G)$. -/
theorem strongEquitableVertexArboricity_zero_eq (G : SimpleGraph V) :
    strongEquitableVertexArboricity G 0 = equitableChromaticThreshold G := by
  simp only [strongEquitableVertexArboricity, equitableChromaticThreshold,
    equitablyTreeColorable_zero_iff]

/-- For any finite graph `G` of order `n` and every `q ≥ max 1 n` (so each color class has at most
`1` vertex), `G` admits an equitable `(q, k)`-tree-coloring for all `k : ℕ∞`. -/
theorem equitablyTreeColorable_of_card_le [Fintype V] (G : SimpleGraph V) (k : ℕ∞)
    {q : ℕ} (hq1 : 1 ≤ q) (hq : Fintype.card V ≤ q) :
    EquitablyTreeColorable G q k := by
  obtain ⟨c, heq⟩ := exists_isEquitableColoring (V := V) hq1
  refine ⟨c, heq, isTreeColoring_of_encard_le_one k fun i ↦ ?_⟩
  classical
  rw [← (Set.toFinite _).cast_ncard_eq]
  have hnc : ({v : V | c v = i} : Set V).ncard = #{v : V | c v = i} := by
    rw [← Set.ncard_coe_finset]; congr 1; ext v; simp
  rw [hnc]
  have hle := card_filter_le_of_isEquitableColoring heq i
  have hdiv : Fintype.card V / q ≤ 1 := Nat.div_le_of_le_mul (by omega)
  have hfin : #{v : V | c v = i} ≤ 1 := by
    by_cases heq_n : Fintype.card V = q
    · have hdvd : q ∣ Fintype.card V := ⟨1, by omega⟩
      have hcard := card_filter_eq_div_of_isEquitableColoring_of_dvd heq
        (by simpa [Fintype.card_fin] using hdvd) i
      simp only [Fintype.card_fin, heq_n, Nat.div_self hq1] at hcard
      omega
    · have hlt : Fintype.card V < q := lt_of_le_of_ne hq heq_n
      have h0 : Fintype.card V / q = 0 := Nat.div_eq_of_lt hlt
      simp only [Fintype.card_fin, h0] at hle
      omega
  exact_mod_cast hfin

/-- For `1 ≤ k`, every nonempty finite graph `G` of order `n` has an equitable
`(q, k)`-tree-coloring for all `q ≥ ⌈n / 2⌉` (in particular for `⌈n / 2⌉ ≤ q ≤ n`). -/
theorem equitablyTreeColorable_of_ceil_half_le [Fintype V] [Nonempty V] (G : SimpleGraph V)
    {k : ℕ∞} (hk : 1 ≤ k) {q : ℕ} (hq : (Fintype.card V + 1) / 2 ≤ q) :
    EquitablyTreeColorable G q k := by
  have hpos : 0 < Fintype.card V := Fintype.card_pos
  have hq1 : 1 ≤ q := by omega
  obtain ⟨c, heq⟩ := exists_isEquitableColoring (V := V) hq1
  refine ⟨c, heq, isTreeColoring_of_encard_le_two hk fun i ↦ ?_⟩
  classical
  rw [← (Set.toFinite _).cast_ncard_eq]
  have hnc : ({v : V | c v = i} : Set V).ncard = #{v : V | c v = i} := by
    rw [← Set.ncard_coe_finset]; congr 1; ext v; simp
  rw [hnc]
  have hle := card_filter_le_of_isEquitableColoring heq i
  simp only [Fintype.card_fin] at hle
  have hfin : #{v : V | c v = i} ≤ 2 := by
    by_cases h2q : Fintype.card V = 2 * q
    · have hdvd : q ∣ Fintype.card V := ⟨2, by omega⟩
      have hcard := card_filter_eq_div_of_isEquitableColoring_of_dvd heq
        (by simpa [Fintype.card_fin] using hdvd) i
      simp only [Fintype.card_fin, h2q] at hcard
      have hdiv2 : 2 * q / q = 2 := Nat.mul_div_left 2 hq1
      omega
    · have hlt : Fintype.card V < 2 * q := by omega
      have hdiv : Fintype.card V / q < 2 := (Nat.div_lt_iff_lt_mul hq1).mpr hlt
      omega
  exact_mod_cast hfin

private theorem strongEquitableVertexArboricity_set_nonempty [Finite V]
    (G : SimpleGraph V) (k : ℕ∞) :
    {t : ℕ | 1 ≤ t ∧ ∀ t' ≥ t, EquitablyTreeColorable G t' k}.Nonempty := by
  classical
  cases nonempty_fintype V
  exact ⟨max 1 (Fintype.card V), le_max_left _ _, fun t' ht' ↦
    equitablyTreeColorable_of_card_le G k (le_trans (le_max_left _ _) ht')
      (le_trans (le_max_right _ _) ht')⟩

/-- For any finite graph `G` and `k : ℕ∞`, `1 ≤ strongEquitableVertexArboricity G k`. -/
theorem one_le_strongEquitableVertexArboricity [Finite V] (G : SimpleGraph V)
    (k : ℕ∞) : 1 ≤ strongEquitableVertexArboricity G k :=
  (Nat.sInf_mem (strongEquitableVertexArboricity_set_nonempty G k)).1

/-- Attainment specification for `strongEquitableVertexArboricity`: `G` has an equitable
`(t', k)`-tree-coloring for all `t' ≥ strongEquitableVertexArboricity G k`. -/
theorem equitablyTreeColorable_of_strongEquitableVertexArboricity_le [Finite V]
    (G : SimpleGraph V) {k : ℕ∞} {t' : ℕ} (ht' : strongEquitableVertexArboricity G k ≤ t') :
    EquitablyTreeColorable G t' k :=
  (Nat.sInf_mem (strongEquitableVertexArboricity_set_nonempty G k)).2 t' ht'

/-- Universal characterization of `strongEquitableVertexArboricity G k ≤ t` for `1 ≤ t`. -/
theorem strongEquitableVertexArboricity_le_iff [Finite V] (G : SimpleGraph V)
    (k : ℕ∞) {t : ℕ} (ht : 1 ≤ t) :
    strongEquitableVertexArboricity G k ≤ t ↔
      ∀ t' ≥ t, EquitablyTreeColorable G t' k :=
  ⟨fun h _ ht' ↦ equitablyTreeColorable_of_strongEquitableVertexArboricity_le G (h.trans ht'),
   fun h ↦ Nat.sInf_le ⟨ht, h⟩⟩

/-- If `G` has no equitable `(q, k)`-tree-coloring, then
`q + 1 ≤ strongEquitableVertexArboricity G k`. -/
theorem le_strongEquitableVertexArboricity_of_not_equitablyTreeColorable [Finite V]
    (G : SimpleGraph V) {k : ℕ∞} {q : ℕ} (hnot : ¬ EquitablyTreeColorable G q k) :
    q + 1 ≤ strongEquitableVertexArboricity G k := by
  by_contra! hlt
  exact hnot
    (equitablyTreeColorable_of_strongEquitableVertexArboricity_le G (Nat.le_of_lt_succ hlt))

/-- For any finite graph, `${va_k}^=(G) ≤ {va_k}^\equiv(G)`. -/
theorem equitableVertexArboricity_le_strong [Finite V] (G : SimpleGraph V) (k : ℕ∞) :
    equitableVertexArboricity G k ≤ strongEquitableVertexArboricity G k :=
  Nat.sInf_le ⟨one_le_strongEquitableVertexArboricity G k,
    equitablyTreeColorable_of_strongEquitableVertexArboricity_le G le_rfl⟩

/-- Graph isomorphisms preserve `strongEquitableVertexArboricity`. -/
theorem iso_strongEquitableVertexArboricity_eq {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (k : ℕ∞) :
    strongEquitableVertexArboricity G k = strongEquitableVertexArboricity H k := by
  simp only [strongEquitableVertexArboricity, iso_equitablyTreeColorable_iff e]

/-- Antitonicity of `strongEquitableVertexArboricity` in `k`. -/
theorem strongEquitableVertexArboricity_anti_k [Finite V] (G : SimpleGraph V)
    {k₁ k₂ : ℕ∞} (hk : k₁ ≤ k₂) :
    strongEquitableVertexArboricity G k₂ ≤ strongEquitableVertexArboricity G k₁ := by
  refine (strongEquitableVertexArboricity_le_iff G k₂
    (one_le_strongEquitableVertexArboricity G k₁)).mpr fun t' ht' ↦ ?_
  exact (equitablyTreeColorable_of_strongEquitableVertexArboricity_le G ht').mono_k hk

/-- Spanning-subgraph monotonicity: if `H` is a spanning subgraph of `G` (`H ≤ G`), then
`${va_k}^\equiv(H) ≤ {va_k}^\equiv(G)`. -/
theorem strongEquitableVertexArboricity_mono [Finite V] {H G : SimpleGraph V}
    (hHG : H ≤ G) (k : ℕ∞) :
    strongEquitableVertexArboricity H k ≤ strongEquitableVertexArboricity G k :=
  (strongEquitableVertexArboricity_le_iff H k
    (one_le_strongEquitableVertexArboricity G k)).mpr fun _ ht' ↦
      (equitablyTreeColorable_of_strongEquitableVertexArboricity_le G ht').anti_graph hHG

end ArboricityParameters

/-! ### 4. Concrete Non-Vacuity Witnesses and Boundary Counterexamples -/

section Witnesses

/-- Boundary counterexample at `k = 0`: `K₂ = ⊤ : SimpleGraph (Fin 2)` has no equitable
`(1, 0)`-tree-coloring, showing `1 ≤ k` is necessary for the `⌈n / 2⌉` tree-coloring bound. -/
theorem not_equitablyTreeColorable_completeGraph_two_one_zero :
    ¬ EquitablyTreeColorable (⊤ : SimpleGraph (Fin 2)) 1 0 := by
  rintro ⟨c, -, htree⟩
  have hne : c 0 ≠ c 1 := isTreeColoring_zero_iff.mp htree (by decide)
  exact hne ((Fin.eq_zero (c 0)).trans (Fin.eq_zero (c 1)).symm)

/-- `⊤ : SimpleGraph (Fin 3)` admits an equitable `(2, 1)`-tree-coloring (`{0, 1}`, `{2}`). -/
theorem equitablyTreeColorable_completeGraph_three_two_one :
    EquitablyTreeColorable (⊤ : SimpleGraph (Fin 3)) 2 1 := by
  let c : Fin 3 → Fin 2 := fun v ↦ if v.val < 2 then 0 else 1
  refine ⟨c, isEquitableColoring_iff_card_filter.mpr (by decide),
    isTreeColoring_of_encard_le_two le_rfl fun i ↦ ?_⟩
  have hnc : ({v : Fin 3 | c v = i} : Set (Fin 3)).ncard = #{v : Fin 3 | c v = i} := by
    rw [← Set.ncard_coe_finset]; congr 1; ext v; simp
  have hcard : #{v : Fin 3 | c v = i} ≤ 2 := by fin_cases i <;> decide
  rw [← (Set.toFinite _).cast_ncard_eq, hnc]
  exact_mod_cast hcard

/-- `⊤ : SimpleGraph (Fin 3)` has no equitable `(1, 1)`-tree-coloring because it contains a
`3`-cycle. -/
theorem not_equitablyTreeColorable_completeGraph_three_one_one :
    ¬ EquitablyTreeColorable (⊤ : SimpleGraph (Fin 3)) 1 1 := by
  rintro ⟨c, -, htree⟩
  have hacyc := (htree 0).1
  let emb : (⊤ : SimpleGraph (Fin 3)) →g
      ((⊤ : SimpleGraph (Fin 3)).induce {v : Fin 3 | c v = 0}) :=
    ⟨fun x ↦ ⟨x, Fin.eq_zero (c x)⟩, fun hadj ↦ hadj⟩
  have hinj : Function.Injective emb := fun _ _ h ↦ congrArg Subtype.val h
  have hacyc_top : (⊤ : SimpleGraph (Fin 3)).IsAcyclic := hacyc.comap emb hinj
  let w : (⊤ : SimpleGraph (Fin 3)).Walk 0 0 :=
    Walk.cons (v := 1) (by decide)
      (Walk.cons (v := 2) (by decide) (Walk.cons (v := 0) (by decide) Walk.nil))
  have hw : w.IsCycle := by
    refine ⟨⟨⟨?_⟩, by simp [w]⟩, ?_⟩ <;> decide
  exact hacyc_top w hw

/-- On `K₃`, `${va_1}^\equiv(K_3) = 2`. -/
theorem strongEquitableVertexArboricity_completeGraph_three_one :
    strongEquitableVertexArboricity (⊤ : SimpleGraph (Fin 3)) 1 = 2 := by
  refine le_antisymm ?_ ?_
  · rw [strongEquitableVertexArboricity_le_iff _ _ (by decide)]
    intro t' ht'
    exact equitablyTreeColorable_of_ceil_half_le _ (by decide) (by simpa using ht')
  · exact le_strongEquitableVertexArboricity_of_not_equitablyTreeColorable _
      not_equitablyTreeColorable_completeGraph_three_one_one

/-- On the 4-cycle `cycleGraph 4`, `${va_2}^\equiv(C_4) = 2`. -/
theorem strongEquitableVertexArboricity_cycleGraph_four_two :
    strongEquitableVertexArboricity (cycleGraph 4) 2 = 2 := by
  refine le_antisymm ?_ ?_
  · rw [strongEquitableVertexArboricity_le_iff _ _ (by decide)]
    intro t' ht'
    exact equitablyTreeColorable_of_ceil_half_le _ (by decide) (by simpa using ht')
  · refine le_strongEquitableVertexArboricity_of_not_equitablyTreeColorable _ ?_
    rintro ⟨c, -, htree⟩
    have hacyc := (htree 0).1
    let emb : cycleGraph 4 →g (cycleGraph 4).induce {v : Fin 4 | c v = 0} :=
      ⟨fun x ↦ ⟨x, Fin.eq_zero (c x)⟩, fun hadj ↦ hadj⟩
    have hacyc4 : (cycleGraph 4).IsAcyclic :=
      hacyc.comap emb (fun _ _ h ↦ congrArg Subtype.val h)
    let w : (cycleGraph 4).Walk 0 0 :=
      Walk.cons (v := 1) (by decide) (Walk.cons (v := 2) (by decide)
        (Walk.cons (v := 3) (by decide) (Walk.cons (v := 0) (by decide) Walk.nil)))
    have hw : w.IsCycle := by
      refine ⟨⟨⟨?_⟩, by simp [w]⟩, ?_⟩ <;> decide
    exact hacyc4 w hw

end Witnesses

end Papers.arxiv_1506_00132
