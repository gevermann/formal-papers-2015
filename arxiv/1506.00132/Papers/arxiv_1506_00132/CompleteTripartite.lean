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

public import Papers.arxiv_1506_00132.Defs

/-!
# Complete Tripartite Graphs and Equitable Tree-Colorings (`arXiv:1506.00132`)

Formalizes Section 2.3 (*Results for complete tripartite graphs*) of Yaping Mao, Zhiwei Guo,
Hong-Jian Lai, and Haixing Zhao, *On the Equitable Vertex Arboricity of Graphs*
(`arXiv:1506.00132` v1, `main.tex`, lines 415–500).

We work on `completeEquipartiteGraph 3 n`, whose vertex type is `Fin 3 × Fin n` with partite sets
$X = \{0\} \times \mathrm{Fin}\,n$, $Y = \{1\} \times \mathrm{Fin}\,n$, and
$Z = \{2\} \times \mathrm{Fin}\,n$ (connected to `completeMultipartiteGraph` via
`SimpleGraph.completeEquipartiteGraph.completeMultipartiteGraph`). After characterizing acyclic
induced subgraphs of `completeEquipartiteGraph 3 n` and giving the general characterization of
equitable $(q, \infty)$-tree-colorings valid for all $n, q \in \mathbb{N}$, we establish the
repaired partition-balance equivalence of Theorem 2.2 via the $18$ color-class
families and balance equations $(1)$–$(3)$, together with witnesses and counterexamples.

## Main declarations

- **Partite counts and the $18$ color-class families**:
  `Papers.arxiv_1506_00132.triPartCard`, `Papers.arxiv_1506_00132.triPartCard_def`,
  `Papers.arxiv_1506_00132.triPartCard_eq_zero_iff`,
  `Papers.arxiv_1506_00132.sum_triPartCard_eq`,
  `Papers.arxiv_1506_00132.triPartCard_zero_add_one_add_two`,
  `Papers.arxiv_1506_00132.encard_inter_part_eq_triPartCard`,
  `Papers.arxiv_1506_00132.triClassX1`, `Papers.arxiv_1506_00132.triClassX1'`,
  `Papers.arxiv_1506_00132.triClassX1''`, `Papers.arxiv_1506_00132.triClassX2`,
  `Papers.arxiv_1506_00132.triClassX2'`, `Papers.arxiv_1506_00132.triClassX2''`,
  `Papers.arxiv_1506_00132.triClassY1`, `Papers.arxiv_1506_00132.triClassY1'`,
  `Papers.arxiv_1506_00132.triClassY1''`, `Papers.arxiv_1506_00132.triClassY2`,
  `Papers.arxiv_1506_00132.triClassY2'`, `Papers.arxiv_1506_00132.triClassY2''`,
  `Papers.arxiv_1506_00132.triClassZ1`, `Papers.arxiv_1506_00132.triClassZ1'`,
  `Papers.arxiv_1506_00132.triClassZ1''`, `Papers.arxiv_1506_00132.triClassZ2`,
  `Papers.arxiv_1506_00132.triClassZ2'`, `Papers.arxiv_1506_00132.triClassZ2''`,
  `Papers.arxiv_1506_00132.TripartiteEq1`, `Papers.arxiv_1506_00132.TripartiteEq2`,
  `Papers.arxiv_1506_00132.TripartiteEq3`, `Papers.arxiv_1506_00132.tripartiteEq1_def`,
  `Papers.arxiv_1506_00132.tripartiteEq2_def`, `Papers.arxiv_1506_00132.tripartiteEq3_def`.
- **Structural acyclicity criterion**:
  `Papers.arxiv_1506_00132.isAcyclic_induce_completeEquipartiteGraph_three_iff`.
- **Equitable $(q, \infty)$-tree-coloring characterizations** (in `Papers.arxiv_1506_00132`):
  `isEquitableTreeColoring_completeEquipartiteGraph_three_iff_general`,
  `isEquitableTreeColoring_completeEquipartiteGraph_three_iff` (Theorem 2.2),
  `equitablyTreeColorable_completeEquipartiteGraph_three_iff_completeMultipartiteGraph`.
- **Witnesses and boundary counterexamples**:
  `Papers.arxiv_1506_00132.isEquitableTreeColoring_completeEquipartiteGraph_three_three_witness`,
  `Papers.arxiv_1506_00132.exists_not_isEquitableTreeColoring_of_tripartiteEq_of_empty_class`,
  `Papers.arxiv_1506_00132.exists_isEquitableTreeColoring_not_tripartiteEq_of_div_eq_two`,
  `Papers.arxiv_1506_00132.exists_tripartiteEq_not_isEquitableTreeColoring_of_div_eq_two`.

## Source correspondence

- `main.tex`, Section 2.3 (lines 415–500):
  - Color-class families $X_1, X_1', X_1'', X_2, X_2', X_2'', \dots, Z_2''$ (lines 424–460):
    `triClassX1` through `triClassZ2''`.
  - Theorem 2.2 (lines 464–500):
    `TripartiteEq1`, `TripartiteEq2`, `TripartiteEq3`, and
    `isEquitableTreeColoring_completeEquipartiteGraph_three_iff`.

## Formalization Notes

Two statement discrepancies in Theorem 2.2 of `arXiv:1506.00132` v1 require
explicit hypotheses for the equivalence to hold:

1. **Lower bound `3 ≤ ⌊3n / q⌋`**: When $a = \lfloor 3n / q \rfloor \le 2$, the $18$ families
   `triClassX1`–`triClassZ2''` need not be pairwise disjoint (in particular, at $a = 2$ one has
   $a - 1 = 1$, causing $X_2' = Y_2'$, $X_2'' = Z_2'$, and $Y_2'' = Z_2''$ to overlap; at
   $a \le 1$, further collisions and negative-truncated $a - 1$ occur). Consequently, at $a = 2$
   both directions of Theorem 2.2 fail even when all color classes are nonempty
   (`exists_isEquitableTreeColoring_not_tripartiteEq_of_div_eq_two` for $n = 2, q = 3$ and
   `exists_tripartiteEq_not_isEquitableTreeColoring_of_div_eq_two` for $n = 4, q = 5$).
2. **Nonempty color classes (`∀ i : Fin q, ∃ v, c v = i`)**: Theorem 2.2 is stated for a "partial
   $q$-coloring" (allowing unused colors), yet Equations $(1)$–$(3)$ sum only over the $18$
   families and leave empty color classes unconstrained. When $a \ge 3$ and some color class is
   empty, Equations $(1)$–$(3)$ can hold while the coloring is not equitable (for instance,
   $n = 4, q = 4$, $a = 3$ with three monochromatic parts of size $4$ and one empty color class,
   witnessed by `exists_not_isEquitableTreeColoring_of_tripartiteEq_of_empty_class`). Requiring
   `3 ≤ 3 * n / q` and `∀ i : Fin q, ∃ v, c v = i` yields the sharp repaired equivalence.
-/

@[expose] public section

open scoped Finset

namespace Papers.arxiv_1506_00132

open SimpleGraph

/-! ### 1. Partite Counts and the 18 Color-Class Families -/

section TripartiteFamilies

/-- Number of vertices in partite set `p : Fin 3` of `completeEquipartiteGraph 3 n` assigned
color `i : Fin q` under `c : Fin 3 × Fin n → Fin q`. -/
def triPartCard {n q : ℕ} (c : Fin 3 × Fin n → Fin q) (p : Fin 3) (i : Fin q) : ℕ :=
  #{x : Fin n | c (p, x) = i}

/-- Definitional unfolding of `Papers.arxiv_1506_00132.triPartCard`. -/
lemma triPartCard_def {n q : ℕ} (c : Fin 3 × Fin n → Fin q) (p : Fin 3) (i : Fin q) :
    triPartCard c p i = #{x : Fin n | c (p, x) = i} := rfl

@[simp]
theorem triPartCard_eq_zero_iff {n q : ℕ} {c : Fin 3 × Fin n → Fin q} {p : Fin 3} {i : Fin q} :
    triPartCard c p i = 0 ↔ ∀ x : Fin n, c (p, x) ≠ i := by
  simp [triPartCard_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]

@[simp]
theorem sum_triPartCard_eq {n q : ℕ} (c : Fin 3 × Fin n → Fin q) (p : Fin 3) :
    ∑ i : Fin q, triPartCard c p i = n := by
  simp_rw [triPartCard_def]
  rw [← Finset.card_eq_sum_card_fiberwise (f := fun x : Fin n ↦ c (p, x))
    (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]

/-- Total size of color class `i` in `completeEquipartiteGraph 3 n` decomposed across the three
partite sets. -/
theorem triPartCard_zero_add_one_add_two {n q : ℕ} (c : Fin 3 × Fin n → Fin q) (i : Fin q) :
    triPartCard c 0 i + triPartCard c 1 i + triPartCard c 2 i =
      #{v : Fin 3 × Fin n | c v = i} := by
  have hsum : ∑ p : Fin 3, triPartCard c p i = #{v : Fin 3 × Fin n | c v = i} := by
    rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst)
      (s := Finset.univ.filter fun v : Fin 3 × Fin n ↦ c v = i) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [triPartCard_def]
    refine Finset.card_bij (fun x _ ↦ (p, x)) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact ⟨hx, trivial⟩
    · intro _ _ _ _ h
      exact congrArg Prod.snd h
    · rintro ⟨p', x⟩ hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
      rcases hv with ⟨hcv, rfl⟩
      exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hcv⟩, rfl⟩
  rw [Fin.sum_univ_three] at hsum
  simpa [add_assoc] using hsum

/-- Extended cardinality of the intersection of color class `i` with partite set `p` equals
`triPartCard c p i`. -/
theorem encard_inter_part_eq_triPartCard {n q : ℕ} (c : Fin 3 × Fin n → Fin q) (p : Fin 3)
    (i : Fin q) :
    ({v : Fin 3 × Fin n | c v = i} ∩ ({p} ×ˢ Set.univ)).encard = (triPartCard c p i : ℕ∞) := by
  let f : Fin n → Fin 3 × Fin n := fun x ↦ (p, x)
  have hf : Function.Injective f := fun _ _ h ↦ congrArg Prod.snd h
  have himg : f '' {x : Fin n | c (p, x) = i} =
      {v : Fin 3 × Fin n | c v = i} ∩ ({p} ×ˢ Set.univ) := by
    ext ⟨p', x'⟩
    simp only [Set.mem_image, Set.mem_ofPred_eq, f, Prod.mk.injEq, Set.mem_inter_iff,
      Set.mem_prod, Set.mem_singleton_iff, Set.mem_univ, and_true]
    constructor
    · rintro ⟨x, hx, rfl, rfl⟩
      exact ⟨hx, rfl⟩
    · rintro ⟨hx, rfl⟩
      exact ⟨x', hx, rfl, rfl⟩
  have hnc : ({x : Fin n | c (p, x) = i} : Set (Fin n)).ncard = #{x : Fin n | c (p, x) = i} := by
    rw [← Set.ncard_coe_finset]; congr 1; ext x; simp
  rw [← himg, hf.encard_image, ← (Set.toFinite _).cast_ncard_eq, hnc, triPartCard_def]

/-- Color-class family `X₁` of size `(a + 1, 0, 0)` across parts `(0, 1, 2)`, where
`a = 3 * n / q`. -/
def triClassX1 {n q : ℕ} (c : Fin 3 × Fin n → Fin q) : Finset (Fin q) :=
  Finset.univ.filter fun i ↦
    triPartCard c 0 i = 3 * n / q + 1 ∧ triPartCard c 1 i = 0 ∧ triPartCard c 2 i = 0

/-- Color-class family `X₁'` of size `(a, 1, 0)` across parts `(0, 1, 2)`, where `a = 3 * n / q`. -/
def triClassX1' {n q : ℕ} (c : Fin 3 × Fin n → Fin q) : Finset (Fin q) :=
  Finset.univ.filter fun i ↦
    triPartCard c 0 i = 3 * n / q ∧ triPartCard c 1 i = 1 ∧ triPartCard c 2 i = 0

/-- Color-class family `X₁''` of size `(a, 0, 1)` across parts `(0, 1, 2)`, where
`a = 3 * n / q`. -/
def triClassX1'' {n q : ℕ} (c : Fin 3 × Fin n → Fin q) : Finset (Fin q) :=
  Finset.univ.filter fun i ↦
    triPartCard c 0 i = 3 * n / q ∧ triPartCard c 1 i = 0 ∧ triPartCard c 2 i = 1

/-- Color-class family `X₂` of size `(a, 0, 0)` across parts `(0, 1, 2)`, where `a = 3 * n / q`. -/
def triClassX2 {n q : ℕ} (c : Fin 3 × Fin n → Fin q) : Finset (Fin q) :=
  Finset.univ.filter fun i ↦
    triPartCard c 0 i = 3 * n / q ∧ triPartCard c 1 i = 0 ∧ triPartCard c 2 i = 0

/-- Color-class family `X₂'` of size `(a - 1, 1, 0)` across parts `(0, 1, 2)`, where
`a = 3 * n / q` (with `a - 1` intended for `1 ≤ a`). -/
def triClassX2' {n q : ℕ} (c : Fin 3 × Fin n → Fin q) : Finset (Fin q) :=
  Finset.univ.filter fun i ↦
    triPartCard c 0 i = 3 * n / q - 1 ∧ triPartCard c 1 i = 1 ∧ triPartCard c 2 i = 0

/-- Color-class family `X₂''` of size `(a - 1, 0, 1)` across parts `(0, 1, 2)`, where
`a = 3 * n / q` (with `a - 1` intended for `1 ≤ a`). -/
def triClassX2'' {n q : ℕ} (c : Fin 3 × Fin n → Fin q) : Finset (Fin q) :=
  Finset.univ.filter fun i ↦
    triPartCard c 0 i = 3 * n / q - 1 ∧ triPartCard c 1 i = 0 ∧ triPartCard c 2 i = 1

/-- Color-class family `Y₁` of size `(0, a + 1, 0)` across parts `(0, 1, 2)`, where
`a = 3 * n / q`. -/
def triClassY1 {n q : ℕ} (c : Fin 3 × Fin n → Fin q) : Finset (Fin q) :=
  Finset.univ.filter fun i ↦
    triPartCard c 0 i = 0 ∧ triPartCard c 1 i = 3 * n / q + 1 ∧ triPartCard c 2 i = 0

/-- Color-class family `Y₁'` of size `(1, a, 0)` across parts `(0, 1, 2)`, where `a = 3 * n / q`. -/
def triClassY1' {n q : ℕ} (c : Fin 3 × Fin n → Fin q) : Finset (Fin q) :=
  Finset.univ.filter fun i ↦
    triPartCard c 0 i = 1 ∧ triPartCard c 1 i = 3 * n / q ∧ triPartCard c 2 i = 0

/-- Color-class family `Y₁''` of size `(0, a, 1)` across parts `(0, 1, 2)`, where
`a = 3 * n / q`. -/
def triClassY1'' {n q : ℕ} (c : Fin 3 × Fin n → Fin q) : Finset (Fin q) :=
  Finset.univ.filter fun i ↦
    triPartCard c 0 i = 0 ∧ triPartCard c 1 i = 3 * n / q ∧ triPartCard c 2 i = 1

/-- Color-class family `Y₂` of size `(0, a, 0)` across parts `(0, 1, 2)`, where `a = 3 * n / q`. -/
def triClassY2 {n q : ℕ} (c : Fin 3 × Fin n → Fin q) : Finset (Fin q) :=
  Finset.univ.filter fun i ↦
    triPartCard c 0 i = 0 ∧ triPartCard c 1 i = 3 * n / q ∧ triPartCard c 2 i = 0

/-- Color-class family `Y₂'` of size `(1, a - 1, 0)` across parts `(0, 1, 2)`, where
`a = 3 * n / q` (with `a - 1` intended for `1 ≤ a`). -/
def triClassY2' {n q : ℕ} (c : Fin 3 × Fin n → Fin q) : Finset (Fin q) :=
  Finset.univ.filter fun i ↦
    triPartCard c 0 i = 1 ∧ triPartCard c 1 i = 3 * n / q - 1 ∧ triPartCard c 2 i = 0

/-- Color-class family `Y₂''` of size `(0, a - 1, 1)` across parts `(0, 1, 2)`, where
`a = 3 * n / q` (with `a - 1` intended for `1 ≤ a`). -/
def triClassY2'' {n q : ℕ} (c : Fin 3 × Fin n → Fin q) : Finset (Fin q) :=
  Finset.univ.filter fun i ↦
    triPartCard c 0 i = 0 ∧ triPartCard c 1 i = 3 * n / q - 1 ∧ triPartCard c 2 i = 1

/-- Color-class family `Z₁` of size `(0, 0, a + 1)` across parts `(0, 1, 2)`, where
`a = 3 * n / q`. -/
def triClassZ1 {n q : ℕ} (c : Fin 3 × Fin n → Fin q) : Finset (Fin q) :=
  Finset.univ.filter fun i ↦
    triPartCard c 0 i = 0 ∧ triPartCard c 1 i = 0 ∧ triPartCard c 2 i = 3 * n / q + 1

/-- Color-class family `Z₁'` of size `(1, 0, a)` across parts `(0, 1, 2)`, where `a = 3 * n / q`. -/
def triClassZ1' {n q : ℕ} (c : Fin 3 × Fin n → Fin q) : Finset (Fin q) :=
  Finset.univ.filter fun i ↦
    triPartCard c 0 i = 1 ∧ triPartCard c 1 i = 0 ∧ triPartCard c 2 i = 3 * n / q

/-- Color-class family `Z₁''` of size `(0, 1, a)` across parts `(0, 1, 2)`, where
`a = 3 * n / q`. -/
def triClassZ1'' {n q : ℕ} (c : Fin 3 × Fin n → Fin q) : Finset (Fin q) :=
  Finset.univ.filter fun i ↦
    triPartCard c 0 i = 0 ∧ triPartCard c 1 i = 1 ∧ triPartCard c 2 i = 3 * n / q

/-- Color-class family `Z₂` of size `(0, 0, a)` across parts `(0, 1, 2)`, where `a = 3 * n / q`. -/
def triClassZ2 {n q : ℕ} (c : Fin 3 × Fin n → Fin q) : Finset (Fin q) :=
  Finset.univ.filter fun i ↦
    triPartCard c 0 i = 0 ∧ triPartCard c 1 i = 0 ∧ triPartCard c 2 i = 3 * n / q

/-- Color-class family `Z₂'` of size `(1, 0, a - 1)` across parts `(0, 1, 2)`, where
`a = 3 * n / q` (with `a - 1` intended for `1 ≤ a`). -/
def triClassZ2' {n q : ℕ} (c : Fin 3 × Fin n → Fin q) : Finset (Fin q) :=
  Finset.univ.filter fun i ↦
    triPartCard c 0 i = 1 ∧ triPartCard c 1 i = 0 ∧ triPartCard c 2 i = 3 * n / q - 1

/-- Color-class family `Z₂''` of size `(0, 1, a - 1)` across parts `(0, 1, 2)`, where
`a = 3 * n / q` (with `a - 1` intended for `1 ≤ a`). -/
def triClassZ2'' {n q : ℕ} (c : Fin 3 × Fin n → Fin q) : Finset (Fin q) :=
  Finset.univ.filter fun i ↦
    triPartCard c 0 i = 0 ∧ triPartCard c 1 i = 1 ∧ triPartCard c 2 i = 3 * n / q - 1

@[simp]
theorem mem_triClassX1 {n q : ℕ} {c : Fin 3 × Fin n → Fin q} {i : Fin q} :
    i ∈ triClassX1 c ↔
      triPartCard c 0 i = 3 * n / q + 1 ∧ triPartCard c 1 i = 0 ∧ triPartCard c 2 i = 0 := by
  simp [triClassX1]

@[simp]
theorem mem_triClassX1' {n q : ℕ} {c : Fin 3 × Fin n → Fin q} {i : Fin q} :
    i ∈ triClassX1' c ↔
      triPartCard c 0 i = 3 * n / q ∧ triPartCard c 1 i = 1 ∧ triPartCard c 2 i = 0 := by
  simp [triClassX1']

@[simp]
theorem mem_triClassX1'' {n q : ℕ} {c : Fin 3 × Fin n → Fin q} {i : Fin q} :
    i ∈ triClassX1'' c ↔
      triPartCard c 0 i = 3 * n / q ∧ triPartCard c 1 i = 0 ∧ triPartCard c 2 i = 1 := by
  simp [triClassX1'']

@[simp]
theorem mem_triClassX2 {n q : ℕ} {c : Fin 3 × Fin n → Fin q} {i : Fin q} :
    i ∈ triClassX2 c ↔
      triPartCard c 0 i = 3 * n / q ∧ triPartCard c 1 i = 0 ∧ triPartCard c 2 i = 0 := by
  simp [triClassX2]

@[simp]
theorem mem_triClassX2' {n q : ℕ} {c : Fin 3 × Fin n → Fin q} {i : Fin q} :
    i ∈ triClassX2' c ↔
      triPartCard c 0 i = 3 * n / q - 1 ∧ triPartCard c 1 i = 1 ∧ triPartCard c 2 i = 0 := by
  simp [triClassX2']

@[simp]
theorem mem_triClassX2'' {n q : ℕ} {c : Fin 3 × Fin n → Fin q} {i : Fin q} :
    i ∈ triClassX2'' c ↔
      triPartCard c 0 i = 3 * n / q - 1 ∧ triPartCard c 1 i = 0 ∧ triPartCard c 2 i = 1 := by
  simp [triClassX2'']

@[simp]
theorem mem_triClassY1 {n q : ℕ} {c : Fin 3 × Fin n → Fin q} {i : Fin q} :
    i ∈ triClassY1 c ↔
      triPartCard c 0 i = 0 ∧ triPartCard c 1 i = 3 * n / q + 1 ∧ triPartCard c 2 i = 0 := by
  simp [triClassY1]

@[simp]
theorem mem_triClassY1' {n q : ℕ} {c : Fin 3 × Fin n → Fin q} {i : Fin q} :
    i ∈ triClassY1' c ↔
      triPartCard c 0 i = 1 ∧ triPartCard c 1 i = 3 * n / q ∧ triPartCard c 2 i = 0 := by
  simp [triClassY1']

@[simp]
theorem mem_triClassY1'' {n q : ℕ} {c : Fin 3 × Fin n → Fin q} {i : Fin q} :
    i ∈ triClassY1'' c ↔
      triPartCard c 0 i = 0 ∧ triPartCard c 1 i = 3 * n / q ∧ triPartCard c 2 i = 1 := by
  simp [triClassY1'']

@[simp]
theorem mem_triClassY2 {n q : ℕ} {c : Fin 3 × Fin n → Fin q} {i : Fin q} :
    i ∈ triClassY2 c ↔
      triPartCard c 0 i = 0 ∧ triPartCard c 1 i = 3 * n / q ∧ triPartCard c 2 i = 0 := by
  simp [triClassY2]

@[simp]
theorem mem_triClassY2' {n q : ℕ} {c : Fin 3 × Fin n → Fin q} {i : Fin q} :
    i ∈ triClassY2' c ↔
      triPartCard c 0 i = 1 ∧ triPartCard c 1 i = 3 * n / q - 1 ∧ triPartCard c 2 i = 0 := by
  simp [triClassY2']

@[simp]
theorem mem_triClassY2'' {n q : ℕ} {c : Fin 3 × Fin n → Fin q} {i : Fin q} :
    i ∈ triClassY2'' c ↔
      triPartCard c 0 i = 0 ∧ triPartCard c 1 i = 3 * n / q - 1 ∧ triPartCard c 2 i = 1 := by
  simp [triClassY2'']

@[simp]
theorem mem_triClassZ1 {n q : ℕ} {c : Fin 3 × Fin n → Fin q} {i : Fin q} :
    i ∈ triClassZ1 c ↔
      triPartCard c 0 i = 0 ∧ triPartCard c 1 i = 0 ∧ triPartCard c 2 i = 3 * n / q + 1 := by
  simp [triClassZ1]

@[simp]
theorem mem_triClassZ1' {n q : ℕ} {c : Fin 3 × Fin n → Fin q} {i : Fin q} :
    i ∈ triClassZ1' c ↔
      triPartCard c 0 i = 1 ∧ triPartCard c 1 i = 0 ∧ triPartCard c 2 i = 3 * n / q := by
  simp [triClassZ1']

@[simp]
theorem mem_triClassZ1'' {n q : ℕ} {c : Fin 3 × Fin n → Fin q} {i : Fin q} :
    i ∈ triClassZ1'' c ↔
      triPartCard c 0 i = 0 ∧ triPartCard c 1 i = 1 ∧ triPartCard c 2 i = 3 * n / q := by
  simp [triClassZ1'']

@[simp]
theorem mem_triClassZ2 {n q : ℕ} {c : Fin 3 × Fin n → Fin q} {i : Fin q} :
    i ∈ triClassZ2 c ↔
      triPartCard c 0 i = 0 ∧ triPartCard c 1 i = 0 ∧ triPartCard c 2 i = 3 * n / q := by
  simp [triClassZ2]

@[simp]
theorem mem_triClassZ2' {n q : ℕ} {c : Fin 3 × Fin n → Fin q} {i : Fin q} :
    i ∈ triClassZ2' c ↔
      triPartCard c 0 i = 1 ∧ triPartCard c 1 i = 0 ∧ triPartCard c 2 i = 3 * n / q - 1 := by
  simp [triClassZ2']

@[simp]
theorem mem_triClassZ2'' {n q : ℕ} {c : Fin 3 × Fin n → Fin q} {i : Fin q} :
    i ∈ triClassZ2'' c ↔
      triPartCard c 0 i = 0 ∧ triPartCard c 1 i = 1 ∧ triPartCard c 2 i = 3 * n / q - 1 := by
  simp [triClassZ2'']

/-- First balance equation `(1)` on partite set `X = {0} × Fin n` with `a = 3 * n / q`
(intended for `1 ≤ q` and `3 ≤ a`, so `a - 1` does not truncate). -/
def TripartiteEq1 {n q : ℕ} (c : Fin 3 × Fin n → Fin q) : Prop :=
  let a := 3 * n / q
  (a + 1) * #(triClassX1 c) + a * #(triClassX2 c) + a * #(triClassX1' c) +
      a * #(triClassX1'' c) + (a - 1) * #(triClassX2' c) + (a - 1) * #(triClassX2'' c) +
      #(triClassY1' c) + #(triClassY2' c) + #(triClassZ1' c) + #(triClassZ2' c) = n

/-- Second balance equation `(2)` on partite set `Y = {1} × Fin n` with `a = 3 * n / q`
(intended for `1 ≤ q` and `3 ≤ a`, so `a - 1` does not truncate). -/
def TripartiteEq2 {n q : ℕ} (c : Fin 3 × Fin n → Fin q) : Prop :=
  let a := 3 * n / q
  (a + 1) * #(triClassY1 c) + a * #(triClassY2 c) + a * #(triClassY1' c) +
      a * #(triClassY1'' c) + (a - 1) * #(triClassY2' c) + (a - 1) * #(triClassY2'' c) +
      #(triClassX1' c) + #(triClassX2' c) + #(triClassZ1'' c) + #(triClassZ2'' c) = n

/-- Third balance equation `(3)` on partite set `Z = {2} × Fin n` with `a = 3 * n / q`
(intended for `1 ≤ q` and `3 ≤ a`, so `a - 1` does not truncate). -/
def TripartiteEq3 {n q : ℕ} (c : Fin 3 × Fin n → Fin q) : Prop :=
  let a := 3 * n / q
  (a + 1) * #(triClassZ1 c) + a * #(triClassZ2 c) + a * #(triClassZ1' c) +
      a * #(triClassZ1'' c) + (a - 1) * #(triClassZ2' c) + (a - 1) * #(triClassZ2'' c) +
      #(triClassX1'' c) + #(triClassX2'' c) + #(triClassY1'' c) + #(triClassY2'' c) = n

/-- Definitional unfolding of `Papers.arxiv_1506_00132.TripartiteEq1`. -/
lemma tripartiteEq1_def {n q : ℕ} (c : Fin 3 × Fin n → Fin q) :
    TripartiteEq1 c =
      (let a := 3 * n / q
      (a + 1) * #(triClassX1 c) + a * #(triClassX2 c) + a * #(triClassX1' c) +
          a * #(triClassX1'' c) + (a - 1) * #(triClassX2' c) + (a - 1) * #(triClassX2'' c) +
          #(triClassY1' c) + #(triClassY2' c) + #(triClassZ1' c) + #(triClassZ2' c) = n) := rfl

/-- Definitional unfolding of `Papers.arxiv_1506_00132.TripartiteEq2`. -/
lemma tripartiteEq2_def {n q : ℕ} (c : Fin 3 × Fin n → Fin q) :
    TripartiteEq2 c =
      (let a := 3 * n / q
      (a + 1) * #(triClassY1 c) + a * #(triClassY2 c) + a * #(triClassY1' c) +
          a * #(triClassY1'' c) + (a - 1) * #(triClassY2' c) + (a - 1) * #(triClassY2'' c) +
          #(triClassX1' c) + #(triClassX2' c) + #(triClassZ1'' c) + #(triClassZ2'' c) = n) := rfl

/-- Definitional unfolding of `Papers.arxiv_1506_00132.TripartiteEq3`. -/
lemma tripartiteEq3_def {n q : ℕ} (c : Fin 3 × Fin n → Fin q) :
    TripartiteEq3 c =
      (let a := 3 * n / q
      (a + 1) * #(triClassZ1 c) + a * #(triClassZ2 c) + a * #(triClassZ1' c) +
          a * #(triClassZ1'' c) + (a - 1) * #(triClassZ2' c) + (a - 1) * #(triClassZ2'' c) +
          #(triClassX1'' c) + #(triClassX2'' c) + #(triClassY1'' c) + #(triClassY2'' c) = n) := rfl

end TripartiteFamilies

/-! ### 2. Structural Acyclicity Criterion for `completeEquipartiteGraph 3 n` -/

section AcyclicityCriterion

private lemma not_isAcyclic_top_fin_three : ¬ (⊤ : SimpleGraph (Fin 3)).IsAcyclic := by
  intro hacyc
  let w : (⊤ : SimpleGraph (Fin 3)).Walk 0 0 :=
    Walk.cons (v := 1) (by decide)
      (Walk.cons (v := 2) (by decide) (Walk.cons (v := 0) (by decide) Walk.nil))
  have hw : w.IsCycle := by
    refine ⟨⟨⟨?_⟩, by simp [w]⟩, ?_⟩ <;> decide
  exact hacyc w hw

private lemma not_isAcyclic_cycleGraph_four : ¬ (cycleGraph 4).IsAcyclic := by
  intro hacyc
  let w : (cycleGraph 4).Walk 0 0 :=
    Walk.cons (v := 1) (by decide) (Walk.cons (v := 2) (by decide)
      (Walk.cons (v := 3) (by decide) (Walk.cons (v := 0) (by decide) Walk.nil)))
  have hw : w.IsCycle := by
    refine ⟨⟨⟨?_⟩, by simp [w]⟩, ?_⟩ <;> decide
  exact hacyc w hw

private lemma isCycle_getVert_ne_of_lt {W : Type*} {H : SimpleGraph W} {v : W}
    {p : H.Walk v v} (hp : p.IsCycle) {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) (hj : j ≤ p.length) :
    p.getVert i ≠ p.getVert j := by
  intro heq
  have h1 : i - 1 < p.support.tail.length := by simp [p.length_support]; omega
  have h2 : j - 1 < p.support.tail.length := by simp [p.length_support]; omega
  have hget : p.support.tail[i - 1]'h1 = p.support.tail[j - 1]'h2 := by
    rw [List.getElem_tail, List.getElem_tail, Walk.support_getElem_eq_getVert,
      Walk.support_getElem_eq_getVert]
    have hi1 : i - 1 + 1 = i := by omega
    have hj1 : j - 1 + 1 = j := by omega
    rw [hi1, hj1]
    exact heq
  have hidx := hp.support_nodup.getElem_inj_iff.mp hget
  omega

private lemma isAcyclic_of_exists_vertex_cover_one {W : Type*} {H : SimpleGraph W}
    (hcov : ∃ c : W, ∀ ⦃u v : W⦄, H.Adj u v → u = c ∨ v = c) : H.IsAcyclic := by
  obtain ⟨c, hc⟩ := hcov
  intro v p hp
  have hlen3 : 3 ≤ p.length := hp.three_le_length
  let u₀ := p.getVert 0
  let u₁ := p.getVert 1
  let u₂ := p.getVert 2
  have hu₀₁ : H.Adj u₀ u₁ := p.adj_getVert_succ (by omega)
  have hu₁₂ : H.Adj u₁ u₂ := p.adj_getVert_succ (by omega)
  have h01 : u₀ ≠ u₁ := hu₀₁.ne
  have h12 : u₁ ≠ u₂ := hu₁₂.ne
  have h0len : p.getVert 0 = p.getVert p.length := p.getVert_zero.trans p.getVert_length.symm
  have h02 : u₀ ≠ u₂ := by
    change p.getVert 0 ≠ p.getVert 2
    rw [h0len]
    exact (isCycle_getVert_ne_of_lt hp (i := 2) (j := p.length) (by omega) (by omega) le_rfl).symm
  rcases Nat.eq_or_lt_of_le hlen3 with hlen_eq | hlen4
  · have hu₂₀ : H.Adj u₂ u₀ := by
      have hadj := p.adj_getVert_succ (i := 2) (by omega)
      have h3 : p.getVert 3 = u₀ := by
        calc p.getVert 3 = p.getVert p.length := by rw [hlen_eq]
          _ = v := p.getVert_length
          _ = u₀ := p.getVert_zero.symm
      rwa [h3] at hadj
    rcases hc hu₀₁ with rfl | rfl
    · exact (hc hu₁₂).elim (fun h ↦ h01 h.symm) (fun h ↦ h02 h.symm)
    · exact (hc hu₂₀).elim (fun h ↦ h12 h.symm) (fun h ↦ h01 h)
  · let u₃ := p.getVert 3
    have hu₂₃ : H.Adj u₂ u₃ := p.adj_getVert_succ (by omega)
    have h03 : u₀ ≠ u₃ := by
      change p.getVert 0 ≠ p.getVert 3
      rw [h0len]
      exact (isCycle_getVert_ne_of_lt hp (i := 3) (j := p.length) (by omega) (by omega) le_rfl).symm
    have h13 : u₁ ≠ u₃ :=
      isCycle_getVert_ne_of_lt hp (i := 1) (j := 3) (by omega) (by omega) (by omega)
    rcases hc hu₀₁ with h0c | h1c <;> rcases hc hu₂₃ with h2c | h3c
    · exact h02 (h0c.trans h2c.symm)
    · exact h03 (h0c.trans h3c.symm)
    · exact h12 (h1c.trans h2c.symm)
    · exact h13 (h1c.trans h3c.symm)

private lemma not_isAcyclic_induce_of_one_lt_encard_two_parts {n : ℕ} {S : Set (Fin 3 × Fin n)}
    {p q : Fin 3} (hpq : p ≠ q)
    (hp : 1 < (S ∩ ({p} ×ˢ Set.univ)).encard)
    (hq : 1 < (S ∩ ({q} ×ˢ Set.univ)).encard) :
    ¬ ((completeEquipartiteGraph 3 n).induce S).IsAcyclic := by
  intro hacyc
  obtain ⟨u₁, u₂, hu₁, hu₂, hu_ne⟩ := Set.one_lt_encard_iff.mp hp
  obtain ⟨w₁, w₂, hw₁, hw₂, hw_ne⟩ := Set.one_lt_encard_iff.mp hq
  obtain ⟨hu₁S, hu₁p, -⟩ := hu₁
  obtain ⟨hu₂S, hu₂p, -⟩ := hu₂
  obtain ⟨hw₁S, hw₁q, -⟩ := hw₁
  obtain ⟨hw₂S, hw₂q, -⟩ := hw₂
  rw [Set.mem_singleton_iff] at hu₁p hu₂p hw₁q hw₂q
  let g : Fin 4 → S := ![⟨u₁, hu₁S⟩, ⟨w₁, hw₁S⟩, ⟨u₂, hu₂S⟩, ⟨w₂, hw₂S⟩]
  have hg_adj : ∀ {x y : Fin 4}, (cycleGraph 4).Adj x y →
      ((completeEquipartiteGraph 3 n).induce S).Adj (g x) (g y) := by
    intro x y hxy
    have h4 : (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0) ∨ (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 1) ∨
        (x = 2 ∧ y = 3) ∨ (x = 3 ∧ y = 2) ∨ (x = 3 ∧ y = 0) ∨ (x = 0 ∧ y = 3) := by
      revert x y hxy; decide
    rcases h4 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp [g, hu₁p, hu₂p, hw₁q, hw₂q, hpq, hpq.symm]
  have hg_inj : Function.Injective g := by
    intro x y hxy
    fin_cases x <;> fin_cases y <;> simp_all [g, Subtype.ext_iff]
  exact not_isAcyclic_cycleGraph_four (hacyc.comap ⟨g, fun h ↦ hg_adj h⟩ hg_inj)

private lemma not_isAcyclic_induce_of_three_parts_nonempty {n : ℕ} {S : Set (Fin 3 × Fin n)}
    (h0 : (S ∩ ({0} ×ˢ Set.univ)).encard ≠ 0)
    (h1 : (S ∩ ({1} ×ˢ Set.univ)).encard ≠ 0)
    (h2 : (S ∩ ({2} ×ˢ Set.univ)).encard ≠ 0) :
    ¬ ((completeEquipartiteGraph 3 n).induce S).IsAcyclic := by
  intro hacyc
  obtain ⟨v₀, hv₀S, hv₀p, -⟩ := Set.encard_ne_zero.mp h0
  obtain ⟨v₁, hv₁S, hv₁p, -⟩ := Set.encard_ne_zero.mp h1
  obtain ⟨v₂, hv₂S, hv₂p, -⟩ := Set.encard_ne_zero.mp h2
  rw [Set.mem_singleton_iff] at hv₀p hv₁p hv₂p
  let g : Fin 3 → S := ![⟨v₀, hv₀S⟩, ⟨v₁, hv₁S⟩, ⟨v₂, hv₂S⟩]
  have hg_adj : ∀ {x y : Fin 3}, (⊤ : SimpleGraph (Fin 3)).Adj x y →
      ((completeEquipartiteGraph 3 n).induce S).Adj (g x) (g y) := by
    intro x y hxy
    fin_cases x <;> fin_cases y <;> simp_all [g]
  have hg_inj : Function.Injective g := by
    intro x y hxy
    fin_cases x <;> fin_cases y <;> simp_all [g]
  exact not_isAcyclic_top_fin_three (hacyc.comap ⟨g, fun h ↦ hg_adj h⟩ hg_inj)

private lemma fin3_eq_of_ne {a p q r : Fin 3} (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hq : a ≠ q) (hr : a ≠ r) : a = p := by
  revert a p q r; decide

private lemma fin3_eq_or_eq_of_ne {a p q r : Fin 3} (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hr : a ≠ r) : a = p ∨ a = q := by
  revert a p q r; decide

private lemma isAcyclic_induce_of_part_empty_of_part_le_one {n : ℕ} {S : Set (Fin 3 × Fin n)}
    {p q r : Fin 3} (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hr : (S ∩ ({r} ×ˢ Set.univ)).encard = 0)
    (hq : (S ∩ ({q} ×ˢ Set.univ)).encard ≤ 1) :
    ((completeEquipartiteGraph 3 n).induce S).IsAcyclic := by
  have hr_empty : S ∩ ({r} ×ˢ Set.univ) = ∅ := Set.encard_eq_zero.mp hr
  have hno_r : ∀ v ∈ S, v.1 ≠ r := fun v hvS hvr ↦ by
    have hmem : v ∈ S ∩ ({r} ×ˢ Set.univ) := ⟨hvS, hvr, trivial⟩
    rw [hr_empty] at hmem
    exact hmem
  by_cases hq0 : (S ∩ ({q} ×ˢ Set.univ)).encard = 0
  · have hq_empty : S ∩ ({q} ×ˢ Set.univ) = ∅ := Set.encard_eq_zero.mp hq0
    have hbot : (completeEquipartiteGraph 3 n).induce S = ⊥ := by
      ext ⟨u, huS⟩ ⟨v, hvS⟩
      simp only [induce_adj, completeEquipartiteGraph_adj, bot_adj, iff_false]
      have hu_p : u.1 = p :=
        fin3_eq_of_ne hpq hpr hqr (fun huq ↦ by
          have hmem : u ∈ S ∩ ({q} ×ˢ Set.univ) := ⟨huS, huq, trivial⟩
          rw [hq_empty] at hmem; exact hmem) (hno_r u huS)
      have hv_p : v.1 = p :=
        fin3_eq_of_ne hpq hpr hqr (fun hvq ↦ by
          have hmem : v ∈ S ∩ ({q} ×ˢ Set.univ) := ⟨hvS, hvq, trivial⟩
          rw [hq_empty] at hmem; exact hmem) (hno_r v hvS)
      rw [hu_p, hv_p]; exact not_not.mpr rfl
    rw [hbot]
    exact isAcyclic_bot
  · obtain ⟨c₀, hc₀S, hc₀q, -⟩ := Set.encard_ne_zero.mp hq0
    rw [Set.mem_singleton_iff] at hc₀q
    have hsub : Set.Subsingleton (S ∩ ({q} ×ˢ Set.univ)) :=
      Set.encard_le_one_iff_subsingleton.mp hq
    refine isAcyclic_of_exists_vertex_cover_one ⟨⟨c₀, hc₀S⟩, fun ⟨u, huS⟩ ⟨v, hvS⟩ huv ↦ ?_⟩
    rw [induce_adj, completeEquipartiteGraph_adj] at huv
    have hup := fin3_eq_or_eq_of_ne hpq hpr hqr (hno_r u huS)
    have hvp := fin3_eq_or_eq_of_ne hpq hpr hqr (hno_r v hvS)
    rcases hup with hu_p | hu_q
    · rcases hvp with hv_p | hv_q
      · exact absurd (hu_p.trans hv_p.symm) huv
      · right; exact Subtype.ext (hsub ⟨hvS, hv_q, trivial⟩ ⟨hc₀S, hc₀q, trivial⟩)
    · left; exact Subtype.ext (hsub ⟨huS, hu_q, trivial⟩ ⟨hc₀S, hc₀q, trivial⟩)

/-- Structural acyclicity criterion for induced subgraphs of `completeEquipartiteGraph 3 n`:
`(completeEquipartiteGraph 3 n).induce S` is acyclic if and only if at least one of the three
partite intersections `S ∩ ({p} ×ˢ Set.univ)` (`p = 0, 1, 2`) is empty and at least two have
extended cardinality at most `1` (equivalently, among the other two, at least one has size `≤ 1`,
embedding into a star `K_{1, m}`). -/
theorem isAcyclic_induce_completeEquipartiteGraph_three_iff (n : ℕ) (S : Set (Fin 3 × Fin n)) :
    ((completeEquipartiteGraph 3 n).induce S).IsAcyclic ↔
      ((S ∩ ({0} ×ˢ Set.univ)).encard = 0 ∨
          (S ∩ ({1} ×ˢ Set.univ)).encard = 0 ∨
          (S ∩ ({2} ×ˢ Set.univ)).encard = 0) ∧
        (((S ∩ ({0} ×ˢ Set.univ)).encard ≤ 1 ∧ (S ∩ ({1} ×ˢ Set.univ)).encard ≤ 1) ∨
          ((S ∩ ({0} ×ˢ Set.univ)).encard ≤ 1 ∧ (S ∩ ({2} ×ˢ Set.univ)).encard ≤ 1) ∨
          ((S ∩ ({1} ×ˢ Set.univ)).encard ≤ 1 ∧ (S ∩ ({2} ×ˢ Set.univ)).encard ≤ 1)) := by
  constructor
  · intro hacyc
    refine ⟨?_, ?_⟩
    · by_contra! h
      exact not_isAcyclic_induce_of_three_parts_nonempty h.1 h.2.1 h.2.2 hacyc
    · by_contra! h
      rcases h with ⟨h01, h02, h12⟩
      by_cases h0 : 1 < (S ∩ ({0} ×ˢ Set.univ)).encard
      · by_cases h1 : 1 < (S ∩ ({1} ×ˢ Set.univ)).encard
        · exact not_isAcyclic_induce_of_one_lt_encard_two_parts (by decide : (0 : Fin 3) ≠ 1)
            h0 h1 hacyc
        · have h2 : 1 < (S ∩ ({2} ×ˢ Set.univ)).encard := h12 (not_lt.mp h1)
          exact not_isAcyclic_induce_of_one_lt_encard_two_parts (by decide : (0 : Fin 3) ≠ 2)
            h0 h2 hacyc
      · have h1 : 1 < (S ∩ ({1} ×ˢ Set.univ)).encard := h01 (not_lt.mp h0)
        have h2 : 1 < (S ∩ ({2} ×ˢ Set.univ)).encard := h02 (not_lt.mp h0)
        exact not_isAcyclic_induce_of_one_lt_encard_two_parts (by decide : (1 : Fin 3) ≠ 2)
          h1 h2 hacyc
  · rintro ⟨hzero, hle1⟩
    rcases hzero with h0 | h1 | h2
    · rcases hle1 with ⟨_, h1⟩ | ⟨_, h2⟩ | ⟨h1, _⟩
      · exact isAcyclic_induce_of_part_empty_of_part_le_one (p := 2) (q := 1) (r := 0)
          (by decide) (by decide) (by decide) h0 h1
      · exact isAcyclic_induce_of_part_empty_of_part_le_one (p := 1) (q := 2) (r := 0)
          (by decide) (by decide) (by decide) h0 h2
      · exact isAcyclic_induce_of_part_empty_of_part_le_one (p := 2) (q := 1) (r := 0)
          (by decide) (by decide) (by decide) h0 h1
    · rcases hle1 with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, h2⟩
      · exact isAcyclic_induce_of_part_empty_of_part_le_one (p := 2) (q := 0) (r := 1)
          (by decide) (by decide) (by decide) h1 h0
      · exact isAcyclic_induce_of_part_empty_of_part_le_one (p := 2) (q := 0) (r := 1)
          (by decide) (by decide) (by decide) h1 h0
      · exact isAcyclic_induce_of_part_empty_of_part_le_one (p := 0) (q := 2) (r := 1)
          (by decide) (by decide) (by decide) h1 h2
    · rcases hle1 with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h1, _⟩
      · exact isAcyclic_induce_of_part_empty_of_part_le_one (p := 1) (q := 0) (r := 2)
          (by decide) (by decide) (by decide) h2 h0
      · exact isAcyclic_induce_of_part_empty_of_part_le_one (p := 1) (q := 0) (r := 2)
          (by decide) (by decide) (by decide) h2 h0
      · exact isAcyclic_induce_of_part_empty_of_part_le_one (p := 0) (q := 1) (r := 2)
          (by decide) (by decide) (by decide) h2 h1

end AcyclicityCriterion

/-! ### 3. General Characterization and Repaired Theorem 2.2 -/

section EquitableTreeColoringTripartite

/-- General characterization of equitable `(q, ∞)`-tree-colorings of `completeEquipartiteGraph 3 n`
valid for all `n` and `q` without requiring `3 ≤ 3 * n / q`. -/
theorem isEquitableTreeColoring_completeEquipartiteGraph_three_iff_general {n q : ℕ}
    {c : Fin 3 × Fin n → Fin q} :
    IsEquitableTreeColoring (completeEquipartiteGraph 3 n) ⊤ c ↔
      (∀ i : Fin q, #{v | c v = i} = 3 * n / q ∨ #{v | c v = i} = 3 * n / q + 1) ∧
        ∀ i : Fin q,
          (triPartCard c 0 i = 0 ∨ triPartCard c 1 i = 0 ∨ triPartCard c 2 i = 0) ∧
            ((triPartCard c 0 i ≤ 1 ∧ triPartCard c 1 i ≤ 1) ∨
              (triPartCard c 0 i ≤ 1 ∧ triPartCard c 2 i ≤ 1) ∨
              (triPartCard c 1 i ≤ 1 ∧ triPartCard c 2 i ≤ 1)) := by
  rw [isEquitableTreeColoring_iff, isTreeColoring_iff]
  constructor
  · rintro ⟨heq, htree⟩
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
    · have hcard := card_filter_eq_or_eq_add_one_of_isEquitableColoring heq i
      simpa only [Fintype.card_prod, Fintype.card_fin] using hcard
    · have hacyc := (isAcyclic_induce_completeEquipartiteGraph_three_iff n
        {v : Fin 3 × Fin n | c v = i}).mp (htree i).1
      simpa only [encard_inter_part_eq_triPartCard, Nat.cast_eq_zero, Nat.cast_le,
        ← ENat.natCast_one] using hacyc
  · rintro ⟨hsize, hacyc⟩
    refine ⟨isEquitableColoring_iff_card_filter.mpr fun i j ↦ ?_, fun i ↦ ⟨?_, fun _ ↦ le_top⟩⟩
    · rcases hsize i with hi | hi <;> rcases hsize j with hj | hj <;> omega
    · refine (isAcyclic_induce_completeEquipartiteGraph_three_iff n
        {v : Fin 3 × Fin n | c v = i}).mpr ?_
      simpa only [encard_inter_part_eq_triPartCard, Nat.cast_eq_zero, Nat.cast_le,
        ← ENat.natCast_one] using hacyc i

private def triTriple (a : ℕ) (j : Fin 18) : ℕ × ℕ × ℕ :=
  match j.val with
  | 0  => (a + 1, 0, 0)
  | 1  => (a, 1, 0)
  | 2  => (a, 0, 1)
  | 3  => (a, 0, 0)
  | 4  => (a - 1, 1, 0)
  | 5  => (a - 1, 0, 1)
  | 6  => (0, a + 1, 0)
  | 7  => (1, a, 0)
  | 8  => (0, a, 1)
  | 9  => (0, a, 0)
  | 10 => (1, a - 1, 0)
  | 11 => (0, a - 1, 1)
  | 12 => (0, 0, a + 1)
  | 13 => (1, 0, a)
  | 14 => (0, 1, a)
  | 15 => (0, 0, a)
  | 16 => (1, 0, a - 1)
  | _  => (0, 1, a - 1)

private def triFamily {n q : ℕ} (c : Fin 3 × Fin n → Fin q) (j : Fin 18) : Finset (Fin q) :=
  match j.val with
  | 0  => triClassX1 c
  | 1  => triClassX1' c
  | 2  => triClassX1'' c
  | 3  => triClassX2 c
  | 4  => triClassX2' c
  | 5  => triClassX2'' c
  | 6  => triClassY1 c
  | 7  => triClassY1' c
  | 8  => triClassY1'' c
  | 9  => triClassY2 c
  | 10 => triClassY2' c
  | 11 => triClassY2'' c
  | 12 => triClassZ1 c
  | 13 => triClassZ1' c
  | 14 => triClassZ1'' c
  | 15 => triClassZ2 c
  | 16 => triClassZ2' c
  | _  => triClassZ2'' c

private def triTripleCoord (p : Fin 3) (t : ℕ × ℕ × ℕ) : ℕ :=
  match p with
  | 0 => t.1
  | 1 => t.2.1
  | 2 => t.2.2

private lemma mem_triFamily_iff {n q : ℕ} {c : Fin 3 × Fin n → Fin q} {i : Fin q} {j : Fin 18} :
    i ∈ triFamily c j ↔
      triPartCard c 0 i = (triTriple (3 * n / q) j).1 ∧
        triPartCard c 1 i = (triTriple (3 * n / q) j).2.1 ∧
        triPartCard c 2 i = (triTriple (3 * n / q) j).2.2 := by
  fin_cases j <;> simp [triFamily, triTriple]

private def triIdx (a : ℕ) (t : ℕ × ℕ × ℕ) : Fin 18 :=
  if 2 ≤ t.1 then
    if t.1 = a + 1 then 0
    else if t.1 = a then (if t.2.1 = 1 then 1 else if t.2.2 = 1 then 2 else 3)
    else if t.2.1 = 1 then 4 else 5
  else if 2 ≤ t.2.1 then
    if t.2.1 = a + 1 then 6
    else if t.2.1 = a then (if t.1 = 1 then 7 else if t.2.2 = 1 then 8 else 9)
    else if t.1 = 1 then 10 else 11
  else
    if t.2.2 = a + 1 then 12
    else if t.2.2 = a then (if t.1 = 1 then 13 else if t.2.1 = 1 then 14 else 15)
    else if t.1 = 1 then 16 else 17

private lemma triIdx_triTriple {a : ℕ} (ha : 3 ≤ a) (j : Fin 18) :
    triIdx a (triTriple a j) = j := by
  fin_cases j <;> simp only [triIdx, triTriple, Fin.reduceFinMk, Fin.isValue] <;>
    split_ifs <;> first | rfl | (exfalso; omega)

private lemma triTriple_injective {a : ℕ} (ha : 3 ≤ a) : Function.Injective (triTriple a) := by
  intro j₁ j₂ heq
  have h1 := triIdx_triTriple ha j₁
  have h2 := triIdx_triTriple ha j₂
  rw [← h1, heq, h2]

private lemma triFamily_pairwiseDisjoint {n q : ℕ} (ha : 3 ≤ 3 * n / q)
    (c : Fin 3 × Fin n → Fin q) :
    (Set.univ : Set (Fin 18)).PairwiseDisjoint (triFamily c) := by
  intro j₁ _ j₂ _ hne
  dsimp [Function.onFun]
  rw [Finset.disjoint_left]
  intro i hi₁ hi₂
  rw [mem_triFamily_iff] at hi₁ hi₂
  have heq : triTriple (3 * n / q) j₁ = triTriple (3 * n / q) j₂ :=
    Prod.ext (hi₁.1.symm.trans hi₂.1)
      (Prod.ext (hi₁.2.1.symm.trans hi₂.2.1) (hi₁.2.2.symm.trans hi₂.2.2))
  exact hne (triTriple_injective ha heq)

private lemma sum_fin18 (f : Fin 18 → ℕ) :
    (∑ j : Fin 18, f j) =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 + f 12 +
        f 13 + f 14 + f 15 + f 16 + f 17 := by
  have hfr : List.finRange 18 =
      [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17] := by decide
  rw [Fin.sum_univ_def, hfr]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  ring

private lemma sum_triFamily_eq_lhs {n q : ℕ} (c : Fin 3 × Fin n → Fin q) (p : Fin 3) :
    ∑ j : Fin 18, triTripleCoord p (triTriple (3 * n / q) j) * #(triFamily c j) =
      match p with
      | 0 => (3 * n / q + 1) * #(triClassX1 c) + (3 * n / q) * #(triClassX2 c) +
          (3 * n / q) * #(triClassX1' c) + (3 * n / q) * #(triClassX1'' c) +
          (3 * n / q - 1) * #(triClassX2' c) + (3 * n / q - 1) * #(triClassX2'' c) +
          #(triClassY1' c) + #(triClassY2' c) + #(triClassZ1' c) + #(triClassZ2' c)
      | 1 => (3 * n / q + 1) * #(triClassY1 c) + (3 * n / q) * #(triClassY2 c) +
          (3 * n / q) * #(triClassY1' c) + (3 * n / q) * #(triClassY1'' c) +
          (3 * n / q - 1) * #(triClassY2' c) + (3 * n / q - 1) * #(triClassY2'' c) +
          #(triClassX1' c) + #(triClassX2' c) + #(triClassZ1'' c) + #(triClassZ2'' c)
      | 2 => (3 * n / q + 1) * #(triClassZ1 c) + (3 * n / q) * #(triClassZ2 c) +
          (3 * n / q) * #(triClassZ1' c) + (3 * n / q) * #(triClassZ1'' c) +
          (3 * n / q - 1) * #(triClassZ2' c) + (3 * n / q - 1) * #(triClassZ2'' c) +
          #(triClassX1'' c) + #(triClassX2'' c) + #(triClassY1'' c) + #(triClassY2'' c) := by
  rw [sum_fin18]
  set a := 3 * n / q
  fin_cases p
  · change (a + 1) * #(triClassX1 c) + a * #(triClassX1' c) + a * #(triClassX1'' c) +
        a * #(triClassX2 c) + (a - 1) * #(triClassX2' c) + (a - 1) * #(triClassX2'' c) +
        0 * #(triClassY1 c) + 1 * #(triClassY1' c) + 0 * #(triClassY1'' c) +
        0 * #(triClassY2 c) + 1 * #(triClassY2' c) + 0 * #(triClassY2'' c) +
        0 * #(triClassZ1 c) + 1 * #(triClassZ1' c) + 0 * #(triClassZ1'' c) +
        0 * #(triClassZ2 c) + 1 * #(triClassZ2' c) + 0 * #(triClassZ2'' c) = _
    dsimp only; ring
  · change 0 * #(triClassX1 c) + 1 * #(triClassX1' c) + 0 * #(triClassX1'' c) +
        0 * #(triClassX2 c) + 1 * #(triClassX2' c) + 0 * #(triClassX2'' c) +
        (a + 1) * #(triClassY1 c) + a * #(triClassY1' c) + a * #(triClassY1'' c) +
        a * #(triClassY2 c) + (a - 1) * #(triClassY2' c) + (a - 1) * #(triClassY2'' c) +
        0 * #(triClassZ1 c) + 0 * #(triClassZ1' c) + 1 * #(triClassZ1'' c) +
        0 * #(triClassZ2 c) + 0 * #(triClassZ2' c) + 1 * #(triClassZ2'' c) = _
    dsimp only; ring
  · change 0 * #(triClassX1 c) + 0 * #(triClassX1' c) + 1 * #(triClassX1'' c) +
        0 * #(triClassX2 c) + 0 * #(triClassX2' c) + 1 * #(triClassX2'' c) +
        0 * #(triClassY1 c) + 0 * #(triClassY1' c) + 1 * #(triClassY1'' c) +
        0 * #(triClassY2 c) + 0 * #(triClassY2' c) + 1 * #(triClassY2'' c) +
        (a + 1) * #(triClassZ1 c) + a * #(triClassZ1' c) + a * #(triClassZ1'' c) +
        a * #(triClassZ2 c) + (a - 1) * #(triClassZ2' c) + (a - 1) * #(triClassZ2'' c) = _
    dsimp only; ring

private lemma sum_biUnion_triFamily_triPartCard {n q : ℕ} (ha : 3 ≤ 3 * n / q)
    (c : Fin 3 × Fin n → Fin q) (p : Fin 3) :
    ∑ i ∈ (Finset.univ : Finset (Fin 18)).biUnion (triFamily c), triPartCard c p i =
      ∑ j : Fin 18, triTripleCoord p (triTriple (3 * n / q) j) * #(triFamily c j) := by
  rw [Finset.sum_biUnion (fun j₁ _ j₂ _ hne ↦
    triFamily_pairwiseDisjoint ha c (Set.mem_univ j₁) (Set.mem_univ j₂) hne)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hconst : ∀ i ∈ triFamily c j,
      triPartCard c p i = triTripleCoord p (triTriple (3 * n / q) j) := by
    intro i hi
    rw [mem_triFamily_iff] at hi
    fin_cases p <;> simp [triTripleCoord, hi]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, mul_comm]

private lemma mem_biUnion_triFamily_iff {n q : ℕ} (ha : 3 ≤ 3 * n / q)
    {c : Fin 3 × Fin n → Fin q} {i : Fin q} :
    i ∈ (Finset.univ : Finset (Fin 18)).biUnion (triFamily c) ↔
      (#{v | c v = i} = 3 * n / q ∨ #{v | c v = i} = 3 * n / q + 1) ∧
        (triPartCard c 0 i = 0 ∨ triPartCard c 1 i = 0 ∨ triPartCard c 2 i = 0) ∧
          ((triPartCard c 0 i ≤ 1 ∧ triPartCard c 1 i ≤ 1) ∨
            (triPartCard c 0 i ≤ 1 ∧ triPartCard c 2 i ≤ 1) ∨
            (triPartCard c 1 i ≤ 1 ∧ triPartCard c 2 i ≤ 1)) := by
  rw [← triPartCard_zero_add_one_add_two]
  set x := triPartCard c 0 i
  set y := triPartCard c 1 i
  set z := triPartCard c 2 i
  set a := 3 * n / q
  constructor
  · intro hi
    obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hi
    rw [mem_triFamily_iff] at hj
    fin_cases j <;> simp only [triTriple] at hj <;> omega
  · rintro ⟨hsum, hzero, hle1⟩
    rw [Finset.mem_biUnion]
    have hx_case : (y = 0 ∧ z = 0) ∨ (y = 1 ∧ z = 0) ∨ (y = 0 ∧ z = 1) →
        ∃ j ∈ (Finset.univ : Finset (Fin 18)), i ∈ triFamily c j := by
      rintro (⟨hy, hz⟩ | ⟨hy, hz⟩ | ⟨hy, hz⟩)
      · rcases hsum with hs | hs
        · exact ⟨3, Finset.mem_univ _, mem_triClassX2.mpr ⟨by omega, hy, hz⟩⟩
        · exact ⟨0, Finset.mem_univ _, mem_triClassX1.mpr ⟨by omega, hy, hz⟩⟩
      · rcases hsum with hs | hs
        · exact ⟨4, Finset.mem_univ _, mem_triClassX2'.mpr ⟨by omega, hy, hz⟩⟩
        · exact ⟨1, Finset.mem_univ _, mem_triClassX1'.mpr ⟨by omega, hy, hz⟩⟩
      · rcases hsum with hs | hs
        · exact ⟨5, Finset.mem_univ _, mem_triClassX2''.mpr ⟨by omega, hy, hz⟩⟩
        · exact ⟨2, Finset.mem_univ _, mem_triClassX1''.mpr ⟨by omega, hy, hz⟩⟩
    have hy_case : (x = 0 ∧ z = 0) ∨ (x = 1 ∧ z = 0) ∨ (x = 0 ∧ z = 1) →
        ∃ j ∈ (Finset.univ : Finset (Fin 18)), i ∈ triFamily c j := by
      rintro (⟨hx, hz⟩ | ⟨hx, hz⟩ | ⟨hx, hz⟩)
      · rcases hsum with hs | hs
        · exact ⟨9, Finset.mem_univ _, mem_triClassY2.mpr ⟨hx, by omega, hz⟩⟩
        · exact ⟨6, Finset.mem_univ _, mem_triClassY1.mpr ⟨hx, by omega, hz⟩⟩
      · rcases hsum with hs | hs
        · exact ⟨10, Finset.mem_univ _, mem_triClassY2'.mpr ⟨hx, by omega, hz⟩⟩
        · exact ⟨7, Finset.mem_univ _, mem_triClassY1'.mpr ⟨hx, by omega, hz⟩⟩
      · rcases hsum with hs | hs
        · exact ⟨11, Finset.mem_univ _, mem_triClassY2''.mpr ⟨hx, by omega, hz⟩⟩
        · exact ⟨8, Finset.mem_univ _, mem_triClassY1''.mpr ⟨hx, by omega, hz⟩⟩
    have hz_case : (x = 0 ∧ y = 0) ∨ (x = 1 ∧ y = 0) ∨ (x = 0 ∧ y = 1) →
        ∃ j ∈ (Finset.univ : Finset (Fin 18)), i ∈ triFamily c j := by
      rintro (⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩)
      · rcases hsum with hs | hs
        · exact ⟨15, Finset.mem_univ _, mem_triClassZ2.mpr ⟨hx, hy, by omega⟩⟩
        · exact ⟨12, Finset.mem_univ _, mem_triClassZ1.mpr ⟨hx, hy, by omega⟩⟩
      · rcases hsum with hs | hs
        · exact ⟨16, Finset.mem_univ _, mem_triClassZ2'.mpr ⟨hx, hy, by omega⟩⟩
        · exact ⟨13, Finset.mem_univ _, mem_triClassZ1'.mpr ⟨hx, hy, by omega⟩⟩
      · rcases hsum with hs | hs
        · exact ⟨17, Finset.mem_univ _, mem_triClassZ2''.mpr ⟨hx, hy, by omega⟩⟩
        · exact ⟨14, Finset.mem_univ _, mem_triClassZ1''.mpr ⟨hx, hy, by omega⟩⟩
    rcases hle1 with ⟨hx1, hy1⟩ | ⟨hx1, hz1⟩ | ⟨hy1, hz1⟩
    · exact hz_case (by omega)
    · exact hy_case (by omega)
    · exact hx_case (by omega)

/-- Repaired characterization of equitable `(q, ∞)`-tree-colorings of `completeEquipartiteGraph 3 n`
via the $18$ color-class families and balance equations `(1)`–`(3)`, assuming `3 ≤ 3 * n / q`
and nonempty color classes (`∀ i : Fin q, ∃ v, c v = i`). -/
theorem isEquitableTreeColoring_completeEquipartiteGraph_three_iff {n q : ℕ}
    (ha : 3 ≤ 3 * n / q) {c : Fin 3 × Fin n → Fin q}
    (hne : ∀ i : Fin q, ∃ v, c v = i) :
    IsEquitableTreeColoring (completeEquipartiteGraph 3 n) ⊤ c ↔
      TripartiteEq1 c ∧ TripartiteEq2 c ∧ TripartiteEq3 c := by
  let U := (Finset.univ : Finset (Fin 18)).biUnion (triFamily c)
  have hsum0 := sum_biUnion_triFamily_triPartCard ha c 0
  have hsum1 := sum_biUnion_triFamily_triPartCard ha c 1
  have hsum2 := sum_biUnion_triFamily_triPartCard ha c 2
  rw [sum_triFamily_eq_lhs] at hsum0 hsum1 hsum2
  dsimp only at hsum0 hsum1 hsum2
  change ∑ i ∈ U, triPartCard c 0 i = _ at hsum0
  change ∑ i ∈ U, triPartCard c 1 i = _ at hsum1
  change ∑ i ∈ U, triPartCard c 2 i = _ at hsum2
  rw [isEquitableTreeColoring_completeEquipartiteGraph_three_iff_general]
  have hU_iff : (∀ i : Fin q, i ∈ U) ↔
      (∀ i : Fin q, #{v | c v = i} = 3 * n / q ∨ #{v | c v = i} = 3 * n / q + 1) ∧
        ∀ i : Fin q,
          (triPartCard c 0 i = 0 ∨ triPartCard c 1 i = 0 ∨ triPartCard c 2 i = 0) ∧
            ((triPartCard c 0 i ≤ 1 ∧ triPartCard c 1 i ≤ 1) ∨
              (triPartCard c 0 i ≤ 1 ∧ triPartCard c 2 i ≤ 1) ∨
              (triPartCard c 1 i ≤ 1 ∧ triPartCard c 2 i ≤ 1)) := by
    simp only [U, mem_biUnion_triFamily_iff ha, forall_and]
  rw [← hU_iff]
  constructor
  · intro hU
    have hU_univ : U = Finset.univ := Finset.eq_univ_iff_forall.mpr hU
    refine ⟨?_, ?_, ?_⟩
    · change _ = n; rw [← hsum0, hU_univ]; exact sum_triPartCard_eq c 0
    · change _ = n; rw [← hsum1, hU_univ]; exact sum_triPartCard_eq c 1
    · change _ = n; rw [← hsum2, hU_univ]; exact sum_triPartCard_eq c 2
  · rintro ⟨heq1, heq2, heq3⟩
    have hsum_U : ∑ i ∈ U, #{v : Fin 3 × Fin n | c v = i} = 3 * n := by
      have hsplit : ∑ i ∈ U, #{v : Fin 3 × Fin n | c v = i} =
          ∑ i ∈ U, triPartCard c 0 i + ∑ i ∈ U, triPartCard c 1 i +
            ∑ i ∈ U, triPartCard c 2 i := by
        simp_rw [← triPartCard_zero_add_one_add_two, Finset.sum_add_distrib]
      rw [hsplit, hsum0, hsum1, hsum2]
      change _ + _ + _ = 3 * n
      have h1 : _ = n := heq1
      have h2 : _ = n := heq2
      have h3 : _ = n := heq3
      omega
    have hsum_all : ∑ i : Fin q, #{v : Fin 3 × Fin n | c v = i} = 3 * n := by
      rw [← Finset.card_eq_sum_card_fiberwise (f := c) (t := Finset.univ)
        (fun _ _ ↦ Finset.mem_univ _), Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
      simp
    have hcompl : ∑ i ∈ Finset.univ \ U, #{v : Fin 3 × Fin n | c v = i} = 0 := by
      have hadd := Finset.sum_sdiff (s₁ := U) (s₂ := Finset.univ) (Finset.subset_univ U)
        (f := fun i : Fin q ↦ #{v : Fin 3 × Fin n | c v = i})
      rw [hsum_U, hsum_all] at hadd
      omega
    rw [Finset.sum_eq_zero_iff] at hcompl
    intro i
    by_contra hiU
    have hi_mem : i ∈ Finset.univ \ U := Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hiU⟩
    have hcard0 := hcompl i hi_mem
    obtain ⟨v, hv⟩ := hne i
    have hpos : 0 < #{v : Fin 3 × Fin n | c v = i} :=
      Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩⟩
    omega

end EquitableTreeColoringTripartite

/-! ### 4. Complete Multipartite Transfer, Witnesses, and Sharpness Counterexamples -/

section WitnessesAndCounterexamples

/-- Transfer of equitable `(q, k)`-tree-colorability between `completeEquipartiteGraph 3 n`
and `completeMultipartiteGraph (Function.const (Fin 3) (Fin n))` via
`SimpleGraph.completeEquipartiteGraph.completeMultipartiteGraph`. -/
theorem equitablyTreeColorable_completeEquipartiteGraph_three_iff_completeMultipartiteGraph
    {n q : ℕ} {k : ℕ∞} :
    EquitablyTreeColorable (completeEquipartiteGraph 3 n) q k ↔
      EquitablyTreeColorable
        (completeMultipartiteGraph (Function.const (Fin 3) (Fin n))) q k :=
  iso_equitablyTreeColorable_iff
    (completeEquipartiteGraph.completeMultipartiteGraph (r := 3) (t := n))

/-- Concrete non-vacuity witness for `n = 3, q = 3` (`a = 3`): an explicit coloring
`c : Fin 3 × Fin 3 → Fin 3` with nonempty color classes satisfying all three balance equations
and hence giving an equitable `(3, ∞)`-tree-coloring of `completeEquipartiteGraph 3 3` (using
classes in `triClassX2'`, `triClassY2''`, and `triClassZ2'`, each inducing a `K_{1, 2}` tree). -/
theorem isEquitableTreeColoring_completeEquipartiteGraph_three_three_witness :
    ∃ c : Fin 3 × Fin 3 → Fin 3,
      (∀ i : Fin 3, ∃ v, c v = i) ∧
        (TripartiteEq1 c ∧ TripartiteEq2 c ∧ TripartiteEq3 c) ∧
          IsEquitableTreeColoring (completeEquipartiteGraph 3 3) ⊤ c := by
  let c : Fin 3 × Fin 3 → Fin 3 := fun v ↦
    if v.1 = 0 then (if v.2 = 2 then 2 else 0)
    else if v.1 = 1 then (if v.2 = 0 then 0 else 1)
    else (if v.2 = 0 then 1 else 2)
  have hne : ∀ i : Fin 3, ∃ v, c v = i := by decide
  have heqs : TripartiteEq1 c ∧ TripartiteEq2 c ∧ TripartiteEq3 c := by
    dsimp only [TripartiteEq1, TripartiteEq2, TripartiteEq3]
    refine ⟨?_, ?_, ?_⟩ <;> decide
  exact ⟨c, hne, heqs,
    (isEquitableTreeColoring_completeEquipartiteGraph_three_iff (n := 3) (q := 3)
      (by decide) hne).mpr heqs⟩

/-- Counterexample showing necessity of the nonempty-color-class hypothesis: for `n = 4, q = 4`
(`a = 3`), coloring each partite set monochromatically with colors `0, 1, 2` and leaving color
`3` empty satisfies `TripartiteEq1 ∧ TripartiteEq2 ∧ TripartiteEq3`, yet is not an equitable
tree-coloring. -/
theorem exists_not_isEquitableTreeColoring_of_tripartiteEq_of_empty_class :
    ∃ c : Fin 3 × Fin 4 → Fin 4,
      (TripartiteEq1 c ∧ TripartiteEq2 c ∧ TripartiteEq3 c) ∧
        ¬ IsEquitableTreeColoring (completeEquipartiteGraph 3 4) ⊤ c := by
  let c : Fin 3 × Fin 4 → Fin 4 := fun v ↦ ⟨v.1.val, by omega⟩
  have heqs : TripartiteEq1 c ∧ TripartiteEq2 c ∧ TripartiteEq3 c := by
    dsimp only [TripartiteEq1, TripartiteEq2, TripartiteEq3]
    refine ⟨?_, ?_, ?_⟩ <;> decide
  refine ⟨c, heqs, ?_⟩
  rw [isEquitableTreeColoring_completeEquipartiteGraph_three_iff_general (n := 4) (q := 4)]
  rintro ⟨hsize, -⟩
  have h3 := hsize 3
  revert h3
  decide

/-- Counterexample showing necessity of `3 ≤ 3 * n / q` in the forward direction: for `n = 2,
q = 3` (`3 * n / q = 2`), there exists a surjective equitable `(3, ∞)`-tree-coloring of
`completeEquipartiteGraph 3 2` that violates `TripartiteEq1 ∧ TripartiteEq2 ∧ TripartiteEq3`
because `triClassX2'` and `triClassY2'` coincide at `a = 2`. -/
theorem exists_isEquitableTreeColoring_not_tripartiteEq_of_div_eq_two :
    ∃ c : Fin 3 × Fin 2 → Fin 3,
      (∀ i : Fin 3, ∃ v, c v = i) ∧
        IsEquitableTreeColoring (completeEquipartiteGraph 3 2) ⊤ c ∧
          ¬ (TripartiteEq1 c ∧ TripartiteEq2 c ∧ TripartiteEq3 c) := by
  let c : Fin 3 × Fin 2 → Fin 3 := fun v ↦
    if v.1 = 0 then (if v.2 = 0 then 0 else 1)
    else if v.1 = 1 then (if v.2 = 0 then 0 else 2)
    else (if v.2 = 0 then 1 else 2)
  refine ⟨c, by decide, ?_, ?_⟩
  · rw [isEquitableTreeColoring_completeEquipartiteGraph_three_iff_general (n := 2) (q := 3)]
    decide
  · rintro ⟨h1, -⟩
    dsimp only [TripartiteEq1] at h1
    revert h1
    decide

/-- Counterexample showing necessity of `3 ≤ 3 * n / q` in the backward direction: for `n = 4,
q = 5` (`3 * n / q = 2`), there exists a surjective coloring `c : Fin 3 × Fin 4 → Fin 5`
satisfying `TripartiteEq1 ∧ TripartiteEq2 ∧ TripartiteEq3`, yet `c` is not an equitable
`(5, ∞)`-tree-coloring because two color classes induce triangles. -/
theorem exists_tripartiteEq_not_isEquitableTreeColoring_of_div_eq_two :
    ∃ c : Fin 3 × Fin 4 → Fin 5,
      (∀ i : Fin 5, ∃ v, c v = i) ∧
        (TripartiteEq1 c ∧ TripartiteEq2 c ∧ TripartiteEq3 c) ∧
          ¬ IsEquitableTreeColoring (completeEquipartiteGraph 3 4) ⊤ c := by
  let c : Fin 3 × Fin 4 → Fin 5 := fun v ↦
    if v.2 = 2 then 3
    else if v.2 = 3 then 4
    else if v.1 = 0 then (if v.2 = 0 then 0 else 1)
    else if v.1 = 1 then (if v.2 = 0 then 0 else 2)
    else (if v.2 = 0 then 1 else 2)
  have heqs : TripartiteEq1 c ∧ TripartiteEq2 c ∧ TripartiteEq3 c := by
    dsimp only [TripartiteEq1, TripartiteEq2, TripartiteEq3]
    refine ⟨?_, ?_, ?_⟩ <;> decide
  refine ⟨c, by decide, heqs, ?_⟩
  rw [isEquitableTreeColoring_completeEquipartiteGraph_three_iff_general (n := 4) (q := 5)]
  rintro ⟨_, hacyc⟩
  have h3 := hacyc 3
  revert h3
  decide

end WitnessesAndCounterexamples

end Papers.arxiv_1506_00132
