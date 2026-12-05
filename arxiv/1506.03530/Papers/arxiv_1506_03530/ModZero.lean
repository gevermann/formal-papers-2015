module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiwei Guo, Haixing Zhao, and Yaping Mao,
   "On the equitable vertex arboricity of complete tripartite graphs", arXiv:1506.03530 (v1,
   2015-06-10), https://arxiv.org/abs/1506.03530v1. Original paper copyright (c) 2015 the authors,
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see Sections 5-6 of https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Combinatorics.SimpleGraph.VertexArboricity.CompleteEquipartite

import Papers.arxiv_1506_03530.Preliminary

/-!
# Strong Equitable Vertex $3$-Arboricity of $K_{4k, 4k, 4k}$ (`arXiv:1506.03530v1`)

This module formalizes Section 3.2 and the $n = 4k$ main theorem of Zhiwei Guo, Haixing Zhao, and
Yaping Mao, *On the equitable vertex arboricity of complete tripartite graphs*
(`arXiv:1506.03530v1`), determining the strong equitable vertex $3$-arboricity
$\mathrm{va}_3^\equiv(K_{4k, 4k, 4k})$ of `SimpleGraph.completeEquipartiteGraph 3 (4 * k)` across
the residue classes of $k$ modulo $5$:

1. **General $k \ge 5m$ upper bound and residue-class corollaries**:
   $\mathrm{va}_3^\equiv(K_{4k, 4k, 4k}) \le 3k - 3m$ for $5m \le k$ and $k \neq 0$, together with
   its specializations for $k \equiv 1, 2, 3, 4 \pmod{5}$.
2. **Exact evaluations for $k \equiv 1, 2, 3 \pmod{5}$ and sharp bounds for $k \equiv 4 \pmod{5}$**:
   matching lower obstructions and mixed size-$4$/size-$5$ downward threshold steps establishing
   $\mathrm{va}_3^\equiv(K_{4k, 4k, 4k}) = (12k + 3) / 5$ ($k \equiv 1$),
   $(12k + 6) / 5$ ($k \equiv 2$), and $(12k + 4) / 5$ ($k \equiv 3$), the universal upper bound
   $\mathrm{va}_3^\equiv(K_{4k, 4k, 4k}) \le (12k - 3) / 5$ ($k \equiv 4$), and the sharp $k = 4$
   equality $\mathrm{va}_3^\equiv(K_{16, 16, 16}) = 9$.
3. **Pure size-$5$/size-$6$ upper bounds for $k = 5m$**:
   $\mathrm{va}_3^\equiv(K_{4k, 4k, 4k}) \le 12m - 3$ ($m \ge 2$), $12m - 6$ ($m \ge 4$),
   $12m - 3q - 3$ ($m \ge 2q + 1$, $q \ge 2$), and $12m - 3q$ ($m \ge 2q$).

## Main declarations

* **General bound and residue corollaries**:
  `strongEquitableVertexArboricity_four_mul_le_of_five_mul_le`,
  `strongEquitableVertexArboricity_four_mul_le_cor_one`,
  `strongEquitableVertexArboricity_four_mul_le_cor_two`,
  `strongEquitableVertexArboricity_four_mul_le_cor_three`,
  `strongEquitableVertexArboricity_four_mul_le_cor_four`.
* **Residue-class lower and upper lemmas ($k \not\equiv 0 \pmod{5}$)**:
  `le_strongEquitableVertexArboricity_four_mul_of_mod_five_eq_one`,
  `le_strongEquitableVertexArboricity_four_mul_of_mod_five_eq_two`,
  `strongEquitableVertexArboricity_four_mul_le_of_mod_five_eq_three`,
  `le_strongEquitableVertexArboricity_four_mul_of_mod_five_eq_three`,
  `strongEquitableVertexArboricity_four_mul_le_of_mod_five_eq_four`,
  `le_strongEquitableVertexArboricity_four_mul_four`.
* **Multiples of $5$ ($k = 5m$)**:
  `strongEquitableVertexArboricity_four_mul_le_sub_three_of_eq_five_mul`,
  `strongEquitableVertexArboricity_four_mul_le_sub_six_of_eq_five_mul`,
  `strongEquitableVertexArboricity_four_mul_le_of_eq_five_mul_of_odd_bound`,
  `strongEquitableVertexArboricity_four_mul_le_of_eq_five_mul_of_even_bound`.
* **Main $K_{4k, 4k, 4k}$ theorem**:
  `strongEquitableVertexArboricity_four_mul_eq_of_mod_five_eq_one`,
  `strongEquitableVertexArboricity_four_mul_eq_of_mod_five_eq_two`,
  `strongEquitableVertexArboricity_four_mul_eq_of_mod_five_eq_three`,
  `strongEquitableVertexArboricity_four_mul_four_eq`,
  `strongEquitableVertexArboricity_four_mul_le_thm2_v_odd`,
  `strongEquitableVertexArboricity_four_mul_le_thm2_v_even`.

## Source correspondence

Corresponds to Section 1 (Theorem 2) and Section 3.2 (Proposition 2, Corollary 1, Lemmas 1–10) of
`main.tex` (`arXiv:1506.03530v1`):

* Proposition 2 (Section 3.2):
  `strongEquitableVertexArboricity_four_mul_le_of_five_mul_le`.
* Corollary 1 `(i)`–`(iv)` (Section 3.2):
  `strongEquitableVertexArboricity_four_mul_le_cor_one`,
  `strongEquitableVertexArboricity_four_mul_le_cor_two`,
  `strongEquitableVertexArboricity_four_mul_le_cor_three`,
  `strongEquitableVertexArboricity_four_mul_le_cor_four`.
* Lemmas 1–6 (Section 3.2):
  `le_strongEquitableVertexArboricity_four_mul_of_mod_five_eq_one`,
  `le_strongEquitableVertexArboricity_four_mul_of_mod_five_eq_two`,
  `strongEquitableVertexArboricity_four_mul_le_of_mod_five_eq_three`,
  `le_strongEquitableVertexArboricity_four_mul_of_mod_five_eq_three`,
  `strongEquitableVertexArboricity_four_mul_le_of_mod_five_eq_four`,
  `le_strongEquitableVertexArboricity_four_mul_four`.
* Lemmas 7–10 (Section 3.2):
  `strongEquitableVertexArboricity_four_mul_le_sub_three_of_eq_five_mul`,
  `strongEquitableVertexArboricity_four_mul_le_sub_six_of_eq_five_mul`,
  `strongEquitableVertexArboricity_four_mul_le_of_eq_five_mul_of_odd_bound`,
  `strongEquitableVertexArboricity_four_mul_le_of_eq_five_mul_of_even_bound`.
* Theorem 2 `(i)`–`(v)` (Section 1 & Section 3.2):
  `strongEquitableVertexArboricity_four_mul_eq_of_mod_five_eq_one`,
  `strongEquitableVertexArboricity_four_mul_eq_of_mod_five_eq_two`,
  `strongEquitableVertexArboricity_four_mul_eq_of_mod_five_eq_three`,
  `strongEquitableVertexArboricity_four_mul_four_eq`,
  `strongEquitableVertexArboricity_four_mul_le_thm2_v_odd`,
  `strongEquitableVertexArboricity_four_mul_le_thm2_v_even`.

## Formalization notes

* Lemma 6 and Theorem 2 `(iv)`: for $k = 5m + 4$ ($k \equiv 4 \pmod{5}$), the obstruction
  analysis at $t = 12m + 8$ solves $5 c_5 + 6 c_6 = 60m + 48$ and $c_5 + c_6 = 12m + 8$ to
  $c_5 = 12m$ and $c_6 = 8$ (for $m \ge 1$; when $m = 0$, every color class has size $6$). At the
  base case $m = 0$ ($k = 4$), $6 \nmid 16$ rules out an equitable $(8, 3)$-tree-coloring, so
  $\mathrm{va}_3^\equiv(K_{16, 16, 16}) = 9$ holds
  (`le_strongEquitableVertexArboricity_four_mul_four`,
  `strongEquitableVertexArboricity_four_mul_four_eq`). For every $m \ge 1$ ($k \ge 9$), however, the
  per-part decompositions $20m + 16 = 5(4m + 2) + 6 \cdot 1$ (twice) and
  $20m + 16 = 5(4m - 4) + 6 \cdot 6$ partition the three parts into $12m$ independent sets of size
  $5$ and $8$ independent sets of size $6$, yielding a proper equitable $(12m + 8)$-coloring; the
  $k \ge 9$ refutation and exact $k = 4$ characterization are formalized in
  `Papers.arxiv_1506_03530.Errata` (`Papers/arxiv_1506_03530/Errata.lean`).
* Proof of Theorem 2 (lines 730–731): the typographical subscript $\mathrm{va}_4^\equiv$ in the
  concluding summary sentences for $k \equiv 4 \pmod{5}$ and $k \equiv 0 \pmod{5}$ refers to
  $\mathrm{va}_3^\equiv$ as stated in Theorem 2, Lemma 5, Lemma 9, and Lemma 10.
* Proofs of Lemma 9 and Lemma 10 (lines 663, 720): the internal citations printed as Lemma 5 and
  Lemma 6 refer to Lemma 7 and Lemma 8 respectively.
-/

@[expose] public section

namespace Papers.arxiv_1506_03530

open SimpleGraph

/-! ### 1. General $k \ge 5m$ Upper Bound and Modulo-$5$ Corollaries -/

/-- If `5 * m ≤ k` and `k ≠ 0`, then the complete tripartite graph
`completeEquipartiteGraph 3 (4 * k)` ($K_{4k, 4k, 4k}$) satisfies
`(completeEquipartiteGraph 3 (4 * k)).strongEquitableVertexArboricity 3 ≤ 3 * k - 3 * m`. -/
theorem strongEquitableVertexArboricity_four_mul_le_of_five_mul_le {k m : ℕ}
    (hkm : 5 * m ≤ k) (hk : k ≠ 0) :
    (completeEquipartiteGraph 3 (4 * k)).strongEquitableVertexArboricity 3 ≤ 3 * k - 3 * m := by
  induction m with
  | zero =>
    exact (strongEquitableVertexArboricity_three_le_three_mul_div (4 * k) (by omega)).trans
      (by omega)
  | succ m ih =>
    refine (strongEquitableVertexArboricity_completeEquipartiteGraph_three_le_mul (h := k - m - 1)
      (by omega) ((ih (by omega)).trans (by omega)) ?_ ?_).trans (by omega)
    · exact equitablyTreeColorable_three_of_part_split 3 (t₀ := k - m) (t₁ := k - m - 1)
        (t₂ := k - m - 1) (s := 4) (by omega) (by omega) (by omega) (by omega)
        ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
    · exact equitablyTreeColorable_three_of_part_split 3 (t₀ := k - m) (t₁ := k - m)
        (t₂ := k - m - 1) (s := 4) (by omega) (by omega) (by omega) (by omega)
        ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩

/-- For every positive integer `k` with `k % 5 = 1`,
`(completeEquipartiteGraph 3 (4 * k)).strongEquitableVertexArboricity 3 ≤ (12 * k + 3) / 5`. -/
theorem strongEquitableVertexArboricity_four_mul_le_cor_one {k : ℕ} (hk : 0 < k)
    (hmod : k % 5 = 1) :
    (completeEquipartiteGraph 3 (4 * k)).strongEquitableVertexArboricity 3 ≤ (12 * k + 3) / 5 :=
  (strongEquitableVertexArboricity_four_mul_le_of_five_mul_le (Nat.mul_div_le k 5)
    hk.ne').trans_eq (by omega)

/-- For every positive integer `k` with `k % 5 = 2`,
`(completeEquipartiteGraph 3 (4 * k)).strongEquitableVertexArboricity 3 ≤ (12 * k + 6) / 5`. -/
theorem strongEquitableVertexArboricity_four_mul_le_cor_two {k : ℕ} (hk : 0 < k)
    (hmod : k % 5 = 2) :
    (completeEquipartiteGraph 3 (4 * k)).strongEquitableVertexArboricity 3 ≤ (12 * k + 6) / 5 :=
  (strongEquitableVertexArboricity_four_mul_le_of_five_mul_le (Nat.mul_div_le k 5)
    hk.ne').trans_eq (by omega)

/-- For every positive integer `k` with `k % 5 = 3`,
`(completeEquipartiteGraph 3 (4 * k)).strongEquitableVertexArboricity 3 ≤ (12 * k + 9) / 5`. -/
theorem strongEquitableVertexArboricity_four_mul_le_cor_three {k : ℕ} (hk : 0 < k)
    (hmod : k % 5 = 3) :
    (completeEquipartiteGraph 3 (4 * k)).strongEquitableVertexArboricity 3 ≤ (12 * k + 9) / 5 :=
  (strongEquitableVertexArboricity_four_mul_le_of_five_mul_le (Nat.mul_div_le k 5)
    hk.ne').trans_eq (by omega)

/-- For every positive integer `k` with `k % 5 = 4`,
`(completeEquipartiteGraph 3 (4 * k)).strongEquitableVertexArboricity 3 ≤ (12 * k + 12) / 5`. -/
theorem strongEquitableVertexArboricity_four_mul_le_cor_four {k : ℕ} (hk : 0 < k)
    (hmod : k % 5 = 4) :
    (completeEquipartiteGraph 3 (4 * k)).strongEquitableVertexArboricity 3 ≤ (12 * k + 12) / 5 :=
  (strongEquitableVertexArboricity_four_mul_le_of_five_mul_le (Nat.mul_div_le k 5)
    hk.ne').trans_eq (by omega)

/-! ### 2. Residue Classes $k \equiv 1, 2, 3, 4 \pmod{5}$ -/

private lemma not_equitablyTreeColorable_three_of_five_mul_add_le_two {n t r : ℕ}
    (ht : r < t) (h3n : 3 * n = 5 * t + r) (hr : r ≤ 2) (hmod5 : n % 5 ≠ 0) :
    ¬ (completeEquipartiteGraph 3 n).EquitablyTreeColorable t 3 := by
  intro hcol
  obtain ⟨a, b, hp, _, hb⟩ :=
    exists_part_counts_of_equitablyTreeColorable_three_of_five_mul_le (by omega) (by omega) hcol
  have hq : 3 * n / t = 5 := Nat.div_eq_of_lt_le (by omega) (by omega)
  have hrem : 3 * n % t = r := by
    have := Nat.div_add_mod (3 * n) t; rw [hq] at this; omega
  have h0 := hp 0; have h1 := hp 1; have h2 := hp 2
  clear hp
  rw [hq] at h0 h1 h2
  rw [hrem] at hb
  rcases (by omega : b 0 = 0 ∨ b 1 = 0 ∨ b 2 = 0) with h | h | h
  · rw [h] at h0; omega
  · rw [h] at h1; omega
  · rw [h] at h2; omega

/-- If `k % 5 = 1`, then
`(12 * k + 3) / 5 ≤ (completeEquipartiteGraph 3 (4 * k)).strongEquitableVertexArboricity 3`. -/
theorem le_strongEquitableVertexArboricity_four_mul_of_mod_five_eq_one {k : ℕ}
    (hmod : k % 5 = 1) :
    (12 * k + 3) / 5 ≤ (completeEquipartiteGraph 3 (4 * k)).strongEquitableVertexArboricity 3 := by
  refine (lt_strongEquitableVertexArboricity_of_not_equitablyTreeColorable
    (t := 12 * (k / 5) + 2) ?_).trans' (by omega)
  by_cases hk5 : k / 5 = 0
  · have hk1 : k = 1 := by omega
    rw [hk1]
    intro hcol
    obtain ⟨a, b, hp, _, _⟩ := exists_part_counts_of_equitablyTreeColorable_three_of_five_mul_le
      (by omega) (by omega) hcol
    have h0 := hp 0
    omega
  · exact not_equitablyTreeColorable_three_of_five_mul_add_le_two (r := 2)
      (by omega) (by omega) le_rfl (by omega)

/-- If `k % 5 = 2`, then
`(12 * k + 6) / 5 ≤ (completeEquipartiteGraph 3 (4 * k)).strongEquitableVertexArboricity 3`. -/
theorem le_strongEquitableVertexArboricity_four_mul_of_mod_five_eq_two {k : ℕ}
    (hmod : k % 5 = 2) :
    (12 * k + 6) / 5 ≤ (completeEquipartiteGraph 3 (4 * k)).strongEquitableVertexArboricity 3 := by
  refine (lt_strongEquitableVertexArboricity_of_not_equitablyTreeColorable
    (t := 12 * (k / 5) + 5) ?_).trans' (by omega)
  exact not_equitablyTreeColorable_three_of_single_four_class (by omega) (by omega) (by omega)

private lemma equitablyTreeColorable_three_four_mul_of_mod_five_eq_three {k : ℕ}
    (hmod : k % 5 = 3) :
    (completeEquipartiteGraph 3 (4 * k)).EquitablyTreeColorable (3 * (4 * (k / 5) + 2) + 2) 3 :=
  equitablyTreeColorable_three_of_four_and_five (c₄ := 4) (c₅ := 12 * (k / 5) + 4)
    (l₀ := 4 * (k / 5) + 2) (l₁ := 4 * (k / 5) + 1) (l₂ := 4 * (k / 5) + 1)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

/-- If `k % 5 = 3`, then
`(completeEquipartiteGraph 3 (4 * k)).strongEquitableVertexArboricity 3 ≤ (12 * k + 4) / 5`. -/
theorem strongEquitableVertexArboricity_four_mul_le_of_mod_five_eq_three {k : ℕ}
    (hmod : k % 5 = 3) :
    (completeEquipartiteGraph 3 (4 * k)).strongEquitableVertexArboricity 3 ≤ (12 * k + 4) / 5 :=
  (strongEquitableVertexArboricity_completeEquipartiteGraph_three_le_add_two (h := 4 * (k / 5) + 2)
    ((strongEquitableVertexArboricity_four_mul_le_cor_three (by omega) hmod).trans (by omega))
    (equitablyTreeColorable_three_four_mul_of_mod_five_eq_three hmod)).trans (by omega)

/-- If `k % 5 = 3`, then
`(12 * k + 4) / 5 ≤ (completeEquipartiteGraph 3 (4 * k)).strongEquitableVertexArboricity 3`. -/
theorem le_strongEquitableVertexArboricity_four_mul_of_mod_five_eq_three {k : ℕ}
    (hmod : k % 5 = 3) :
    (12 * k + 4) / 5 ≤ (completeEquipartiteGraph 3 (4 * k)).strongEquitableVertexArboricity 3 := by
  refine (lt_strongEquitableVertexArboricity_of_not_equitablyTreeColorable
    (t := 12 * (k / 5) + 7) ?_).trans' (by omega)
  exact not_equitablyTreeColorable_three_of_five_mul_add_le_two (r := 1)
    (by omega) (by omega) (by omega) (by omega)

/-- If `k % 5 = 4`, then
`(completeEquipartiteGraph 3 (4 * k)).strongEquitableVertexArboricity 3 ≤ (12 * k - 3) / 5`. -/
theorem strongEquitableVertexArboricity_four_mul_le_of_mod_five_eq_four {k : ℕ}
    (hmod : k % 5 = 4) :
    (completeEquipartiteGraph 3 (4 * k)).strongEquitableVertexArboricity 3 ≤ (12 * k - 3) / 5 := by
  set m := k / 5
  refine (strongEquitableVertexArboricity_completeEquipartiteGraph_three_le_mul (h := 4 * m + 3)
    (by omega)
    ((strongEquitableVertexArboricity_four_mul_le_cor_four (by omega) hmod).trans (by omega))
    ?_ ?_).trans (by omega)
  · exact equitablyTreeColorable_three_of_four_and_five (c₄ := 2) (c₅ := 12 * m + 8)
      (l₀ := 4 * m + 2) (l₁ := 4 * m + 3) (l₂ := 4 * m + 3)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact equitablyTreeColorable_three_of_four_and_five (c₄ := 7) (c₅ := 12 * m + 4)
      (l₀ := 4 * m + 2) (l₁ := 4 * m + 1) (l₂ := 4 * m + 1)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

/-- At `k = 4`, the complete tripartite graph `completeEquipartiteGraph 3 (4 * 4)`
($K_{16, 16, 16}$) satisfies
`(12 * 4 - 3) / 5 ≤ (completeEquipartiteGraph 3 (4 * 4)).strongEquitableVertexArboricity 3`. -/
theorem le_strongEquitableVertexArboricity_four_mul_four :
    (12 * 4 - 3) / 5 ≤ (completeEquipartiteGraph 3 (4 * 4)).strongEquitableVertexArboricity 3 := by
  refine lt_strongEquitableVertexArboricity_of_not_equitablyTreeColorable (t := 8) fun hcol ↦ ?_
  obtain ⟨a, b, hp, _, hb⟩ :=
    exists_part_counts_of_equitablyTreeColorable_three_of_five_mul_le (by omega) (by omega) hcol
  have h0 := hp 0
  omega

/-! ### 3. Multiples of $5$ ($k = 5m$) -/

private lemma strongEquitableVertexArboricity_four_mul_le_of_three_mul_le_two_mul {k m r : ℕ}
    (hk_pos : 0 < k) (hk : k = 5 * m) (hr : 3 * r ≤ 2 * m) :
    (completeEquipartiteGraph 3 (4 * k)).strongEquitableVertexArboricity 3 ≤ 12 * m - 3 * r := by
  induction r with
  | zero =>
    exact (strongEquitableVertexArboricity_four_mul_le_of_five_mul_le (m := m) (by omega)
      hk_pos.ne').trans (by omega)
  | succ r ih =>
    refine (strongEquitableVertexArboricity_completeEquipartiteGraph_three_le_mul
      (h := 4 * m - r - 1) (by omega) ((ih (by omega)).trans (by omega)) ?_ ?_).trans (by omega)
    · exact equitablyTreeColorable_three_of_part_split 3 (t₀ := 4 * m - r - 1)
        (t₁ := 4 * m - r - 1) (t₂ := 4 * m - r) (s := 5) (by omega) (by omega) (by omega)
        (by omega) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
    · exact equitablyTreeColorable_three_of_part_split 3 (t₀ := 4 * m - r - 1)
        (t₁ := 4 * m - r) (t₂ := 4 * m - r) (s := 5) (by omega) (by omega) (by omega)
        (by omega) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩

/-- If `k = 5 * m` and `2 ≤ m`, then
`(completeEquipartiteGraph 3 (4 * k)).strongEquitableVertexArboricity 3 ≤ 12 * m - 3`. -/
theorem strongEquitableVertexArboricity_four_mul_le_sub_three_of_eq_five_mul {k m : ℕ}
    (hk : k = 5 * m) (hm : 2 ≤ m) :
    (completeEquipartiteGraph 3 (4 * k)).strongEquitableVertexArboricity 3 ≤ 12 * m - 3 :=
  strongEquitableVertexArboricity_four_mul_le_of_three_mul_le_two_mul (r := 1) (by omega) hk
    (by omega)

/-- If `k = 5 * m` and `4 ≤ m`, then
`(completeEquipartiteGraph 3 (4 * k)).strongEquitableVertexArboricity 3 ≤ 12 * m - 6`. -/
theorem strongEquitableVertexArboricity_four_mul_le_sub_six_of_eq_five_mul {k m : ℕ}
    (hk : k = 5 * m) (hm : 4 ≤ m) :
    (completeEquipartiteGraph 3 (4 * k)).strongEquitableVertexArboricity 3 ≤ 12 * m - 6 :=
  strongEquitableVertexArboricity_four_mul_le_of_three_mul_le_two_mul (r := 2) (by omega) hk
    (by omega)

/-- If `k = 5 * m`, `2 * q + 1 ≤ m`, and `2 ≤ q`, then
`(completeEquipartiteGraph 3 (4 * k)).strongEquitableVertexArboricity 3 ≤ 12 * m - 3 * q - 3`. -/
theorem strongEquitableVertexArboricity_four_mul_le_of_eq_five_mul_of_odd_bound {k m q : ℕ}
    (hk : k = 5 * m) (hm : 2 * q + 1 ≤ m) (hq : 2 ≤ q) :
    (completeEquipartiteGraph 3 (4 * k)).strongEquitableVertexArboricity 3 ≤
      12 * m - 3 * q - 3 :=
  (strongEquitableVertexArboricity_four_mul_le_of_three_mul_le_two_mul (r := q + 1) (by omega) hk
    (by omega)).trans (by omega)

/-- If `k = 5 * m` and `2 * q ≤ m`, then
`(completeEquipartiteGraph 3 (4 * k)).strongEquitableVertexArboricity 3 ≤ 12 * m - 3 * q`. -/
theorem strongEquitableVertexArboricity_four_mul_le_of_eq_five_mul_of_even_bound {k m q : ℕ}
    (hk : k = 5 * m) (hm : 2 * q ≤ m) :
    (completeEquipartiteGraph 3 (4 * k)).strongEquitableVertexArboricity 3 ≤ 12 * m - 3 * q := by
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · rw [Nat.mul_zero, strongEquitableVertexArboricity_eq_zero_iff.mpr ⟨fun ⟨_, x⟩ ↦ x.elim0⟩]
    exact Nat.zero_le _
  · exact strongEquitableVertexArboricity_four_mul_le_of_three_mul_le_two_mul hk_pos hk (by omega)

/-! ### 4. Main $K_{4k, 4k, 4k}$ Theorem -/

/-- For every positive integer `k` with `k % 5 = 1`,
`(completeEquipartiteGraph 3 (4 * k)).strongEquitableVertexArboricity 3 = (12 * k + 3) / 5`. -/
theorem strongEquitableVertexArboricity_four_mul_eq_of_mod_five_eq_one {k : ℕ} (hk : 0 < k)
    (hmod : k % 5 = 1) :
    (completeEquipartiteGraph 3 (4 * k)).strongEquitableVertexArboricity 3 = (12 * k + 3) / 5 :=
  le_antisymm (strongEquitableVertexArboricity_four_mul_le_cor_one hk hmod)
    (le_strongEquitableVertexArboricity_four_mul_of_mod_five_eq_one hmod)

/-- For every positive integer `k` with `k % 5 = 2`,
`(completeEquipartiteGraph 3 (4 * k)).strongEquitableVertexArboricity 3 = (12 * k + 6) / 5`. -/
theorem strongEquitableVertexArboricity_four_mul_eq_of_mod_five_eq_two {k : ℕ} (hk : 0 < k)
    (hmod : k % 5 = 2) :
    (completeEquipartiteGraph 3 (4 * k)).strongEquitableVertexArboricity 3 = (12 * k + 6) / 5 :=
  le_antisymm (strongEquitableVertexArboricity_four_mul_le_cor_two hk hmod)
    (le_strongEquitableVertexArboricity_four_mul_of_mod_five_eq_two hmod)

/-- For every positive integer `k` with `k % 5 = 3`,
`(completeEquipartiteGraph 3 (4 * k)).strongEquitableVertexArboricity 3 = (12 * k + 4) / 5`. -/
theorem strongEquitableVertexArboricity_four_mul_eq_of_mod_five_eq_three {k : ℕ} (hk : 0 < k)
    (hmod : k % 5 = 3) :
    (completeEquipartiteGraph 3 (4 * k)).strongEquitableVertexArboricity 3 = (12 * k + 4) / 5 :=
  le_antisymm
    ((strongEquitableVertexArboricity_completeEquipartiteGraph_three_le_add_two
      (h := 4 * (k / 5) + 2)
      ((strongEquitableVertexArboricity_four_mul_le_cor_three hk hmod).trans (by omega))
      (equitablyTreeColorable_three_four_mul_of_mod_five_eq_three hmod)).trans (by omega))
    (le_strongEquitableVertexArboricity_four_mul_of_mod_five_eq_three hmod)

/-- At `k = 4`, the complete tripartite graph `completeEquipartiteGraph 3 (4 * 4)`
($K_{16, 16, 16}$) satisfies
`(completeEquipartiteGraph 3 (4 * 4)).strongEquitableVertexArboricity 3 = (12 * 4 - 3) / 5`. -/
theorem strongEquitableVertexArboricity_four_mul_four_eq :
    (completeEquipartiteGraph 3 (4 * 4)).strongEquitableVertexArboricity 3 = (12 * 4 - 3) / 5 :=
  le_antisymm (strongEquitableVertexArboricity_four_mul_le_of_mod_five_eq_four rfl)
    le_strongEquitableVertexArboricity_four_mul_four

/-- For every positive integer `k` with `k = 5 * m`, `2 * q + 1 ≤ m`, and `2 ≤ q`,
`(completeEquipartiteGraph 3 (4 * k)).strongEquitableVertexArboricity 3 ≤ 12 * m - 3 * q - 3`. -/
theorem strongEquitableVertexArboricity_four_mul_le_thm2_v_odd {k m q : ℕ}
    (hk_pos : 0 < k) (hk : k = 5 * m) (hm : 2 * q + 1 ≤ m) (hq : 2 ≤ q) :
    (completeEquipartiteGraph 3 (4 * k)).strongEquitableVertexArboricity 3 ≤
      12 * m - 3 * q - 3 :=
  (strongEquitableVertexArboricity_four_mul_le_of_three_mul_le_two_mul (r := q + 1) hk_pos hk
    (by omega)).trans (by omega)

/-- For every positive integer `k` with `k = 5 * m` and `2 * q ≤ m`,
`(completeEquipartiteGraph 3 (4 * k)).strongEquitableVertexArboricity 3 ≤ 12 * m - 3 * q`. -/
theorem strongEquitableVertexArboricity_four_mul_le_thm2_v_even {k m q : ℕ}
    (hk_pos : 0 < k) (hk : k = 5 * m) (hm : 2 * q ≤ m) :
    (completeEquipartiteGraph 3 (4 * k)).strongEquitableVertexArboricity 3 ≤ 12 * m - 3 * q :=
  strongEquitableVertexArboricity_four_mul_le_of_three_mul_le_two_mul (r := q) hk_pos hk
    (by omega)

end Papers.arxiv_1506_03530
