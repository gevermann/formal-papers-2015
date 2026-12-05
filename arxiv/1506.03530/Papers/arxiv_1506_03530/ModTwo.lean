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
# Strong Equitable Vertex $3$-Arboricity of $K_{4k+2, 4k+2, 4k+2}$ (`arXiv:1506.03530v1`)

This module formalizes Section 3.4 and the $n = 4k + 2$ main theorem of Zhiwei Guo, Haixing Zhao,
and Yaping Mao, *On the equitable vertex arboricity of complete tripartite graphs*
(`arXiv:1506.03530v1`), determining exact values and upper bounds for the strong equitable vertex
$3$-arboricity $\mathrm{va}_3^\equiv(K_{4k+2, 4k+2, 4k+2})$ of
`SimpleGraph.completeEquipartiteGraph 3 (4 * k + 2)` across the five residue classes of $k$
modulo $5$:

1. **General stepping bound and residue-class corollaries**:
   $\mathrm{va}_3^\equiv(K_{4k+2, 4k+2, 4k+2}) \le 3k - 3m$ whenever $5m + 2 \le k$, together with
   its specializations to $k \equiv 3, 4, 0, 1 \pmod{5}$.
2. **Exact evaluations for $k \equiv 3, 4, 0 \pmod{5}$ and $k = 6$**:
   sharp lower and upper bounds via pure size-$5$/size-$6$ part-count obstructions, the single
   size-$4$ color-class modular obstruction, and mixed size-$4$/size-$5$ constructions, yielding
   $\mathrm{va}_3^\equiv(K_{4k+2, 4k+2, 4k+2}) = (12k + 9) / 5$ for $k \equiv 3 \pmod{5}$,
   $(12k + 12) / 5$ for $k \equiv 4 \pmod{5}$, $(12k + 10) / 5$ for $k \equiv 0 \pmod{5}$, and
   $\mathrm{va}_3^\equiv(K_{26, 26, 26}) = 15$ at $k = 6$ alongside the general upper bound
   $\mathrm{va}_3^\equiv(K_{4k+2, 4k+2, 4k+2}) \le (12k + 3) / 5$ for $k \equiv 1 \pmod{5}$,
   $k \neq 1$.
3. **Inductive upper bounds for $k = 5m + 2$**:
   $\mathrm{va}_3^\equiv(K_{4k+2, 4k+2, 4k+2}) \le 12m + 3$ for $m \ge 2$,
   $\le 12m - 3q + 3$ for $m \ge 2q + 1$ ($q \ge 1$), and $\le 12m - 3q + 6$ for $m \ge 2q$.

## Main declarations

* **General stepping bound and corollaries**:
  `strongEquitableVertexArboricity_four_mul_add_two_le_of_five_mul_add_two_le`,
  `strongEquitableVertexArboricity_four_mul_add_two_le_cor_one`,
  `strongEquitableVertexArboricity_four_mul_add_two_le_cor_two`,
  `strongEquitableVertexArboricity_four_mul_add_two_le_cor_three`,
  `strongEquitableVertexArboricity_four_mul_add_two_le_cor_four`.
* **Residue-class lower and upper bounds**:
  `le_strongEquitableVertexArboricity_four_mul_add_two_of_mod_five_eq_three`,
  `le_strongEquitableVertexArboricity_four_mul_add_two_of_mod_five_eq_four`,
  `strongEquitableVertexArboricity_four_mul_add_two_le_of_mod_five_eq_zero`,
  `le_strongEquitableVertexArboricity_four_mul_add_two_of_mod_five_eq_zero`,
  `strongEquitableVertexArboricity_four_mul_add_two_le_of_mod_five_eq_one`,
  `le_strongEquitableVertexArboricity_four_mul_six_add_two`,
  `strongEquitableVertexArboricity_four_mul_add_two_le_of_eq_five_mul_add_two_two_le`,
  `strongEquitableVertexArboricity_four_mul_add_two_le_of_eq_five_mul_add_two_odd`,
  `strongEquitableVertexArboricity_four_mul_add_two_le_of_eq_five_mul_add_two_even`.
* **Exact evaluations and summary bounds for $K_{4k+2, 4k+2, 4k+2}$**:
  `strongEquitableVertexArboricity_four_mul_add_two_eq_of_mod_five_eq_three`,
  `strongEquitableVertexArboricity_four_mul_add_two_eq_of_mod_five_eq_four`,
  `strongEquitableVertexArboricity_four_mul_add_two_eq_of_mod_five_eq_zero`,
  `strongEquitableVertexArboricity_four_mul_six_add_two_eq`,
  `strongEquitableVertexArboricity_four_mul_add_two_le_thm4_v_odd`,
  `strongEquitableVertexArboricity_four_mul_add_two_le_thm4_v_even`.

## Source correspondence

Corresponds to Section 3.4 and Theorem 4 of `main.tex` (`arXiv:1506.03530v1`):

* Proposition 4 (Section 3.4):
  `strongEquitableVertexArboricity_four_mul_add_two_le_of_five_mul_add_two_le`.
* Corollary 3(i)–(iv) (Section 3.4):
  `strongEquitableVertexArboricity_four_mul_add_two_le_cor_one`,
  `strongEquitableVertexArboricity_four_mul_add_two_le_cor_two`,
  `strongEquitableVertexArboricity_four_mul_add_two_le_cor_three`,
  `strongEquitableVertexArboricity_four_mul_add_two_le_cor_four`.
* Lemmas 20–24 (Section 3.4):
  `le_strongEquitableVertexArboricity_four_mul_add_two_of_mod_five_eq_three`,
  `le_strongEquitableVertexArboricity_four_mul_add_two_of_mod_five_eq_four`,
  `strongEquitableVertexArboricity_four_mul_add_two_le_of_mod_five_eq_zero`,
  `le_strongEquitableVertexArboricity_four_mul_add_two_of_mod_five_eq_zero`,
  `strongEquitableVertexArboricity_four_mul_add_two_le_of_mod_five_eq_one`.
* Lemma 25 (Section 3.4, at its sharp $k = 6$ base case):
  `le_strongEquitableVertexArboricity_four_mul_six_add_two`.
* Lemmas 26–28 (Section 3.4):
  `strongEquitableVertexArboricity_four_mul_add_two_le_of_eq_five_mul_add_two_two_le`,
  `strongEquitableVertexArboricity_four_mul_add_two_le_of_eq_five_mul_add_two_odd`,
  `strongEquitableVertexArboricity_four_mul_add_two_le_of_eq_five_mul_add_two_even`.
* Theorem 4(i)–(v) (Section 1 & Section 3.4):
  `strongEquitableVertexArboricity_four_mul_add_two_eq_of_mod_five_eq_three`,
  `strongEquitableVertexArboricity_four_mul_add_two_eq_of_mod_five_eq_four`,
  `strongEquitableVertexArboricity_four_mul_add_two_eq_of_mod_five_eq_zero`,
  `strongEquitableVertexArboricity_four_mul_six_add_two_eq`,
  `strongEquitableVertexArboricity_four_mul_add_two_le_thm4_v_odd`,
  `strongEquitableVertexArboricity_four_mul_add_two_le_thm4_v_even`.

## Formalization notes

* **Statement discrepancy in Lemma 25 and Theorem 4(iv) (`arXiv:1506.03530v1`)**:
  For $k = 5m + 6$ ($k \equiv 1 \pmod{5}$, $k \neq 1$) and $t = 12m + 14$, the per-part counts
  $(a_p, b_p)$ of pure size-$5$ and size-$6$ color classes satisfy $5 a_p + 6 b_p = 20m + 26$ with
  $b_0 + b_1 + b_2 = 8$. At $m = 0$ ($k = 6$, $K_{26, 26, 26}$), $6 b_p \le 26$ and
  $b_p \equiv 1 \pmod{5}$ force $b_p = 1$ for every $p$, ruling out an equitable
  $(14, 3)$-tree-coloring and establishing $\mathrm{va}_3^\equiv(K_{26, 26, 26}) = 15$
  (`le_strongEquitableVertexArboricity_four_mul_six_add_two`,
  `strongEquitableVertexArboricity_four_mul_six_add_two_eq`). For every $m \ge 1$ ($k \ge 11$),
  however, $(b_0, b_1, b_2) = (6, 1, 1)$ and $(a_0, a_1, a_2) = (4m - 2, 4m + 4, 4m + 4)$ satisfy
  $5 a_p + 6 b_p = 20m + 26$, yielding an equitable $(12m + 14, 3)$-tree-coloring of
  $K_{4k+2, 4k+2, 4k+2}$ (formalized with explicit counterexamples in
  `Papers.arxiv_1506_03530.Errata`, `Papers/arxiv_1506_03530/Errata.lean`).
* **Minor typographical notes in Section 3.4 (`arXiv:1506.03530v1`)**:
  In the proofs of Lemmas 27 and 28, the citation printed as Lemma 20 refers to Lemma 26; in the
  proof of Lemma 27, $K_{4k+1, 4k+1, 4k+1}$ is a typographical slip for $K_{4k+2, 4k+2, 4k+2}$; and
  in the closing proof line for Theorem 4(iv), $(12k + 5) / 5$ is a typographical slip for
  $(12k + 3) / 5$.
-/

@[expose] public section

namespace Papers.arxiv_1506_03530

open SimpleGraph

/-! ### 1. Private Stepping and Obstruction Helpers for $K_{4k+2, 4k+2, 4k+2}$ -/

private lemma strongEquitableVertexArboricity_four_mul_add_two_le_mul_of_split {n h s : ℕ}
    (hh : 1 ≤ h)
    (htop : (completeEquipartiteGraph 3 n).strongEquitableVertexArboricity 3 ≤ 3 * (h + 1))
    (hlo : s * (h + 1) ≤ n) (hhi : n ≤ (s + 1) * h) :
    (completeEquipartiteGraph 3 n).strongEquitableVertexArboricity 3 ≤ 3 * h := by
  have hh_lo : s * h ≤ n := (Nat.mul_le_mul_left s (Nat.le_succ h)).trans hlo
  have hh1_hi : n ≤ (s + 1) * (h + 1) := hhi.trans (Nat.mul_le_mul_left (s + 1) (Nat.le_succ h))
  refine strongEquitableVertexArboricity_completeEquipartiteGraph_three_le_mul hh htop ?_ ?_
  · exact equitablyTreeColorable_three_of_part_split 3
      (by omega : 1 ≤ h + 1) hh hh (by omega) ⟨hlo, hh1_hi⟩ ⟨hh_lo, hhi⟩ ⟨hh_lo, hhi⟩
  · exact equitablyTreeColorable_three_of_part_split 3
      (by omega : 1 ≤ h + 1) (by omega : 1 ≤ h + 1) hh (by omega)
      ⟨hlo, hh1_hi⟩ ⟨hlo, hh1_hi⟩ ⟨hh_lo, hhi⟩

private lemma add_one_le_strongEquitableVertexArboricity_four_mul_add_two_of_five_six {n t : ℕ}
    (ht : 1 ≤ t) (h5 : 5 * t ≤ 3 * n) (h6 : 3 * n < 6 * t)
    (hno : ∀ a₀ b₀ a₁ b₁ a₂ b₂ : ℕ,
      5 * a₀ + 6 * b₀ = n → 5 * a₁ + 6 * b₁ = n → 5 * a₂ + 6 * b₂ = n →
        b₀ + b₁ + b₂ = 3 * n - 5 * t → False) :
    t + 1 ≤ (completeEquipartiteGraph 3 n).strongEquitableVertexArboricity 3 := by
  refine lt_strongEquitableVertexArboricity_of_not_equitablyTreeColorable fun hcol ↦ ?_
  obtain ⟨a, b, hab, _, hb_sum⟩ :=
    exists_part_counts_of_equitablyTreeColorable_three_of_five_mul_le ht h5 hcol
  have hdiv : 3 * n / t = 5 := Nat.div_eq_of_lt_le (by omega) (by omega)
  have hrem : 3 * n % t = 3 * n - 5 * t := by
    have hdm := Nat.div_add_mod (3 * n) t
    rw [hdiv] at hdm
    omega
  have h₀ := hab 0; have h₁ := hab 1; have h₂ := hab 2
  rw [hdiv] at h₀ h₁ h₂
  rw [hrem] at hb_sum
  exact hno (a 0) (b 0) (a 1) (b 1) (a 2) (b 2) h₀ h₁ h₂ hb_sum

/-! ### 2. General Stepping Bound and Residue-Class Corollaries -/

/-- Whenever `5 * m + 2 ≤ k`, the complete tripartite graph
`completeEquipartiteGraph 3 (4 * k + 2)` ($K_{4k+2, 4k+2, 4k+2}$) satisfies
`(completeEquipartiteGraph 3 (4 * k + 2)).strongEquitableVertexArboricity 3 ≤ 3 * k - 3 * m`. -/
theorem strongEquitableVertexArboricity_four_mul_add_two_le_of_five_mul_add_two_le {k m : ℕ}
    (hkm : 5 * m + 2 ≤ k) :
    (completeEquipartiteGraph 3 (4 * k + 2)).strongEquitableVertexArboricity 3 ≤ 3 * k - 3 * m := by
  induction m with
  | zero =>
    exact (strongEquitableVertexArboricity_three_le_three_mul_div (4 * k + 2) (by omega)).trans
      (by omega)
  | succ m ih =>
    have htop :
        (completeEquipartiteGraph 3 (4 * k + 2)).strongEquitableVertexArboricity 3 ≤
          3 * (k - m - 1 + 1) :=
      (ih (by omega)).trans_eq (by omega)
    exact (strongEquitableVertexArboricity_four_mul_add_two_le_mul_of_split (s := 4)
      (by omega : 1 ≤ k - m - 1) htop (by omega) (by omega)).trans_eq (by omega)

/-- For every `k : ℕ` with `k % 5 = 3`,
`(completeEquipartiteGraph 3 (4 * k + 2)).strongEquitableVertexArboricity 3 ≤ (12 * k + 9) / 5`. -/
theorem strongEquitableVertexArboricity_four_mul_add_two_le_cor_one {k : ℕ} (hmod : k % 5 = 3) :
    (completeEquipartiteGraph 3 (4 * k + 2)).strongEquitableVertexArboricity 3 ≤
      (12 * k + 9) / 5 :=
  (strongEquitableVertexArboricity_four_mul_add_two_le_of_five_mul_add_two_le
    (m := k / 5) (by omega)).trans (by omega)

/-- For every `k : ℕ` with `k % 5 = 4`,
`(completeEquipartiteGraph 3 (4 * k + 2)).strongEquitableVertexArboricity 3 ≤ (12 * k + 12) / 5`. -/
theorem strongEquitableVertexArboricity_four_mul_add_two_le_cor_two {k : ℕ} (hmod : k % 5 = 4) :
    (completeEquipartiteGraph 3 (4 * k + 2)).strongEquitableVertexArboricity 3 ≤
      (12 * k + 12) / 5 :=
  (strongEquitableVertexArboricity_four_mul_add_two_le_of_five_mul_add_two_le
    (m := k / 5) (by omega)).trans (by omega)

/-- For every `k : ℕ` with `k % 5 = 0`,
`(completeEquipartiteGraph 3 (4 * k + 2)).strongEquitableVertexArboricity 3 ≤ (12 * k + 15) / 5`. -/
theorem strongEquitableVertexArboricity_four_mul_add_two_le_cor_three {k : ℕ} (hmod : k % 5 = 0) :
    (completeEquipartiteGraph 3 (4 * k + 2)).strongEquitableVertexArboricity 3 ≤
      (12 * k + 15) / 5 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simpa using (strongEquitableVertexArboricity_completeEquipartiteGraph_three_two_of_two_le
      (by decide : 2 ≤ 3)).le.trans (by decide : 2 ≤ 3)
  · exact (strongEquitableVertexArboricity_four_mul_add_two_le_of_five_mul_add_two_le
      (m := k / 5 - 1) (by omega)).trans (by omega)

/-- For every `k : ℕ` with `k % 5 = 1`,
`(completeEquipartiteGraph 3 (4 * k + 2)).strongEquitableVertexArboricity 3 ≤ (12 * k + 18) / 5`. -/
theorem strongEquitableVertexArboricity_four_mul_add_two_le_cor_four {k : ℕ} (hmod : k % 5 = 1) :
    (completeEquipartiteGraph 3 (4 * k + 2)).strongEquitableVertexArboricity 3 ≤
      (12 * k + 18) / 5 := by
  by_cases hk1 : k = 1
  · subst hk1
    exact (strongEquitableVertexArboricity_three_le_three_mul_div 6 (by decide)).trans (by decide)
  · exact (strongEquitableVertexArboricity_four_mul_add_two_le_of_five_mul_add_two_le
      (m := k / 5 - 1) (by omega)).trans (by omega)

/-! ### 3. Exact Lower and Upper Bounds for $k \equiv 3, 4, 0, 1 \pmod{5}$ -/

/-- Lower bound for `k % 5 = 3`:
`(12 * k + 9) / 5 ≤ (completeEquipartiteGraph 3 (4 * k + 2)).strongEquitableVertexArboricity 3`. -/
theorem le_strongEquitableVertexArboricity_four_mul_add_two_of_mod_five_eq_three {k : ℕ}
    (hmod : k % 5 = 3) :
    (12 * k + 9) / 5 ≤
      (completeEquipartiteGraph 3 (4 * k + 2)).strongEquitableVertexArboricity 3 := by
  set m := k / 5
  have hk_eq : k = 5 * m + 3 := by omega
  have htarget : (12 * k + 9) / 5 = (12 * m + 8) + 1 := by omega
  rw [htarget]
  exact add_one_le_strongEquitableVertexArboricity_four_mul_add_two_of_five_six
    (by omega) (by omega) (by omega) (by omega)

/-- Lower bound for `k % 5 = 4`:
`(12 * k + 12) / 5 ≤ (completeEquipartiteGraph 3 (4 * k + 2)).strongEquitableVertexArboricity 3`. -/
theorem le_strongEquitableVertexArboricity_four_mul_add_two_of_mod_five_eq_four {k : ℕ}
    (hmod : k % 5 = 4) :
    (12 * k + 12) / 5 ≤
      (completeEquipartiteGraph 3 (4 * k + 2)).strongEquitableVertexArboricity 3 := by
  set m := k / 5
  have hk_eq : k = 5 * m + 4 := by omega
  have htarget : (12 * k + 12) / 5 = (12 * m + 11) + 1 := by omega
  rw [htarget]
  exact lt_strongEquitableVertexArboricity_of_not_equitablyTreeColorable
    (not_equitablyTreeColorable_three_of_single_four_class (by omega) (by omega) (by omega))

/-- Strengthened upper bound for `k % 5 = 0`:
`(completeEquipartiteGraph 3 (4 * k + 2)).strongEquitableVertexArboricity 3 ≤ (12 * k + 10) / 5`. -/
theorem strongEquitableVertexArboricity_four_mul_add_two_le_of_mod_five_eq_zero {k : ℕ}
    (hmod : k % 5 = 0) :
    (completeEquipartiteGraph 3 (4 * k + 2)).strongEquitableVertexArboricity 3 ≤
      (12 * k + 10) / 5 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simpa using (strongEquitableVertexArboricity_completeEquipartiteGraph_three_two_of_two_le
      (by decide : 2 ≤ 3)).le
  · set m := k / 5 - 1
    have hk_eq : k = 5 * m + 5 := by omega
    have htop :
        (completeEquipartiteGraph 3 (4 * k + 2)).strongEquitableVertexArboricity 3 ≤
          3 * (4 * m + 4 + 1) :=
      (strongEquitableVertexArboricity_four_mul_add_two_le_cor_three hmod).trans_eq (by omega)
    have hstep :
        (completeEquipartiteGraph 3 (4 * k + 2)).EquitablyTreeColorable (3 * (4 * m + 4) + 2) 3 :=
      equitablyTreeColorable_three_of_four_and_five (c₄ := 4) (c₅ := 12 * m + 10)
        (l₀ := 4 * m + 4) (l₁ := 4 * m + 3) (l₂ := 4 * m + 3)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    exact (strongEquitableVertexArboricity_completeEquipartiteGraph_three_le_add_two
      htop hstep).trans_eq (by omega)

/-- Lower bound for `k % 5 = 0`:
`(12 * k + 10) / 5 ≤ (completeEquipartiteGraph 3 (4 * k + 2)).strongEquitableVertexArboricity 3`. -/
theorem le_strongEquitableVertexArboricity_four_mul_add_two_of_mod_five_eq_zero {k : ℕ}
    (hmod : k % 5 = 0) :
    (12 * k + 10) / 5 ≤
      (completeEquipartiteGraph 3 (4 * k + 2)).strongEquitableVertexArboricity 3 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simpa using (strongEquitableVertexArboricity_completeEquipartiteGraph_three_two_of_two_le
      (by decide : 2 ≤ 3)).symm.le
  · set m := k / 5 - 1
    have hk_eq : k = 5 * m + 5 := by omega
    have htarget : (12 * k + 10) / 5 = (12 * m + 13) + 1 := by omega
    rw [htarget]
    exact add_one_le_strongEquitableVertexArboricity_four_mul_add_two_of_five_six
      (by omega) (by omega) (by omega) (by omega)

/-- Strengthened upper bound for `k % 5 = 1` with `k ≠ 1`:
`(completeEquipartiteGraph 3 (4 * k + 2)).strongEquitableVertexArboricity 3 ≤ (12 * k + 3) / 5`. -/
theorem strongEquitableVertexArboricity_four_mul_add_two_le_of_mod_five_eq_one {k : ℕ}
    (hmod : k % 5 = 1) (hne : k ≠ 1) :
    (completeEquipartiteGraph 3 (4 * k + 2)).strongEquitableVertexArboricity 3 ≤
      (12 * k + 3) / 5 := by
  set m := k / 5 - 1
  have hk_eq : k = 5 * m + 6 := by omega
  have htop :
      (completeEquipartiteGraph 3 (4 * k + 2)).strongEquitableVertexArboricity 3 ≤
        3 * (4 * m + 5 + 1) :=
    (strongEquitableVertexArboricity_four_mul_add_two_le_cor_four hmod).trans_eq (by omega)
  have h1 :
      (completeEquipartiteGraph 3 (4 * k + 2)).EquitablyTreeColorable (3 * (4 * m + 5) + 1) 3 :=
    equitablyTreeColorable_three_of_four_and_five (c₄ := 2) (c₅ := 12 * m + 14)
      (l₀ := 4 * m + 4) (l₁ := 4 * m + 5) (l₂ := 4 * m + 5)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have h2 :
      (completeEquipartiteGraph 3 (4 * k + 2)).EquitablyTreeColorable (3 * (4 * m + 5) + 2) 3 :=
    equitablyTreeColorable_three_of_four_and_five (c₄ := 7) (c₅ := 12 * m + 10)
      (l₀ := 4 * m + 4) (l₁ := 4 * m + 3) (l₂ := 4 * m + 3)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  exact (strongEquitableVertexArboricity_completeEquipartiteGraph_three_le_mul
    (by omega : 1 ≤ 4 * m + 5) htop h1 h2).trans_eq (by omega)

/-- Sharp lower bound at `k = 6` ($K_{26, 26, 26}$):
`(12 * 6 + 3) / 5 ≤ (completeEquipartiteGraph 3 (4 * 6 + 2)).strongEquitableVertexArboricity 3`. -/
theorem le_strongEquitableVertexArboricity_four_mul_six_add_two :
    (12 * 6 + 3) / 5 ≤
      (completeEquipartiteGraph 3 (4 * 6 + 2)).strongEquitableVertexArboricity 3 :=
  add_one_le_strongEquitableVertexArboricity_four_mul_add_two_of_five_six (n := 4 * 6 + 2)
    (t := 14) (by decide) (by decide) (by decide) (by omega)

/-! ### 4. Inductive Upper Bounds for $k = 5m + 2$ -/

/-- For `k = 5 * m + 2` with `2 ≤ m`,
`(completeEquipartiteGraph 3 (4 * k + 2)).strongEquitableVertexArboricity 3 ≤ 12 * m + 3`. -/
theorem strongEquitableVertexArboricity_four_mul_add_two_le_of_eq_five_mul_add_two_two_le
    {k m : ℕ} (hk : k = 5 * m + 2) (hm : 2 ≤ m) :
    (completeEquipartiteGraph 3 (4 * k + 2)).strongEquitableVertexArboricity 3 ≤ 12 * m + 3 := by
  have htop :
      (completeEquipartiteGraph 3 (4 * k + 2)).strongEquitableVertexArboricity 3 ≤
        3 * (4 * m + 1 + 1) :=
    (strongEquitableVertexArboricity_four_mul_add_two_le_of_five_mul_add_two_le
      (m := m) (by omega)).trans_eq (by omega)
  exact (strongEquitableVertexArboricity_four_mul_add_two_le_mul_of_split (s := 5)
    (by omega : 1 ≤ 4 * m + 1) htop (by omega) (by omega)).trans_eq (by omega)

/-- Odd-offset stepping bound for `k = 5 * m + 2`: whenever `2 * q + 1 ≤ m` and `1 ≤ q`, we have
`(completeEquipartiteGraph 3 (4 * k + 2)).strongEquitableVertexArboricity 3 ≤ 12 * m - 3 * q + 3`.
-/
theorem strongEquitableVertexArboricity_four_mul_add_two_le_of_eq_five_mul_add_two_odd
    {k m q : ℕ} (hk : k = 5 * m + 2) (hm : 2 * q + 1 ≤ m) (hq : 1 ≤ q) :
    (completeEquipartiteGraph 3 (4 * k + 2)).strongEquitableVertexArboricity 3 ≤
      12 * m - 3 * q + 3 := by
  rcases q with _ | d
  · exact absurd hq (by decide)
  · induction d with
    | zero =>
      have htop :
          (completeEquipartiteGraph 3 (4 * k + 2)).strongEquitableVertexArboricity 3 ≤
            3 * (4 * m + 1) :=
        (strongEquitableVertexArboricity_four_mul_add_two_le_of_eq_five_mul_add_two_two_le hk
          (by omega)).trans_eq (by omega)
      exact (strongEquitableVertexArboricity_four_mul_add_two_le_mul_of_split (s := 5)
        (by omega : 1 ≤ 4 * m) htop (by omega) (by omega)).trans_eq (by omega)
    | succ d ih =>
      have htop :
          (completeEquipartiteGraph 3 (4 * k + 2)).strongEquitableVertexArboricity 3 ≤
            3 * (4 * m - (d + 2) + 1 + 1) :=
        (ih (by omega) (by omega)).trans_eq (by omega)
      exact (strongEquitableVertexArboricity_four_mul_add_two_le_mul_of_split (s := 5)
        (by omega : 1 ≤ 4 * m - (d + 2) + 1) htop (by omega) (by omega)).trans_eq (by omega)

/-- Even-offset stepping bound for `k = 5 * m + 2`: whenever `2 * q ≤ m`,
`(completeEquipartiteGraph 3 (4 * k + 2)).strongEquitableVertexArboricity 3 ≤ 12 * m - 3 * q + 6`.
-/
theorem strongEquitableVertexArboricity_four_mul_add_two_le_of_eq_five_mul_add_two_even
    {k m q : ℕ} (hk : k = 5 * m + 2) (hm : 2 * q ≤ m) :
    (completeEquipartiteGraph 3 (4 * k + 2)).strongEquitableVertexArboricity 3 ≤
      12 * m - 3 * q + 6 := by
  rcases q with _ | _ | d
  · exact (strongEquitableVertexArboricity_four_mul_add_two_le_of_five_mul_add_two_le
      (m := m) (by omega)).trans_eq (by omega)
  · exact (strongEquitableVertexArboricity_four_mul_add_two_le_of_eq_five_mul_add_two_two_le hk
      (by omega)).trans_eq (by omega)
  · exact (strongEquitableVertexArboricity_four_mul_add_two_le_of_eq_five_mul_add_two_odd hk
      (q := d + 1) (by omega) (by omega)).trans_eq (by omega)

/-! ### 5. Exact Values and Summary Bounds on $K_{4k+2, 4k+2, 4k+2}$ -/

/-- Exact value for positive `k` with `k % 5 = 3`:
`(completeEquipartiteGraph 3 (4 * k + 2)).strongEquitableVertexArboricity 3 = (12 * k + 9) / 5`. -/
theorem strongEquitableVertexArboricity_four_mul_add_two_eq_of_mod_five_eq_three {k : ℕ}
    (hk : 0 < k) (hmod : k % 5 = 3) :
    (completeEquipartiteGraph 3 (4 * k + 2)).strongEquitableVertexArboricity 3 =
      (12 * k + 9) / 5 := by
  rcases k with _ | k
  · exact absurd hk (Nat.lt_irrefl 0)
  · exact le_antisymm
      (strongEquitableVertexArboricity_four_mul_add_two_le_cor_one hmod)
      (le_strongEquitableVertexArboricity_four_mul_add_two_of_mod_five_eq_three hmod)

/-- Exact value for positive `k` with `k % 5 = 4`:
`(completeEquipartiteGraph 3 (4 * k + 2)).strongEquitableVertexArboricity 3 = (12 * k + 12) / 5`. -/
theorem strongEquitableVertexArboricity_four_mul_add_two_eq_of_mod_five_eq_four {k : ℕ}
    (hk : 0 < k) (hmod : k % 5 = 4) :
    (completeEquipartiteGraph 3 (4 * k + 2)).strongEquitableVertexArboricity 3 =
      (12 * k + 12) / 5 := by
  rcases k with _ | k
  · exact absurd hk (Nat.lt_irrefl 0)
  · exact le_antisymm
      (strongEquitableVertexArboricity_four_mul_add_two_le_cor_two hmod)
      (le_strongEquitableVertexArboricity_four_mul_add_two_of_mod_five_eq_four hmod)

/-- Exact value for positive `k` with `k % 5 = 0`:
`(completeEquipartiteGraph 3 (4 * k + 2)).strongEquitableVertexArboricity 3 = (12 * k + 10) / 5`. -/
theorem strongEquitableVertexArboricity_four_mul_add_two_eq_of_mod_five_eq_zero {k : ℕ}
    (hk : 0 < k) (hmod : k % 5 = 0) :
    (completeEquipartiteGraph 3 (4 * k + 2)).strongEquitableVertexArboricity 3 =
      (12 * k + 10) / 5 := by
  rcases k with _ | k
  · exact absurd hk (Nat.lt_irrefl 0)
  · exact le_antisymm
      (strongEquitableVertexArboricity_four_mul_add_two_le_of_mod_five_eq_zero hmod)
      (le_strongEquitableVertexArboricity_four_mul_add_two_of_mod_five_eq_zero hmod)

/-- Exact value at `k = 6` ($K_{26, 26, 26}$):
`(completeEquipartiteGraph 3 (4 * 6 + 2)).strongEquitableVertexArboricity 3 = (12 * 6 + 3) / 5`. -/
theorem strongEquitableVertexArboricity_four_mul_six_add_two_eq :
    (completeEquipartiteGraph 3 (4 * 6 + 2)).strongEquitableVertexArboricity 3 =
      (12 * 6 + 3) / 5 :=
  le_antisymm
    (strongEquitableVertexArboricity_four_mul_add_two_le_of_mod_five_eq_one rfl (by decide))
    le_strongEquitableVertexArboricity_four_mul_six_add_two

/-- Odd-offset summary bound for positive `k = 5 * m + 2` with `2 * q + 1 ≤ m` and `1 ≤ q`:
`(completeEquipartiteGraph 3 (4 * k + 2)).strongEquitableVertexArboricity 3 ≤ 12 * m - 3 * q + 3`.
-/
theorem strongEquitableVertexArboricity_four_mul_add_two_le_thm4_v_odd {k m q : ℕ}
    (hk_pos : 0 < k) (hk : k = 5 * m + 2) (hm : 2 * q + 1 ≤ m) (hq : 1 ≤ q) :
    (completeEquipartiteGraph 3 (4 * k + 2)).strongEquitableVertexArboricity 3 ≤
      12 * m - 3 * q + 3 := by
  rcases k with _ | k
  · exact absurd hk_pos (Nat.lt_irrefl 0)
  · exact strongEquitableVertexArboricity_four_mul_add_two_le_of_eq_five_mul_add_two_odd hk hm hq

/-- Even-offset summary bound for positive `k = 5 * m + 2` with `2 * q ≤ m`:
`(completeEquipartiteGraph 3 (4 * k + 2)).strongEquitableVertexArboricity 3 ≤ 12 * m - 3 * q + 6`.
-/
theorem strongEquitableVertexArboricity_four_mul_add_two_le_thm4_v_even {k m q : ℕ}
    (hk_pos : 0 < k) (hk : k = 5 * m + 2) (hm : 2 * q ≤ m) :
    (completeEquipartiteGraph 3 (4 * k + 2)).strongEquitableVertexArboricity 3 ≤
      12 * m - 3 * q + 6 := by
  rcases k with _ | k
  · exact absurd hk_pos (Nat.lt_irrefl 0)
  · exact strongEquitableVertexArboricity_four_mul_add_two_le_of_eq_five_mul_add_two_even hk hm

end Papers.arxiv_1506_03530
