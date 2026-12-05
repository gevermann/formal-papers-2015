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
# Strong Equitable Vertex $3$-Arboricity of $K_{4k+1, 4k+1, 4k+1}$ (`arXiv:1506.03530v1`)

This module formalizes Section 3.3 and the $n = 4 k + 1$ main theorem of Zhiwei Guo, Haixing Zhao,
and Yaping Mao, *On the equitable vertex arboricity of complete tripartite graphs*
(`arXiv:1506.03530v1`), determining the strong equitable vertex $3$-arboricity
$\mathrm{va}_3^\equiv(K_{4k+1, 4k+1, 4k+1})$ of `SimpleGraph.completeEquipartiteGraph 3 (4 * k + 1)`
across residue classes of $k$ modulo $5$:

1. **General $k \ge 5 m + 1$ upper bound and residue corollaries**:
   inductive part-splitting descent $\mathrm{va}_3^\equiv(K_{4k+1, 4k+1, 4k+1}) \le 3 k - 3 m$ for
   $k \ge 5 m + 1$ and its specializations to $k \equiv 2, 3, 4, 0 \pmod{5}$.
2. **Exact values for $k \equiv 2, 3, 4 \pmod{5}$, the $k \equiv 0 \pmod{5}$ upper bound, and the
   sharp $k = 5$ equality**:
   modular part-purity obstructions at $k \equiv 2, 3, 4 \pmod{5}$, mixed size-$4$ and pure
   size-$5$ constructions at $k \equiv 4 \pmod{5}$ and $k \equiv 0 \pmod{5}$ ($0 < k$), and the
   exact base evaluation $\mathrm{va}_3^\equiv(K_{21, 21, 21}) = 12$ at $k = 5$.
3. **Recursive upper bounds for $k = 5 m + 1$ and assembly of the $n = 4 k + 1$ main theorem**:
   pure size-$5$/$6$ descent for $m \ge 2$, $m \ge 2 q + 1$ ($q \ge 1$), and $m \ge 2 q$, together
   with all clauses of the $n = 4 k + 1$ main theorem.

## Main declarations

* **General $k \ge 5 m + 1$ bound and residue corollaries**:
  `strongEquitableVertexArboricity_four_mul_add_one_le_of_five_mul_add_one_le`,
  `strongEquitableVertexArboricity_four_mul_add_one_le_cor_one`,
  `strongEquitableVertexArboricity_four_mul_add_one_le_cor_two`,
  `strongEquitableVertexArboricity_four_mul_add_one_le_cor_three`,
  `strongEquitableVertexArboricity_four_mul_add_one_le_cor_four`.
* **Sharp bounds for $k \equiv 2, 3, 4, 0 \pmod{5}$**:
  `le_strongEquitableVertexArboricity_four_mul_add_one_of_mod_five_eq_two`,
  `le_strongEquitableVertexArboricity_four_mul_add_one_of_mod_five_eq_three`,
  `strongEquitableVertexArboricity_four_mul_add_one_le_of_mod_five_eq_four`,
  `le_strongEquitableVertexArboricity_four_mul_add_one_of_mod_five_eq_four`,
  `strongEquitableVertexArboricity_four_mul_add_one_le_of_mod_five_eq_zero`,
  `le_strongEquitableVertexArboricity_four_mul_five_add_one`.
* **Recursive upper bounds for $k = 5 m + 1$**:
  `strongEquitableVertexArboricity_four_mul_add_one_le_of_eq_five_mul_add_one_two_le`,
  `strongEquitableVertexArboricity_four_mul_add_one_le_of_eq_five_mul_add_one_odd`,
  `strongEquitableVertexArboricity_four_mul_add_one_le_of_eq_five_mul_add_one_even`.
* **Main $K_{4k+1, 4k+1, 4k+1}$ theorem**:
  `strongEquitableVertexArboricity_four_mul_add_one_eq_of_mod_five_eq_two`,
  `strongEquitableVertexArboricity_four_mul_add_one_eq_of_mod_five_eq_three`,
  `strongEquitableVertexArboricity_four_mul_add_one_eq_of_mod_five_eq_four`,
  `strongEquitableVertexArboricity_four_mul_five_add_one_eq`,
  `strongEquitableVertexArboricity_four_mul_add_one_le_thm3_v_odd`,
  `strongEquitableVertexArboricity_four_mul_add_one_le_thm3_v_even`.

## Source correspondence

Corresponds to Section 1 (Theorem 3) and Section 3.3 of `main.tex` (`arXiv:1506.03530v1`):

* Proposition 3 (Section 3.3):
  `strongEquitableVertexArboricity_four_mul_add_one_le_of_five_mul_add_one_le`.
* Corollary 2(i)–(iv) (Section 3.3):
  `strongEquitableVertexArboricity_four_mul_add_one_le_cor_one`,
  `strongEquitableVertexArboricity_four_mul_add_one_le_cor_two`,
  `strongEquitableVertexArboricity_four_mul_add_one_le_cor_three`,
  `strongEquitableVertexArboricity_four_mul_add_one_le_cor_four`.
* Lemmas 11–16 (Section 3.3):
  `le_strongEquitableVertexArboricity_four_mul_add_one_of_mod_five_eq_two`,
  `le_strongEquitableVertexArboricity_four_mul_add_one_of_mod_five_eq_three`,
  `strongEquitableVertexArboricity_four_mul_add_one_le_of_mod_five_eq_four`,
  `le_strongEquitableVertexArboricity_four_mul_add_one_of_mod_five_eq_four`,
  `strongEquitableVertexArboricity_four_mul_add_one_le_of_mod_five_eq_zero`,
  `le_strongEquitableVertexArboricity_four_mul_five_add_one`.
* Lemmas 17–19 (Section 3.3):
  `strongEquitableVertexArboricity_four_mul_add_one_le_of_eq_five_mul_add_one_two_le`,
  `strongEquitableVertexArboricity_four_mul_add_one_le_of_eq_five_mul_add_one_odd`,
  `strongEquitableVertexArboricity_four_mul_add_one_le_of_eq_five_mul_add_one_even`.
* Theorem 3(i)–(v) (Section 1 & Section 3.3):
  `strongEquitableVertexArboricity_four_mul_add_one_eq_of_mod_five_eq_two`,
  `strongEquitableVertexArboricity_four_mul_add_one_eq_of_mod_five_eq_three`,
  `strongEquitableVertexArboricity_four_mul_add_one_eq_of_mod_five_eq_four`,
  `strongEquitableVertexArboricity_four_mul_five_add_one_eq`,
  `strongEquitableVertexArboricity_four_mul_add_one_le_thm3_v_odd`,
  `strongEquitableVertexArboricity_four_mul_add_one_le_thm3_v_even`.

## Formalization notes

In `main.tex` (`arXiv:1506.03530v1`), Lemma 16 and Theorem 3(iv) state
$\mathrm{va}_3^\equiv(K_{4k+1, 4k+1, 4k+1}) \ge 12 k / 5$ (and hence $= 12 k / 5$) for every
positive $k \equiv 0 \pmod{5}$ ($k = 5 m + 5$). At $t = 12 m + 11$, the fiber-count system
$c_5 + c_6 = 12 m + 11$, $5 c_5 + 6 c_6 = 60 m + 63$ has unique solution $c_5 = 12 m + 3$,
$c_6 = 8$. For the base case $m = 0$ ($k = 5$, $n = 21$), $6 \cdot 6 = 36 > 21$ prevents placing
six size-$6$ color classes inside one part, so the lower bound holds sharply
(`le_strongEquitableVertexArboricity_four_mul_five_add_one`,
`strongEquitableVertexArboricity_four_mul_five_add_one_eq`). For $m \ge 1$ ($k \ge 10$), however,
the per-part split $(b_0, b_1, b_2) = (6, 1, 1)$ and $(a_0, a_1, a_2) = (4 m - 3, 4 m + 3, 4 m + 3)$
realizes an equitable $(12 m + 11, 3)$-tree-coloring (and at $k = 10$,
$\mathrm{va}_3^\equiv(K_{41, 41, 41}) \le 21 < 24$); the counterexamples and sharp $k \ge 10$ bounds
are formalized in `Papers.arxiv_1506_03530.Errata` and documented in `README.md`
(`## Formalization Notes`). In addition, the proofs of Lemmas 18 and 19 cite Lemma 13 where
Lemma 17 is used, and the $q = 2$ case of Lemma 19 follows directly from Lemma 18 applied at
$q - 1 = 1$.
-/

@[expose] public section

namespace Papers.arxiv_1506_03530

open SimpleGraph

/-! ### 1. General $k \ge 5 m + 1$ Upper Bound and Residue Corollaries -/

private lemma strongEquitableVertexArboricity_four_mul_add_one_step_of_part_split
    {n h s : ℕ} (hh : 1 ≤ h)
    (htop : (completeEquipartiteGraph 3 n).strongEquitableVertexArboricity 3 ≤ 3 * (h + 1))
    (hlo : s * (h + 1) ≤ n) (hhi : n ≤ (s + 1) * h) :
    (completeEquipartiteGraph 3 n).strongEquitableVertexArboricity 3 ≤ 3 * h := by
  have hb0 : s * h ≤ n ∧ n ≤ (s + 1) * h := ⟨(Nat.mul_le_mul_left s (by omega)).trans hlo, hhi⟩
  have hb1 : s * (h + 1) ≤ n ∧ n ≤ (s + 1) * (h + 1) :=
    ⟨hlo, hhi.trans (Nat.mul_le_mul_left (s + 1) (by omega))⟩
  exact strongEquitableVertexArboricity_completeEquipartiteGraph_three_le_mul hh htop
    (equitablyTreeColorable_three_of_part_split 3 (by omega) hh hh (by omega) hb1 hb0 hb0)
    (equitablyTreeColorable_three_of_part_split 3 (by omega) (by omega) hh (by omega) hb1 hb1 hb0)

/-- If `5 * m + 1 ≤ k`, then the strong equitable vertex `3`-arboricity of
`completeEquipartiteGraph 3 (4 * k + 1)` ($K_{4k+1, 4k+1, 4k+1}$) is at most `3 * k - 3 * m`. -/
theorem strongEquitableVertexArboricity_four_mul_add_one_le_of_five_mul_add_one_le
    {k m : ℕ} (hkm : 5 * m + 1 ≤ k) :
    (completeEquipartiteGraph 3 (4 * k + 1)).strongEquitableVertexArboricity 3 ≤
      3 * k - 3 * m := by
  induction m with
  | zero =>
    exact (strongEquitableVertexArboricity_three_le_three_mul_div (4 * k + 1) (by omega)).trans
      (by omega)
  | succ m ih =>
    have hstep := strongEquitableVertexArboricity_four_mul_add_one_step_of_part_split
      (n := 4 * k + 1) (h := k - (m + 1)) (s := 4) (by omega)
      ((ih (by omega)).trans (by omega)) (by omega) (by omega)
    exact hstep.trans (by omega)

/-- If `k % 5 = 2`, then
`(completeEquipartiteGraph 3 (4 * k + 1)).strongEquitableVertexArboricity 3 ≤ (12 * k + 6) / 5`. -/
theorem strongEquitableVertexArboricity_four_mul_add_one_le_cor_one
    {k : ℕ} (hmod : k % 5 = 2) :
    (completeEquipartiteGraph 3 (4 * k + 1)).strongEquitableVertexArboricity 3 ≤
      (12 * k + 6) / 5 :=
  (strongEquitableVertexArboricity_four_mul_add_one_le_of_five_mul_add_one_le
    (m := k / 5) (by omega)).trans (by omega)

/-- If `k % 5 = 3`, then
`(completeEquipartiteGraph 3 (4 * k + 1)).strongEquitableVertexArboricity 3 ≤ (12 * k + 9) / 5`. -/
theorem strongEquitableVertexArboricity_four_mul_add_one_le_cor_two
    {k : ℕ} (hmod : k % 5 = 3) :
    (completeEquipartiteGraph 3 (4 * k + 1)).strongEquitableVertexArboricity 3 ≤
      (12 * k + 9) / 5 :=
  (strongEquitableVertexArboricity_four_mul_add_one_le_of_five_mul_add_one_le
    (m := k / 5) (by omega)).trans (by omega)

/-- If `k % 5 = 4`, then
`(completeEquipartiteGraph 3 (4 * k + 1)).strongEquitableVertexArboricity 3 ≤ (12 * k + 12) / 5`. -/
theorem strongEquitableVertexArboricity_four_mul_add_one_le_cor_three
    {k : ℕ} (hmod : k % 5 = 4) :
    (completeEquipartiteGraph 3 (4 * k + 1)).strongEquitableVertexArboricity 3 ≤
      (12 * k + 12) / 5 :=
  (strongEquitableVertexArboricity_four_mul_add_one_le_of_five_mul_add_one_le
    (m := k / 5) (by omega)).trans (by omega)

/-- If `0 < k` and `k % 5 = 0`, then
`(completeEquipartiteGraph 3 (4 * k + 1)).strongEquitableVertexArboricity 3 ≤ (12 * k + 15) / 5`. -/
theorem strongEquitableVertexArboricity_four_mul_add_one_le_cor_four
    {k : ℕ} (hk : 0 < k) (hmod : k % 5 = 0) :
    (completeEquipartiteGraph 3 (4 * k + 1)).strongEquitableVertexArboricity 3 ≤
      (12 * k + 15) / 5 :=
  (strongEquitableVertexArboricity_four_mul_add_one_le_of_five_mul_add_one_le
    (m := k / 5 - 1) (by omega)).trans (by omega)

/-! ### 2. Lower and Sharp Upper Bounds for $k \equiv 2, 3, 4, 0 \pmod{5}$ -/

private lemma not_equitablyTreeColorable_four_mul_add_one_of_quot_five {n t r : ℕ}
    (ht : 1 ≤ t) (hdiv_eq : 5 * t + r = 3 * n) (hr : r < t)
    (hobs : ∀ a₀ a₁ a₂ b₀ b₁ b₂ : ℕ,
      5 * a₀ + 6 * b₀ = n → 5 * a₁ + 6 * b₁ = n → 5 * a₂ + 6 * b₂ = n →
      b₀ + b₁ + b₂ = r → False) :
    ¬ (completeEquipartiteGraph 3 n).EquitablyTreeColorable t 3 := by
  intro hcol
  have hdiv : 3 * n / t = 5 := Nat.div_eq_of_lt_le (by omega) (by omega)
  have hrem : 3 * n % t = r := by
    have hdm := Nat.div_add_mod (3 * n) t
    rw [hdiv] at hdm
    omega
  obtain ⟨a, b, hpart, -, hbsum⟩ :=
    exists_part_counts_of_equitablyTreeColorable_three_of_five_mul_le ht (by omega) hcol
  have h0 := hpart 0; have h1 := hpart 1; have h2 := hpart 2
  rw [hdiv] at h0 h1 h2
  rw [hrem] at hbsum
  exact hobs (a 0) (a 1) (a 2) (b 0) (b 1) (b 2) h0 h1 h2 hbsum

/-- If `k % 5 = 2`, then
`(12 * k + 6) / 5 ≤ (completeEquipartiteGraph 3 (4 * k + 1)).strongEquitableVertexArboricity 3`. -/
theorem le_strongEquitableVertexArboricity_four_mul_add_one_of_mod_five_eq_two
    {k : ℕ} (hmod : k % 5 = 2) :
    (12 * k + 6) / 5 ≤
      (completeEquipartiteGraph 3 (4 * k + 1)).strongEquitableVertexArboricity 3 := by
  have hlt := lt_strongEquitableVertexArboricity_of_not_equitablyTreeColorable
    (not_equitablyTreeColorable_four_mul_add_one_of_quot_five
      (n := 4 * k + 1) (t := 12 * (k / 5) + 5) (r := 2)
      (by omega) (by omega) (by omega) fun _ _ _ _ _ _ h0 _ _ hb ↦ by omega)
  omega

/-- If `k % 5 = 3`, then
`(12 * k + 9) / 5 ≤ (completeEquipartiteGraph 3 (4 * k + 1)).strongEquitableVertexArboricity 3`. -/
theorem le_strongEquitableVertexArboricity_four_mul_add_one_of_mod_five_eq_three
    {k : ℕ} (hmod : k % 5 = 3) :
    (12 * k + 9) / 5 ≤
      (completeEquipartiteGraph 3 (4 * k + 1)).strongEquitableVertexArboricity 3 := by
  have hlt := lt_strongEquitableVertexArboricity_of_not_equitablyTreeColorable
    (not_equitablyTreeColorable_three_of_single_four_class
      (n := 4 * k + 1) (t := 12 * (k / 5) + 8) (by omega) (by omega) (by omega))
  omega

/-- If `k % 5 = 4`, then
`(completeEquipartiteGraph 3 (4 * k + 1)).strongEquitableVertexArboricity 3 ≤ (12 * k + 7) / 5`. -/
theorem strongEquitableVertexArboricity_four_mul_add_one_le_of_mod_five_eq_four
    {k : ℕ} (hmod : k % 5 = 4) :
    (completeEquipartiteGraph 3 (4 * k + 1)).strongEquitableVertexArboricity 3 ≤
      (12 * k + 7) / 5 := by
  set m := k / 5
  have hstep := strongEquitableVertexArboricity_completeEquipartiteGraph_three_le_add_two
    (n := 4 * k + 1) (k := 3) (h := 4 * m + 3)
    ((strongEquitableVertexArboricity_four_mul_add_one_le_cor_three hmod).trans (by omega))
    (equitablyTreeColorable_three_of_four_and_five
      (n := 4 * k + 1) (t := 3 * (4 * m + 3) + 2) (c₄ := 4) (c₅ := 12 * m + 7)
      (l₀ := 4 * m + 3) (l₁ := 4 * m + 2) (l₂ := 4 * m + 2)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
  exact hstep.trans (by omega)

/-- If `k % 5 = 4`, then
`(12 * k + 7) / 5 ≤ (completeEquipartiteGraph 3 (4 * k + 1)).strongEquitableVertexArboricity 3`. -/
theorem le_strongEquitableVertexArboricity_four_mul_add_one_of_mod_five_eq_four
    {k : ℕ} (hmod : k % 5 = 4) :
    (12 * k + 7) / 5 ≤
      (completeEquipartiteGraph 3 (4 * k + 1)).strongEquitableVertexArboricity 3 := by
  have hlt := lt_strongEquitableVertexArboricity_of_not_equitablyTreeColorable
    (not_equitablyTreeColorable_four_mul_add_one_of_quot_five
      (n := 4 * k + 1) (t := 12 * (k / 5) + 10) (r := 1)
      (by omega) (by omega) (by omega) fun _ _ _ _ _ _ h0 _ _ hb ↦ by omega)
  omega

/-- If `0 < k` and `k % 5 = 0`, then
`(completeEquipartiteGraph 3 (4 * k + 1)).strongEquitableVertexArboricity 3 ≤ 12 * k / 5`. -/
theorem strongEquitableVertexArboricity_four_mul_add_one_le_of_mod_five_eq_zero
    {k : ℕ} (hk : 0 < k) (hmod : k % 5 = 0) :
    (completeEquipartiteGraph 3 (4 * k + 1)).strongEquitableVertexArboricity 3 ≤ 12 * k / 5 := by
  set m := k / 5 - 1
  have hstep := strongEquitableVertexArboricity_completeEquipartiteGraph_three_le_mul
    (n := 4 * k + 1) (k := 3) (h := 4 * m + 4) (by omega)
    ((strongEquitableVertexArboricity_four_mul_add_one_le_cor_four hk hmod).trans (by omega))
    (equitablyTreeColorable_three_of_four_and_five
      (n := 4 * k + 1) (t := 3 * (4 * m + 4) + 1) (c₄ := 2) (c₅ := 12 * m + 11)
      (l₀ := 4 * m + 3) (l₁ := 4 * m + 4) (l₂ := 4 * m + 4)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
    (equitablyTreeColorable_three_of_four_and_five
      (n := 4 * k + 1) (t := 3 * (4 * m + 4) + 2) (c₄ := 7) (c₅ := 12 * m + 7)
      (l₀ := 4 * m + 3) (l₁ := 4 * m + 2) (l₂ := 4 * m + 2)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
  exact hstep.trans (by omega)

/-- Sharp lower bound at `k = 5` ($K_{21, 21, 21}$):
`12 * 5 / 5 ≤ (completeEquipartiteGraph 3 (4 * 5 + 1)).strongEquitableVertexArboricity 3`. -/
theorem le_strongEquitableVertexArboricity_four_mul_five_add_one :
    12 * 5 / 5 ≤ (completeEquipartiteGraph 3 (4 * 5 + 1)).strongEquitableVertexArboricity 3 :=
  lt_strongEquitableVertexArboricity_of_not_equitablyTreeColorable
    (not_equitablyTreeColorable_four_mul_add_one_of_quot_five
      (n := 4 * 5 + 1) (t := 11) (r := 8)
      (by omega) (by omega) (by omega) fun _ _ _ _ _ _ h0 h1 h2 hb ↦ by omega)

/-! ### 3. Recursive Upper Bounds for $k = 5 m + 1$ -/

/-- If `k = 5 * m + 1` and `2 ≤ m`, then
`(completeEquipartiteGraph 3 (4 * k + 1)).strongEquitableVertexArboricity 3 ≤ 12 * m`. -/
theorem strongEquitableVertexArboricity_four_mul_add_one_le_of_eq_five_mul_add_one_two_le
    {k m : ℕ} (hk : k = 5 * m + 1) (hm : 2 ≤ m) :
    (completeEquipartiteGraph 3 (4 * k + 1)).strongEquitableVertexArboricity 3 ≤ 12 * m := by
  have hstep := strongEquitableVertexArboricity_four_mul_add_one_step_of_part_split
    (n := 4 * k + 1) (h := 4 * m) (s := 5) (by omega)
    ((strongEquitableVertexArboricity_four_mul_add_one_le_of_five_mul_add_one_le
      (m := m) (by omega)).trans (by omega))
    (by omega) (by omega)
  exact hstep.trans (by omega)

/-- If `k = 5 * m + 1`, `2 * q + 1 ≤ m`, and `1 ≤ q`, then
`(completeEquipartiteGraph 3 (4 * k + 1)).strongEquitableVertexArboricity 3 ≤ 12 * m - 3 * q`. -/
theorem strongEquitableVertexArboricity_four_mul_add_one_le_of_eq_five_mul_add_one_odd
    {k m q : ℕ} (hk : k = 5 * m + 1) (hm : 2 * q + 1 ≤ m) (hq : 1 ≤ q) :
    (completeEquipartiteGraph 3 (4 * k + 1)).strongEquitableVertexArboricity 3 ≤
      12 * m - 3 * q := by
  induction q, hq using Nat.le_induction with
  | base =>
    have hstep := strongEquitableVertexArboricity_four_mul_add_one_step_of_part_split
      (n := 4 * k + 1) (h := 4 * m - 1) (s := 5) (by omega)
      ((strongEquitableVertexArboricity_four_mul_add_one_le_of_eq_five_mul_add_one_two_le
        hk (by omega)).trans (by omega))
      (by omega) (by omega)
    exact hstep.trans (by omega)
  | succ q hq1 ih =>
    have hstep := strongEquitableVertexArboricity_four_mul_add_one_step_of_part_split
      (n := 4 * k + 1) (h := 4 * m - (q + 1)) (s := 5) (by omega)
      ((ih (by omega)).trans (by omega))
      (by omega) (by omega)
    exact hstep.trans (by omega)

/-- If `k = 5 * m + 1` and `2 * q ≤ m`, then
`(completeEquipartiteGraph 3 (4 * k + 1)).strongEquitableVertexArboricity 3 ≤ 12 * m - 3 * q + 3`.
-/
theorem strongEquitableVertexArboricity_four_mul_add_one_le_of_eq_five_mul_add_one_even
    {k m q : ℕ} (hk : k = 5 * m + 1) (hm : 2 * q ≤ m) :
    (completeEquipartiteGraph 3 (4 * k + 1)).strongEquitableVertexArboricity 3 ≤
      12 * m - 3 * q + 3 := by
  rcases q with _ | _ | q
  · exact (strongEquitableVertexArboricity_four_mul_add_one_le_of_five_mul_add_one_le
      (m := m) (by omega)).trans (by omega)
  · exact (strongEquitableVertexArboricity_four_mul_add_one_le_of_eq_five_mul_add_one_two_le
      hk (by omega)).trans (by omega)
  · exact (strongEquitableVertexArboricity_four_mul_add_one_le_of_eq_five_mul_add_one_odd
      hk (q := q + 1) (by omega) (by omega)).trans (by omega)

/-! ### 4. Main Theorem on $K_{4k+1, 4k+1, 4k+1}$ -/

/-- For every positive integer `k` with `k % 5 = 2`,
`(completeEquipartiteGraph 3 (4 * k + 1)).strongEquitableVertexArboricity 3 = (12 * k + 6) / 5`. -/
theorem strongEquitableVertexArboricity_four_mul_add_one_eq_of_mod_five_eq_two
    {k : ℕ} (hk : 0 < k) (hmod : k % 5 = 2) :
    (completeEquipartiteGraph 3 (4 * k + 1)).strongEquitableVertexArboricity 3 =
      (12 * k + 6) / 5 := by
  cases k with
  | zero => exact absurd hk (Nat.lt_irrefl 0)
  | succ k =>
    exact le_antisymm (strongEquitableVertexArboricity_four_mul_add_one_le_cor_one hmod)
      (le_strongEquitableVertexArboricity_four_mul_add_one_of_mod_five_eq_two hmod)

/-- For every positive integer `k` with `k % 5 = 3`,
`(completeEquipartiteGraph 3 (4 * k + 1)).strongEquitableVertexArboricity 3 = (12 * k + 9) / 5`. -/
theorem strongEquitableVertexArboricity_four_mul_add_one_eq_of_mod_five_eq_three
    {k : ℕ} (hk : 0 < k) (hmod : k % 5 = 3) :
    (completeEquipartiteGraph 3 (4 * k + 1)).strongEquitableVertexArboricity 3 =
      (12 * k + 9) / 5 := by
  cases k with
  | zero => exact absurd hk (Nat.lt_irrefl 0)
  | succ k =>
    exact le_antisymm (strongEquitableVertexArboricity_four_mul_add_one_le_cor_two hmod)
      (le_strongEquitableVertexArboricity_four_mul_add_one_of_mod_five_eq_three hmod)

/-- For every positive integer `k` with `k % 5 = 4`,
`(completeEquipartiteGraph 3 (4 * k + 1)).strongEquitableVertexArboricity 3 = (12 * k + 7) / 5`. -/
theorem strongEquitableVertexArboricity_four_mul_add_one_eq_of_mod_five_eq_four
    {k : ℕ} (hk : 0 < k) (hmod : k % 5 = 4) :
    (completeEquipartiteGraph 3 (4 * k + 1)).strongEquitableVertexArboricity 3 =
      (12 * k + 7) / 5 := by
  cases k with
  | zero => exact absurd hk (Nat.lt_irrefl 0)
  | succ k =>
    exact le_antisymm (strongEquitableVertexArboricity_four_mul_add_one_le_of_mod_five_eq_four hmod)
      (le_strongEquitableVertexArboricity_four_mul_add_one_of_mod_five_eq_four hmod)

/-- Exact evaluation at `k = 5` ($K_{21, 21, 21}$):
`(completeEquipartiteGraph 3 (4 * 5 + 1)).strongEquitableVertexArboricity 3 = 12 * 5 / 5`. -/
theorem strongEquitableVertexArboricity_four_mul_five_add_one_eq :
    (completeEquipartiteGraph 3 (4 * 5 + 1)).strongEquitableVertexArboricity 3 = 12 * 5 / 5 :=
  le_antisymm
    (strongEquitableVertexArboricity_four_mul_add_one_le_of_mod_five_eq_zero (by omega) rfl)
    le_strongEquitableVertexArboricity_four_mul_five_add_one

/-- For every positive integer `k` with `k = 5 * m + 1`, `2 * q + 1 ≤ m`, and `1 ≤ q`,
`(completeEquipartiteGraph 3 (4 * k + 1)).strongEquitableVertexArboricity 3 ≤ 12 * m - 3 * q`. -/
theorem strongEquitableVertexArboricity_four_mul_add_one_le_thm3_v_odd
    {k m q : ℕ} (hk_pos : 0 < k) (hk : k = 5 * m + 1) (hm : 2 * q + 1 ≤ m) (hq : 1 ≤ q) :
    (completeEquipartiteGraph 3 (4 * k + 1)).strongEquitableVertexArboricity 3 ≤
      12 * m - 3 * q := by
  cases k with
  | zero => exact absurd hk_pos (Nat.lt_irrefl 0)
  | succ k =>
    exact strongEquitableVertexArboricity_four_mul_add_one_le_of_eq_five_mul_add_one_odd hk hm hq

/-- For every positive integer `k` with `k = 5 * m + 1` and `2 * q ≤ m`,
`(completeEquipartiteGraph 3 (4 * k + 1)).strongEquitableVertexArboricity 3 ≤ 12 * m - 3 * q + 3`.
-/
theorem strongEquitableVertexArboricity_four_mul_add_one_le_thm3_v_even
    {k m q : ℕ} (hk_pos : 0 < k) (hk : k = 5 * m + 1) (hm : 2 * q ≤ m) :
    (completeEquipartiteGraph 3 (4 * k + 1)).strongEquitableVertexArboricity 3 ≤
      12 * m - 3 * q + 3 := by
  cases k with
  | zero => exact absurd hk_pos (Nat.lt_irrefl 0)
  | succ k =>
    exact strongEquitableVertexArboricity_four_mul_add_one_le_of_eq_five_mul_add_one_even hk hm

end Papers.arxiv_1506_03530
