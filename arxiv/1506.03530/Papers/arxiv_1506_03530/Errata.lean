module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiwei Guo, Haixing Zhao, and Yaping Mao,
   "On the equitable vertex arboricity of complete tripartite graphs", arXiv:1506.03530 (v1,
   2015-06-10), https://arxiv.org/abs/1506.03530v1. Original paper copyright (c) 2015 the authors,
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see Sections 5-6 of https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_1506_03530.Preliminary

/-!
# Statement Discrepancies, Strengthened Bounds, and Witnesses (`arXiv:1506.03530v1`)

This module formalizes standing-assumption-compliant counterexamples, direct refutations of the
$c_6 = 8$ obstruction steps, strengthened general upper bounds, and sharp $\leftrightarrow$
characterizations for the three parallel statement discrepancies in `arXiv:1506.03530v1`, together
with concrete non-degenerate intended-domain witnesses for the parameterized upper bounds:

1. **Discrepancy 1 ($K_{4k, 4k, 4k}$ with $k \equiv 4 \pmod{5}$)**:
   for $k = 5m + 4$ with $m \ge 1$ ($k \ge 9$), partitioning the three parts of
   $K_{20m+16, 20m+16, 20m+16}$ into $(4m + 2, 4m + 3, 4m + 3)$ and $(4m + 2, 4m + 2, 4m + 3)$
   equitable fibers of sizes $5$ and $6$ yields proper equitable $(12m + 8)$- and
   $(12m + 7)$-colorings, strengthening the upper bound to
   $\mathrm{va}_3^\equiv(K_{4k, 4k, 4k}) \le (12k - 18) / 5$. On the smallest counterexample
   $k = 9$ ($K_{36, 36, 36}$),
   $\mathrm{va}_3^\equiv(K_{36, 36, 36}) = 18 < 21 = (12 \cdot 9 - 3) / 5$, and equality
   $\mathrm{va}_3^\equiv(K_{4k, 4k, 4k}) = (12k - 3) / 5$ holds if and only if $k = 4$.
2. **Discrepancy 2 ($K_{4k+1, 4k+1, 4k+1}$ with $k \equiv 0 \pmod{5}$)**:
   for $k = 5m + 5$ with $m \ge 1$ ($k \ge 10$), partitioning the parts of
   $K_{20m+21, 20m+21, 20m+21}$ into $(4m + 3, 4m + 4, 4m + 4)$ and $(4m + 3, 4m + 3, 4m + 4)$
   equitable fibers yields proper equitable $(12m + 11)$- and $(12m + 10)$-colorings and proves
   $\mathrm{va}_3^\equiv(K_{4k+1, 4k+1, 4k+1}) \le (12k - 15) / 5$. On $k = 10$ ($K_{41, 41, 41}$),
   $\mathrm{va}_3^\equiv(K_{41, 41, 41}) = 21 < 24 = 12 \cdot 10 / 5$, and equality
   $\mathrm{va}_3^\equiv(K_{4k+1, 4k+1, 4k+1}) = 12k / 5$ holds if and only if $k = 5$.
3. **Discrepancy 3 ($K_{4k+2, 4k+2, 4k+2}$ with $k \equiv 1 \pmod{5}$)**:
   for $k = 5m + 6$ with $m \ge 1$ ($k \ge 11$), partitioning the parts of
   $K_{20m+26, 20m+26, 20m+26}$ into $(4m + 4, 4m + 5, 4m + 5)$ and $(4m + 4, 4m + 4, 4m + 5)$
   equitable fibers yields proper equitable $(12m + 14)$- and $(12m + 13)$-colorings and proves
   $\mathrm{va}_3^\equiv(K_{4k+2, 4k+2, 4k+2}) \le (12k - 12) / 5$. On $k = 11$ ($K_{46, 46, 46}$),
   $\mathrm{va}_3^\equiv(K_{46, 46, 46}) = 24 < 27 = (12 \cdot 11 + 3) / 5$, and equality
   $\mathrm{va}_3^\equiv(K_{4k+2, 4k+2, 4k+2}) = (12k + 3) / 5$ holds for $k \ne 1$ if and only if
   $k = 6$ (and across all $k > 0$ with $k \equiv 1 \pmod{5}$ if and only if $k = 1 \vee k = 6$).
4. **Concrete non-degenerate parameterized-bound witnesses**:
   explicit evaluations and joint witness theorems on $K_{200, 200, 200}$ ($k = 50, m = 10, q = 4$),
   $K_{45, 45, 45}$ ($k = 11, m = 2, q = 1$), $K_{65, 65, 65}$ ($k = 16, m = 3, q = 1$),
   $K_{50, 50, 50}$ ($k = 12, m = 2, q = 1$), and $K_{70, 70, 70}$ ($k = 17, m = 3, q = 1$).

## Main declarations

* **Discrepancy 1 ($n = 4k$, $k \equiv 4 \pmod{5}$)**:
  `equitablyColorable_four_mul_five_mul_add_four_eight`,
  `equitablyTreeColorable_four_mul_five_mul_add_four_eight`,
  `equitablyColorable_four_mul_five_mul_add_four_seven`,
  `strongEquitableVertexArboricity_four_mul_le_repaired_of_nine_le`,
  `strongEquitableVertexArboricity_three_thirtySix`, `counterexample_lemma6_theorem2_iv`,
  `strongEquitableVertexArboricity_four_mul_eq_iff_of_mod_five_eq_four`.
* **Discrepancy 2 ($n = 4k + 1$, $k \equiv 0 \pmod{5}$)**:
  `equitablyColorable_four_mul_add_one_five_mul_add_five_eleven`,
  `equitablyTreeColorable_four_mul_add_one_five_mul_add_five_eleven`,
  `equitablyColorable_four_mul_add_one_five_mul_add_five_ten`,
  `strongEquitableVertexArboricity_four_mul_add_one_le_repaired_of_ten_le`,
  `strongEquitableVertexArboricity_three_fortyOne`, `counterexample_lemma16_theorem3_iv`,
  `strongEquitableVertexArboricity_four_mul_add_one_eq_iff_of_mod_five_eq_zero`.
* **Discrepancy 3 ($n = 4k + 2$, $k \equiv 1 \pmod{5}$)**:
  `equitablyColorable_four_mul_add_two_five_mul_add_six_fourteen`,
  `equitablyTreeColorable_four_mul_add_two_five_mul_add_six_fourteen`,
  `equitablyColorable_four_mul_add_two_five_mul_add_six_thirteen`,
  `strongEquitableVertexArboricity_four_mul_add_two_le_repaired_of_eleven_le`,
  `strongEquitableVertexArboricity_three_fortySix`, `counterexample_lemma25_theorem4_iv`,
  `strongEquitableVertexArboricity_four_mul_add_two_eq_iff_of_mod_five_eq_one_ne_one`,
  `strongEquitableVertexArboricity_four_mul_add_two_eq_iff_of_mod_five_eq_one`.
* **Concrete intended-domain witnesses**:
  `strongEquitableVertexArboricity_three_twoHundred_le_oneHundredFive`,
  `strongEquitableVertexArboricity_three_fortyFive_le_twentyFour`,
  `strongEquitableVertexArboricity_three_sixtyFive_le_thirtyThree`,
  `strongEquitableVertexArboricity_three_fifty_le_twentySeven`,
  `strongEquitableVertexArboricity_three_seventy_le_thirtySix`,
  `exists_parameterized_bound_witness_twoHundred`,
  `exists_parameterized_bound_witness_fortyFive`,
  `exists_parameterized_bound_witness_sixtyFive`,
  `exists_parameterized_bound_witness_fifty`,
  `exists_parameterized_bound_witness_seventy`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:1506.03530v1`):

* Lemma 6 (Section 3.2) and Theorem 2(iv) (Section 1):
  `equitablyColorable_four_mul_five_mul_add_four_eight`,
  `equitablyTreeColorable_four_mul_five_mul_add_four_eight`,
  `equitablyColorable_four_mul_five_mul_add_four_seven`,
  `strongEquitableVertexArboricity_four_mul_le_repaired_of_nine_le`,
  `strongEquitableVertexArboricity_three_thirtySix`, `counterexample_lemma6_theorem2_iv`,
  `strongEquitableVertexArboricity_four_mul_eq_iff_of_mod_five_eq_four`.
* Lemma 16 (Section 3.3) and Theorem 3(iv) (Section 1):
  `equitablyColorable_four_mul_add_one_five_mul_add_five_eleven`,
  `equitablyTreeColorable_four_mul_add_one_five_mul_add_five_eleven`,
  `equitablyColorable_four_mul_add_one_five_mul_add_five_ten`,
  `strongEquitableVertexArboricity_four_mul_add_one_le_repaired_of_ten_le`,
  `strongEquitableVertexArboricity_three_fortyOne`, `counterexample_lemma16_theorem3_iv`,
  `strongEquitableVertexArboricity_four_mul_add_one_eq_iff_of_mod_five_eq_zero`.
* Lemma 25 (Section 3.4) and Theorem 4(iv) (Section 1):
  `equitablyColorable_four_mul_add_two_five_mul_add_six_fourteen`,
  `equitablyTreeColorable_four_mul_add_two_five_mul_add_six_fourteen`,
  `equitablyColorable_four_mul_add_two_five_mul_add_six_thirteen`,
  `strongEquitableVertexArboricity_four_mul_add_two_le_repaired_of_eleven_le`,
  `strongEquitableVertexArboricity_three_fortySix`, `counterexample_lemma25_theorem4_iv`,
  `strongEquitableVertexArboricity_four_mul_add_two_eq_iff_of_mod_five_eq_one_ne_one`,
  `strongEquitableVertexArboricity_four_mul_add_two_eq_iff_of_mod_five_eq_one`.
* Theorem 2(v), Theorem 3(v), and Theorem 4(v) concrete non-degenerate witnesses:
  `strongEquitableVertexArboricity_three_twoHundred_le_oneHundredFive`,
  `strongEquitableVertexArboricity_three_fortyFive_le_twentyFour`,
  `strongEquitableVertexArboricity_three_sixtyFive_le_thirtyThree`,
  `strongEquitableVertexArboricity_three_fifty_le_twentySeven`,
  `strongEquitableVertexArboricity_three_seventy_le_thirtySix`,
  `exists_parameterized_bound_witness_twoHundred`,
  `exists_parameterized_bound_witness_fortyFive`,
  `exists_parameterized_bound_witness_sixtyFive`,
  `exists_parameterized_bound_witness_fifty`,
  `exists_parameterized_bound_witness_seventy`.

## Formalization notes

In `arXiv:1506.03530v1`, Lemma 6 (lines 585–608), Lemma 16 (lines 902–925), and Lemma 25 (lines
1232–1255) deduce non-existence of equitable $(12m + 8, 3)$-, $(12m + 11, 3)$-, and
$(12m + 14, 3)$-tree-colorings from $c_6 = 8$ and part purity of size-$5$ and size-$6$ color
classes. While the resulting lower bounds hold at $m = 0$ ($k = 4, 5, 6$, where a single part has
fewer than $36$ vertices), for every $m \ge 1$ a part can accommodate six size-$6$ classes via the
distribution $(b_0, b_1, b_2) = (6, 1, 1)$, yielding proper equitable colorings and strictly smaller
values of $\mathrm{va}_3^\equiv$ in Theorems 2(iv), 3(iv), and 4(iv) (starting at
$K_{36, 36, 36}$, $K_{41, 41, 41}$, and $K_{46, 46, 46}$). In addition, line 1367 in the proof
summary of Theorem 4 writes $\frac{12k + 5}{5}$ in place of the Theorem 4(iv) expression
$\frac{12k + 3}{5}$ (and at the excluded case $k = 1$, $\mathrm{va}_3^\equiv(K_{6, 6, 6})$ also
equals $3 = (12 \cdot 1 + 3) / 5$). See `README.md` (`## Formalization Notes`).
-/

@[expose] public section

namespace Papers.arxiv_1506_03530

open SimpleGraph

/-! ### 0. Unified Band-Stepping and Part-Count Obstruction Helpers -/

private lemma strongEquitableVertexArboricity_three_le_mul_of_band {n s h₀ h₁ : ℕ}
    (hh₀ : 1 ≤ h₀) (hle : h₀ ≤ h₁) (hlo : s * h₁ ≤ n) (hhi : n ≤ (s + 1) * h₀)
    (htop : (completeEquipartiteGraph 3 n).strongEquitableVertexArboricity 3 ≤ 3 * h₁) :
    (completeEquipartiteGraph 3 n).strongEquitableVertexArboricity 3 ≤ 3 * h₀ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  induction d with
  | zero => simpa using htop
  | succ d ih =>
    have hstep :
        (completeEquipartiteGraph 3 n).strongEquitableVertexArboricity 3 ≤ 3 * (h₀ + d) := by
      refine strongEquitableVertexArboricity_completeEquipartiteGraph_three_le_mul
        (by omega) (by simpa [Nat.add_assoc] using htop) ?_ ?_
      · exact equitablyTreeColorable_three_of_part_split 3 (t₀ := h₀ + d + 1)
          (t₁ := h₀ + d) (t₂ := h₀ + d) (s := s) (by omega) (by omega) (by omega) (by omega)
          ⟨by nlinarith, by nlinarith⟩ ⟨by nlinarith, by nlinarith⟩ ⟨by nlinarith, by nlinarith⟩
      · exact equitablyTreeColorable_three_of_part_split 3 (t₀ := h₀ + d + 1)
          (t₁ := h₀ + d + 1) (t₂ := h₀ + d) (s := s) (by omega) (by omega) (by omega) (by omega)
          ⟨by nlinarith, by nlinarith⟩ ⟨by nlinarith, by nlinarith⟩ ⟨by nlinarith, by nlinarith⟩
    exact ih (by omega) (by nlinarith) hstep

private lemma strongEquitableVertexArboricity_three_le_mul_of_two_bands {n h₀ h₁ : ℕ}
    (hn : 3 ≤ n) (hh₀ : 1 ≤ h₀) (hle₁ : h₀ ≤ h₁) (hle₂ : h₁ ≤ (n + 1) / 4)
    (hlo₁ : 4 * ((n + 1) / 4) ≤ n) (hhi₁ : n ≤ 5 * h₁)
    (hlo₀ : 5 * h₁ ≤ n) (hhi₀ : n ≤ 6 * h₀) :
    (completeEquipartiteGraph 3 n).strongEquitableVertexArboricity 3 ≤ 3 * h₀ :=
  strongEquitableVertexArboricity_three_le_mul_of_band hh₀ hle₁ hlo₀ hhi₀
    (strongEquitableVertexArboricity_three_le_mul_of_band (hh₀.trans hle₁) hle₂ hlo₁ hhi₁
      (strongEquitableVertexArboricity_three_le_three_mul_div n hn))

private lemma strongEquitableVertexArboricity_five_mul_add_one_le_three_mul {u : ℕ}
    (hu : 3 ≤ u) (hmod : u % 4 ≠ 2) :
    (completeEquipartiteGraph 3 (5 * u + 1)).strongEquitableVertexArboricity 3 ≤ 3 * u := by
  have htop : (completeEquipartiteGraph 3 (5 * u + 1)).strongEquitableVertexArboricity 3 ≤
      3 * (u + 1) :=
    strongEquitableVertexArboricity_three_le_mul_of_band (s := 4) (h₀ := u + 1)
      (h₁ := (5 * u + 2) / 4) (by omega) (by omega) (by omega) (by omega)
      (strongEquitableVertexArboricity_three_le_three_mul_div (5 * u + 1) (by omega))
  refine strongEquitableVertexArboricity_completeEquipartiteGraph_three_le_mul (by omega) htop ?_ ?_
  · exact equitablyTreeColorable_three_of_four_and_five (n := 5 * u + 1) (t := 3 * u + 1)
      (c₄ := 2) (c₅ := 3 * u - 1) (l₀ := u - 1) (l₁ := u) (l₂ := u)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact equitablyTreeColorable_three_of_four_and_five (n := 5 * u + 1) (t := 3 * u + 2)
      (c₄ := 7) (c₅ := 3 * u - 5) (l₀ := u - 1) (l₁ := u - 2) (l₂ := u - 2)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

private lemma add_one_le_strongEquitableVertexArboricity_of_no_part_counts {n t : ℕ}
    (ht : 1 ≤ t) (h5 : 5 * t ≤ 3 * n)
    (hno : ∀ a₀ a₁ a₂ b₀ b₁ b₂ : ℕ,
      (3 * n / t) * a₀ + (3 * n / t + 1) * b₀ = n →
      (3 * n / t) * a₁ + (3 * n / t + 1) * b₁ = n →
      (3 * n / t) * a₂ + (3 * n / t + 1) * b₂ = n →
      a₀ + a₁ + a₂ = t - 3 * n % t →
      b₀ + b₁ + b₂ = 3 * n % t → False) :
    t + 1 ≤ (completeEquipartiteGraph 3 n).strongEquitableVertexArboricity 3 := by
  refine lt_strongEquitableVertexArboricity_of_not_equitablyTreeColorable fun hcol ↦ ?_
  obtain ⟨a, b, hpart, ha, hb⟩ :=
    exists_part_counts_of_equitablyTreeColorable_three_of_five_mul_le ht h5 hcol
  exact hno (a 0) (a 1) (a 2) (b 0) (b 1) (b 2) (hpart 0) (hpart 1) (hpart 2) ha hb

/-! ### 1. Discrepancy 1: $K_{4k, 4k, 4k}$ for $k \equiv 4 \pmod{5}$ -/

/-- For every `1 ≤ m`, `completeEquipartiteGraph 3 (4 * (5 * m + 4))` ($K_{20m+16, 20m+16, 20m+16}$)
is properly equitably `(12 * m + 8)`-colorable by splitting the three parts into `4 * m + 2`,
`4 * m + 3`, and `4 * m + 3` fibers of sizes `5` and `6`. -/
theorem equitablyColorable_four_mul_five_mul_add_four_eight {m : ℕ} (hm : 1 ≤ m) :
    (completeEquipartiteGraph 3 (4 * (5 * m + 4))).EquitablyColorable (12 * m + 8) :=
  equitablyColorable_three_of_part_split (t₀ := 4 * m + 2) (t₁ := 4 * m + 3) (t₂ := 4 * m + 3)
    (s := 5) (by omega) (by omega) (by omega) (by omega) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
    ⟨by omega, by omega⟩

/-- For every `1 ≤ m`, `completeEquipartiteGraph 3 (4 * (5 * m + 4))` admits an equitable
`(12 * m + 8, 3)`-tree-coloring. -/
theorem equitablyTreeColorable_four_mul_five_mul_add_four_eight {m : ℕ} (hm : 1 ≤ m) :
    (completeEquipartiteGraph 3 (4 * (5 * m + 4))).EquitablyTreeColorable (12 * m + 8) 3 :=
  (equitablyTreeColorable_zero_iff.mpr
    (equitablyColorable_four_mul_five_mul_add_four_eight hm)).mono_degree (by omega)

/-- For every `1 ≤ m`, `completeEquipartiteGraph 3 (4 * (5 * m + 4))` is properly equitably
`(12 * m + 7)`-colorable by splitting the three parts into `4 * m + 2`, `4 * m + 2`, and
`4 * m + 3` fibers of sizes `5` and `6`. -/
theorem equitablyColorable_four_mul_five_mul_add_four_seven {m : ℕ} (hm : 1 ≤ m) :
    (completeEquipartiteGraph 3 (4 * (5 * m + 4))).EquitablyColorable (12 * m + 7) :=
  equitablyColorable_three_of_part_split (t₀ := 4 * m + 2) (t₁ := 4 * m + 2) (t₂ := 4 * m + 3)
    (s := 5) (by omega) (by omega) (by omega) (by omega) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
    ⟨by omega, by omega⟩

/-- Strengthened upper bound for `k % 5 = 4` with `9 ≤ k`:
`(completeEquipartiteGraph 3 (4 * k)).strongEquitableVertexArboricity 3 ≤ (12 * k - 18) / 5`. -/
theorem strongEquitableVertexArboricity_four_mul_le_repaired_of_nine_le {k : ℕ}
    (hmod : k % 5 = 4) (hk : 9 ≤ k) :
    (completeEquipartiteGraph 3 (4 * k)).strongEquitableVertexArboricity 3 ≤ (12 * k - 18) / 5 := by
  set m := k / 5
  have hm : 1 ≤ m := by omega
  have hn : 4 * k = 4 * (5 * m + 4) := by omega
  have hbound : (12 * k - 18) / 5 = 3 * (4 * m + 2) := by omega
  have htop :
      (completeEquipartiteGraph 3 (4 * (5 * m + 4))).strongEquitableVertexArboricity 3 ≤
        3 * (4 * m + 2 + 1) := by
    rw [show 4 * (5 * m + 4) = 5 * (4 * m + 3) + 1 from by omega,
      show 3 * (4 * m + 2 + 1) = 3 * (4 * m + 3) from by omega]
    exact strongEquitableVertexArboricity_five_mul_add_one_le_three_mul (u := 4 * m + 3)
      (by omega) (by omega)
  rw [hn, hbound]
  refine strongEquitableVertexArboricity_completeEquipartiteGraph_three_le_mul (by omega) htop ?_ ?_
  · rw [show 3 * (4 * m + 2) + 1 = 12 * m + 7 from by omega]
    exact (equitablyTreeColorable_zero_iff.mpr
      (equitablyColorable_four_mul_five_mul_add_four_seven hm)).mono_degree (by omega)
  · rw [show 3 * (4 * m + 2) + 2 = 12 * m + 8 from by omega]
    exact equitablyTreeColorable_four_mul_five_mul_add_four_eight hm

/-- Exact strong equitable vertex `3`-arboricity of $K_{36, 36, 36}$ (`k = 9`):
`(completeEquipartiteGraph 3 36).strongEquitableVertexArboricity 3 = 18`. -/
theorem strongEquitableVertexArboricity_three_thirtySix :
    (completeEquipartiteGraph 3 36).strongEquitableVertexArboricity 3 = 18 :=
  le_antisymm
    (strongEquitableVertexArboricity_four_mul_le_repaired_of_nine_le (k := 9) rfl (by omega))
    (add_one_le_strongEquitableVertexArboricity_of_no_part_counts (n := 36) (t := 17)
      (by omega) (by omega) (by intro a₀ a₁ a₂ b₀ b₁ b₂; omega))

/-- Standing-assumption-compliant counterexample to the unamended `k % 5 = 4` formula on
$K_{4k, 4k, 4k}$: there exists `k > 0` with `k % 5 = 4` for which
`(completeEquipartiteGraph 3 (4 * k)).strongEquitableVertexArboricity 3 < (12 * k - 3) / 5`. -/
theorem counterexample_lemma6_theorem2_iv :
    ∃ k : ℕ, 0 < k ∧ k % 5 = 4 ∧
      (completeEquipartiteGraph 3 (4 * k)).strongEquitableVertexArboricity 3 < (12 * k - 3) / 5 :=
  ⟨9, by omega, rfl, by simp [strongEquitableVertexArboricity_three_thirtySix]⟩

private lemma strongEquitableVertexArboricity_three_sixteen :
    (completeEquipartiteGraph 3 16).strongEquitableVertexArboricity 3 = 9 :=
  le_antisymm
    (strongEquitableVertexArboricity_five_mul_add_one_le_three_mul (u := 3) (by omega) (by omega))
    (add_one_le_strongEquitableVertexArboricity_of_no_part_counts (n := 16) (t := 8)
      (by omega) (by omega) (by intro a₀ a₁ a₂ b₀ b₁ b₂; omega))

/-- Sharp characterization for `0 < k` with `k % 5 = 4`:
`(completeEquipartiteGraph 3 (4 * k)).strongEquitableVertexArboricity 3 = (12 * k - 3) / 5` holds
if and only if `k = 4`. -/
theorem strongEquitableVertexArboricity_four_mul_eq_iff_of_mod_five_eq_four {k : ℕ}
    (hk : 0 < k) (hmod : k % 5 = 4) :
    (completeEquipartiteGraph 3 (4 * k)).strongEquitableVertexArboricity 3 = (12 * k - 3) / 5 ↔
      k = 4 := by
  refine ⟨fun heq ↦ ?_, ?_⟩
  · by_contra hne
    have hle := strongEquitableVertexArboricity_four_mul_le_repaired_of_nine_le hmod (by omega)
    omega
  · rintro rfl
    exact strongEquitableVertexArboricity_three_sixteen

/-! ### 2. Discrepancy 2: $K_{4k+1, 4k+1, 4k+1}$ for $k \equiv 0 \pmod{5}$ -/

/-- For every `1 ≤ m`, `completeEquipartiteGraph 3 (4 * (5 * m + 5) + 1)`
($K_{20m+21, 20m+21, 20m+21}$) is properly equitably `(12 * m + 11)`-colorable by splitting the
three parts into `4 * m + 3`, `4 * m + 4`, and `4 * m + 4` fibers of sizes `5` and `6`. -/
theorem equitablyColorable_four_mul_add_one_five_mul_add_five_eleven {m : ℕ} (hm : 1 ≤ m) :
    (completeEquipartiteGraph 3 (4 * (5 * m + 5) + 1)).EquitablyColorable (12 * m + 11) :=
  equitablyColorable_three_of_part_split (t₀ := 4 * m + 3) (t₁ := 4 * m + 4) (t₂ := 4 * m + 4)
    (s := 5) (by omega) (by omega) (by omega) (by omega) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
    ⟨by omega, by omega⟩

/-- For every `1 ≤ m`, `completeEquipartiteGraph 3 (4 * (5 * m + 5) + 1)` admits an equitable
`(12 * m + 11, 3)`-tree-coloring. -/
theorem equitablyTreeColorable_four_mul_add_one_five_mul_add_five_eleven {m : ℕ} (hm : 1 ≤ m) :
    (completeEquipartiteGraph 3 (4 * (5 * m + 5) + 1)).EquitablyTreeColorable (12 * m + 11) 3 :=
  (equitablyTreeColorable_zero_iff.mpr
    (equitablyColorable_four_mul_add_one_five_mul_add_five_eleven hm)).mono_degree (by omega)

/-- For every `1 ≤ m`, `completeEquipartiteGraph 3 (4 * (5 * m + 5) + 1)` is properly equitably
`(12 * m + 10)`-colorable by splitting the three parts into `4 * m + 3`, `4 * m + 3`, and
`4 * m + 4` fibers of sizes `5` and `6`. -/
theorem equitablyColorable_four_mul_add_one_five_mul_add_five_ten {m : ℕ} (hm : 1 ≤ m) :
    (completeEquipartiteGraph 3 (4 * (5 * m + 5) + 1)).EquitablyColorable (12 * m + 10) :=
  equitablyColorable_three_of_part_split (t₀ := 4 * m + 3) (t₁ := 4 * m + 3) (t₂ := 4 * m + 4)
    (s := 5) (by omega) (by omega) (by omega) (by omega) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
    ⟨by omega, by omega⟩

/-- Strengthened upper bound for `k % 5 = 0` with `10 ≤ k`:
`(completeEquipartiteGraph 3 (4 * k + 1)).strongEquitableVertexArboricity 3 ≤ (12 * k - 15) / 5`. -/
theorem strongEquitableVertexArboricity_four_mul_add_one_le_repaired_of_ten_le {k : ℕ}
    (hmod : k % 5 = 0) (hk : 10 ≤ k) :
    (completeEquipartiteGraph 3 (4 * k + 1)).strongEquitableVertexArboricity 3 ≤
      (12 * k - 15) / 5 := by
  set m := k / 5 - 1
  have hm : 1 ≤ m := by omega
  have hn : 4 * k + 1 = 4 * (5 * m + 5) + 1 := by omega
  have hbound : (12 * k - 15) / 5 = 3 * (4 * m + 3) := by omega
  have htop :
      (completeEquipartiteGraph 3 (4 * (5 * m + 5) + 1)).strongEquitableVertexArboricity 3 ≤
        3 * (4 * m + 3 + 1) := by
    rw [show 4 * (5 * m + 5) + 1 = 5 * (4 * m + 4) + 1 from by omega,
      show 3 * (4 * m + 3 + 1) = 3 * (4 * m + 4) from by omega]
    exact strongEquitableVertexArboricity_five_mul_add_one_le_three_mul (u := 4 * m + 4)
      (by omega) (by omega)
  rw [hn, hbound]
  refine strongEquitableVertexArboricity_completeEquipartiteGraph_three_le_mul (by omega) htop ?_ ?_
  · rw [show 3 * (4 * m + 3) + 1 = 12 * m + 10 from by omega]
    exact (equitablyTreeColorable_zero_iff.mpr
      (equitablyColorable_four_mul_add_one_five_mul_add_five_ten hm)).mono_degree (by omega)
  · rw [show 3 * (4 * m + 3) + 2 = 12 * m + 11 from by omega]
    exact equitablyTreeColorable_four_mul_add_one_five_mul_add_five_eleven hm

/-- Exact strong equitable vertex `3`-arboricity of $K_{41, 41, 41}$ (`k = 10`):
`(completeEquipartiteGraph 3 41).strongEquitableVertexArboricity 3 = 21`. -/
theorem strongEquitableVertexArboricity_three_fortyOne :
    (completeEquipartiteGraph 3 41).strongEquitableVertexArboricity 3 = 21 :=
  le_antisymm
    (strongEquitableVertexArboricity_four_mul_add_one_le_repaired_of_ten_le (k := 10) rfl
      (by omega))
    (add_one_le_strongEquitableVertexArboricity_of_no_part_counts (n := 41) (t := 20)
      (by omega) (by omega) (by intro a₀ a₁ a₂ b₀ b₁ b₂; omega))

/-- Standing-assumption-compliant counterexample to the unamended `k % 5 = 0` formula on
$K_{4k+1, 4k+1, 4k+1}$: there exists `k > 0` with `k % 5 = 0` for which
`(completeEquipartiteGraph 3 (4 * k + 1)).strongEquitableVertexArboricity 3 < 12 * k / 5`. -/
theorem counterexample_lemma16_theorem3_iv :
    ∃ k : ℕ, 0 < k ∧ k % 5 = 0 ∧
      (completeEquipartiteGraph 3 (4 * k + 1)).strongEquitableVertexArboricity 3 < 12 * k / 5 :=
  ⟨10, by omega, rfl, by simp [strongEquitableVertexArboricity_three_fortyOne]⟩

private lemma strongEquitableVertexArboricity_three_twentyOne :
    (completeEquipartiteGraph 3 21).strongEquitableVertexArboricity 3 = 12 :=
  le_antisymm
    (strongEquitableVertexArboricity_five_mul_add_one_le_three_mul (u := 4) (by omega) (by omega))
    (add_one_le_strongEquitableVertexArboricity_of_no_part_counts (n := 21) (t := 11)
      (by omega) (by omega) (by intro a₀ a₁ a₂ b₀ b₁ b₂; omega))

/-- Sharp characterization for `0 < k` with `k % 5 = 0`:
`(completeEquipartiteGraph 3 (4 * k + 1)).strongEquitableVertexArboricity 3 = 12 * k / 5` holds
if and only if `k = 5`. -/
theorem strongEquitableVertexArboricity_four_mul_add_one_eq_iff_of_mod_five_eq_zero {k : ℕ}
    (hk : 0 < k) (hmod : k % 5 = 0) :
    (completeEquipartiteGraph 3 (4 * k + 1)).strongEquitableVertexArboricity 3 = 12 * k / 5 ↔
      k = 5 := by
  refine ⟨fun heq ↦ ?_, ?_⟩
  · by_contra hne
    have hle := strongEquitableVertexArboricity_four_mul_add_one_le_repaired_of_ten_le hmod
      (by omega)
    omega
  · rintro rfl
    exact strongEquitableVertexArboricity_three_twentyOne

/-! ### 3. Discrepancy 3: $K_{4k+2, 4k+2, 4k+2}$ for $k \equiv 1 \pmod{5}$ -/

/-- For every `1 ≤ m`, `completeEquipartiteGraph 3 (4 * (5 * m + 6) + 2)`
($K_{20m+26, 20m+26, 20m+26}$) is properly equitably `(12 * m + 14)`-colorable by splitting the
three parts into `4 * m + 4`, `4 * m + 5`, and `4 * m + 5` fibers of sizes `5` and `6`. -/
theorem equitablyColorable_four_mul_add_two_five_mul_add_six_fourteen {m : ℕ} (hm : 1 ≤ m) :
    (completeEquipartiteGraph 3 (4 * (5 * m + 6) + 2)).EquitablyColorable (12 * m + 14) :=
  equitablyColorable_three_of_part_split (t₀ := 4 * m + 4) (t₁ := 4 * m + 5) (t₂ := 4 * m + 5)
    (s := 5) (by omega) (by omega) (by omega) (by omega) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
    ⟨by omega, by omega⟩

/-- For every `1 ≤ m`, `completeEquipartiteGraph 3 (4 * (5 * m + 6) + 2)` admits an equitable
`(12 * m + 14, 3)`-tree-coloring. -/
theorem equitablyTreeColorable_four_mul_add_two_five_mul_add_six_fourteen {m : ℕ} (hm : 1 ≤ m) :
    (completeEquipartiteGraph 3 (4 * (5 * m + 6) + 2)).EquitablyTreeColorable (12 * m + 14) 3 :=
  (equitablyTreeColorable_zero_iff.mpr
    (equitablyColorable_four_mul_add_two_five_mul_add_six_fourteen hm)).mono_degree (by omega)

/-- For every `1 ≤ m`, `completeEquipartiteGraph 3 (4 * (5 * m + 6) + 2)` is properly equitably
`(12 * m + 13)`-colorable by splitting the three parts into `4 * m + 4`, `4 * m + 4`, and
`4 * m + 5` fibers of sizes `5` and `6`. -/
theorem equitablyColorable_four_mul_add_two_five_mul_add_six_thirteen {m : ℕ} (hm : 1 ≤ m) :
    (completeEquipartiteGraph 3 (4 * (5 * m + 6) + 2)).EquitablyColorable (12 * m + 13) :=
  equitablyColorable_three_of_part_split (t₀ := 4 * m + 4) (t₁ := 4 * m + 4) (t₂ := 4 * m + 5)
    (s := 5) (by omega) (by omega) (by omega) (by omega) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
    ⟨by omega, by omega⟩

/-- Strengthened upper bound for `k % 5 = 1` with `11 ≤ k`:
`(completeEquipartiteGraph 3 (4 * k + 2)).strongEquitableVertexArboricity 3 ≤ (12 * k - 12) / 5`. -/
theorem strongEquitableVertexArboricity_four_mul_add_two_le_repaired_of_eleven_le {k : ℕ}
    (hmod : k % 5 = 1) (hk : 11 ≤ k) :
    (completeEquipartiteGraph 3 (4 * k + 2)).strongEquitableVertexArboricity 3 ≤
      (12 * k - 12) / 5 := by
  set m := k / 5 - 1
  have hm : 1 ≤ m := by omega
  have hn : 4 * k + 2 = 4 * (5 * m + 6) + 2 := by omega
  have hbound : (12 * k - 12) / 5 = 3 * (4 * m + 4) := by omega
  have htop :
      (completeEquipartiteGraph 3 (4 * (5 * m + 6) + 2)).strongEquitableVertexArboricity 3 ≤
        3 * (4 * m + 4 + 1) := by
    rw [show 4 * (5 * m + 6) + 2 = 5 * (4 * m + 5) + 1 from by omega,
      show 3 * (4 * m + 4 + 1) = 3 * (4 * m + 5) from by omega]
    exact strongEquitableVertexArboricity_five_mul_add_one_le_three_mul (u := 4 * m + 5)
      (by omega) (by omega)
  rw [hn, hbound]
  refine strongEquitableVertexArboricity_completeEquipartiteGraph_three_le_mul (by omega) htop ?_ ?_
  · rw [show 3 * (4 * m + 4) + 1 = 12 * m + 13 from by omega]
    exact (equitablyTreeColorable_zero_iff.mpr
      (equitablyColorable_four_mul_add_two_five_mul_add_six_thirteen hm)).mono_degree (by omega)
  · rw [show 3 * (4 * m + 4) + 2 = 12 * m + 14 from by omega]
    exact equitablyTreeColorable_four_mul_add_two_five_mul_add_six_fourteen hm

/-- Exact strong equitable vertex `3`-arboricity of $K_{46, 46, 46}$ (`k = 11`):
`(completeEquipartiteGraph 3 46).strongEquitableVertexArboricity 3 = 24`. -/
theorem strongEquitableVertexArboricity_three_fortySix :
    (completeEquipartiteGraph 3 46).strongEquitableVertexArboricity 3 = 24 :=
  le_antisymm
    (strongEquitableVertexArboricity_four_mul_add_two_le_repaired_of_eleven_le (k := 11) rfl
      (by omega))
    (add_one_le_strongEquitableVertexArboricity_of_no_part_counts (n := 46) (t := 23)
      (by omega) (by omega) (by intro a₀ a₁ a₂ b₀ b₁ b₂; omega))

/-- Standing-assumption-compliant counterexample to the unamended `k % 5 = 1`, `k ≠ 1` formula on
$K_{4k+2, 4k+2, 4k+2}$: there exists `k > 0` with `k % 5 = 1` and `k ≠ 1` for which
`(completeEquipartiteGraph 3 (4 * k + 2)).strongEquitableVertexArboricity 3 < (12 * k + 3) / 5`. -/
theorem counterexample_lemma25_theorem4_iv :
    ∃ k : ℕ, 0 < k ∧ k % 5 = 1 ∧ k ≠ 1 ∧
      (completeEquipartiteGraph 3 (4 * k + 2)).strongEquitableVertexArboricity 3 <
        (12 * k + 3) / 5 :=
  ⟨11, by omega, rfl, by omega, by simp [strongEquitableVertexArboricity_three_fortySix]⟩

private lemma strongEquitableVertexArboricity_three_six :
    (completeEquipartiteGraph 3 6).strongEquitableVertexArboricity 3 = 3 :=
  le_antisymm
    (strongEquitableVertexArboricity_three_le_three_mul_div 6 (by omega))
    (add_one_le_strongEquitableVertexArboricity_of_no_part_counts (n := 6) (t := 2)
      (by omega) (by omega) (by intro a₀ a₁ a₂ b₀ b₁ b₂; omega))

private lemma strongEquitableVertexArboricity_three_twentySix :
    (completeEquipartiteGraph 3 26).strongEquitableVertexArboricity 3 = 15 :=
  le_antisymm
    (strongEquitableVertexArboricity_five_mul_add_one_le_three_mul (u := 5) (by omega) (by omega))
    (add_one_le_strongEquitableVertexArboricity_of_no_part_counts (n := 26) (t := 14)
      (by omega) (by omega) (by intro a₀ a₁ a₂ b₀ b₁ b₂; omega))

/-- Sharp characterization for `0 < k` with `k % 5 = 1` and `k ≠ 1`:
`(completeEquipartiteGraph 3 (4 * k + 2)).strongEquitableVertexArboricity 3 = (12 * k + 3) / 5`
holds if and only if `k = 6`. -/
theorem strongEquitableVertexArboricity_four_mul_add_two_eq_iff_of_mod_five_eq_one_ne_one {k : ℕ}
    (hk : 0 < k) (hmod : k % 5 = 1) (hne : k ≠ 1) :
    (completeEquipartiteGraph 3 (4 * k + 2)).strongEquitableVertexArboricity 3 =
      (12 * k + 3) / 5 ↔ k = 6 := by
  refine ⟨fun heq ↦ ?_, ?_⟩
  · by_contra hne6
    have hle := strongEquitableVertexArboricity_four_mul_add_two_le_repaired_of_eleven_le hmod
      (by omega)
    omega
  · rintro rfl
    exact strongEquitableVertexArboricity_three_twentySix

/-- Sharp characterization across all `0 < k` with `k % 5 = 1` (including `k = 1`, i.e.
$K_{6, 6, 6}$):
`(completeEquipartiteGraph 3 (4 * k + 2)).strongEquitableVertexArboricity 3 = (12 * k + 3) / 5`
holds if and only if `k = 1 ∨ k = 6`. -/
theorem strongEquitableVertexArboricity_four_mul_add_two_eq_iff_of_mod_five_eq_one {k : ℕ}
    (hk : 0 < k) (hmod : k % 5 = 1) :
    (completeEquipartiteGraph 3 (4 * k + 2)).strongEquitableVertexArboricity 3 =
      (12 * k + 3) / 5 ↔ k = 1 ∨ k = 6 := by
  by_cases h1 : k = 1
  · subst h1
    simp [strongEquitableVertexArboricity_three_six]
  · rw [strongEquitableVertexArboricity_four_mul_add_two_eq_iff_of_mod_five_eq_one_ne_one hk hmod
      h1]
    exact ⟨Or.inr, fun h ↦ h.resolve_left h1⟩

/-! ### 4. Concrete Non-Degenerate Intended-Domain Parameterized-Bound Witnesses -/

/-- Concrete evaluation on $K_{200, 200, 200}$ (`k = 50, m = 10, q = 4`):
`(completeEquipartiteGraph 3 200).strongEquitableVertexArboricity 3 ≤ 105`. -/
theorem strongEquitableVertexArboricity_three_twoHundred_le_oneHundredFive :
    (completeEquipartiteGraph 3 200).strongEquitableVertexArboricity 3 ≤ 105 :=
  strongEquitableVertexArboricity_three_le_mul_of_two_bands (h₀ := 35) (h₁ := 40)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

/-- Concrete evaluation on $K_{45, 45, 45}$ (`k = 11, m = 2, q = 1`):
`(completeEquipartiteGraph 3 45).strongEquitableVertexArboricity 3 ≤ 24`. -/
theorem strongEquitableVertexArboricity_three_fortyFive_le_twentyFour :
    (completeEquipartiteGraph 3 45).strongEquitableVertexArboricity 3 ≤ 24 :=
  strongEquitableVertexArboricity_three_le_mul_of_two_bands (h₀ := 8) (h₁ := 9)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

/-- Concrete evaluation on $K_{65, 65, 65}$ (`k = 16, m = 3, q = 1`):
`(completeEquipartiteGraph 3 65).strongEquitableVertexArboricity 3 ≤ 33`. -/
theorem strongEquitableVertexArboricity_three_sixtyFive_le_thirtyThree :
    (completeEquipartiteGraph 3 65).strongEquitableVertexArboricity 3 ≤ 33 :=
  strongEquitableVertexArboricity_three_le_mul_of_two_bands (h₀ := 11) (h₁ := 13)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

/-- Concrete evaluation on $K_{50, 50, 50}$ (`k = 12, m = 2, q = 1`):
`(completeEquipartiteGraph 3 50).strongEquitableVertexArboricity 3 ≤ 27`. -/
theorem strongEquitableVertexArboricity_three_fifty_le_twentySeven :
    (completeEquipartiteGraph 3 50).strongEquitableVertexArboricity 3 ≤ 27 :=
  strongEquitableVertexArboricity_three_le_mul_of_two_bands (h₀ := 9) (h₁ := 10)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

/-- Concrete evaluation on $K_{70, 70, 70}$ (`k = 17, m = 3, q = 1`):
`(completeEquipartiteGraph 3 70).strongEquitableVertexArboricity 3 ≤ 36`. -/
theorem strongEquitableVertexArboricity_three_seventy_le_thirtySix :
    (completeEquipartiteGraph 3 70).strongEquitableVertexArboricity 3 ≤ 36 :=
  strongEquitableVertexArboricity_three_le_mul_of_two_bands (h₀ := 12) (h₁ := 14)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

/-- Non-degenerate joint witness (`k = 50, m = 10, q = 4`, i.e. $K_{200, 200, 200}$) inhabiting the
parameterized hypotheses `0 < k`, `k = 5 * m`, `2 ≤ q`, `2 * q + 1 ≤ m` together with the bound
`(completeEquipartiteGraph 3 (4 * k)).strongEquitableVertexArboricity 3 ≤ 12 * m - 3 * q - 3`. -/
theorem exists_parameterized_bound_witness_twoHundred :
    ∃ k m q : ℕ, 0 < k ∧ k = 5 * m ∧ 2 ≤ q ∧ 2 * q + 1 ≤ m ∧
      (completeEquipartiteGraph 3 (4 * k)).strongEquitableVertexArboricity 3 ≤
        12 * m - 3 * q - 3 :=
  ⟨50, 10, 4, by omega, rfl, by omega, by omega,
    strongEquitableVertexArboricity_three_twoHundred_le_oneHundredFive⟩

/-- Non-degenerate joint witness (`k = 11, m = 2, q = 1`, i.e. $K_{45, 45, 45}$) inhabiting the
parameterized hypotheses `0 < k`, `k = 5 * m + 1`, `1 ≤ q`, `2 * q ≤ m` together with the bound
`(completeEquipartiteGraph 3 (4 * k + 1)).strongEquitableVertexArboricity 3 ≤
12 * m - 3 * q + 3`. -/
theorem exists_parameterized_bound_witness_fortyFive :
    ∃ k m q : ℕ, 0 < k ∧ k = 5 * m + 1 ∧ 1 ≤ q ∧ 2 * q ≤ m ∧
      (completeEquipartiteGraph 3 (4 * k + 1)).strongEquitableVertexArboricity 3 ≤
        12 * m - 3 * q + 3 :=
  ⟨11, 2, 1, by omega, rfl, by omega, by omega,
    strongEquitableVertexArboricity_three_fortyFive_le_twentyFour⟩

/-- Non-degenerate joint witness (`k = 16, m = 3, q = 1`, i.e. $K_{65, 65, 65}$) inhabiting the
parameterized hypotheses `0 < k`, `k = 5 * m + 1`, `1 ≤ q`, `2 * q + 1 ≤ m` together with the bound
`(completeEquipartiteGraph 3 (4 * k + 1)).strongEquitableVertexArboricity 3 ≤ 12 * m - 3 * q`. -/
theorem exists_parameterized_bound_witness_sixtyFive :
    ∃ k m q : ℕ, 0 < k ∧ k = 5 * m + 1 ∧ 1 ≤ q ∧ 2 * q + 1 ≤ m ∧
      (completeEquipartiteGraph 3 (4 * k + 1)).strongEquitableVertexArboricity 3 ≤
        12 * m - 3 * q :=
  ⟨16, 3, 1, by omega, rfl, by omega, by omega,
    strongEquitableVertexArboricity_three_sixtyFive_le_thirtyThree⟩

/-- Non-degenerate joint witness (`k = 12, m = 2, q = 1`, i.e. $K_{50, 50, 50}$) inhabiting the
parameterized hypotheses `0 < k`, `k = 5 * m + 2`, `1 ≤ q`, `2 * q ≤ m` together with the bound
`(completeEquipartiteGraph 3 (4 * k + 2)).strongEquitableVertexArboricity 3 ≤
12 * m - 3 * q + 6`. -/
theorem exists_parameterized_bound_witness_fifty :
    ∃ k m q : ℕ, 0 < k ∧ k = 5 * m + 2 ∧ 1 ≤ q ∧ 2 * q ≤ m ∧
      (completeEquipartiteGraph 3 (4 * k + 2)).strongEquitableVertexArboricity 3 ≤
        12 * m - 3 * q + 6 :=
  ⟨12, 2, 1, by omega, rfl, by omega, by omega,
    strongEquitableVertexArboricity_three_fifty_le_twentySeven⟩

/-- Non-degenerate joint witness (`k = 17, m = 3, q = 1`, i.e. $K_{70, 70, 70}$) inhabiting the
parameterized hypotheses `0 < k`, `k = 5 * m + 2`, `1 ≤ q`, `2 * q + 1 ≤ m` together with the bound
`(completeEquipartiteGraph 3 (4 * k + 2)).strongEquitableVertexArboricity 3 ≤
12 * m - 3 * q + 3`. -/
theorem exists_parameterized_bound_witness_seventy :
    ∃ k m q : ℕ, 0 < k ∧ k = 5 * m + 2 ∧ 1 ≤ q ∧ 2 * q + 1 ≤ m ∧
      (completeEquipartiteGraph 3 (4 * k + 2)).strongEquitableVertexArboricity 3 ≤
        12 * m - 3 * q + 3 :=
  ⟨17, 3, 1, by omega, rfl, by omega, by omega,
    strongEquitableVertexArboricity_three_seventy_le_thirtySix⟩

end Papers.arxiv_1506_03530
