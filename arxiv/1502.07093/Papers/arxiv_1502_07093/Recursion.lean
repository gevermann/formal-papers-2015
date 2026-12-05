module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Johan Kok, Susanth C, and Sunny Joseph
Kalayathankal, "A Note on the Gutman Index of Jaco Graphs", arXiv:1502.07093 (2015 LaTeX
source, https://arxiv.org/abs/1502.07093). Original paper copyright (c) 2015 the author(s),
distributed under the Creative Commons Attribution 4.0 International License (CC BY 4.0,
https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_1502_07093.Defs

/-!
# Recursive Formula for the Gutman Index of Underlying Jaco Graphs

This module formalizes the recursive transition for the Gutman index from $J^*_n(x)$ to
$J^*_{n+1}(x)$ (`2 ≤ n`) under standard Lean axioms, together with the exact stepwise identities
for the five vertex-pair regimes relative to the prime Jaconian vertex, the exact integer gap
between the true recursion and the printed formula, and concrete small-order evaluations and
counterexamples.

## Main declarations

- `Papers.arxiv_1502_07093.printedGutmanSuccRHS`, `Papers.arxiv_1502_07093.repairedGutmanSuccRHS`
- `Papers.arxiv_1502_07093.gutmanIndex_jacoGraph_split`
- `gutmanTerm_jacoGraph_succ_step1`, `sum_gutmanTerm_jacoGraph_succ_step1`
- `gutmanTerm_jacoGraph_succ_step2`, `sum_gutmanTerm_jacoGraph_succ_step2`
- `gutmanTerm_jacoGraph_succ_step3`, `sum_gutmanTerm_jacoGraph_succ_step3`
- `gutmanTerm_jacoGraph_succ_step4`, `sum_gutmanTerm_jacoGraph_succ_step4`
- `gutmanTerm_jacoGraph_succ_step5`, `sum_gutmanTerm_jacoGraph_succ_step5`
- `gutmanIndex_jacoGraph_succ`, `gutmanIndex_jacoGraph_succ_expanded`
- `Papers.arxiv_1502_07093.gutmanIndex_jacoGraph_succ_sub_printed`
- `Papers.arxiv_1502_07093.gutmanIndex_jacoGraph_succ_two_ne_printed`,
  `Papers.arxiv_1502_07093.gutmanIndex_jacoGraph_succ_three_ne_printed`,
  `Papers.arxiv_1502_07093.dist_jacoGraph_four_last_gt_firstHope`,
  `Papers.arxiv_1502_07093.gutmanIndex_jacoGraph_succ_five_ne_printed`,
  `Papers.arxiv_1502_07093.gutmanIndex_jacoGraph_succ_six_ne_printed`

## Source correspondence

- `arXiv:1502.07093` (2015 LaTeX source), Section 2, Theorem 2.1 (`main.tex`, lines 75–105):
  recursive formula for $\mathrm{Gut}(J^*_{n+1}(x))$ in terms of $J^*_n(x)$ via the five-step
  partition of unordered vertex pairs around the prime Jaconian vertex $v_i$.

## Formalization Notes

- In `arXiv:1502.07093` (2015 LaTeX source), Section 2, Theorem 2.1 (`main.tex`, lines 75–105),
  the printed right-hand side (`Papers.arxiv_1502_07093.printedGutmanSuccRHS`) differs from
  $\mathrm{Gut}(J^*_{n+1}(x))$ due to four stepwise discrepancies in Steps 3–5
  (`Papers.arxiv_1502_07093.gutmanIndex_jacoGraph_succ_sub_printed`):
  1. Step 3 (`main.tex`, lines 92–93) sums $1$ over all pairs $i + 1 \le t < q \le n$ of Hope
     vertices and records $n - i - 1$ rather than $\binom{n - i}{2} = \frac{(n - i)(n - i - 1)}{2}$,
     omitting $\binom{n - i - 1}{2}$ (which is positive whenever $n - i \ge 3$, e.g. $n = 6$ in
     `Papers.arxiv_1502_07093.gutmanIndex_jacoGraph_succ_six_ne_printed`).
  2. Step 4 (`main.tex`, lines 95–97) writes $d_{J^*_n(x)}(v_k, v_n) + 1$ for
     $d_{J^*_{n+1}(x)}(v_k, v_{n+1})$ ($1 \le k \le i$), whereas shortest paths from $v_k$ to
     $v_{n+1}$ enter the Hope clique through the first Hope vertex $v_{i+1}$, giving
     $d_{J^*_n(x)}(v_k, v_{i+1}) + 1$ (`dist_jacoGraph_succ_castSucc_last_of_le`;
     witnessed pointwise at $n = 4$ by `dist_jacoGraph_four_last_gt_firstHope`). Expanding
     that sum further replaces $(n - i)\sum_{k=1}^i d_{J^*_n(x)}(v_k) = (n - i)\frac{i(i+1)}{2}$
     with $i(n - i)$, omitting $\binom{i}{2}(n - i)$ whenever $i \ge 2$.
  3. Step 5 (`main.tex`, lines 99–101) uses $d_{J^*_n(x)}(v_t)$ rather than
     $d_{J^*_{n+1}(x)}(v_t) = d_{J^*_n(x)}(v_t) + 1$ for $i + 1 \le t \le n$ (and transiently writes
     $d_{J^*_n(x)}(v_t, v_n)$, which is $0$ at $t = n$, before replacing it by $1$), omitting
     $(n - i)^2$.
  4. The printed identity fails already at $n = 2$
     (`gutmanIndex_jacoGraph_succ_two_ne_printed`: $6 \ne 5$) as well as at $n = 3$ and
     $n = 5$, where $J_n(x)$ has a unique Jaconian vertex
     (`Papers.arxiv_1502_07093.gutmanIndex_jacoGraph_succ_three_ne_printed`: $19 \ne 17$;
     `gutmanIndex_jacoGraph_succ_five_ne_printed`: $127 \ne 117$). The repaired recursion
     is proved for all $n \ge 2$ in `Papers.arxiv_1502_07093.gutmanIndex_jacoGraph_succ`.
-/

@[expose] public section

open Finset

namespace Papers.arxiv_1502_07093

/-! ### 1. Printed and Repaired Recursion Right-Hand Sides -/

section RHSDefs

/-- The expression printed on the right-hand side of the recursive formula for
$\mathrm{Gut}(J^*_{n+1}(x))$ in terms of $J^*_n(x)$ (`2 ≤ n`), evaluated at the prime Jaconian
vertex $v_i$ (`i = primeJaconianVertex n _`, with 1-based index `i.1 + 1`). -/
noncomputable def printedGutmanSuccRHS (n : ℕ) (hn : 2 ≤ n) : ℕ :=
  let i := primeJaconianVertex n (by omega)
  gutmanIndex (jacoGraph n) +
    (∑ k ∈ Finset.Iic i, ∑ t ∈ Finset.Ioi i, (jacoGraph n).degree k * (jacoGraph n).dist k t) +
    (∑ t ∈ Finset.Ioi i, ∑ q ∈ Finset.Ioi t,
      ((jacoGraph n).degree t + (jacoGraph n).degree q)) +
    (n - (i.1 + 1)) *
      ((∑ k ∈ Finset.Iic i, (jacoGraph n).degree k * (jacoGraph n).dist k ⟨n - 1, by omega⟩) +
        ∑ t ∈ Finset.Ioi i, (jacoGraph n).degree t) +
    (n - (i.1 + 1) - 1) +
    (i.1 + 1) * (n - (i.1 + 1))

lemma printedGutmanSuccRHS_def (n : ℕ) (hn : 2 ≤ n) :
    printedGutmanSuccRHS n hn =
      let i := primeJaconianVertex n (by omega)
      gutmanIndex (jacoGraph n) +
        (∑ k ∈ Finset.Iic i, ∑ t ∈ Finset.Ioi i, (jacoGraph n).degree k * (jacoGraph n).dist k t) +
        (∑ t ∈ Finset.Ioi i, ∑ q ∈ Finset.Ioi t,
          ((jacoGraph n).degree t + (jacoGraph n).degree q)) +
        (n - (i.1 + 1)) * ((∑ k ∈ Finset.Iic i,
            (jacoGraph n).degree k * (jacoGraph n).dist k ⟨n - 1, by omega⟩) +
          ∑ t ∈ Finset.Ioi i, (jacoGraph n).degree t) +
        (n - (i.1 + 1) - 1) + (i.1 + 1) * (n - (i.1 + 1)) := rfl

/-- The repaired right-hand side of the recursive formula for $\mathrm{Gut}(J^*_{n+1}(x))$ in terms
of $J^*_n(x)$ (`2 ≤ n`), evaluated at `i = primeJaconianVertex n _` and `firstHopeVertex n hn`. -/
noncomputable def repairedGutmanSuccRHS (n : ℕ) (hn : 2 ≤ n) : ℕ :=
  let i := primeJaconianVertex n (by omega)
  gutmanIndex (jacoGraph n) +
    (∑ k ∈ Finset.Iic i, ∑ t ∈ Finset.Ioi i, (jacoGraph n).degree k * (jacoGraph n).dist k t) +
    (∑ t ∈ Finset.Ioi i, ∑ q ∈ Finset.Ioi t,
      ((jacoGraph n).degree t + (jacoGraph n).degree q)) +
    (n - (i.1 + 1)) * ((∑ k ∈ Finset.Iic i,
        (jacoGraph n).degree k * ((jacoGraph n).dist k (firstHopeVertex n hn) + 1)) +
      ∑ t ∈ Finset.Ioi i, ((jacoGraph n).degree t + 1)) +
    (n - (i.1 + 1)).choose 2

lemma repairedGutmanSuccRHS_def (n : ℕ) (hn : 2 ≤ n) :
    repairedGutmanSuccRHS n hn =
      let i := primeJaconianVertex n (by omega)
      gutmanIndex (jacoGraph n) +
        (∑ k ∈ Finset.Iic i, ∑ t ∈ Finset.Ioi i, (jacoGraph n).degree k * (jacoGraph n).dist k t) +
        (∑ t ∈ Finset.Ioi i, ∑ q ∈ Finset.Ioi t,
          ((jacoGraph n).degree t + (jacoGraph n).degree q)) +
        (n - (i.1 + 1)) * ((∑ k ∈ Finset.Iic i,
            (jacoGraph n).degree k * ((jacoGraph n).dist k (firstHopeVertex n hn) + 1)) +
          ∑ t ∈ Finset.Ioi i, ((jacoGraph n).degree t + 1)) +
        (n - (i.1 + 1)).choose 2 := rfl

end RHSDefs

/-! ### 2. Triangular Sum Decomposition and Stepwise Identities -/

section StepwiseRecursion

private lemma sum_univ_split_Iic_Ioi {n : ℕ} (i : Fin n) (g : Fin n → ℕ) :
    ∑ u : Fin n, g u = (∑ k ∈ Finset.Iic i, g k) + ∑ t ∈ Finset.Ioi i, g t := by
  have huniv : (Finset.univ : Finset (Fin n)) = Finset.Iic i ∪ Finset.Ioi i := by
    ext u; simp [le_or_gt]
  rw [huniv, Finset.sum_union (Finset.disjoint_left.mpr fun u hu₁ hu₂ ↦
    not_lt_of_ge (Finset.mem_Iic.mp hu₁) (Finset.mem_Ioi.mp hu₂))]

private lemma sum_fin_lt_split {n : ℕ} (i : Fin n) (f : Fin n → Fin n → ℕ) :
    ∑ ℓ : Fin n, ∑ j ∈ Finset.Ioi ℓ, f ℓ j =
      (∑ k ∈ Finset.Iic i, ∑ q ∈ Finset.Ioc k i, f k q) +
      (∑ k ∈ Finset.Iic i, ∑ t ∈ Finset.Ioi i, f k t) +
      ∑ t ∈ Finset.Ioi i, ∑ q ∈ Finset.Ioi t, f t q := by
  rw [sum_univ_split_Iic_Ioi i]
  have hIic : ∀ k ∈ Finset.Iic i,
      ∑ j ∈ Finset.Ioi k, f k j =
        (∑ q ∈ Finset.Ioc k i, f k q) + ∑ t ∈ Finset.Ioi i, f k t := by
    intro k hk
    have hki : k ≤ i := Finset.mem_Iic.mp hk
    have hunion : Finset.Ioi k = Finset.Ioc k i ∪ Finset.Ioi i := by
      ext x
      simp only [Finset.mem_Ioi, Finset.mem_union, Finset.mem_Ioc]
      exact ⟨fun hkx ↦ (le_or_gt x i).imp (fun hxi ↦ ⟨hkx, hxi⟩) id,
        fun h ↦ h.elim And.left (lt_of_le_of_lt hki)⟩
    rw [hunion, Finset.sum_union (Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦
      not_lt_of_ge (Finset.mem_Ioc.mp hx₁).2 (Finset.mem_Ioi.mp hx₂))]
  rw [Finset.sum_congr rfl hIic, Finset.sum_add_distrib]

private lemma sum_fin_succ_lt_peel_last {n : ℕ} (g : Fin (n + 1) → Fin (n + 1) → ℕ) :
    ∑ ℓ : Fin (n + 1), ∑ j ∈ Finset.Ioi ℓ, g ℓ j =
      (∑ u : Fin n, ∑ v ∈ Finset.Ioi u, g u.castSucc v.castSucc) +
      ∑ u : Fin n, g u.castSucc (Fin.last n) := by
  rw [Fin.sum_univ_castSucc]
  have hlast : Finset.Ioi (Fin.last n) = ∅ := by
    ext j; simp [Fin.le_last]
  rw [hlast, Finset.sum_empty, add_zero]
  have hcast : ∀ u : Fin n,
      ∑ j ∈ Finset.Ioi u.castSucc, g u.castSucc j =
        (∑ v ∈ Finset.Ioi u, g u.castSucc v.castSucc) + g u.castSucc (Fin.last n) := by
    intro u
    have hset : Finset.Ioi u.castSucc =
        insert (Fin.last n) ((Finset.Ioi u).map ⟨Fin.castSucc, Fin.castSucc_injective n⟩) := by
      ext w; refine Fin.lastCases ?_ ?_ w
      · simp [Fin.castSucc_lt_last]
      · intro v; simp [Fin.castSucc_ne_last]
    rw [hset, Finset.sum_insert (by simp [Fin.castSucc_ne_last]), Finset.sum_map, add_comm]
    rfl
  simp_rw [hcast, Finset.sum_add_distrib]

/-- Three-regime decomposition of $\mathrm{Gut}(J^*_n(x))$ (`2 ≤ n`) around the prime Jaconian
vertex $v_i$, using unit pairwise distances inside the Hope clique (`i < t < q`). -/
theorem gutmanIndex_jacoGraph_split {n : ℕ} (hn : 2 ≤ n) :
    let i := primeJaconianVertex n (by omega)
    gutmanIndex (jacoGraph n) =
      (∑ k ∈ Finset.Iic i, ∑ q ∈ Finset.Ioc k i,
        (jacoGraph n).degree k * (jacoGraph n).degree q * (jacoGraph n).dist k q) +
      (∑ k ∈ Finset.Iic i, ∑ t ∈ Finset.Ioi i,
        (jacoGraph n).degree k * (jacoGraph n).degree t * (jacoGraph n).dist k t) +
      ∑ t ∈ Finset.Ioi i, ∑ q ∈ Finset.Ioi t,
        (jacoGraph n).degree t * (jacoGraph n).degree q := by
  dsimp only
  let i := primeJaconianVertex n (by omega)
  rw [gutmanIndex_fin_eq_sum_lt (jacoGraph n), sum_fin_lt_split i]
  congr 1
  refine Finset.sum_congr rfl fun t ht ↦ Finset.sum_congr rfl fun q hq ↦ ?_
  rw [dist_jacoGraph_of_gt_primeJaconianVertex hn (Finset.mem_Ioi.mp ht) (Finset.mem_Ioi.mp hq),
    mul_one]

/-- Pairwise Gutman contribution for two vertices `k, q ≤ primeJaconianVertex` in $J^*_{n+1}(x)$
(`2 ≤ n`): degrees and distances remain unchanged from $J^*_n(x)$. -/
theorem gutmanTerm_jacoGraph_succ_step1 {n : ℕ} (hn : 2 ≤ n) {k q : Fin n}
    (hk : k ≤ primeJaconianVertex n (by omega))
    (hq : q ≤ primeJaconianVertex n (by omega)) :
    (jacoGraph (n + 1)).degree k.castSucc * (jacoGraph (n + 1)).degree q.castSucc *
        (jacoGraph (n + 1)).dist k.castSucc q.castSucc =
      (jacoGraph n).degree k * (jacoGraph n).degree q * (jacoGraph n).dist k q := by
  rw [degree_jacoGraph_succ_castSucc_of_le hn hk, degree_jacoGraph_succ_castSucc_of_le hn hq,
    dist_jacoGraph_succ_castSucc hn]

/-- Summed Gutman contribution in $J^*_{n+1}(x)$ (`2 ≤ n`) over pairs `k < q ≤ primeJaconianVertex`.
-/
theorem sum_gutmanTerm_jacoGraph_succ_step1 {n : ℕ} (hn : 2 ≤ n) :
    let i := primeJaconianVertex n (by omega)
    (∑ k ∈ Finset.Iic i, ∑ q ∈ Finset.Ioc k i,
        (jacoGraph (n + 1)).degree k.castSucc * (jacoGraph (n + 1)).degree q.castSucc *
          (jacoGraph (n + 1)).dist k.castSucc q.castSucc) =
      ∑ k ∈ Finset.Iic i, ∑ q ∈ Finset.Ioc k i,
        (jacoGraph n).degree k * (jacoGraph n).degree q * (jacoGraph n).dist k q := by
  dsimp only
  refine Finset.sum_congr rfl fun k hk ↦ Finset.sum_congr rfl fun q hq ↦ ?_
  exact gutmanTerm_jacoGraph_succ_step1 hn (Finset.mem_Iic.mp hk) (Finset.mem_Ioc.mp hq).2

/-- Pairwise Gutman contribution in $J^*_{n+1}(x)$ (`2 ≤ n`) for `k ≤ primeJaconianVertex < t`: the
degree of `t` increases by `1` while the degree of `k` and distance `dist k t` remain unchanged. -/
theorem gutmanTerm_jacoGraph_succ_step2 {n : ℕ} (hn : 2 ≤ n) {k t : Fin n}
    (hk : k ≤ primeJaconianVertex n (by omega))
    (ht : primeJaconianVertex n (by omega) < t) :
    (jacoGraph (n + 1)).degree k.castSucc * (jacoGraph (n + 1)).degree t.castSucc *
        (jacoGraph (n + 1)).dist k.castSucc t.castSucc =
      (jacoGraph n).degree k * (jacoGraph n).degree t * (jacoGraph n).dist k t +
        (jacoGraph n).degree k * (jacoGraph n).dist k t := by
  rw [degree_jacoGraph_succ_castSucc_of_le hn hk, degree_jacoGraph_succ_castSucc_of_gt hn ht,
    dist_jacoGraph_succ_castSucc hn]
  ring

/-- Summed Gutman contribution in $J^*_{n+1}(x)$ (`2 ≤ n`) over cross pairs
`k ≤ primeJaconianVertex < t`. -/
theorem sum_gutmanTerm_jacoGraph_succ_step2 {n : ℕ} (hn : 2 ≤ n) :
    let i := primeJaconianVertex n (by omega)
    (∑ k ∈ Finset.Iic i, ∑ t ∈ Finset.Ioi i,
        (jacoGraph (n + 1)).degree k.castSucc * (jacoGraph (n + 1)).degree t.castSucc *
          (jacoGraph (n + 1)).dist k.castSucc t.castSucc) =
      (∑ k ∈ Finset.Iic i, ∑ t ∈ Finset.Ioi i,
        (jacoGraph n).degree k * (jacoGraph n).degree t * (jacoGraph n).dist k t) +
      ∑ k ∈ Finset.Iic i, ∑ t ∈ Finset.Ioi i,
        (jacoGraph n).degree k * (jacoGraph n).dist k t := by
  dsimp only
  have hcongr : ∀ k ∈ Finset.Iic (primeJaconianVertex n (by omega)),
      (∑ t ∈ Finset.Ioi (primeJaconianVertex n (by omega)),
        (jacoGraph (n + 1)).degree k.castSucc * (jacoGraph (n + 1)).degree t.castSucc *
          (jacoGraph (n + 1)).dist k.castSucc t.castSucc) =
      (∑ t ∈ Finset.Ioi (primeJaconianVertex n (by omega)),
        (jacoGraph n).degree k * (jacoGraph n).degree t * (jacoGraph n).dist k t) +
      ∑ t ∈ Finset.Ioi (primeJaconianVertex n (by omega)),
        (jacoGraph n).degree k * (jacoGraph n).dist k t := by
    intro k hk
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun t ht ↦
      gutmanTerm_jacoGraph_succ_step2 hn (Finset.mem_Iic.mp hk) (Finset.mem_Ioi.mp ht)
  rw [Finset.sum_congr rfl hcongr, Finset.sum_add_distrib]

/-- Pairwise Gutman contribution in $J^*_{n+1}(x)$ (`2 ≤ n`) for two Hope vertices
`primeJaconianVertex < t < q`: both degrees increase by `1` and their distance equals `1`. -/
theorem gutmanTerm_jacoGraph_succ_step3 {n : ℕ} (hn : 2 ≤ n) {t q : Fin n}
    (ht : primeJaconianVertex n (by omega) < t) (htq : t < q) :
    (jacoGraph (n + 1)).degree t.castSucc * (jacoGraph (n + 1)).degree q.castSucc *
        (jacoGraph (n + 1)).dist t.castSucc q.castSucc =
      (jacoGraph n).degree t * (jacoGraph n).degree q +
        ((jacoGraph n).degree t + (jacoGraph n).degree q) + 1 := by
  rw [degree_jacoGraph_succ_castSucc_of_gt hn ht,
    degree_jacoGraph_succ_castSucc_of_gt hn (ht.trans htq),
    dist_jacoGraph_succ_castSucc hn, dist_jacoGraph_of_gt_primeJaconianVertex hn ht htq]
  ring

/-- The number of strictly ordered pairs `t < q` of Hope vertices (`primeJaconianVertex < t < q`)
in `jacoGraph n` (`2 ≤ n`) equals `(n - (i.1 + 1)).choose 2`. -/
theorem sum_card_Ioi_gt_primeJaconianVertex {n : ℕ} (hn : 2 ≤ n) :
    let i := primeJaconianVertex n (by omega)
    (∑ t ∈ Finset.Ioi i, (Finset.Ioi t).card) = (n - (i.1 + 1)).choose 2 := by
  dsimp only
  have hi_lt := primeJaconianVertex_val_add_one_lt hn
  rw [Nat.choose_two_right, ← Finset.sum_range_id]
  refine Finset.sum_bij (fun t _ ↦ n - 1 - t.1) ?_ ?_ ?_ (fun t _ ↦ Fin.card_Ioi t)
  · intro t ht
    have hlt : (primeJaconianVertex n (by omega)).1 < t.1 := Fin.lt_def.mp (Finset.mem_Ioi.mp ht)
    have := t.isLt
    rw [Finset.mem_range]; omega
  · intro t₁ _ t₂ _ heq
    have := t₁.isLt; have := t₂.isLt
    exact Fin.ext (by omega)
  · intro m hm
    rw [Finset.mem_range] at hm
    refine ⟨⟨n - 1 - m, by omega⟩, Finset.mem_Ioi.mpr (Fin.lt_def.mpr ?_), ?_⟩
    · dsimp only; omega
    · dsimp only; omega

/-- Explicit division formula for `(n - (i.1 + 1)).choose 2` (`2 ≤ n`). -/
theorem choose_two_sub_primeJaconianVertex (n : ℕ) (hn : 2 ≤ n) :
    (n - ((primeJaconianVertex n (by omega)).1 + 1)).choose 2 =
      (n - ((primeJaconianVertex n (by omega)).1 + 1)) *
        (n - ((primeJaconianVertex n (by omega)).1 + 1) - 1) / 2 :=
  Nat.choose_two_right _

/-- Summed Gutman contribution in $J^*_{n+1}(x)$ (`2 ≤ n`) over pairs of Hope vertices
`primeJaconianVertex < t < q`. -/
theorem sum_gutmanTerm_jacoGraph_succ_step3 {n : ℕ} (hn : 2 ≤ n) :
    let i := primeJaconianVertex n (by omega)
    (∑ t ∈ Finset.Ioi i, ∑ q ∈ Finset.Ioi t,
        (jacoGraph (n + 1)).degree t.castSucc * (jacoGraph (n + 1)).degree q.castSucc *
          (jacoGraph (n + 1)).dist t.castSucc q.castSucc) =
      (∑ t ∈ Finset.Ioi i, ∑ q ∈ Finset.Ioi t,
        (jacoGraph n).degree t * (jacoGraph n).degree q) +
      (∑ t ∈ Finset.Ioi i, ∑ q ∈ Finset.Ioi t,
        ((jacoGraph n).degree t + (jacoGraph n).degree q)) +
      (n - (i.1 + 1)).choose 2 := by
  dsimp only
  let i := primeJaconianVertex n (by omega)
  have hinner : ∀ t ∈ Finset.Ioi i,
      (∑ q ∈ Finset.Ioi t,
        (jacoGraph (n + 1)).degree t.castSucc * (jacoGraph (n + 1)).degree q.castSucc *
          (jacoGraph (n + 1)).dist t.castSucc q.castSucc) =
      ((∑ q ∈ Finset.Ioi t, (jacoGraph n).degree t * (jacoGraph n).degree q) +
        ∑ q ∈ Finset.Ioi t, ((jacoGraph n).degree t + (jacoGraph n).degree q)) +
        (Finset.Ioi t).card := by
    intro t ht
    have hcongr : ∀ q ∈ Finset.Ioi t,
        (jacoGraph (n + 1)).degree t.castSucc * (jacoGraph (n + 1)).degree q.castSucc *
          (jacoGraph (n + 1)).dist t.castSucc q.castSucc =
        ((jacoGraph n).degree t * (jacoGraph n).degree q +
          ((jacoGraph n).degree t + (jacoGraph n).degree q)) + 1 :=
      fun q hq ↦ gutmanTerm_jacoGraph_succ_step3 hn (Finset.mem_Ioi.mp ht) (Finset.mem_Ioi.mp hq)
    rw [Finset.sum_congr rfl hcongr, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_const, smul_eq_mul, mul_one]
  rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib, Finset.sum_add_distrib,
    sum_card_Ioi_gt_primeJaconianVertex hn]

/-- Pairwise Gutman contribution in $J^*_{n+1}(x)$ (`2 ≤ n`) between `k ≤ primeJaconianVertex` and
the newly added vertex `Fin.last n` ($v_{n+1}$), governed by the distance to `firstHopeVertex n hn`.
-/
theorem gutmanTerm_jacoGraph_succ_step4 {n : ℕ} (hn : 2 ≤ n) {k : Fin n}
    (hk : k ≤ primeJaconianVertex n (by omega)) :
    (jacoGraph (n + 1)).degree k.castSucc * (jacoGraph (n + 1)).degree (Fin.last n) *
        (jacoGraph (n + 1)).dist k.castSucc (Fin.last n) =
      (jacoGraph n).degree k * (n - ((primeJaconianVertex n (by omega)).1 + 1)) *
        ((jacoGraph n).dist k (firstHopeVertex n hn) + 1) := by
  rw [degree_jacoGraph_succ_castSucc_of_le hn hk, degree_jacoGraph_succ_last hn,
    dist_jacoGraph_succ_castSucc_last_of_le hn hk]

/-- Summed Gutman contribution in $J^*_{n+1}(x)$ (`2 ≤ n`) over pairs `(k, Fin.last n)` for
`k ≤ primeJaconianVertex`. -/
theorem sum_gutmanTerm_jacoGraph_succ_step4 {n : ℕ} (hn : 2 ≤ n) :
    let i := primeJaconianVertex n (by omega)
    (∑ k ∈ Finset.Iic i,
        (jacoGraph (n + 1)).degree k.castSucc * (jacoGraph (n + 1)).degree (Fin.last n) *
          (jacoGraph (n + 1)).dist k.castSucc (Fin.last n)) =
      (n - (i.1 + 1)) *
        ∑ k ∈ Finset.Iic i,
          (jacoGraph n).degree k * ((jacoGraph n).dist k (firstHopeVertex n hn) + 1) := by
  dsimp only
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [gutmanTerm_jacoGraph_succ_step4 hn (Finset.mem_Iic.mp hk)]
  ring

/-- The sum of degrees in `jacoGraph n` (`2 ≤ n`) up to `primeJaconianVertex` equals
`((i.1 + 1).choose 2) + (i.1 + 1) = (i.1 + 1) * (i.1 + 2) / 2`. -/
theorem sum_degree_jacoGraph_le_primeJaconianVertex {n : ℕ} (hn : 2 ≤ n) :
    let i := primeJaconianVertex n (by omega)
    (∑ k ∈ Finset.Iic i, (jacoGraph n).degree k) = (i.1 + 1).choose 2 + (i.1 + 1) ∧
      (∑ k ∈ Finset.Iic i, (jacoGraph n).degree k) = (i.1 + 1) * (i.1 + 2) / 2 := by
  dsimp only
  have hi_lt := (primeJaconianVertex n (by omega)).isLt
  have hsum : (∑ k ∈ Finset.Iic (primeJaconianVertex n (by omega)), (jacoGraph n).degree k) =
      ∑ m ∈ Finset.range ((primeJaconianVertex n (by omega)).1 + 1), (m + 1) := by
    refine Finset.sum_bij (fun k _ ↦ k.1) ?_
      (fun _ _ _ _ h ↦ Fin.ext h) ?_
      (fun k hk ↦ degree_jacoGraph_of_le_primeJaconianVertex hn (Finset.mem_Iic.mp hk))
    · intro k hk
      have hle := Fin.le_def.mp (Finset.mem_Iic.mp hk)
      rw [Finset.mem_range]; omega
    · intro m hm
      rw [Finset.mem_range] at hm
      exact ⟨⟨m, by omega⟩, Finset.mem_Iic.mpr (Fin.le_def.mpr (by dsimp only; omega)), rfl⟩
  rw [hsum, Finset.sum_add_distrib, Finset.sum_range_id, Finset.sum_const, Finset.card_range,
    smul_eq_mul, mul_one, ← Nat.choose_two_right]
  refine ⟨rfl, ?_⟩
  let m := (primeJaconianVertex n (by omega)).1 + 1
  have hchoose : (m + 1).choose 2 = m.choose 2 + m := by
    rw [Nat.choose_succ_succ m 1, Nat.choose_one_right, add_comm]
  change m.choose 2 + m = m * (m + 1) / 2
  rw [← hchoose, Nat.choose_two_right, Nat.add_sub_cancel, mul_comm]

/-- Pairwise Gutman contribution in $J^*_{n+1}(x)$ (`2 ≤ n`) between any Hope vertex
`t > primeJaconianVertex` and the newly added vertex `Fin.last n` ($v_{n+1}$). -/
theorem gutmanTerm_jacoGraph_succ_step5 {n : ℕ} (hn : 2 ≤ n) {t : Fin n}
    (ht : primeJaconianVertex n (by omega) < t) :
    (jacoGraph (n + 1)).degree t.castSucc * (jacoGraph (n + 1)).degree (Fin.last n) *
        (jacoGraph (n + 1)).dist t.castSucc (Fin.last n) =
      ((jacoGraph n).degree t + 1) * (n - ((primeJaconianVertex n (by omega)).1 + 1)) * 1 := by
  rw [degree_jacoGraph_succ_castSucc_of_gt hn ht, degree_jacoGraph_succ_last hn,
    dist_jacoGraph_succ_castSucc_last_of_gt hn ht]

/-- Summed Gutman contribution in $J^*_{n+1}(x)$ (`2 ≤ n`) over pairs `(t, Fin.last n)` for
`primeJaconianVertex < t`. -/
theorem sum_gutmanTerm_jacoGraph_succ_step5 {n : ℕ} (hn : 2 ≤ n) :
    let i := primeJaconianVertex n (by omega)
    (∑ t ∈ Finset.Ioi i,
        (jacoGraph (n + 1)).degree t.castSucc * (jacoGraph (n + 1)).degree (Fin.last n) *
          (jacoGraph (n + 1)).dist t.castSucc (Fin.last n)) =
      (n - (i.1 + 1)) * ∑ t ∈ Finset.Ioi i, ((jacoGraph n).degree t + 1) := by
  dsimp only
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  rw [gutmanTerm_jacoGraph_succ_step5 hn (Finset.mem_Ioi.mp ht)]
  ring

/-- Repaired recursive formula for the Gutman index of the underlying Jaco graph $J^*_{n+1}(x)$
(`2 ≤ n`). -/
theorem gutmanIndex_jacoGraph_succ (n : ℕ) (hn : 2 ≤ n) :
    gutmanIndex (jacoGraph (n + 1)) = repairedGutmanSuccRHS n hn := by
  let i := primeJaconianVertex n (by omega)
  rw [gutmanIndex_fin_eq_sum_lt (jacoGraph (n + 1)), sum_fin_succ_lt_peel_last,
    sum_fin_lt_split i, sum_univ_split_Iic_Ioi i,
    sum_gutmanTerm_jacoGraph_succ_step1 hn, sum_gutmanTerm_jacoGraph_succ_step2 hn,
    sum_gutmanTerm_jacoGraph_succ_step3 hn, sum_gutmanTerm_jacoGraph_succ_step4 hn,
    sum_gutmanTerm_jacoGraph_succ_step5 hn, repairedGutmanSuccRHS_def,
    gutmanIndex_jacoGraph_split hn]
  dsimp only [i]
  ring

/-- Expanded display form of the repaired recursive formula for $\mathrm{Gut}(J^*_{n+1}(x))$
(`2 ≤ n`), writing the Hope-pair constant term explicitly as
`(n - (i.1 + 1)) * (n - (i.1 + 1) - 1) / 2`. -/
theorem gutmanIndex_jacoGraph_succ_expanded (n : ℕ) (hn : 2 ≤ n) :
    let i := primeJaconianVertex n (by omega)
    gutmanIndex (jacoGraph (n + 1)) = gutmanIndex (jacoGraph n) +
      (∑ k ∈ Finset.Iic i, ∑ t ∈ Finset.Ioi i, (jacoGraph n).degree k * (jacoGraph n).dist k t) +
      (∑ t ∈ Finset.Ioi i, ∑ q ∈ Finset.Ioi t,
        ((jacoGraph n).degree t + (jacoGraph n).degree q)) +
      (n - (i.1 + 1)) * ((∑ k ∈ Finset.Iic i,
          (jacoGraph n).degree k * ((jacoGraph n).dist k (firstHopeVertex n hn) + 1)) +
        ∑ t ∈ Finset.Ioi i, ((jacoGraph n).degree t + 1)) +
      (n - (i.1 + 1)) * (n - (i.1 + 1) - 1) / 2 := by
  dsimp only
  rw [gutmanIndex_jacoGraph_succ n hn, repairedGutmanSuccRHS_def]
  dsimp only
  rw [choose_two_sub_primeJaconianVertex n hn]

end StepwiseRecursion

/-! ### 3. Stepwise Gap Characterization and Concrete Counterexamples -/

section GapAndCounterexamples

/-- For `2 ≤ n` and `k ≤ primeJaconianVertex`, the distance in `jacoGraph n` from `k` to
`firstHopeVertex n hn` never exceeds the distance from `k` to the last vertex `⟨n - 1, _⟩`. -/
theorem dist_jacoGraph_firstHopeVertex_le_last {n : ℕ} (hn : 2 ≤ n) {k : Fin n}
    (hk : k ≤ primeJaconianVertex n (by omega)) :
    (jacoGraph n).dist k (firstHopeVertex n hn) ≤ (jacoGraph n).dist k ⟨n - 1, by omega⟩ := by
  have hlt := primeJaconianVertex_val_add_one_lt hn
  exact dist_jacoGraph_firstHopeVertex_le hn hk (Fin.lt_def.mpr (by dsimp only; omega))

/-- Exact integer difference between $\mathrm{Gut}(J^*_{n+1}(x))$ and `printedGutmanSuccRHS n hn`
for all `2 ≤ n`, decomposing the discrepancy into the four contributions from Hope-pair counting,
Jaconian-prefix degree summation, Hope-vertex degree increments, and replacement of
`firstHopeVertex` by `v_n`. -/
theorem gutmanIndex_jacoGraph_succ_sub_printed (n : ℕ) (hn : 2 ≤ n) :
    let i := primeJaconianVertex n (by omega)
    (gutmanIndex (jacoGraph (n + 1)) : ℤ) - (printedGutmanSuccRHS n hn : ℤ) =
      ((n - (i.1 + 1) - 1).choose 2 : ℤ) +
        ((i.1 + 1).choose 2 * (n - (i.1 + 1)) : ℤ) +
        ((n - (i.1 + 1)) ^ 2 : ℤ) -
        (n - (i.1 + 1) : ℤ) *
          ∑ k ∈ Finset.Iic i,
            ((jacoGraph n).degree k : ℤ) *
              (((jacoGraph n).dist k ⟨n - 1, by omega⟩ : ℤ) -
                ((jacoGraph n).dist k (firstHopeVertex n hn) : ℤ)) := by
  dsimp only
  have hi_lt := primeJaconianVertex_val_add_one_lt hn
  let i := primeJaconianVertex n (by omega)
  have hh_choose : (n - (i.1 + 1)).choose 2 =
      (n - (i.1 + 1) - 1).choose 2 + (n - (i.1 + 1) - 1) := by
    have heq : n - (i.1 + 1) = (n - (i.1 + 1) - 1) + 1 := by dsimp only [i]; omega
    conv_lhs => rw [heq]
    rw [Nat.choose_succ_succ (n - (i.1 + 1) - 1) 1, Nat.choose_one_right, add_comm]
  have hstep4_split :
      (∑ k ∈ Finset.Iic i,
        (jacoGraph n).degree k * ((jacoGraph n).dist k (firstHopeVertex n hn) + 1)) =
      (∑ k ∈ Finset.Iic i, (jacoGraph n).degree k * (jacoGraph n).dist k (firstHopeVertex n hn)) +
        ((i.1 + 1).choose 2 + (i.1 + 1)) := by
    have hmul1 : ∀ k ∈ Finset.Iic i,
        (jacoGraph n).degree k * ((jacoGraph n).dist k (firstHopeVertex n hn) + 1) =
        (jacoGraph n).degree k * (jacoGraph n).dist k (firstHopeVertex n hn) +
          (jacoGraph n).degree k := fun _ _ ↦ by ring
    rw [Finset.sum_congr rfl hmul1, Finset.sum_add_distrib,
      (sum_degree_jacoGraph_le_primeJaconianVertex hn).1]
  have hstep5_split :
      (∑ t ∈ Finset.Ioi i, ((jacoGraph n).degree t + 1)) =
      (∑ t ∈ Finset.Ioi i, (jacoGraph n).degree t) + (n - (i.1 + 1)) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Fin.card_Ioi, smul_eq_mul, mul_one]
    have hsub : n - 1 - i.1 = n - (i.1 + 1) := by dsimp only [i]; omega
    rw [hsub]
  rw [gutmanIndex_jacoGraph_succ n hn, repairedGutmanSuccRHS_def, printedGutmanSuccRHS_def]
  dsimp only [i] at hh_choose hstep4_split hstep5_split ⊢
  rw [hh_choose, hstep4_split, hstep5_split]
  have hcast_h : ((n - ((primeJaconianVertex n (by omega)).1 + 1) : ℕ) : ℤ) =
      (n : ℤ) - (((primeJaconianVertex n (by omega)).1 : ℤ) + 1) := by
    rw [Nat.cast_sub hi_lt.le]; push_cast; ring
  have hcast_hm1 : ((n - ((primeJaconianVertex n (by omega)).1 + 1) - 1 : ℕ) : ℤ) =
      (n : ℤ) - (((primeJaconianVertex n (by omega)).1 : ℤ) + 1) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n - ((primeJaconianVertex n (by omega)).1 + 1)),
      hcast_h, Nat.cast_one]
  push_cast
  rw [hcast_h, hcast_hm1]
  have hsum_diff :
      (∑ k ∈ Finset.Iic (primeJaconianVertex n (by omega)),
          ((jacoGraph n).degree k : ℤ) *
            (((jacoGraph n).dist k ⟨n - 1, by omega⟩ : ℤ) -
              ((jacoGraph n).dist k (firstHopeVertex n hn) : ℤ))) =
      (∑ k ∈ Finset.Iic (primeJaconianVertex n (by omega)),
          ((jacoGraph n).degree k : ℤ) * ((jacoGraph n).dist k ⟨n - 1, by omega⟩ : ℤ)) -
        ∑ k ∈ Finset.Iic (primeJaconianVertex n (by omega)),
          ((jacoGraph n).degree k : ℤ) * ((jacoGraph n).dist k (firstHopeVertex n hn) : ℤ) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsum_diff]
  ring

@[simp] theorem gutmanIndex_jacoGraph_zero : gutmanIndex (jacoGraph 0) = 0 :=
  gutmanIndex_of_subsingleton _

@[simp] theorem gutmanIndex_jacoGraph_one : gutmanIndex (jacoGraph 1) = 0 :=
  gutmanIndex_of_subsingleton _

private lemma primeJaconianVertex_eq_of_degree_le {n : ℕ} (hn : 2 ≤ n) (v : Fin n)
    (hv : (jacoGraph n).degree v = v.1 + 1)
    (hle : ∀ u : Fin n, (jacoGraph n).degree u ≤ v.1 + 1) :
    primeJaconianVertex n (by omega) = v := by
  have hmax : (jacoGraph n).maxDegree = v.1 + 1 :=
    le_antisymm ((jacoGraph n).maxDegree_le_of_forall_degree_le _ hle)
      (hv ▸ (jacoGraph n).degree_le_maxDegree v)
  have hdeg := maxDegree_jacoGraph hn
  exact Fin.ext (by omega)

private lemma mem_jaconianVertices_one_zero_iff {n : ℕ} (hn : 2 ≤ n) (x : Fin n) :
    x ∈ jaconianVertices 1 0 n ↔
      (jacoGraph n).degree x = (primeJaconianVertex n (by omega)).1 + 1 := by
  rw [mem_jaconianVertices_iff, maxDegree_jacoGraph hn]

/-- In `jacoGraph 2`, the prime Jaconian vertex is `0` ($v_1$). -/
theorem primeJaconianVertex_two : primeJaconianVertex 2 (by omega) = ⟨0, by decide⟩ := by
  have hlt := primeJaconianVertex_val_add_one_lt (n := 2) (by omega)
  exact Fin.ext (by dsimp only; omega)

private lemma firstHopeVertex_two : firstHopeVertex 2 (by omega) = 1 := by
  ext; rw [val_firstHopeVertex, primeJaconianVertex_two]; rfl

private lemma degree_jacoGraph_two :
    (jacoGraph 2).degree 0 = 1 ∧ (jacoGraph 2).degree 1 = 1 := by
  refine ⟨degree_jacoGraph_zero (by omega), ?_⟩
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hset : (jacoGraph 2).neighborFinset 1 = {0} := by
    ext x; fin_cases x
    · simp only [Fin.zero_eta, SimpleGraph.mem_neighborFinset, Finset.mem_singleton, iff_true]
      exact (jacoGraph_adj_zero_one (n := 2) (by omega)).symm
    · simp
  rw [hset]; rfl

private lemma dist_jacoGraph_two_zero_one : (jacoGraph 2).dist 0 1 = 1 :=
  SimpleGraph.dist_eq_one_iff_adj.mpr (jacoGraph_adj_zero_one (by omega))

/-- Both vertices of `jacoGraph 2` belong to `jaconianVertices 1 0 2`. -/
theorem jaconianVertices_two :
    jaconianVertices 1 0 2 = {⟨0, by decide⟩, ⟨1, by decide⟩} := by
  obtain ⟨hd0, hd1⟩ := degree_jacoGraph_two
  ext x; fin_cases x
  · change (0 : Fin 2) ∈ jaconianVertices 1 0 2 ↔ (0 : Fin 2) ∈ ({0, 1} : Finset (Fin 2))
    rw [mem_jaconianVertices_one_zero_iff (by omega), primeJaconianVertex_two, hd0]; decide
  · change (1 : Fin 2) ∈ jaconianVertices 1 0 2 ↔ (1 : Fin 2) ∈ ({0, 1} : Finset (Fin 2))
    rw [mem_jaconianVertices_one_zero_iff (by omega), primeJaconianVertex_two, hd1]; decide

/-- The Gutman index of $J^*_2(x)$ equals `1`. -/
theorem gutmanIndex_jacoGraph_two : gutmanIndex (jacoGraph 2) = 1 := by
  rw [gutmanIndex_fin_eq_sum_lt (jacoGraph 2), Fin.sum_univ_two]
  have h0 : Finset.Ioi (0 : Fin 2) = {1} := by decide
  have h1 : Finset.Ioi (1 : Fin 2) = ∅ := by decide
  rw [h0, h1, Finset.sum_singleton, Finset.sum_empty, degree_jacoGraph_two.1,
    degree_jacoGraph_two.2, dist_jacoGraph_two_zero_one]
  rfl

/-- The Gutman index of $J^*_3(x)$ equals `6`. -/
theorem gutmanIndex_jacoGraph_three : gutmanIndex (jacoGraph 3) = 6 := by
  rw [gutmanIndex_jacoGraph_succ 2 (by omega), repairedGutmanSuccRHS_def]
  dsimp only
  rw [show primeJaconianVertex 2 (by omega) = (0 : Fin 2) from primeJaconianVertex_two,
    firstHopeVertex_two, gutmanIndex_jacoGraph_two]
  have hIic : Finset.Iic (0 : Fin 2) = {0} := by decide
  have hIoi0 : Finset.Ioi (0 : Fin 2) = {1} := by decide
  have hIoi1 : Finset.Ioi (1 : Fin 2) = ∅ := by decide
  rw [hIic, hIoi0, Finset.sum_singleton, Finset.sum_singleton, Finset.sum_singleton, hIoi1,
    Finset.sum_empty, Finset.sum_singleton, Finset.sum_singleton,
    degree_jacoGraph_two.1, degree_jacoGraph_two.2, dist_jacoGraph_two_zero_one]
  norm_num

/-- At `n = 2`, `printedGutmanSuccRHS` evaluates to `5`. -/
theorem printedGutmanSuccRHS_two : printedGutmanSuccRHS 2 (by omega) = 5 := by
  have hgap := gutmanIndex_jacoGraph_succ_sub_printed 2 (by omega)
  dsimp only at hgap
  rw [gutmanIndex_jacoGraph_three,
    show primeJaconianVertex 2 (by omega) = (0 : Fin 2) from primeJaconianVertex_two,
    firstHopeVertex_two] at hgap
  have hIic : Finset.Iic (0 : Fin 2) = {0} := by decide
  have hlast : (⟨2 - 1, by omega⟩ : Fin 2) = 1 := rfl
  rw [hIic, hlast, Finset.sum_singleton, sub_self, mul_zero] at hgap
  norm_num at hgap; omega

/-- Smallest counterexample (`n = 2`) to the printed recursion: $\mathrm{Gut}(J^*_3(x)) = 6$,
whereas `printedGutmanSuccRHS 2 _ = 5`. -/
theorem gutmanIndex_jacoGraph_succ_two_ne_printed :
    gutmanIndex (jacoGraph 3) = 6 ∧
      printedGutmanSuccRHS 2 (by omega) = 5 ∧
      gutmanIndex (jacoGraph 3) ≠ printedGutmanSuccRHS 2 (by omega) :=
  ⟨gutmanIndex_jacoGraph_three, printedGutmanSuccRHS_two, by
    rw [gutmanIndex_jacoGraph_three, printedGutmanSuccRHS_two]; decide⟩

private lemma degree_jacoGraph_three :
    (jacoGraph 3).degree 0 = 1 ∧ (jacoGraph 3).degree 1 = 2 ∧ (jacoGraph 3).degree 2 = 1 :=
  ⟨(degree_jacoGraph_succ_castSucc_of_le (n := 2) (u := 0) (by omega)
      (by rw [primeJaconianVertex_two]; decide)).trans degree_jacoGraph_two.1,
    (degree_jacoGraph_succ_castSucc_of_gt (n := 2) (u := 1) (by omega)
      (by rw [primeJaconianVertex_two]; decide)).trans (by rw [degree_jacoGraph_two.2]),
    by
      change (jacoGraph 3).degree (Fin.last 2) = 1
      rw [degree_jacoGraph_succ_last (n := 2) (by omega), primeJaconianVertex_two]; rfl⟩

private lemma dist_jacoGraph_three :
    (jacoGraph 3).dist 0 1 = 1 ∧ (jacoGraph 3).dist 0 2 = 2 ∧ (jacoGraph 3).dist 1 2 = 1 :=
  ⟨(dist_jacoGraph_succ_castSucc (n := 2) (by omega) 0 1).trans dist_jacoGraph_two_zero_one,
    (dist_jacoGraph_succ_castSucc_last_of_le (n := 2) (k := 0) (by omega)
      (by rw [primeJaconianVertex_two]; decide)).trans
      (by rw [firstHopeVertex_two, dist_jacoGraph_two_zero_one]),
    dist_jacoGraph_succ_castSucc_last_of_gt (n := 2) (t := 1) (by omega)
      (by rw [primeJaconianVertex_two]; decide)⟩

/-- In `jacoGraph 3`, the prime Jaconian vertex is `1` ($v_2$). -/
theorem primeJaconianVertex_three : primeJaconianVertex 3 (by omega) = ⟨1, by decide⟩ := by
  have hge := one_le_primeJaconianVertex_val (n := 3) (by omega)
  have hlt := primeJaconianVertex_val_add_one_lt (n := 3) (by omega)
  exact Fin.ext (by dsimp only; omega)

private lemma firstHopeVertex_three : firstHopeVertex 3 (by omega) = 2 := by
  ext; rw [val_firstHopeVertex, primeJaconianVertex_three]; rfl

/-- `jacoGraph 3` has the unique Jaconian vertex `1` ($v_2$). -/
theorem jaconianVertices_three : jaconianVertices 1 0 3 = {⟨1, by decide⟩} := by
  obtain ⟨hd0, hd1, hd2⟩ := degree_jacoGraph_three
  ext x; fin_cases x
  · change (0 : Fin 3) ∈ jaconianVertices 1 0 3 ↔ (0 : Fin 3) ∈ ({1} : Finset (Fin 3))
    rw [mem_jaconianVertices_one_zero_iff (by omega), primeJaconianVertex_three, hd0]; decide
  · change (1 : Fin 3) ∈ jaconianVertices 1 0 3 ↔ (1 : Fin 3) ∈ ({1} : Finset (Fin 3))
    rw [mem_jaconianVertices_one_zero_iff (by omega), primeJaconianVertex_three, hd1]; decide
  · change (2 : Fin 3) ∈ jaconianVertices 1 0 3 ↔ (2 : Fin 3) ∈ ({1} : Finset (Fin 3))
    rw [mem_jaconianVertices_one_zero_iff (by omega), primeJaconianVertex_three, hd2]; decide

/-- The Gutman index of $J^*_4(x)$ equals `19`. -/
theorem gutmanIndex_jacoGraph_four : gutmanIndex (jacoGraph 4) = 19 := by
  obtain ⟨hd0, hd1, hd2⟩ := degree_jacoGraph_three
  obtain ⟨_, hdist02, hdist12⟩ := dist_jacoGraph_three
  rw [gutmanIndex_jacoGraph_succ 3 (by omega), repairedGutmanSuccRHS_def]
  dsimp only
  rw [show primeJaconianVertex 3 (by omega) = (1 : Fin 3) from primeJaconianVertex_three,
    firstHopeVertex_three, gutmanIndex_jacoGraph_three]
  have hIic : Finset.Iic (1 : Fin 3) = {0, 1} := by decide
  have hIoi1 : Finset.Ioi (1 : Fin 3) = {2} := by decide
  have hIoi2 : Finset.Ioi (2 : Fin 3) = ∅ := by decide
  rw [hIic, hIoi1, Finset.sum_pair (by decide), Finset.sum_singleton, Finset.sum_singleton,
    Finset.sum_singleton, hIoi2, Finset.sum_empty, Finset.sum_pair (by decide),
    Finset.sum_singleton, hd0, hd1, hd2, hdist02, hdist12]
  norm_num

/-- At `n = 3`, `printedGutmanSuccRHS` evaluates to `17`. -/
theorem printedGutmanSuccRHS_three : printedGutmanSuccRHS 3 (by omega) = 17 := by
  have hgap := gutmanIndex_jacoGraph_succ_sub_printed 3 (by omega)
  dsimp only at hgap
  rw [gutmanIndex_jacoGraph_four,
    show primeJaconianVertex 3 (by omega) = (1 : Fin 3) from primeJaconianVertex_three,
    firstHopeVertex_three] at hgap
  have hIic : Finset.Iic (1 : Fin 3) = {0, 1} := by decide
  have hlast : (⟨3 - 1, by omega⟩ : Fin 3) = 2 := rfl
  rw [hIic, hlast, Finset.sum_pair (by decide)] at hgap
  simp only [sub_self, mul_zero] at hgap
  norm_num at hgap; omega

/-- Counterexample at `n = 3` (where `jaconianVertices 1 0 3` is the singleton `{v_2}`):
$\mathrm{Gut}(J^*_4(x)) = 19$, whereas `printedGutmanSuccRHS 3 _ = 17`. -/
theorem gutmanIndex_jacoGraph_succ_three_ne_printed :
    jaconianVertices 1 0 3 = {⟨1, by decide⟩} ∧ gutmanIndex (jacoGraph 4) = 19 ∧
      printedGutmanSuccRHS 3 (by omega) = 17 ∧
      gutmanIndex (jacoGraph 4) ≠ printedGutmanSuccRHS 3 (by omega) :=
  ⟨jaconianVertices_three, gutmanIndex_jacoGraph_four, printedGutmanSuccRHS_three, by
    rw [gutmanIndex_jacoGraph_four, printedGutmanSuccRHS_three]; decide⟩

private lemma degree_jacoGraph_four :
    (jacoGraph 4).degree 0 = 1 ∧ (jacoGraph 4).degree 1 = 2 ∧
      (jacoGraph 4).degree 2 = 2 ∧ (jacoGraph 4).degree 3 = 1 := by
  obtain ⟨hd0, hd1, hd2⟩ := degree_jacoGraph_three
  exact ⟨(degree_jacoGraph_succ_castSucc_of_le (n := 3) (u := 0) (by omega)
      (by rw [primeJaconianVertex_three]; decide)).trans hd0,
    (degree_jacoGraph_succ_castSucc_of_le (n := 3) (u := 1) (by omega)
      (by rw [primeJaconianVertex_three]; decide)).trans hd1,
    (degree_jacoGraph_succ_castSucc_of_gt (n := 3) (u := 2) (by omega)
      (by rw [primeJaconianVertex_three]; decide)).trans (by rw [hd2]),
    by
      change (jacoGraph 4).degree (Fin.last 3) = 1
      rw [degree_jacoGraph_succ_last (n := 3) (by omega), primeJaconianVertex_three]; rfl⟩

private lemma dist_jacoGraph_four :
    (jacoGraph 4).dist 0 2 = 2 ∧ (jacoGraph 4).dist 0 3 = 3 ∧
      (jacoGraph 4).dist 1 2 = 1 ∧ (jacoGraph 4).dist 1 3 = 2 := by
  obtain ⟨_, hdist02, hdist12⟩ := dist_jacoGraph_three
  exact ⟨(dist_jacoGraph_succ_castSucc (n := 3) (by omega) 0 2).trans hdist02,
    (dist_jacoGraph_succ_castSucc_last_of_le (n := 3) (k := 0) (by omega)
      (by rw [primeJaconianVertex_three]; decide)).trans (by rw [firstHopeVertex_three, hdist02]),
    (dist_jacoGraph_succ_castSucc (n := 3) (by omega) 1 2).trans hdist12,
    (dist_jacoGraph_succ_castSucc_last_of_le (n := 3) (k := 1) (by omega)
      (by rw [primeJaconianVertex_three]; decide)).trans (by rw [firstHopeVertex_three, hdist12])⟩

/-- In `jacoGraph 4`, the prime Jaconian vertex is `1` ($v_2$). -/
theorem primeJaconianVertex_four : primeJaconianVertex 4 (by omega) = ⟨1, by decide⟩ := by
  obtain ⟨hd0, hd1, hd2, hd3⟩ := degree_jacoGraph_four
  refine primeJaconianVertex_eq_of_degree_le (by omega) ⟨1, by decide⟩ hd1 fun u ↦ ?_
  fin_cases u <;> [change (jacoGraph 4).degree 0 ≤ 2; change (jacoGraph 4).degree 1 ≤ 2;
    change (jacoGraph 4).degree 2 ≤ 2; change (jacoGraph 4).degree 3 ≤ 2] <;> omega

private lemma firstHopeVertex_four : firstHopeVertex 4 (by omega) = 2 := by
  ext; rw [val_firstHopeVertex, primeJaconianVertex_four]; rfl

/-- Pointwise witness at `n = 4` that the distance from `v_1` (`0 ≤ primeJaconianVertex`) to `v_n`
($v_4$) strictly exceeds its distance to `firstHopeVertex` ($v_3$): `3 > 2`. -/
theorem dist_jacoGraph_four_last_gt_firstHope :
    primeJaconianVertex 4 (by omega) = ⟨1, by decide⟩ ∧
      firstHopeVertex 4 (by omega) = ⟨2, by decide⟩ ∧
      (jacoGraph 4).dist ⟨0, by decide⟩ (firstHopeVertex 4 (by omega)) = 2 ∧
      (jacoGraph 4).dist ⟨0, by decide⟩ ⟨3, by decide⟩ = 3 ∧
      (jacoGraph 4).dist ⟨0, by decide⟩ (firstHopeVertex 4 (by omega)) <
        (jacoGraph 4).dist ⟨0, by decide⟩ ⟨3, by decide⟩ := by
  obtain ⟨h02, h03, _, _⟩ := dist_jacoGraph_four
  refine ⟨primeJaconianVertex_four, firstHopeVertex_four, ?_, h03, ?_⟩
  · rw [firstHopeVertex_four]; exact h02
  · rw [firstHopeVertex_four]; change (jacoGraph 4).dist 0 2 < (jacoGraph 4).dist 0 3; omega

/-- The Gutman index of $J^*_5(x)$ equals `58`. -/
theorem gutmanIndex_jacoGraph_five : gutmanIndex (jacoGraph 5) = 58 := by
  obtain ⟨hd0, hd1, hd2, hd3⟩ := degree_jacoGraph_four
  obtain ⟨h02, h03, h12, h13⟩ := dist_jacoGraph_four
  rw [gutmanIndex_jacoGraph_succ 4 (by omega), repairedGutmanSuccRHS_def]
  dsimp only
  rw [show primeJaconianVertex 4 (by omega) = (1 : Fin 4) from primeJaconianVertex_four,
    firstHopeVertex_four, gutmanIndex_jacoGraph_four]
  have hIic : Finset.Iic (1 : Fin 4) = {0, 1} := by decide
  have hIoi1 : Finset.Ioi (1 : Fin 4) = {2, 3} := by decide
  have hIoi2 : Finset.Ioi (2 : Fin 4) = {3} := by decide
  have hIoi3 : Finset.Ioi (3 : Fin 4) = ∅ := by decide
  rw [hIic, hIoi1, Finset.sum_pair (by decide), Finset.sum_pair (by decide),
    Finset.sum_pair (by decide), Finset.sum_pair (by decide), hIoi2, hIoi3,
    Finset.sum_singleton, Finset.sum_empty, Finset.sum_pair (by decide),
    Finset.sum_pair (by decide), hd0, hd1, hd2, hd3, h02, h03, h12, h13]
  norm_num

/-- At `n = 4`, opposing Step 4 and Step 5 errors cancel numerically so that
`printedGutmanSuccRHS 4 _ = 58 = gutmanIndex (jacoGraph 5)`. -/
theorem printedGutmanSuccRHS_four : printedGutmanSuccRHS 4 (by omega) = 58 := by
  obtain ⟨hd0, hd1, _, _⟩ := degree_jacoGraph_four
  obtain ⟨h02, h03, h12, h13⟩ := dist_jacoGraph_four
  have hgap := gutmanIndex_jacoGraph_succ_sub_printed 4 (by omega)
  dsimp only at hgap
  rw [gutmanIndex_jacoGraph_five,
    show primeJaconianVertex 4 (by omega) = (1 : Fin 4) from primeJaconianVertex_four,
    firstHopeVertex_four] at hgap
  have hIic : Finset.Iic (1 : Fin 4) = {0, 1} := by decide
  have hlast : (⟨4 - 1, by omega⟩ : Fin 4) = 3 := rfl
  rw [hIic, hlast, Finset.sum_pair (by decide), hd0, hd1, h02, h03, h12, h13] at hgap
  norm_num at hgap; omega

private lemma degree_jacoGraph_five :
    (jacoGraph 5).degree 0 = 1 ∧ (jacoGraph 5).degree 1 = 2 ∧ (jacoGraph 5).degree 2 = 3 ∧
      (jacoGraph 5).degree 3 = 2 ∧ (jacoGraph 5).degree 4 = 2 := by
  obtain ⟨hd0, hd1, hd2, hd3⟩ := degree_jacoGraph_four
  exact ⟨(degree_jacoGraph_succ_castSucc_of_le (n := 4) (u := 0) (by omega)
      (by rw [primeJaconianVertex_four]; decide)).trans hd0,
    (degree_jacoGraph_succ_castSucc_of_le (n := 4) (u := 1) (by omega)
      (by rw [primeJaconianVertex_four]; decide)).trans hd1,
    (degree_jacoGraph_succ_castSucc_of_gt (n := 4) (u := 2) (by omega)
      (by rw [primeJaconianVertex_four]; decide)).trans (by rw [hd2]),
    (degree_jacoGraph_succ_castSucc_of_gt (n := 4) (u := 3) (by omega)
      (by rw [primeJaconianVertex_four]; decide)).trans (by rw [hd3]),
    by
      change (jacoGraph 5).degree (Fin.last 4) = 2
      rw [degree_jacoGraph_succ_last (n := 4) (by omega), primeJaconianVertex_four]; rfl⟩

private lemma dist_jacoGraph_five :
    (jacoGraph 5).dist 0 3 = 3 ∧ (jacoGraph 5).dist 0 4 = 3 ∧
      (jacoGraph 5).dist 1 3 = 2 ∧ (jacoGraph 5).dist 1 4 = 2 ∧
      (jacoGraph 5).dist 2 3 = 1 ∧ (jacoGraph 5).dist 2 4 = 1 := by
  obtain ⟨h02, h03, h12, h13⟩ := dist_jacoGraph_four
  exact ⟨(dist_jacoGraph_succ_castSucc (n := 4) (by omega) 0 3).trans h03,
    (dist_jacoGraph_succ_castSucc_last_of_le (n := 4) (k := 0) (by omega)
      (by rw [primeJaconianVertex_four]; decide)).trans (by rw [firstHopeVertex_four, h02]),
    (dist_jacoGraph_succ_castSucc (n := 4) (by omega) 1 3).trans h13,
    (dist_jacoGraph_succ_castSucc_last_of_le (n := 4) (k := 1) (by omega)
      (by rw [primeJaconianVertex_four]; decide)).trans (by rw [firstHopeVertex_four, h12]),
    (dist_jacoGraph_succ_castSucc (n := 4) (by omega) 2 3).trans
      (dist_jacoGraph_of_gt_primeJaconianVertex (n := 4) (by omega)
        (by rw [primeJaconianVertex_four]; decide) (by decide)),
    dist_jacoGraph_succ_castSucc_last_of_gt (n := 4) (t := 2) (by omega)
      (by rw [primeJaconianVertex_four]; decide)⟩

/-- In `jacoGraph 5`, the prime Jaconian vertex is `2` ($v_3$). -/
theorem primeJaconianVertex_five : primeJaconianVertex 5 (by omega) = ⟨2, by decide⟩ := by
  obtain ⟨hd0, hd1, hd2, hd3, hd4⟩ := degree_jacoGraph_five
  refine primeJaconianVertex_eq_of_degree_le (by omega) ⟨2, by decide⟩ hd2 fun u ↦ ?_
  fin_cases u <;> [change (jacoGraph 5).degree 0 ≤ 3; change (jacoGraph 5).degree 1 ≤ 3;
    change (jacoGraph 5).degree 2 ≤ 3; change (jacoGraph 5).degree 3 ≤ 3;
    change (jacoGraph 5).degree 4 ≤ 3] <;> omega

private lemma firstHopeVertex_five : firstHopeVertex 5 (by omega) = 3 := by
  ext; rw [val_firstHopeVertex, primeJaconianVertex_five]; rfl

/-- `jacoGraph 5` has the unique Jaconian vertex `2` ($v_3$). -/
theorem jaconianVertices_five : jaconianVertices 1 0 5 = {⟨2, by decide⟩} := by
  obtain ⟨hd0, hd1, hd2, hd3, hd4⟩ := degree_jacoGraph_five
  ext x; fin_cases x <;>
    [change (0 : Fin 5) ∈ _ ↔ (0 : Fin 5) ∈ ({2} : Finset (Fin 5));
     change (1 : Fin 5) ∈ _ ↔ (1 : Fin 5) ∈ ({2} : Finset (Fin 5));
     change (2 : Fin 5) ∈ _ ↔ (2 : Fin 5) ∈ ({2} : Finset (Fin 5));
     change (3 : Fin 5) ∈ _ ↔ (3 : Fin 5) ∈ ({2} : Finset (Fin 5));
     change (4 : Fin 5) ∈ _ ↔ (4 : Fin 5) ∈ ({2} : Finset (Fin 5))] <;>
    rw [mem_jaconianVertices_one_zero_iff (by omega), primeJaconianVertex_five] <;>
    [rw [hd0]; rw [hd1]; rw [hd2]; rw [hd3]; rw [hd4]] <;> decide

/-- The Gutman index of $J^*_6(x)$ equals `127`. -/
theorem gutmanIndex_jacoGraph_six : gutmanIndex (jacoGraph 6) = 127 := by
  obtain ⟨hd0, hd1, hd2, hd3, hd4⟩ := degree_jacoGraph_five
  obtain ⟨h03, h04, h13, h14, h23, h24⟩ := dist_jacoGraph_five
  rw [gutmanIndex_jacoGraph_succ 5 (by omega), repairedGutmanSuccRHS_def]
  dsimp only
  rw [show primeJaconianVertex 5 (by omega) = (2 : Fin 5) from primeJaconianVertex_five,
    firstHopeVertex_five, gutmanIndex_jacoGraph_five]
  have hIic : Finset.Iic (2 : Fin 5) = {0, 1, 2} := by decide
  have hIoi2 : Finset.Ioi (2 : Fin 5) = {3, 4} := by decide
  have hIoi3 : Finset.Ioi (3 : Fin 5) = {4} := by decide
  have hIoi4 : Finset.Ioi (4 : Fin 5) = ∅ := by decide
  rw [hIic, hIoi2,
    Finset.sum_insert (by decide), Finset.sum_pair (by decide),
    Finset.sum_pair (by decide), Finset.sum_pair (by decide), Finset.sum_pair (by decide),
    Finset.sum_pair (by decide), hIoi3, hIoi4, Finset.sum_singleton, Finset.sum_empty,
    Finset.sum_insert (by decide), Finset.sum_pair (by decide),
    Finset.sum_pair (by decide), hd0, hd1, hd2, hd3, hd4, h03, h04, h13, h14, h23, h24]
  norm_num

/-- At `n = 5`, `printedGutmanSuccRHS` evaluates to `117`. -/
theorem printedGutmanSuccRHS_five : printedGutmanSuccRHS 5 (by omega) = 117 := by
  obtain ⟨h03, h04, h13, h14, h23, h24⟩ := dist_jacoGraph_five
  have hgap := gutmanIndex_jacoGraph_succ_sub_printed 5 (by omega)
  dsimp only at hgap
  rw [gutmanIndex_jacoGraph_six,
    show primeJaconianVertex 5 (by omega) = (2 : Fin 5) from primeJaconianVertex_five,
    firstHopeVertex_five] at hgap
  have hIic : Finset.Iic (2 : Fin 5) = {0, 1, 2} := by decide
  have hlast : (⟨5 - 1, by omega⟩ : Fin 5) = 4 := rfl
  rw [hIic, hlast, Finset.sum_insert (by decide), Finset.sum_pair (by decide),
    h03, h04, h13, h14, h23, h24] at hgap
  norm_num at hgap; omega

/-- Counterexample at `n = 5` (where `jaconianVertices 1 0 5` is the singleton `{v_3}`):
$\mathrm{Gut}(J^*_6(x)) = 127$, whereas `printedGutmanSuccRHS 5 _ = 117`. -/
theorem gutmanIndex_jacoGraph_succ_five_ne_printed :
    jaconianVertices 1 0 5 = {⟨2, by decide⟩} ∧ gutmanIndex (jacoGraph 6) = 127 ∧
      printedGutmanSuccRHS 5 (by omega) = 117 ∧
      gutmanIndex (jacoGraph 6) ≠ printedGutmanSuccRHS 5 (by omega) :=
  ⟨jaconianVertices_five, gutmanIndex_jacoGraph_six, printedGutmanSuccRHS_five, by
    rw [gutmanIndex_jacoGraph_six, printedGutmanSuccRHS_five]; decide⟩

private lemma degree_jacoGraph_six :
    (jacoGraph 6).degree 0 = 1 ∧ (jacoGraph 6).degree 1 = 2 ∧ (jacoGraph 6).degree 2 = 3 ∧
      (jacoGraph 6).degree 3 = 3 ∧ (jacoGraph 6).degree 4 = 3 ∧ (jacoGraph 6).degree 5 = 2 := by
  obtain ⟨hd0, hd1, hd2, hd3, hd4⟩ := degree_jacoGraph_five
  exact ⟨(degree_jacoGraph_succ_castSucc_of_le (n := 5) (u := 0) (by omega)
      (by rw [primeJaconianVertex_five]; decide)).trans hd0,
    (degree_jacoGraph_succ_castSucc_of_le (n := 5) (u := 1) (by omega)
      (by rw [primeJaconianVertex_five]; decide)).trans hd1,
    (degree_jacoGraph_succ_castSucc_of_le (n := 5) (u := 2) (by omega)
      (by rw [primeJaconianVertex_five]; decide)).trans hd2,
    (degree_jacoGraph_succ_castSucc_of_gt (n := 5) (u := 3) (by omega)
      (by rw [primeJaconianVertex_five]; decide)).trans (by rw [hd3]),
    (degree_jacoGraph_succ_castSucc_of_gt (n := 5) (u := 4) (by omega)
      (by rw [primeJaconianVertex_five]; decide)).trans (by rw [hd4]),
    by
      change (jacoGraph 6).degree (Fin.last 5) = 2
      rw [degree_jacoGraph_succ_last (n := 5) (by omega), primeJaconianVertex_five]; rfl⟩

private lemma dist_jacoGraph_six :
    (jacoGraph 6).dist 0 3 = 3 ∧ (jacoGraph 6).dist 0 4 = 3 ∧ (jacoGraph 6).dist 0 5 = 4 ∧
      (jacoGraph 6).dist 1 3 = 2 ∧ (jacoGraph 6).dist 1 4 = 2 ∧ (jacoGraph 6).dist 1 5 = 3 ∧
      (jacoGraph 6).dist 2 3 = 1 ∧ (jacoGraph 6).dist 2 4 = 1 ∧ (jacoGraph 6).dist 2 5 = 2 := by
  obtain ⟨h03, h04, h13, h14, h23, h24⟩ := dist_jacoGraph_five
  exact ⟨(dist_jacoGraph_succ_castSucc (n := 5) (by omega) 0 3).trans h03,
    (dist_jacoGraph_succ_castSucc (n := 5) (by omega) 0 4).trans h04,
    (dist_jacoGraph_succ_castSucc_last_of_le (n := 5) (k := 0) (by omega)
      (by rw [primeJaconianVertex_five]; decide)).trans (by rw [firstHopeVertex_five, h03]),
    (dist_jacoGraph_succ_castSucc (n := 5) (by omega) 1 3).trans h13,
    (dist_jacoGraph_succ_castSucc (n := 5) (by omega) 1 4).trans h14,
    (dist_jacoGraph_succ_castSucc_last_of_le (n := 5) (k := 1) (by omega)
      (by rw [primeJaconianVertex_five]; decide)).trans (by rw [firstHopeVertex_five, h13]),
    (dist_jacoGraph_succ_castSucc (n := 5) (by omega) 2 3).trans h23,
    (dist_jacoGraph_succ_castSucc (n := 5) (by omega) 2 4).trans h24,
    (dist_jacoGraph_succ_castSucc_last_of_le (n := 5) (k := 2) (by omega)
      (by rw [primeJaconianVertex_five]; decide)).trans (by rw [firstHopeVertex_five, h23])⟩

/-- In `jacoGraph 6`, the prime Jaconian vertex is `2` ($v_3$), leaving `3` Hope vertices. -/
theorem primeJaconianVertex_six : primeJaconianVertex 6 (by omega) = ⟨2, by decide⟩ := by
  obtain ⟨hd0, hd1, hd2, hd3, hd4, hd5⟩ := degree_jacoGraph_six
  refine primeJaconianVertex_eq_of_degree_le (by omega) ⟨2, by decide⟩ hd2 fun u ↦ ?_
  fin_cases u <;> [change (jacoGraph 6).degree 0 ≤ 3; change (jacoGraph 6).degree 1 ≤ 3;
    change (jacoGraph 6).degree 2 ≤ 3; change (jacoGraph 6).degree 3 ≤ 3;
    change (jacoGraph 6).degree 4 ≤ 3; change (jacoGraph 6).degree 5 ≤ 3] <;> omega

private lemma firstHopeVertex_six : firstHopeVertex 6 (by omega) = 3 := by
  ext; rw [val_firstHopeVertex, primeJaconianVertex_six]; rfl

/-- The Gutman index of $J^*_7(x)$ equals `263`. -/
theorem gutmanIndex_jacoGraph_seven : gutmanIndex (jacoGraph 7) = 263 := by
  obtain ⟨hd0, hd1, hd2, hd3, hd4, hd5⟩ := degree_jacoGraph_six
  obtain ⟨h03, h04, h05, h13, h14, h15, h23, h24, h25⟩ := dist_jacoGraph_six
  rw [gutmanIndex_jacoGraph_succ 6 (by omega), repairedGutmanSuccRHS_def]
  dsimp only
  rw [show primeJaconianVertex 6 (by omega) = (2 : Fin 6) from primeJaconianVertex_six,
    firstHopeVertex_six, gutmanIndex_jacoGraph_six]
  have hIic : Finset.Iic (2 : Fin 6) = {0, 1, 2} := by decide
  have hIoi2 : Finset.Ioi (2 : Fin 6) = {3, 4, 5} := by decide
  have hIoi3 : Finset.Ioi (3 : Fin 6) = {4, 5} := by decide
  have hIoi4 : Finset.Ioi (4 : Fin 6) = {5} := by decide
  have hIoi5 : Finset.Ioi (5 : Fin 6) = ∅ := by decide
  rw [hIic, hIoi2,
    Finset.sum_insert (by decide), Finset.sum_pair (by decide),
    Finset.sum_insert (by decide), Finset.sum_pair (by decide),
    Finset.sum_insert (by decide), Finset.sum_pair (by decide),
    Finset.sum_insert (by decide), Finset.sum_pair (by decide),
    Finset.sum_insert (by decide), Finset.sum_pair (by decide),
    hIoi3, hIoi4, hIoi5, Finset.sum_pair (by decide), Finset.sum_singleton, Finset.sum_empty,
    Finset.sum_insert (by decide), Finset.sum_pair (by decide),
    Finset.sum_insert (by decide), Finset.sum_pair (by decide),
    hd0, hd1, hd2, hd3, hd4, hd5, h03, h04, h05, h13, h14, h15, h23, h24, h25]
  norm_num

/-- At `n = 6`, `printedGutmanSuccRHS` evaluates to `262`. -/
theorem printedGutmanSuccRHS_six : printedGutmanSuccRHS 6 (by omega) = 262 := by
  obtain ⟨hd0, hd1, hd2, _, _, _⟩ := degree_jacoGraph_six
  obtain ⟨h03, _, h05, h13, _, h15, h23, _, h25⟩ := dist_jacoGraph_six
  have hgap := gutmanIndex_jacoGraph_succ_sub_printed 6 (by omega)
  dsimp only at hgap
  rw [gutmanIndex_jacoGraph_seven,
    show primeJaconianVertex 6 (by omega) = (2 : Fin 6) from primeJaconianVertex_six,
    firstHopeVertex_six] at hgap
  have hIic : Finset.Iic (2 : Fin 6) = {0, 1, 2} := by decide
  have hlast : (⟨6 - 1, by omega⟩ : Fin 6) = 5 := rfl
  rw [hIic, hlast, Finset.sum_insert (by decide), Finset.sum_pair (by decide),
    hd0, hd1, hd2, h03, h05, h13, h15, h23, h25] at hgap
  norm_num at hgap; omega

/-- Counterexample at `n = 6`, where `n - (i.1 + 1) = 3` so that the Hope-pair count
`(6 - 3).choose 2 = 3` strictly exceeds `6 - 3 - 1 = 2` and every stepwise discrepancy is
non-zero: $\mathrm{Gut}(J^*_7(x)) = 263 \ne 262 = \mathrm{printedGutmanSuccRHS}\;6$. -/
theorem gutmanIndex_jacoGraph_succ_six_ne_printed :
    primeJaconianVertex 6 (by omega) = ⟨2, by decide⟩ ∧
      (6 - ((primeJaconianVertex 6 (by omega)).1 + 1)).choose 2 ≠
        6 - ((primeJaconianVertex 6 (by omega)).1 + 1) - 1 ∧
      gutmanIndex (jacoGraph 7) = 263 ∧
      printedGutmanSuccRHS 6 (by omega) = 262 ∧
      gutmanIndex (jacoGraph 7) ≠ printedGutmanSuccRHS 6 (by omega) := by
  refine ⟨primeJaconianVertex_six, ?_, gutmanIndex_jacoGraph_seven, printedGutmanSuccRHS_six, ?_⟩
  · rw [primeJaconianVertex_six]; decide
  · rw [gutmanIndex_jacoGraph_seven, printedGutmanSuccRHS_six]; decide

end GapAndCounterexamples

end Papers.arxiv_1502_07093
