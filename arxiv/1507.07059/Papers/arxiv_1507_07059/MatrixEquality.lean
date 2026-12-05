module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Lihua You, Yujie Shu, Pingzhi Yuan, "Sharp upper and lower bounds for the spectral radius of a
nonnegative irreducible matrix and its applications", arXiv:1507.07059 (v1),
https://arxiv.org/abs/1507.07059. Original paper copyright (c) 2015 Lihua You, Yujie Shu,
Pingzhi Yuan, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_1507_07059.MatrixUpperEquality

import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Irreducible

/-!
# Lower Equality Characterization and Row-Sum Diagonal Specializations

This module completes Section 2 of Lihua You, Yujie Shu, and Pingzhi Yuan, *Sharp upper and lower
bounds for the spectral radius of a nonnegative irreducible matrix and its applications*
(`arXiv:1507.07059v1`), proving:

1. The lower equality characterization (`realSpectralRadius_eq_min_diagShiftPairBound_iff`) and
   bipartition-reversal symmetry (`exists_hasBipartiteDiagBalance_lt_one_and_gt_one`) for
   `\label{T2}`.
2. The collapse theorem `eq_one_of_hasBipartiteDiagBalance_rowSum`: when the diagonal shift equals
   the row sums `t = A.rowSum`, any bipartite scaling parameter `l > 0` necessarily satisfies
   `l = 1`.
3. Both the sharp constant-shift and literal `(i) ∨ (ii)` (`l > 0`) equality characterizations for
   `\label{cor26}` (`min_rowSumShiftPairBound_le_realSpectralRadius`,
   `realSpectralRadius_le_max_rowSumShiftPairBound`,
   `realSpectralRadius_eq_max_rowSumShiftPairBound_iff`,
   `realSpectralRadius_eq_min_rowSumShiftPairBound_iff`,
   `realSpectralRadius_eq_max_rowSumShiftPairBound_iff_or_bipartite`,
   `realSpectralRadius_eq_min_rowSumShiftPairBound_iff_or_bipartite`) and the all-pairs bound and
   equality characterization of `\label{prop27}`
   (`realSpectralRadius_le_max_all_rowSumShiftPairBound`,
   `realSpectralRadius_eq_max_all_rowSumShiftPairBound_iff`).

## Main declarations

- `Papers.arxiv_1507_07059.realSpectralRadius_eq_min_diagShiftPairBound_iff`
- `Papers.arxiv_1507_07059.exists_hasBipartiteDiagBalance_lt_one_and_gt_one`
- `Papers.arxiv_1507_07059.eq_one_of_hasBipartiteDiagBalance_rowSum`
- `Papers.arxiv_1507_07059.min_rowSumShiftPairBound_le_realSpectralRadius`
- `Papers.arxiv_1507_07059.realSpectralRadius_le_max_rowSumShiftPairBound`
- `Papers.arxiv_1507_07059.realSpectralRadius_eq_max_rowSumShiftPairBound_iff`
- `Papers.arxiv_1507_07059.realSpectralRadius_eq_min_rowSumShiftPairBound_iff`
- `Papers.arxiv_1507_07059.realSpectralRadius_eq_max_rowSumShiftPairBound_iff_or_bipartite`
- `Papers.arxiv_1507_07059.realSpectralRadius_eq_min_rowSumShiftPairBound_iff_or_bipartite`
- `Papers.arxiv_1507_07059.realSpectralRadius_le_max_all_rowSumShiftPairBound`
- `Papers.arxiv_1507_07059.realSpectralRadius_eq_max_all_rowSumShiftPairBound_iff`

## Source correspondence

- `main.tex` (`arXiv:1507.07059v1`, Section 2):
  - `\label{T2}` (`\label{eq25}`, `\label{eq26}`):
    `Papers.arxiv_1507_07059.realSpectralRadius_eq_min_diagShiftPairBound_iff`,
    `Papers.arxiv_1507_07059.exists_hasBipartiteDiagBalance_lt_one_and_gt_one`.
  - `\label{cor26}` (`\label{eq221}`):
    `Papers.arxiv_1507_07059.min_rowSumShiftPairBound_le_realSpectralRadius`,
    `Papers.arxiv_1507_07059.realSpectralRadius_le_max_rowSumShiftPairBound`,
    `Papers.arxiv_1507_07059.realSpectralRadius_eq_max_rowSumShiftPairBound_iff`,
    `Papers.arxiv_1507_07059.realSpectralRadius_eq_min_rowSumShiftPairBound_iff`,
    `Papers.arxiv_1507_07059.realSpectralRadius_eq_max_rowSumShiftPairBound_iff_or_bipartite`,
    `Papers.arxiv_1507_07059.realSpectralRadius_eq_min_rowSumShiftPairBound_iff_or_bipartite`,
    `Papers.arxiv_1507_07059.eq_one_of_hasBipartiteDiagBalance_rowSum`.
  - `\label{prop27}` (`\label{eq222}`):
    `Papers.arxiv_1507_07059.realSpectralRadius_le_max_all_rowSumShiftPairBound`,
    `Papers.arxiv_1507_07059.realSpectralRadius_eq_max_all_rowSumShiftPairBound_iff`.

## Formalization notes

See `README.md#formalization-notes` for the `l > 1` / `l < 1` exclusivity note on `\label{T2}`,
the collapse of condition (ii) to `l = 1` in `\label{cor26}`, and the resulting validity of
`\label{prop27}`.
-/

public section

namespace Papers.arxiv_1507_07059

open Matrix
open scoped Matrix

section LowerAndRowSumEquality

variable {V : Type*} [Fintype V]

private lemma necessity_min_case2 {A : Matrix V V ℝ} (hA : A.IsIrreducible) {t : V → ℝ}
    {ρ : ℝ} (ht_lt : ∀ i, t i < ρ)
    (hmin : ∀ i j, A i j ≠ 0 → ρ ≤ diagShiftPairBound A t i j)
    {x : V → ℝ} (hx_pos : ∀ i, 0 < x i) (hx_ge : ∀ i, 1 ≤ x i)
    (heq : ∀ i, (ρ - t i) * x i = (∑ k : V, A i k * A.rowSum k * x k) / A.rowSum i)
    {p q : V} (hxp : x p = 1) (hapq : A p q ≠ 0) (hxq_gt : 1 < x q)
    (hpa : ∀ k, A p k ≠ 0 → x k = x q) :
    HasBipartiteDiagBalance A t {k | x k = 1} {k | x k = x q} (x q) := by
  classical
  let _ : Quiver V := A.toQuiver
  have hsr_pos : ∀ i, 0 < secondRowSum A i / A.rowSum i := fun i ↦
    div_pos (secondRowSum_pos_of_isIrreducible hA i) (rowSum_pos_of_isIrreducible hA i)
  have hmul_le : ∀ i j, A i j ≠ 0 →
      (ρ - t i) * (ρ - t j) ≤
        (secondRowSum A i / A.rowSum i) * (secondRowSum A j / A.rowSum j) := fun i j hij ↦
    (le_diagShiftPairBound_iff hA (ht_lt i).le (ht_lt j).le).mp (hmin i j hij)
  have hstep_from_U : ∀ u w : V, x u = 1 → (∀ k, A u k ≠ 0 → x k = x w) → A u w ≠ 0 →
      ∀ k, A w k ≠ 0 → x k = 1 := by
    intro u w hxu hu_const hauw
    have hu_eq : ρ - t u = x w * (secondRowSum A u / A.rowSum u) := by
      have h := heq u
      rw [hxu, mul_one] at h
      rw [h, (mul_div_le_row_sum_iff hA (fun k hk ↦ (hu_const k hk).ge)).2.mpr hu_const]
    have hw_ge : 1 * (secondRowSum A w / A.rowSum w) ≤ (ρ - t w) * x w := by
      rw [heq w]
      exact (mul_div_le_row_sum_iff hA (fun k _ ↦ hx_ge k)).1
    have hle := hmul_le u w hauw
    have hw_eq : (ρ - t w) * x w = 1 * (secondRowSum A w / A.rowSum w) := by
      apply le_antisymm _ hw_ge
      have h1 : (ρ - t u) * ((ρ - t w) * x w) = x w * ((ρ - t u) * (ρ - t w)) := by ring
      have h2 : x w * ((ρ - t u) * (ρ - t w)) ≤
          x w * (secondRowSum A u / A.rowSum u) * (1 * (secondRowSum A w / A.rowSum w)) := by
        have := mul_le_mul_of_nonneg_left hle (hx_pos w).le
        linarith
      rw [← h1, ← hu_eq] at h2
      exact le_of_mul_le_mul_left h2 (sub_pos.mpr (ht_lt u))
    rw [heq w] at hw_eq
    exact (mul_div_le_row_sum_iff hA (fun k _ ↦ hx_ge k)).2.mp hw_eq
  have hstep_from_W : ∀ w u : V, (∀ k, A w k ≠ 0 → x k = 1) → A w u ≠ 0 →
      ∃ c : ℝ, c ≤ x w ∧ (∀ k, A u k ≠ 0 → x k = c) := by
    intro w u hw_one hawu
    have hxu : x u = 1 := hw_one u hawu
    have hw_eq : (ρ - t w) * x w = secondRowSum A w / A.rowSum w := by
      rw [heq w]
      simpa using (mul_div_le_row_sum_iff hA (fun k _ ↦ hx_ge k)).2.mpr hw_one
    obtain ⟨v, hv_mem, hv_min⟩ :=
      Finset.exists_min_image (outNbrs A u) x (outNbrs_nonempty_of_isIrreducible hA u)
    have hauv : A u v ≠ 0 := mem_outNbrs.mp hv_mem
    have hu_ge : x v * (secondRowSum A u / A.rowSum u) ≤ ρ - t u := by
      have h := heq u
      rw [hxu, mul_one] at h
      rw [h]
      exact (mul_div_le_row_sum_iff hA (fun k hk ↦ hv_min k (mem_outNbrs.mpr hk))).1
    have hxv_le_xw : x v ≤ x w := by
      have hle := hmul_le w u hawu
      have hmul1 : (secondRowSum A w / A.rowSum w) * (x v * (secondRowSum A u / A.rowSum u)) ≤
          (ρ - t w) * x w * (ρ - t u) := by
        rw [hw_eq]
        exact mul_le_mul_of_nonneg_left hu_ge (hsr_pos w).le
      have hmul2 : x v * ((secondRowSum A w / A.rowSum w) * (secondRowSum A u / A.rowSum u)) ≤
          x w * ((secondRowSum A w / A.rowSum w) * (secondRowSum A u / A.rowSum u)) := by
        have := mul_le_mul_of_nonneg_left hle (hx_pos w).le
        linarith
      exact le_of_mul_le_mul_right hmul2 (mul_pos (hsr_pos w) (hsr_pos u))
    have hv_ge : secondRowSum A v / A.rowSum v ≤ (ρ - t v) * x v := by
      rw [heq v]
      simpa using (mul_div_le_row_sum_iff hA (fun k _ ↦ hx_ge k)).1
    have hu_eq : ρ - t u = x v * (secondRowSum A u / A.rowSum u) := by
      apply le_antisymm _ hu_ge
      have hle := hmul_le u v hauv
      have h1 : (ρ - t u) * (secondRowSum A v / A.rowSum v) ≤
          (ρ - t u) * ((ρ - t v) * x v) :=
        mul_le_mul_of_nonneg_left hv_ge (sub_pos.mpr (ht_lt u)).le
      have h2 : x v * ((ρ - t u) * (ρ - t v)) ≤
          x v * ((secondRowSum A u / A.rowSum u) * (secondRowSum A v / A.rowSum v)) :=
        mul_le_mul_of_nonneg_left hle (hx_pos v).le
      have h3 : (ρ - t u) * (secondRowSum A v / A.rowSum v) ≤
          x v * (secondRowSum A u / A.rowSum u) * (secondRowSum A v / A.rowSum v) := by linarith
      exact le_of_mul_le_mul_right h3 (hsr_pos v)
    have hconst : ∀ k, A u k ≠ 0 → x k = x v := by
      have h := heq u
      rw [hxu, mul_one] at h
      rw [h] at hu_eq
      exact (mul_div_le_row_sum_iff hA (fun k hk ↦ hv_min k (mem_outNbrs.mpr hk))).2.mp hu_eq
    exact ⟨x v, hxv_le_xw, hconst⟩
  have hpath : ∀ {v : V} (path : Quiver.Path p v),
      (Even path.length → x v = 1 ∧ ∃ c, c ≤ x q ∧ ∀ k, A v k ≠ 0 → x k = c) ∧
      (Odd path.length → x v ≤ x q ∧ ∀ k, A v k ≠ 0 → x k = 1) := by
    intro v path
    induction path with
    | nil =>
      refine ⟨fun _ ↦ ⟨hxp, x q, le_rfl, hpa⟩, fun hodd ↦ by simp at hodd⟩
    | @cons b c path' e ih =>
      have hne : A b c ≠ 0 := e.down.ne'
      constructor
      · intro heven
        have hodd : Odd path'.length := by
          rcases heven with ⟨k, hk⟩
          rw [Quiver.Path.length_cons] at hk
          rcases k with _ | k
          · omega
          · exact ⟨k, by omega⟩
        obtain ⟨hxb_le, hb_one⟩ := ih.2 hodd
        obtain ⟨cval, hc_le, hc_const⟩ := hstep_from_W b c hb_one hne
        exact ⟨hb_one c hne, cval, hc_le.trans hxb_le, hc_const⟩
      · intro hodd
        have heven : Even path'.length := by
          rcases hodd with ⟨k, hk⟩
          rw [Quiver.Path.length_cons] at hk
          exact ⟨k, by omega⟩
        obtain ⟨hxb_one, cval, hc_le, hb_const⟩ := ih.1 heven
        have hxc : x c = cval := hb_const c hne
        have hc_one := hstep_from_U b c hxb_one (fun k hk ↦ (hb_const k hk).trans hxc.symm) hne
        exact ⟨hxc.le.trans hc_le, hc_one⟩
  have hodd_eq_xq : ∀ {w : V} (path : Quiver.Path p w), Odd path.length → x w = x q := by
    intro w path hodd
    obtain ⟨hw_le, _⟩ := (hpath path).2 hodd
    obtain ⟨rpath, hr_pos⟩ := hA.connected w p
    obtain ⟨u, r0, e_up, _⟩ :=
      (Quiver.Path.length_ne_zero_iff_eq_cons (p := rpath)).mp (Nat.pos_iff_ne_zero.mp hr_pos)
    have haup : A u p ≠ 0 := e_up.down.ne'
    let full0 : Quiver.Path p u := path.comp r0
    rcases Nat.even_or_odd full0.length with heven_u | hodd_u
    · have hodd_p : Odd (full0.cons e_up).length := by
        rw [Quiver.Path.length_cons]
        exact heven_u.add_one
      have hp_one := ((hpath (full0.cons e_up)).2 hodd_p).2 q hapq
      linarith
    · have hr0_even : Even r0.length := by
        have hlen : full0.length = path.length + r0.length := Quiver.Path.length_comp path r0
        rw [hlen] at hodd_u
        rcases Nat.even_or_odd r0.length with h | h
        · exact h
        · exfalso
          exact Nat.not_even_iff_odd.mpr hodd_u (hodd.add_odd h)
      have hanti : ∀ {a b : V} (s : Quiver.Path a b) (p_a : Quiver.Path p a),
          Odd p_a.length →
          (Even s.length → x b ≤ x a) ∧
          (Odd s.length → ∀ k, A b k ≠ 0 → x k ≤ x a) := by
        intro a b s
        induction s with
        | nil =>
          intro _ _
          exact ⟨fun _ ↦ le_rfl, fun h ↦ by simp at h⟩
        | @cons y z s1 e2 ih =>
          intro p_a hpa_odd
          have hne_yz : A y z ≠ 0 := e2.down.ne'
          constructor
          · intro hs_even
            have hs1_odd : Odd s1.length := by
              rcases hs_even with ⟨k, hk⟩
              rw [Quiver.Path.length_cons] at hk
              rcases k with _ | k
              · omega
              · exact ⟨k, by omega⟩
            exact (ih p_a hpa_odd).2 hs1_odd z hne_yz
          · intro hs_odd k hzk
            have hs1_even : Even s1.length := by
              rcases hs_odd with ⟨m, hm⟩
              rw [Quiver.Path.length_cons] at hm
              exact ⟨m, by omega⟩
            have hle1 : x y ≤ x a := (ih p_a hpa_odd).1 hs1_even
            have hp_y_odd : Odd (p_a.comp s1).length := by
              rw [Quiver.Path.length_comp]
              exact hpa_odd.add_even hs1_even
            have hy_one := ((hpath (p_a.comp s1)).2 hp_y_odd).2
            obtain ⟨cval, hc_le, hc_const⟩ := hstep_from_W y z hy_one hne_yz
            exact ((hc_const k hzk).le.trans hc_le).trans hle1
      have hxu_le_xw : x u ≤ x w := (hanti r0 path hodd).1 hr0_even
      have hu_one := ((hpath full0).2 hodd_u).2
      have hu_eq : (ρ - t u) * x u = secondRowSum A u / A.rowSum u := by
        rw [heq u]
        simpa using (mul_div_le_row_sum_iff hA (fun k _ ↦ hx_ge k)).2.mpr hu_one
      have hp_eq : ρ - t p = x q * (secondRowSum A p / A.rowSum p) := by
        have h := heq p
        rw [hxp, mul_one] at h
        rw [h, (mul_div_le_row_sum_iff hA (fun k hk ↦ (hpa k hk).ge)).2.mpr hpa]
      have hle := hmul_le u p haup
      have hxq_le_xu : x q ≤ x u := by
        have h1 : x u * ((ρ - t u) * (ρ - t p)) ≤
            x u * ((secondRowSum A u / A.rowSum u) * (secondRowSum A p / A.rowSum p)) :=
          mul_le_mul_of_nonneg_left hle (hx_pos u).le
        have h2 : x u * ((ρ - t u) * (ρ - t p)) =
            x q * ((secondRowSum A u / A.rowSum u) * (secondRowSum A p / A.rowSum p)) := by
          have : x u * ((ρ - t u) * (ρ - t p)) = ((ρ - t u) * x u) * (ρ - t p) := by ring
          rw [this, hu_eq, hp_eq]
          ring
        rw [h2] at h1
        exact le_of_mul_le_mul_right h1 (mul_pos (hsr_pos u) (hsr_pos p))
      linarith
  set U : Set V := {k | x k = 1}
  set W : Set V := {k | x k = x q}
  have hU_ne : U.Nonempty := ⟨p, hxp⟩
  have hW_ne : W.Nonempty := ⟨q, rfl⟩
  have hdisj : Disjoint U W := Set.disjoint_left.mpr fun k hkU hkW ↦ by
    change x k = 1 at hkU
    change x k = x q at hkW
    linarith
  have hunion : U ∪ W = Set.univ := by
    ext k
    simp only [Set.mem_union, Set.mem_univ, iff_true]
    obtain ⟨pk, _⟩ := hA.connected p k
    rcases Nat.even_or_odd pk.length with heven | hodd
    · exact Or.inl ((hpath pk).1 heven).1
    · exact Or.inr (hodd_eq_xq pk hodd)
  have hsup : ∀ i j, A i j ≠ 0 → (i ∈ U ∧ j ∈ W) ∨ (i ∈ W ∧ j ∈ U) := by
    intro i j hij
    obtain ⟨pi, _⟩ := hA.connected p i
    have eij : i ⟶ j := PLift.up ((hA.nonneg i j).lt_of_ne' hij)
    let pj : Quiver.Path p j := pi.cons eij
    rcases Nat.even_or_odd pi.length with heven | hodd
    · refine Or.inl ⟨((hpath pi).1 heven).1, hodd_eq_xq pj ?_⟩
      rw [Quiver.Path.length_cons]
      exact heven.add_one
    · refine Or.inr ⟨hodd_eq_xq pi hodd, ((hpath pj).1 ?_).1⟩
      rw [Quiver.Path.length_cons]
      exact hodd.add_one
  refine ⟨⟨hU_ne, hW_ne, hdisj, hunion, hsup⟩, hx_pos q, ρ, fun i hiU ↦ ?_, fun j hjW ↦ ?_⟩
  · change x i = 1 at hiU
    have hi_const : ∀ k, A i k ≠ 0 → x k = x q := fun k hik ↦ by
      rcases hsup i k hik with ⟨_, hkW⟩ | ⟨hiW, _⟩
      · exact hkW
      · exact absurd hiU (fun h ↦ Set.disjoint_left.mp hdisj h hiW)
    have h := heq i
    rw [hiU, mul_one,
      (mul_div_le_row_sum_iff hA (fun k hk ↦ (hi_const k hk).ge)).2.mpr hi_const] at h
    have : x q * (secondRowSum A i / A.rowSum i) = x q * secondRowSum A i / A.rowSum i := by ring
    linarith
  · change x j = x q at hjW
    have hj_const : ∀ k, A j k ≠ 0 → x k = 1 := fun k hjk ↦ by
      rcases hsup j k hjk with ⟨hjU, _⟩ | ⟨_, hkU⟩
      · exact absurd hjU (fun h ↦ Set.disjoint_left.mp hdisj h hjW)
      · exact hkU
    have h := heq j
    rw [hjW, (mul_div_le_row_sum_iff hA (fun k _ ↦ hx_ge k)).2.mpr hj_const] at h
    have hxq_ne : x q ≠ 0 := (hx_pos q).ne'
    have h1 : ρ - t j = secondRowSum A j / (x q * A.rowSum j) := by
      have := congrArg (· / x q) h
      field_simp [hxq_ne, (rowSum_pos_of_isIrreducible hA j).ne'] at this ⊢
      linarith
    linarith

/-- **Equality characterization for the lower pairwise diagonally-shifted spectral bound**:
`ρ(A + diag t) = min { f(i, j) | A i j ≠ 0 }` if and only if either `t i + s_i / r_i` is constant
for all `i`, or `HasBipartiteDiagBalance A t U W l` holds for some bipartition `(U, W)` and
`l > 0`. -/
theorem realSpectralRadius_eq_min_diagShiftPairBound_iff [Nonempty V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : A.IsIrreducible) (hdiag : ∀ i, A i i = 0)
    {t : V → ℝ} (ht : ∀ i, 0 ≤ t i) :
    (A + diagonal t).realSpectralRadius =
        (nonzeroEntryPairs A).inf' (nonzeroEntryPairs_nonempty_of_isIrreducible hA)
          (fun p ↦ diagShiftPairBound A t p.1 p.2) ↔
      (∀ i j : V, t i + secondRowSum A i / A.rowSum i = t j + secondRowSum A j / A.rowSum j) ∨
        ∃ U W : Set V, ∃ l : ℝ, HasBipartiteDiagBalance A t U W l := by
  set B := A + diagonal t
  have hne := nonzeroEntryPairs_nonempty_of_isIrreducible hA
  constructor
  · intro hEq
    have hmin : ∀ i j, A i j ≠ 0 → B.realSpectralRadius ≤ diagShiftPairBound A t i j := by
      intro i j hij
      rw [hEq]
      have hmem : (i, j) ∈ nonzeroEntryPairs A := mem_nonzeroEntryPairs.mpr hij
      exact Finset.inf'_le (f := fun e : V × V ↦ diagShiftPairBound A t e.1 e.2) hmem
    obtain ⟨x₀, hx₀_pos, ht_lt, heq₀⟩ := exists_pos_eigenvector_conj hA hdiag ht
    obtain ⟨p, _, hp_min⟩ := Finset.exists_min_image Finset.univ x₀ Finset.univ_nonempty
    let x : V → ℝ := fun k ↦ x₀ k / x₀ p
    have hx_pos : ∀ i, 0 < x i := fun i ↦ div_pos (hx₀_pos i) (hx₀_pos p)
    have hx_ge : ∀ i, 1 ≤ x i := fun i ↦
      (one_le_div (hx₀_pos p)).mpr (hp_min i (Finset.mem_univ i))
    have hxp : x p = 1 := div_self (hx₀_pos p).ne'
    have heq : ∀ i, (B.realSpectralRadius - t i) * x i =
        (∑ k : V, A i k * A.rowSum k * x k) / A.rowSum i := fun i ↦ by
      have h := congrArg (· / x₀ p) (heq₀ i)
      simp only [x]
      have hsum : ∑ k : V, A i k * A.rowSum k * (x₀ k / x₀ p) =
          (∑ k : V, A i k * A.rowSum k * x₀ k) / x₀ p := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hsum]
      have : (B.realSpectralRadius - t i) * (x₀ i / x₀ p) =
          (B.realSpectralRadius - t i) * x₀ i / x₀ p := by ring
      rw [this, h, div_right_comm]
    obtain ⟨q, hq_mem, hq_min⟩ :=
      Finset.exists_min_image (outNbrs A p) x (outNbrs_nonempty_of_isIrreducible hA p)
    have hapq : A p q ≠ 0 := mem_outNbrs.mp hq_mem
    have h1 : x q * (secondRowSum A p / A.rowSum p) ≤ B.realSpectralRadius - t p := by
      have h := heq p
      rw [hxp, mul_one] at h
      rw [h]
      exact (mul_div_le_row_sum_iff hA (fun k hk ↦ hq_min k (mem_outNbrs.mpr hk))).1
    have h2 : secondRowSum A q / A.rowSum q ≤ (B.realSpectralRadius - t q) * x q := by
      rw [heq q]
      simpa using (mul_div_le_row_sum_iff hA (fun k _ ↦ hx_ge k)).1
    have hle_pq :
        (B.realSpectralRadius - t p) * (B.realSpectralRadius - t q) ≤
          (secondRowSum A p / A.rowSum p) * (secondRowSum A q / A.rowSum q) :=
      (le_diagShiftPairBound_iff hA (ht_lt p).le (ht_lt q).le).mp (hmin p q hapq)
    have h1_eq : B.realSpectralRadius - t p = x q * (secondRowSum A p / A.rowSum p) := by
      apply le_antisymm _ h1
      have hsrq := div_pos (secondRowSum_pos_of_isIrreducible hA q)
        (rowSum_pos_of_isIrreducible hA q)
      have hA1 : (B.realSpectralRadius - t p) * (secondRowSum A q / A.rowSum q) ≤
          (B.realSpectralRadius - t p) * ((B.realSpectralRadius - t q) * x q) :=
        mul_le_mul_of_nonneg_left h2 (sub_pos.mpr (ht_lt p)).le
      have hA2 : x q * ((B.realSpectralRadius - t p) * (B.realSpectralRadius - t q)) ≤
          x q * ((secondRowSum A p / A.rowSum p) * (secondRowSum A q / A.rowSum q)) :=
        mul_le_mul_of_nonneg_left hle_pq (hx_pos q).le
      have hA3 : (B.realSpectralRadius - t p) * (secondRowSum A q / A.rowSum q) ≤
          x q * (secondRowSum A p / A.rowSum p) * (secondRowSum A q / A.rowSum q) := by linarith
      exact le_of_mul_le_mul_right hA3 hsrq
    have hpa : ∀ k, A p k ≠ 0 → x k = x q := by
      have h := heq p
      rw [hxp, mul_one] at h
      rw [h] at h1_eq
      exact (mul_div_le_row_sum_iff hA (fun k hk ↦ hq_min k (mem_outNbrs.mpr hk))).2.mp h1_eq
    rcases (hx_ge q).eq_or_lt with hxq_one | hxq_gt
    · left
      have hall_one : ∀ k : V, x k = 1 := by
        by_contra hnot
        push Not at hnot
        obtain ⟨z, hz⟩ := hnot
        set S : Set V := {k | x k = 1}
        have hpS : p ∈ S := hxp
        have hp_nbrs : ∀ k, A p k ≠ 0 → k ∈ S := fun k hk ↦ (hpa k hk).trans hxq_one.symm
        obtain ⟨l₁, l₂, l₃, hl₁S, hl₂S, hl₃S, ha12, ha23⟩ :=
          exists_two_step_exit_of_isIrreducible hA hpS hp_nbrs ⟨z, hz⟩
        change x l₁ = 1 at hl₁S
        change x l₂ = 1 at hl₂S
        have hxl₃_gt : 1 < x l₃ := (hx_ge l₃).lt_of_ne (Ne.symm hl₃S)
        have h_l1 : secondRowSum A l₁ / A.rowSum l₁ ≤ B.realSpectralRadius - t l₁ := by
          have h := heq l₁
          rw [hl₁S, mul_one] at h
          rw [h]
          simpa using (mul_div_le_row_sum_iff hA (fun k _ ↦ hx_ge k)).1
        have h_l2 : secondRowSum A l₂ / A.rowSum l₂ < B.realSpectralRadius - t l₂ := by
          have h := heq l₂
          rw [hl₂S, mul_one] at h
          rw [h]
          have hle := (mul_div_le_row_sum_iff hA (i := l₂) (fun k _ ↦ hx_ge k)).1
          have hne_eq : (∑ k : V, A l₂ k * A.rowSum k * x k) / A.rowSum l₂ ≠
              1 * (secondRowSum A l₂ / A.rowSum l₂) := fun he ↦ by
            have := ((mul_div_le_row_sum_iff hA (i := l₂) (fun k _ ↦ hx_ge k)).2.mp he) l₃ ha23
            linarith
          have : 1 * (secondRowSum A l₂ / A.rowSum l₂) <
              (∑ k : V, A l₂ k * A.rowSum k * x k) / A.rowSum l₂ := lt_of_le_of_ne hle hne_eq.symm
          linarith
        have hgt_prod : (secondRowSum A l₁ / A.rowSum l₁) * (secondRowSum A l₂ / A.rowSum l₂) <
            (B.realSpectralRadius - t l₁) * (B.realSpectralRadius - t l₂) := by
          have h1pos : 0 < secondRowSum A l₁ / A.rowSum l₁ :=
            div_pos (secondRowSum_pos_of_isIrreducible hA l₁) (rowSum_pos_of_isIrreducible hA l₁)
          have h2pos : 0 < B.realSpectralRadius - t l₂ := sub_pos.mpr (ht_lt l₂)
          calc (secondRowSum A l₁ / A.rowSum l₁) * (secondRowSum A l₂ / A.rowSum l₂)
              < (secondRowSum A l₁ / A.rowSum l₁) * (B.realSpectralRadius - t l₂) :=
                mul_lt_mul_of_pos_left h_l2 h1pos
            _ ≤ (B.realSpectralRadius - t l₁) * (B.realSpectralRadius - t l₂) :=
                mul_le_mul_of_nonneg_right h_l1 h2pos.le
        have hq12 := (le_diagShiftPairBound_iff hA (ht_lt l₁).le (ht_lt l₂).le).mp
          (hmin l₁ l₂ ha12)
        linarith
      have hconst_rho : ∀ i : V, t i + secondRowSum A i / A.rowSum i = B.realSpectralRadius := by
        intro i
        have h := heq i
        rw [hall_one i, mul_one] at h
        have hsum : ∑ k : V, A i k * A.rowSum k * x k = secondRowSum A i := by
          rw [secondRowSum_def]
          exact Finset.sum_congr rfl fun k _ ↦ by rw [hall_one k, mul_one]
        rw [hsum] at h
        linarith
      intro i j
      rw [hconst_rho i, hconst_rho j]
    · right
      exact ⟨{k | x k = 1}, {k | x k = x q}, x q,
        necessity_min_case2 hA ht_lt hmin hx_pos hx_ge heq hxp hapq hxq_gt hpa⟩
  · rintro (hconst | ⟨U, W, l, hbal⟩)
    · obtain ⟨m, hrho, hf⟩ := exists_realSpectralRadius_eq_of_const_shift hA ht hconst
      rw [hrho]
      refine le_antisymm ?_ ?_
      · rw [Finset.le_inf'_iff]
        intro e _
        exact (hf e.1 e.2).ge
      · obtain ⟨e, he⟩ := hne
        exact (Finset.inf'_le (f := fun p : V × V ↦ diagShiftPairBound A t p.1 p.2) he).trans
          (hf e.1 e.2).le
    · obtain ⟨m, hrho, hf⟩ := exists_realSpectralRadius_eq_of_hasBipartiteDiagBalance hA ht hbal
      rw [hrho]
      refine le_antisymm ?_ ?_
      · rw [Finset.le_inf'_iff]
        intro e he
        exact (hf e.1 e.2 (mem_nonzeroEntryPairs.mp he)).ge
      · obtain ⟨e, he⟩ := hne
        exact (Finset.inf'_le (f := fun p : V × V ↦ diagShiftPairBound A t p.1 p.2) he).trans
          (hf e.1 e.2 (mem_nonzeroEntryPairs.mp he)).le

/-- Whenever condition (ii) holds with `l ≠ 1`, both the lower and upper equalities hold
simultaneously, and there exist bipartition orderings realizing both `0 < l₁ < 1` and `1 < l₂`. -/
theorem exists_hasBipartiteDiagBalance_lt_one_and_gt_one [Nonempty V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : A.IsIrreducible) (hdiag : ∀ i, A i i = 0)
    {t : V → ℝ} (ht : ∀ i, 0 ≤ t i)
    {U W : Set V} {l : ℝ} (hbal : HasBipartiteDiagBalance A t U W l) (hl_ne : l ≠ 1) :
    ((A + diagonal t).realSpectralRadius =
        (nonzeroEntryPairs A).inf' (nonzeroEntryPairs_nonempty_of_isIrreducible hA)
          (fun p ↦ diagShiftPairBound A t p.1 p.2) ∧
      (A + diagonal t).realSpectralRadius =
        (nonzeroEntryPairs A).sup' (nonzeroEntryPairs_nonempty_of_isIrreducible hA)
          (fun p ↦ diagShiftPairBound A t p.1 p.2)) ∧
      (∃ U₁ W₁ l₁, 0 < l₁ ∧ l₁ < 1 ∧ HasBipartiteDiagBalance A t U₁ W₁ l₁) ∧
      (∃ U₂ W₂ l₂, 1 < l₂ ∧ HasBipartiteDiagBalance A t U₂ W₂ l₂) := by
  have hl_pos : 0 < l := hbal.2.1
  have hmin := (realSpectralRadius_eq_min_diagShiftPairBound_iff hA hdiag ht).mpr
    (Or.inr ⟨U, W, l, hbal⟩)
  have hmax := (realSpectralRadius_eq_max_diagShiftPairBound_iff hA hdiag ht).mpr
    (Or.inr ⟨U, W, l, hbal⟩)
  rcases lt_or_gt_of_ne hl_ne with hlt | hgt
  · exact ⟨⟨hmin, hmax⟩, ⟨U, W, l, hl_pos, hlt, hbal⟩,
      ⟨W, U, l⁻¹, (one_lt_inv₀ hl_pos).mpr hlt, hbal.swap⟩⟩
  · exact ⟨⟨hmin, hmax⟩, ⟨W, U, l⁻¹, inv_pos.mpr hl_pos, inv_lt_one_of_one_lt₀ hgt, hbal.swap⟩,
      ⟨U, W, l, hgt, hbal⟩⟩

/-! ### Diagonal row-sum specialization `t = A.rowSum` -/

/-- **Collapse of bipartite scaling for `t = A.rowSum`**: when the diagonal shift equals the row
sums `t_i = r_i`, any bipartite scaling parameter `l > 0` satisfying
`HasBipartiteDiagBalance A A.rowSum U W l` must equal `l = 1`. -/
theorem eq_one_of_hasBipartiteDiagBalance_rowSum {A : Matrix V V ℝ}
    (hA : A.IsIrreducible)
    {U W : Set V} {l : ℝ} (hbal : HasBipartiteDiagBalance A A.rowSum U W l) : l = 1 := by
  classical
  rcases hbal with ⟨⟨hU_ne, hW_ne, hdisj, _, hsup⟩, hl, m, hU, hW⟩
  let fU : Finset V := Finset.univ.filter fun i ↦ i ∈ U
  let fW : Finset V := Finset.univ.filter fun j ↦ j ∈ W
  have hfU_ne : fU.Nonempty := by
    obtain ⟨u, hu⟩ := hU_ne
    exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩⟩
  have hfW_ne : fW.Nonempty := by
    obtain ⟨w, hw⟩ := hW_ne
    exact ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw⟩⟩
  obtain ⟨uMax, huMax_mem, huMax⟩ := Finset.exists_max_image fU A.rowSum hfU_ne
  obtain ⟨uMin, huMin_mem, huMin⟩ := Finset.exists_min_image fU A.rowSum hfU_ne
  obtain ⟨wMax, hwMax_mem, hwMax⟩ := Finset.exists_max_image fW A.rowSum hfW_ne
  obtain ⟨wMin, hwMin_mem, hwMin⟩ := Finset.exists_min_image fW A.rowSum hfW_ne
  have huMax_U : uMax ∈ U := (Finset.mem_filter.mp huMax_mem).2
  have huMin_U : uMin ∈ U := (Finset.mem_filter.mp huMin_mem).2
  have hwMax_W : wMax ∈ W := (Finset.mem_filter.mp hwMax_mem).2
  have hwMin_W : wMin ∈ W := (Finset.mem_filter.mp hwMin_mem).2
  have hU_avg : ∀ i ∈ U, A.rowSum wMin ≤ secondRowSum A i / A.rowSum i ∧
      secondRowSum A i / A.rowSum i ≤ A.rowSum wMax := by
    intro i hiU
    have hri := rowSum_pos_of_isIrreducible hA i
    have hlo : A.rowSum wMin * A.rowSum i ≤ secondRowSum A i := by
      calc A.rowSum wMin * A.rowSum i
          = A.rowSum wMin * ∑ j : V, A i j := congrArg (A.rowSum wMin * ·) (A.rowSum_apply i)
        _ = ∑ j : V, A.rowSum wMin * A i j := Finset.mul_sum _ _ _
        _ ≤ ∑ j : V, A i j * A.rowSum j := Finset.sum_le_sum fun j _ ↦ by
            by_cases hij : A i j = 0
            · simp [hij]
            · have hjW : j ∈ W := by
                rcases hsup i j hij with ⟨_, hjW⟩ | ⟨hiW, _⟩
                · exact hjW
                · exact absurd hiU (Set.disjoint_left.mp hdisj.symm hiW)
              have hle := hwMin j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjW⟩)
              have := mul_le_mul_of_nonneg_left hle (hA.nonneg i j)
              linarith
        _ = secondRowSum A i := secondRowSum_def A i |>.symm
    have hhi : secondRowSum A i ≤ A.rowSum wMax * A.rowSum i := by
      calc secondRowSum A i
          = ∑ j : V, A i j * A.rowSum j := secondRowSum_def A i
        _ ≤ ∑ j : V, A.rowSum wMax * A i j := Finset.sum_le_sum fun j _ ↦ by
            by_cases hij : A i j = 0
            · simp [hij]
            · have hjW : j ∈ W := by
                rcases hsup i j hij with ⟨_, hjW⟩ | ⟨hiW, _⟩
                · exact hjW
                · exact absurd hiU (Set.disjoint_left.mp hdisj.symm hiW)
              have hle := hwMax j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjW⟩)
              have := mul_le_mul_of_nonneg_left hle (hA.nonneg i j)
              linarith
        _ = A.rowSum wMax * ∑ j : V, A i j := (Finset.mul_sum _ _ _).symm
        _ = A.rowSum wMax * A.rowSum i := congrArg (A.rowSum wMax * ·) (A.rowSum_apply i).symm
    exact ⟨(le_div_iff₀ hri).mpr hlo, (div_le_iff₀ hri).mpr hhi⟩
  have hW_avg : ∀ j ∈ W, A.rowSum uMin ≤ secondRowSum A j / A.rowSum j ∧
      secondRowSum A j / A.rowSum j ≤ A.rowSum uMax := by
    intro j hjW
    have hrj := rowSum_pos_of_isIrreducible hA j
    have hlo : A.rowSum uMin * A.rowSum j ≤ secondRowSum A j := by
      calc A.rowSum uMin * A.rowSum j
          = A.rowSum uMin * ∑ i : V, A j i := congrArg (A.rowSum uMin * ·) (A.rowSum_apply j)
        _ = ∑ i : V, A.rowSum uMin * A j i := Finset.mul_sum _ _ _
        _ ≤ ∑ i : V, A j i * A.rowSum i := Finset.sum_le_sum fun i _ ↦ by
            by_cases hji : A j i = 0
            · simp [hji]
            · have hiU : i ∈ U := by
                rcases hsup j i hji with ⟨hjU, _⟩ | ⟨_, hiU⟩
                · exact absurd hjU (Set.disjoint_left.mp hdisj.symm hjW)
                · exact hiU
              have hle := huMin i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hiU⟩)
              have := mul_le_mul_of_nonneg_left hle (hA.nonneg j i)
              linarith
        _ = secondRowSum A j := secondRowSum_def A j |>.symm
    have hhi : secondRowSum A j ≤ A.rowSum uMax * A.rowSum j := by
      calc secondRowSum A j
          = ∑ i : V, A j i * A.rowSum i := secondRowSum_def A j
        _ ≤ ∑ i : V, A.rowSum uMax * A j i := Finset.sum_le_sum fun i _ ↦ by
            by_cases hji : A j i = 0
            · simp [hji]
            · have hiU : i ∈ U := by
                rcases hsup j i hji with ⟨hjU, _⟩ | ⟨_, hiU⟩
                · exact absurd hjU (Set.disjoint_left.mp hdisj.symm hjW)
                · exact hiU
              have hle := huMax i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hiU⟩)
              have := mul_le_mul_of_nonneg_left hle (hA.nonneg j i)
              linarith
        _ = A.rowSum uMax * ∑ i : V, A j i := (Finset.mul_sum _ _ _).symm
        _ = A.rowSum uMax * A.rowSum j := congrArg (A.rowSum uMax * ·) (A.rowSum_apply j).symm
    exact ⟨(le_div_iff₀ hrj).mpr hlo, (div_le_iff₀ hrj).mpr hhi⟩
  have hl_le : l ≤ 1 := by
    have h1 : A.rowSum uMax + l * A.rowSum wMin ≤ m := by
      have hUm := hU uMax huMax_U
      have havg := (hU_avg uMax huMax_U).1
      have hmul1 : l * A.rowSum wMin ≤ l * (secondRowSum A uMax / A.rowSum uMax) :=
        mul_le_mul_of_nonneg_left havg hl.le
      rw [← mul_div_assoc] at hmul1
      linarith
    have h2 : m ≤ A.rowSum wMin + A.rowSum uMax / l := by
      have hWm := hW wMin hwMin_W
      have havg := (hW_avg wMin hwMin_W).2
      have hrew : secondRowSum A wMin / (l * A.rowSum wMin) =
          (secondRowSum A wMin / A.rowSum wMin) / l := by ring
      have h3 : (secondRowSum A wMin / A.rowSum wMin) / l ≤ A.rowSum uMax / l :=
        div_le_div_of_nonneg_right havg hl.le
      linarith
    have hcomb : A.rowSum uMax + l * A.rowSum wMin ≤ A.rowSum wMin + A.rowSum uMax / l :=
      h1.trans h2
    have hmul := mul_le_mul_of_nonneg_left hcomb hl.le
    rw [mul_add, mul_add, mul_div_cancel₀ _ hl.ne'] at hmul
    have hfac : (l - 1) * (A.rowSum uMax + l * A.rowSum wMin) ≤ 0 := by nlinarith
    have hpos : 0 < A.rowSum uMax + l * A.rowSum wMin :=
      add_pos (rowSum_pos_of_isIrreducible hA uMax)
        (mul_pos hl (rowSum_pos_of_isIrreducible hA wMin))
    have : l - 1 ≤ 0 := nonpos_of_mul_nonpos_left hfac hpos
    linarith
  have hl_ge : 1 ≤ l := by
    have h1 : A.rowSum wMax + A.rowSum uMin / l ≤ m := by
      have hWm := hW wMax hwMax_W
      have havg := (hW_avg wMax hwMax_W).1
      have hrew : secondRowSum A wMax / (l * A.rowSum wMax) =
          (secondRowSum A wMax / A.rowSum wMax) / l := by ring
      have h3 : A.rowSum uMin / l ≤ (secondRowSum A wMax / A.rowSum wMax) / l :=
        div_le_div_of_nonneg_right havg hl.le
      linarith
    have h2 : m ≤ A.rowSum uMin + l * A.rowSum wMax := by
      have hUm := hU uMin huMin_U
      have havg := (hU_avg uMin huMin_U).2
      have hmul1 : l * (secondRowSum A uMin / A.rowSum uMin) ≤ l * A.rowSum wMax :=
        mul_le_mul_of_nonneg_left havg hl.le
      rw [← mul_div_assoc] at hmul1
      linarith
    have hcomb : A.rowSum wMax + A.rowSum uMin / l ≤ A.rowSum uMin + l * A.rowSum wMax :=
      h1.trans h2
    have hmul := mul_le_mul_of_nonneg_left hcomb hl.le
    rw [mul_add, mul_add, mul_div_cancel₀ _ hl.ne'] at hmul
    have hfac : (1 - l) * (A.rowSum uMin + l * A.rowSum wMax) ≤ 0 := by nlinarith
    have hpos : 0 < A.rowSum uMin + l * A.rowSum wMax :=
      add_pos (rowSum_pos_of_isIrreducible hA uMin)
        (mul_pos hl (rowSum_pos_of_isIrreducible hA wMax))
    have : 1 - l ≤ 0 := nonpos_of_mul_nonpos_left hfac hpos
    linarith
  linarith

/-- Lower pairwise spectral bound for `A + diagonal A.rowSum` over nonzero off-diagonal entries of
an irreducible nonnegative matrix `A` with zero diagonal. -/
theorem min_rowSumShiftPairBound_le_realSpectralRadius [Nonempty V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : A.IsIrreducible) (hdiag : ∀ i, A i i = 0) :
    (nonzeroEntryPairs A).inf' (nonzeroEntryPairs_nonempty_of_isIrreducible hA)
      (fun p ↦ diagShiftPairBound A A.rowSum p.1 p.2) ≤
        (A + diagonal A.rowSum).realSpectralRadius :=
  min_diagShiftPairBound_le_realSpectralRadius hA hdiag fun i ↦
    (rowSum_pos_of_isIrreducible hA i).le

/-- Upper pairwise spectral bound for `A + diagonal A.rowSum` over nonzero off-diagonal entries of
an irreducible nonnegative matrix `A` with zero diagonal. -/
theorem realSpectralRadius_le_max_rowSumShiftPairBound [Nonempty V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : A.IsIrreducible) (hdiag : ∀ i, A i i = 0) :
    (A + diagonal A.rowSum).realSpectralRadius ≤
      (nonzeroEntryPairs A).sup' (nonzeroEntryPairs_nonempty_of_isIrreducible hA)
        fun p ↦ diagShiftPairBound A A.rowSum p.1 p.2 :=
  realSpectralRadius_le_max_diagShiftPairBound hA hdiag fun i ↦
    (rowSum_pos_of_isIrreducible hA i).le

/-- Disjunctive `(i) ∨ (ii)` (`l > 0`) equality characterization for the upper row-sum-shifted
pairwise bound. -/
theorem realSpectralRadius_eq_max_rowSumShiftPairBound_iff_or_bipartite
    [Nonempty V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : A.IsIrreducible) (hdiag : ∀ i, A i i = 0) :
    (A + diagonal A.rowSum).realSpectralRadius =
        (nonzeroEntryPairs A).sup' (nonzeroEntryPairs_nonempty_of_isIrreducible hA)
          (fun p ↦ diagShiftPairBound A A.rowSum p.1 p.2) ↔
      (∀ i j : V, A.rowSum i + secondRowSum A i / A.rowSum i =
        A.rowSum j + secondRowSum A j / A.rowSum j) ∨
        ∃ U W : Set V, ∃ l : ℝ, HasBipartiteDiagBalance A A.rowSum U W l :=
  realSpectralRadius_eq_max_diagShiftPairBound_iff hA hdiag fun i ↦
    (rowSum_pos_of_isIrreducible hA i).le

/-- Disjunctive `(i) ∨ (ii)` (`l > 0`) equality characterization for the lower row-sum-shifted
pairwise bound. -/
theorem realSpectralRadius_eq_min_rowSumShiftPairBound_iff_or_bipartite
    [Nonempty V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : A.IsIrreducible) (hdiag : ∀ i, A i i = 0) :
    (A + diagonal A.rowSum).realSpectralRadius =
        (nonzeroEntryPairs A).inf' (nonzeroEntryPairs_nonempty_of_isIrreducible hA)
          (fun p ↦ diagShiftPairBound A A.rowSum p.1 p.2) ↔
      (∀ i j : V, A.rowSum i + secondRowSum A i / A.rowSum i =
        A.rowSum j + secondRowSum A j / A.rowSum j) ∨
        ∃ U W : Set V, ∃ l : ℝ, HasBipartiteDiagBalance A A.rowSum U W l :=
  realSpectralRadius_eq_min_diagShiftPairBound_iff hA hdiag fun i ↦
    (rowSum_pos_of_isIrreducible hA i).le

/-- **Sharp equality characterization for the upper row-sum-shifted pairwise bound**: because
bipartite scaling for `t_i = r_i` forces `l = 1`, equality holds in the upper bound over nonzero
entries if and only if `r_i + s_i / r_i` is constant for all `i`. -/
theorem realSpectralRadius_eq_max_rowSumShiftPairBound_iff
    [Nonempty V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : A.IsIrreducible) (hdiag : ∀ i, A i i = 0) :
    (A + diagonal A.rowSum).realSpectralRadius =
        (nonzeroEntryPairs A).sup' (nonzeroEntryPairs_nonempty_of_isIrreducible hA)
          (fun p ↦ diagShiftPairBound A A.rowSum p.1 p.2) ↔
      ∀ i j : V, A.rowSum i + secondRowSum A i / A.rowSum i =
        A.rowSum j + secondRowSum A j / A.rowSum j := by
  rw [realSpectralRadius_eq_max_rowSumShiftPairBound_iff_or_bipartite hA hdiag]
  constructor
  · rintro (hconst | ⟨U, W, l, hbal⟩)
    · exact hconst
    · have hl : l = 1 := eq_one_of_hasBipartiteDiagBalance_rowSum hA hbal
      subst hl
      rcases hbal with ⟨⟨_, _, _, hunion, _⟩, _, m, hU, hW⟩
      have hall : ∀ i : V, A.rowSum i + secondRowSum A i / A.rowSum i = m := fun i ↦ by
        rcases (hunion.symm ▸ Set.mem_univ i : i ∈ U ∪ W) with hiU | hiW
        · simpa using hU i hiU
        · simpa using hW i hiW
      intro i j
      rw [hall i, hall j]
  · exact Or.inl

/-- **Sharp equality characterization for the lower row-sum-shifted pairwise bound**: equality holds
in the lower bound over nonzero entries for `t_i = r_i` if and only if `r_i + s_i / r_i` is
constant for all `i`. -/
theorem realSpectralRadius_eq_min_rowSumShiftPairBound_iff
    [Nonempty V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : A.IsIrreducible) (hdiag : ∀ i, A i i = 0) :
    (A + diagonal A.rowSum).realSpectralRadius =
        (nonzeroEntryPairs A).inf' (nonzeroEntryPairs_nonempty_of_isIrreducible hA)
          (fun p ↦ diagShiftPairBound A A.rowSum p.1 p.2) ↔
      ∀ i j : V, A.rowSum i + secondRowSum A i / A.rowSum i =
        A.rowSum j + secondRowSum A j / A.rowSum j := by
  rw [realSpectralRadius_eq_min_rowSumShiftPairBound_iff_or_bipartite hA hdiag]
  constructor
  · rintro (hconst | ⟨U, W, l, hbal⟩)
    · exact hconst
    · have hl : l = 1 := eq_one_of_hasBipartiteDiagBalance_rowSum hA hbal
      subst hl
      rcases hbal with ⟨⟨_, _, _, hunion, _⟩, _, m, hU, hW⟩
      have hall : ∀ i : V, A.rowSum i + secondRowSum A i / A.rowSum i = m := fun i ↦ by
        rcases (hunion.symm ▸ Set.mem_univ i : i ∈ U ∪ W) with hiU | hiW
        · simpa using hU i hiU
        · simpa using hW i hiW
      intro i j
      rw [hall i, hall j]
  · exact Or.inl

/-- **Hong–You all-pairs upper bound**: upper bound on `ρ(A + diag r)` over all index pairs
`(i, j)`. -/
theorem realSpectralRadius_le_max_all_rowSumShiftPairBound
    [Nonempty V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : A.IsIrreducible) (hdiag : ∀ i, A i i = 0) :
    (A + diagonal A.rowSum).realSpectralRadius ≤
      (Finset.univ : Finset (V × V)).sup' Finset.univ_nonempty
        fun p ↦ diagShiftPairBound A A.rowSum p.1 p.2 := by
  refine (realSpectralRadius_le_max_rowSumShiftPairBound hA hdiag).trans ?_
  rw [Finset.sup'_le_iff]
  intro p _
  exact Finset.le_sup' (f := fun e : V × V ↦ diagShiftPairBound A A.rowSum e.1 e.2)
    (Finset.mem_univ p)

/-- **Hong–You all-pairs equality characterization**: equality in the all-pairs upper bound on
`ρ(A + diag r)` holds if and only if `r_i + s_i / r_i` is constant for all `i`. -/
theorem realSpectralRadius_eq_max_all_rowSumShiftPairBound_iff
    [Nonempty V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : A.IsIrreducible) (hdiag : ∀ i, A i i = 0) :
    (A + diagonal A.rowSum).realSpectralRadius =
        (Finset.univ : Finset (V × V)).sup' Finset.univ_nonempty
          (fun p ↦ diagShiftPairBound A A.rowSum p.1 p.2) ↔
      ∀ i j : V, A.rowSum i + secondRowSum A i / A.rowSum i =
        A.rowSum j + secondRowSum A j / A.rowSum j := by
  constructor
  · intro hEq
    have h1 := realSpectralRadius_le_max_rowSumShiftPairBound hA hdiag
    have h2 : (nonzeroEntryPairs A).sup' (nonzeroEntryPairs_nonempty_of_isIrreducible hA)
        (fun p ↦ diagShiftPairBound A A.rowSum p.1 p.2) ≤
        (Finset.univ : Finset (V × V)).sup' Finset.univ_nonempty
          (fun p ↦ diagShiftPairBound A A.rowSum p.1 p.2) := by
      rw [Finset.sup'_le_iff]
      intro p _
      exact Finset.le_sup' (f := fun e : V × V ↦ diagShiftPairBound A A.rowSum e.1 e.2)
        (Finset.mem_univ p)
    have hnz : (A + diagonal A.rowSum).realSpectralRadius =
        (nonzeroEntryPairs A).sup' (nonzeroEntryPairs_nonempty_of_isIrreducible hA)
          (fun p ↦ diagShiftPairBound A A.rowSum p.1 p.2) := le_antisymm h1 (hEq ▸ h2)
    exact (realSpectralRadius_eq_max_rowSumShiftPairBound_iff hA hdiag).mp hnz
  · intro hconst
    obtain ⟨m, hrho, hf⟩ := exists_realSpectralRadius_eq_of_const_shift hA
      (fun i ↦ (rowSum_pos_of_isIrreducible hA i).le) hconst
    rw [hrho]
    refine le_antisymm ?_ ?_
    · obtain ⟨i₀⟩ := ‹Nonempty V›
      exact (hf i₀ i₀).symm.le.trans
        (Finset.le_sup' (f := fun e : V × V ↦ diagShiftPairBound A A.rowSum e.1 e.2)
          (Finset.mem_univ (i₀, i₀)))
    · rw [Finset.sup'_le_iff]
      intro p _
      exact (hf p.1 p.2).le

end LowerAndRowSumEquality

end Papers.arxiv_1507_07059
