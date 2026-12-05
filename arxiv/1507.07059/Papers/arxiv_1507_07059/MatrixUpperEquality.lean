module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Lihua You, Yujie Shu, Pingzhi Yuan, "Sharp upper and lower bounds for the spectral radius of a
nonnegative irreducible matrix and its applications", arXiv:1507.07059 (v1),
https://arxiv.org/abs/1507.07059. Original paper copyright (c) 2015 Lihua You, Yujie Shu,
Pingzhi Yuan, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_1507_07059.MatrixBounds

import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Irreducible

/-!
# Upper Equality Characterization for Diagonally Shifted Irreducible Matrices

This module proves the shortest-path exit helper and the complete upper equality characterization
for diagonally shifted nonnegative irreducible matrices (`\label{T2}`, `\label{eq25}`,
`\label{eq26}`) in Section 2 of Lihua You, Yujie Shu, and Pingzhi Yuan, *Sharp upper and lower
bounds for the spectral radius of a nonnegative irreducible matrix and its applications*
(`arXiv:1507.07059v1`).

## Main declarations

- `Papers.arxiv_1507_07059.exists_two_step_exit_of_isIrreducible`
- `Papers.arxiv_1507_07059.realSpectralRadius_eq_max_diagShiftPairBound_iff`

## Source correspondence

- `main.tex` (`arXiv:1507.07059v1`, Section 2):
  - `\label{T2}` (`\label{eq25}`, `\label{eq26}`):
    `Papers.arxiv_1507_07059.realSpectralRadius_eq_max_diagShiftPairBound_iff`.

## Formalization notes

See `README.md#formalization-notes` for the bipartition-ordering note on `l > 1` vs. `l < 1`
in `\label{T2}`.
-/

public section

namespace Papers.arxiv_1507_07059

open Matrix
open scoped Matrix

section PathExit

variable {V : Type*}

/-- Shortest-path helper for necessity Case 1: if `A` is irreducible and `S` is a proper subset of
`V` containing a vertex `p` whose out-neighbors all lie in `S`, then there exist `l₁, l₂ ∈ S` and
`l₃ ∉ S` such that `A l₁ l₂ ≠ 0` and `A l₂ l₃ ≠ 0`. -/
theorem exists_two_step_exit_of_isIrreducible {A : Matrix V V ℝ} (hA : A.IsIrreducible)
    {S : Set V} {p : V} (hp : p ∈ S) (hp_nbrs : ∀ k, A p k ≠ 0 → k ∈ S)
    (hproper : ∃ z, z ∉ S) :
    ∃ l₁ l₂ l₃ : V, l₁ ∈ S ∧ l₂ ∈ S ∧ l₃ ∉ S ∧ A l₁ l₂ ≠ 0 ∧ A l₂ l₃ ≠ 0 := by
  classical
  let _ : Quiver V := A.toQuiver
  have hex : ∃ n : ℕ, ∃ z : V, z ∉ S ∧ ∃ q : Quiver.Path p z, q.length = n := by
    obtain ⟨z, hz⟩ := hproper
    obtain ⟨q, _⟩ := hA.connected p z
    exact ⟨q.length, z, hz, q, rfl⟩
  let n := Nat.find hex
  obtain ⟨z, hz, q, hq_len⟩ := Nat.find_spec hex
  have hmin : ∀ m < n, ∀ w : V, w ∉ S → ∀ q' : Quiver.Path p w, q'.length ≠ m := by
    intro m hm w hw q' hlen
    exact Nat.find_min hex hm ⟨w, hw, q', hlen⟩
  cases q with
  | nil => exact absurd hp hz
  | @cons l₂ _ q₁ e₂ =>
    have hl₂_S : l₂ ∈ S := by
      by_contra hl₂_not
      exact hmin q₁.length (by simp [n, ← hq_len]) l₂ hl₂_not q₁ rfl
    cases q₁ with
    | nil => exact absurd (hp_nbrs z e₂.down.ne') hz
    | @cons l₁ _ q₀ e₁ =>
      have hl₁_S : l₁ ∈ S := by
        by_contra hl₁_not
        exact hmin q₀.length (by simp [n, ← hq_len]) l₁ hl₁_not q₀ rfl
      exact ⟨l₁, l₂, z, hl₁_S, hl₂_S, hz, e₁.down.ne', e₂.down.ne'⟩

end PathExit

section UpperEquality

variable {V : Type*} [Fintype V]

private lemma necessity_max_case2 {A : Matrix V V ℝ} (hA : A.IsIrreducible) {t : V → ℝ}
    {ρ : ℝ} (ht_lt : ∀ i, t i < ρ)
    (hmax : ∀ i j, A i j ≠ 0 → diagShiftPairBound A t i j ≤ ρ)
    {x : V → ℝ} (hx_pos : ∀ i, 0 < x i) (hx_le : ∀ i, x i ≤ 1)
    (heq : ∀ i, (ρ - t i) * x i = (∑ k : V, A i k * A.rowSum k * x k) / A.rowSum i)
    {p q : V} (hxp : x p = 1) (hapq : A p q ≠ 0) (hxq_lt : x q < 1)
    (hpa : ∀ k, A p k ≠ 0 → x k = x q) :
    HasBipartiteDiagBalance A t {k | x k = 1} {k | x k = x q} (x q) := by
  classical
  let _ : Quiver V := A.toQuiver
  have hsr_pos : ∀ i, 0 < secondRowSum A i / A.rowSum i := fun i ↦
    div_pos (secondRowSum_pos_of_isIrreducible hA i) (rowSum_pos_of_isIrreducible hA i)
  have hmul_ge : ∀ i j, A i j ≠ 0 →
      (secondRowSum A i / A.rowSum i) * (secondRowSum A j / A.rowSum j) ≤
        (ρ - t i) * (ρ - t j) := fun i j hij ↦
    (diagShiftPairBound_le_iff hA (ht_lt i).le (ht_lt j).le).mp (hmax i j hij)
  have hstep_from_U : ∀ u w : V, x u = 1 → (∀ k, A u k ≠ 0 → x k = x w) → A u w ≠ 0 →
      ∀ k, A w k ≠ 0 → x k = 1 := by
    intro u w hxu hu_const hauw
    have hu_eq : ρ - t u = x w * (secondRowSum A u / A.rowSum u) := by
      have h := heq u
      rw [hxu, mul_one] at h
      rw [h, (row_sum_le_mul_div_iff hA (fun k hk ↦ (hu_const k hk).le)).2.mpr hu_const]
    have hw_le : (ρ - t w) * x w ≤ 1 * (secondRowSum A w / A.rowSum w) := by
      rw [heq w]
      exact (row_sum_le_mul_div_iff hA (fun k _ ↦ hx_le k)).1
    have hge := hmul_ge u w hauw
    have hw_eq : (ρ - t w) * x w = 1 * (secondRowSum A w / A.rowSum w) := by
      apply le_antisymm hw_le
      have h1 : (ρ - t u) * ((ρ - t w) * x w) = x w * ((ρ - t u) * (ρ - t w)) := by ring
      have h2 : x w * (secondRowSum A u / A.rowSum u) * (1 * (secondRowSum A w / A.rowSum w)) ≤
          x w * ((ρ - t u) * (ρ - t w)) := by
        have := mul_le_mul_of_nonneg_left hge (hx_pos w).le
        linarith
      rw [← hu_eq, ← h1] at h2
      exact le_of_mul_le_mul_left h2 (sub_pos.mpr (ht_lt u))
    rw [heq w] at hw_eq
    exact (row_sum_le_mul_div_iff hA (fun k _ ↦ hx_le k)).2.mp hw_eq
  have hstep_from_W : ∀ w u : V, (∀ k, A w k ≠ 0 → x k = 1) → A w u ≠ 0 →
      ∃ c : ℝ, x w ≤ c ∧ (∀ k, A u k ≠ 0 → x k = c) := by
    intro w u hw_one hawu
    have hxu : x u = 1 := hw_one u hawu
    have hw_eq : (ρ - t w) * x w = secondRowSum A w / A.rowSum w := by
      rw [heq w]
      simpa using (row_sum_le_mul_div_iff hA (fun k _ ↦ hx_le k)).2.mpr hw_one
    obtain ⟨v, hv_mem, hv_max⟩ :=
      Finset.exists_max_image (outNbrs A u) x (outNbrs_nonempty_of_isIrreducible hA u)
    have hauv : A u v ≠ 0 := mem_outNbrs.mp hv_mem
    have hu_le : ρ - t u ≤ x v * (secondRowSum A u / A.rowSum u) := by
      have h := heq u
      rw [hxu, mul_one] at h
      rw [h]
      exact (row_sum_le_mul_div_iff hA (fun k hk ↦ hv_max k (mem_outNbrs.mpr hk))).1
    have hxw_le_xv : x w ≤ x v := by
      have hge := hmul_ge w u hawu
      have hmul1 : (ρ - t w) * x w * (ρ - t u) ≤
          (secondRowSum A w / A.rowSum w) * (x v * (secondRowSum A u / A.rowSum u)) := by
        rw [hw_eq]
        exact mul_le_mul_of_nonneg_left hu_le (hsr_pos w).le
      have hmul2 : x w * ((secondRowSum A w / A.rowSum w) * (secondRowSum A u / A.rowSum u)) ≤
          x v * ((secondRowSum A w / A.rowSum w) * (secondRowSum A u / A.rowSum u)) := by
        have := mul_le_mul_of_nonneg_left hge (hx_pos w).le
        linarith
      exact le_of_mul_le_mul_right hmul2 (mul_pos (hsr_pos w) (hsr_pos u))
    have hv_le : (ρ - t v) * x v ≤ secondRowSum A v / A.rowSum v := by
      rw [heq v]
      simpa using (row_sum_le_mul_div_iff hA (fun k _ ↦ hx_le k)).1
    have hu_eq : ρ - t u = x v * (secondRowSum A u / A.rowSum u) := by
      apply le_antisymm hu_le
      have hge := hmul_ge u v hauv
      have h1 : (ρ - t u) * ((ρ - t v) * x v) ≤ (ρ - t u) * (secondRowSum A v / A.rowSum v) :=
        mul_le_mul_of_nonneg_left hv_le (sub_pos.mpr (ht_lt u)).le
      have h2 : x v * ((secondRowSum A u / A.rowSum u) * (secondRowSum A v / A.rowSum v)) ≤
          x v * ((ρ - t u) * (ρ - t v)) :=
        mul_le_mul_of_nonneg_left hge (hx_pos v).le
      have h3 : x v * (secondRowSum A u / A.rowSum u) * (secondRowSum A v / A.rowSum v) ≤
          (ρ - t u) * (secondRowSum A v / A.rowSum v) := by linarith
      exact le_of_mul_le_mul_right h3 (hsr_pos v)
    have hconst : ∀ k, A u k ≠ 0 → x k = x v := by
      have h := heq u
      rw [hxu, mul_one] at h
      rw [h] at hu_eq
      exact (row_sum_le_mul_div_iff hA (fun k hk ↦ hv_max k (mem_outNbrs.mpr hk))).2.mp hu_eq
    exact ⟨x v, hxw_le_xv, hconst⟩
  have hpath : ∀ {v : V} (path : Quiver.Path p v),
      (Even path.length → x v = 1 ∧ ∃ c, x q ≤ c ∧ ∀ k, A v k ≠ 0 → x k = c) ∧
      (Odd path.length → x q ≤ x v ∧ ∀ k, A v k ≠ 0 → x k = 1) := by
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
        obtain ⟨hxb_ge, hb_one⟩ := ih.2 hodd
        obtain ⟨cval, hc_ge, hc_const⟩ := hstep_from_W b c hb_one hne
        exact ⟨hb_one c hne, cval, hxb_ge.trans hc_ge, hc_const⟩
      · intro hodd
        have heven : Even path'.length := by
          rcases hodd with ⟨k, hk⟩
          rw [Quiver.Path.length_cons] at hk
          exact ⟨k, by omega⟩
        obtain ⟨hxb_one, cval, hc_ge, hb_const⟩ := ih.1 heven
        have hxc : x c = cval := hb_const c hne
        have hc_one := hstep_from_U b c hxb_one (fun k hk ↦ (hb_const k hk).trans hxc.symm) hne
        exact ⟨hc_ge.trans hxc.symm.le, hc_one⟩
  have hodd_eq_xq : ∀ {w : V} (path : Quiver.Path p w), Odd path.length → x w = x q := by
    intro w path hodd
    obtain ⟨hw_ge, _⟩ := (hpath path).2 hodd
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
      have hmono : ∀ {a b : V} (s : Quiver.Path a b) (p_a : Quiver.Path p a),
          Odd p_a.length →
          (Even s.length → x a ≤ x b) ∧
          (Odd s.length → ∀ k, A b k ≠ 0 → x a ≤ x k) := by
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
            have hle1 : x a ≤ x y := (ih p_a hpa_odd).1 hs1_even
            have hp_y_odd : Odd (p_a.comp s1).length := by
              rw [Quiver.Path.length_comp]
              exact hpa_odd.add_even hs1_even
            have hy_one := ((hpath (p_a.comp s1)).2 hp_y_odd).2
            obtain ⟨cval, hc_ge, hc_const⟩ := hstep_from_W y z hy_one hne_yz
            exact hle1.trans (hc_ge.trans (hc_const k hzk).symm.le)
      have hxw_le_xu : x w ≤ x u := (hmono r0 path hodd).1 hr0_even
      have hu_one := ((hpath full0).2 hodd_u).2
      have hu_eq : (ρ - t u) * x u = secondRowSum A u / A.rowSum u := by
        rw [heq u]
        simpa using (row_sum_le_mul_div_iff hA (fun k _ ↦ hx_le k)).2.mpr hu_one
      have hp_eq : ρ - t p = x q * (secondRowSum A p / A.rowSum p) := by
        have h := heq p
        rw [hxp, mul_one] at h
        rw [h, (row_sum_le_mul_div_iff hA (fun k hk ↦ (hpa k hk).le)).2.mpr hpa]
      have hge := hmul_ge u p haup
      have hxu_le_xq : x u ≤ x q := by
        have h1 : x u * ((secondRowSum A u / A.rowSum u) * (secondRowSum A p / A.rowSum p)) ≤
            x u * ((ρ - t u) * (ρ - t p)) := mul_le_mul_of_nonneg_left hge (hx_pos u).le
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
      (row_sum_le_mul_div_iff hA (fun k hk ↦ (hi_const k hk).le)).2.mpr hi_const] at h
    have : x q * (secondRowSum A i / A.rowSum i) = x q * secondRowSum A i / A.rowSum i := by ring
    linarith
  · change x j = x q at hjW
    have hj_const : ∀ k, A j k ≠ 0 → x k = 1 := fun k hjk ↦ by
      rcases hsup j k hjk with ⟨hjU, _⟩ | ⟨_, hkU⟩
      · exact absurd hjU (fun h ↦ Set.disjoint_left.mp hdisj h hjW)
      · exact hkU
    have h := heq j
    rw [hjW, (row_sum_le_mul_div_iff hA (fun k _ ↦ hx_le k)).2.mpr hj_const] at h
    have hxq_ne : x q ≠ 0 := (hx_pos q).ne'
    have h1 : ρ - t j = secondRowSum A j / (x q * A.rowSum j) := by
      have := congrArg (· / x q) h
      field_simp [hxq_ne, (rowSum_pos_of_isIrreducible hA j).ne'] at this ⊢
      linarith
    linarith

/-- **Equality characterization for the upper pairwise diagonally-shifted spectral bound**:
`ρ(A + diag t) = max { f(i, j) | A i j ≠ 0 }` if and only if either `t i + s_i / r_i` is constant
for all `i`, or `HasBipartiteDiagBalance A t U W l` holds for some bipartition `(U, W)` and
`l > 0`. -/
theorem realSpectralRadius_eq_max_diagShiftPairBound_iff [Nonempty V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : A.IsIrreducible) (hdiag : ∀ i, A i i = 0)
    {t : V → ℝ} (ht : ∀ i, 0 ≤ t i) :
    (A + diagonal t).realSpectralRadius =
        (nonzeroEntryPairs A).sup' (nonzeroEntryPairs_nonempty_of_isIrreducible hA)
          (fun p ↦ diagShiftPairBound A t p.1 p.2) ↔
      (∀ i j : V, t i + secondRowSum A i / A.rowSum i = t j + secondRowSum A j / A.rowSum j) ∨
        ∃ U W : Set V, ∃ l : ℝ, HasBipartiteDiagBalance A t U W l := by
  set B := A + diagonal t
  have hne := nonzeroEntryPairs_nonempty_of_isIrreducible hA
  constructor
  · intro hEq
    have hmax : ∀ i j, A i j ≠ 0 → diagShiftPairBound A t i j ≤ B.realSpectralRadius := by
      intro i j hij
      rw [hEq]
      have hmem : (i, j) ∈ nonzeroEntryPairs A := mem_nonzeroEntryPairs.mpr hij
      exact Finset.le_sup' (f := fun e : V × V ↦ diagShiftPairBound A t e.1 e.2) hmem
    obtain ⟨x₀, hx₀_pos, ht_lt, heq₀⟩ := exists_pos_eigenvector_conj hA hdiag ht
    obtain ⟨p, _, hp_max⟩ := Finset.exists_max_image Finset.univ x₀ Finset.univ_nonempty
    let x : V → ℝ := fun k ↦ x₀ k / x₀ p
    have hx_pos : ∀ i, 0 < x i := fun i ↦ div_pos (hx₀_pos i) (hx₀_pos p)
    have hx_le : ∀ i, x i ≤ 1 := fun i ↦
      (div_le_one (hx₀_pos p)).mpr (hp_max i (Finset.mem_univ i))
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
    obtain ⟨q, hq_mem, hq_max⟩ :=
      Finset.exists_max_image (outNbrs A p) x (outNbrs_nonempty_of_isIrreducible hA p)
    have hapq : A p q ≠ 0 := mem_outNbrs.mp hq_mem
    have h1 : B.realSpectralRadius - t p ≤ x q * (secondRowSum A p / A.rowSum p) := by
      have h := heq p
      rw [hxp, mul_one] at h
      rw [h]
      exact (row_sum_le_mul_div_iff hA (fun k hk ↦ hq_max k (mem_outNbrs.mpr hk))).1
    have h2 : (B.realSpectralRadius - t q) * x q ≤ secondRowSum A q / A.rowSum q := by
      rw [heq q]
      simpa using (row_sum_le_mul_div_iff hA (fun k _ ↦ hx_le k)).1
    have hge_pq :
        (secondRowSum A p / A.rowSum p) * (secondRowSum A q / A.rowSum q) ≤
          (B.realSpectralRadius - t p) * (B.realSpectralRadius - t q) :=
      (diagShiftPairBound_le_iff hA (ht_lt p).le (ht_lt q).le).mp (hmax p q hapq)
    have h1_eq : B.realSpectralRadius - t p = x q * (secondRowSum A p / A.rowSum p) := by
      apply le_antisymm h1
      have hsrq := div_pos (secondRowSum_pos_of_isIrreducible hA q)
        (rowSum_pos_of_isIrreducible hA q)
      have hA1 : (B.realSpectralRadius - t p) * ((B.realSpectralRadius - t q) * x q) ≤
          (B.realSpectralRadius - t p) * (secondRowSum A q / A.rowSum q) :=
        mul_le_mul_of_nonneg_left h2 (sub_pos.mpr (ht_lt p)).le
      have hA2 : x q * ((secondRowSum A p / A.rowSum p) * (secondRowSum A q / A.rowSum q)) ≤
          x q * ((B.realSpectralRadius - t p) * (B.realSpectralRadius - t q)) :=
        mul_le_mul_of_nonneg_left hge_pq (hx_pos q).le
      have hA3 : x q * (secondRowSum A p / A.rowSum p) * (secondRowSum A q / A.rowSum q) ≤
          (B.realSpectralRadius - t p) * (secondRowSum A q / A.rowSum q) := by linarith
      exact le_of_mul_le_mul_right hA3 hsrq
    have hpa : ∀ k, A p k ≠ 0 → x k = x q := by
      have h := heq p
      rw [hxp, mul_one] at h
      rw [h] at h1_eq
      exact (row_sum_le_mul_div_iff hA (fun k hk ↦ hq_max k (mem_outNbrs.mpr hk))).2.mp h1_eq
    rcases (hx_le q).eq_or_lt with hxq_one | hxq_lt
    · left
      have hall_one : ∀ k : V, x k = 1 := by
        by_contra hnot
        push Not at hnot
        obtain ⟨z, hz⟩ := hnot
        set S : Set V := {k | x k = 1}
        have hpS : p ∈ S := hxp
        have hp_nbrs : ∀ k, A p k ≠ 0 → k ∈ S := fun k hk ↦ (hpa k hk).trans hxq_one
        obtain ⟨l₁, l₂, l₃, hl₁S, hl₂S, hl₃S, ha12, ha23⟩ :=
          exists_two_step_exit_of_isIrreducible hA hpS hp_nbrs ⟨z, hz⟩
        change x l₁ = 1 at hl₁S
        change x l₂ = 1 at hl₂S
        have hxl₃_lt : x l₃ < 1 := (hx_le l₃).lt_of_ne hl₃S
        have h_l1 : B.realSpectralRadius - t l₁ ≤ secondRowSum A l₁ / A.rowSum l₁ := by
          have h := heq l₁
          rw [hl₁S, mul_one] at h
          rw [h]
          simpa using (row_sum_le_mul_div_iff hA (fun k _ ↦ hx_le k)).1
        have h_l2 : B.realSpectralRadius - t l₂ < secondRowSum A l₂ / A.rowSum l₂ := by
          have h := heq l₂
          rw [hl₂S, mul_one] at h
          rw [h]
          have hle := (row_sum_le_mul_div_iff hA (i := l₂) (fun k _ ↦ hx_le k)).1
          have hne_eq : (∑ k : V, A l₂ k * A.rowSum k * x k) / A.rowSum l₂ ≠
              1 * (secondRowSum A l₂ / A.rowSum l₂) := fun he ↦ by
            have := ((row_sum_le_mul_div_iff hA (i := l₂) (fun k _ ↦ hx_le k)).2.mp he) l₃ ha23
            linarith
          have : (∑ k : V, A l₂ k * A.rowSum k * x k) / A.rowSum l₂ <
              1 * (secondRowSum A l₂ / A.rowSum l₂) := lt_of_le_of_ne hle hne_eq
          linarith
        have hlt_prod : (B.realSpectralRadius - t l₁) * (B.realSpectralRadius - t l₂) <
            (secondRowSum A l₁ / A.rowSum l₁) * (secondRowSum A l₂ / A.rowSum l₂) := by
          have h1pos : 0 < B.realSpectralRadius - t l₁ := sub_pos.mpr (ht_lt l₁)
          have h2pos : 0 < secondRowSum A l₂ / A.rowSum l₂ :=
            div_pos (secondRowSum_pos_of_isIrreducible hA l₂) (rowSum_pos_of_isIrreducible hA l₂)
          calc (B.realSpectralRadius - t l₁) * (B.realSpectralRadius - t l₂)
              < (B.realSpectralRadius - t l₁) * (secondRowSum A l₂ / A.rowSum l₂) :=
                mul_lt_mul_of_pos_left h_l2 h1pos
            _ ≤ (secondRowSum A l₁ / A.rowSum l₁) * (secondRowSum A l₂ / A.rowSum l₂) :=
                mul_le_mul_of_nonneg_right h_l1 h2pos.le
        have hle12 := (diagShiftPairBound_le_iff hA (ht_lt l₁).le (ht_lt l₂).le).mp
          (hmax l₁ l₂ ha12)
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
        necessity_max_case2 hA ht_lt hmax hx_pos hx_le heq hxp hapq hxq_lt hpa⟩
  · rintro (hconst | ⟨U, W, l, hbal⟩)
    · obtain ⟨m, hrho, hf⟩ := exists_realSpectralRadius_eq_of_const_shift hA ht hconst
      rw [hrho]
      refine le_antisymm ?_ ?_
      · obtain ⟨e, he⟩ := hne
        exact (hf e.1 e.2).symm.le.trans
          (Finset.le_sup' (f := fun p : V × V ↦ diagShiftPairBound A t p.1 p.2) he)
      · rw [Finset.sup'_le_iff]
        intro e _
        exact (hf e.1 e.2).le
    · obtain ⟨m, hrho, hf⟩ := exists_realSpectralRadius_eq_of_hasBipartiteDiagBalance hA ht hbal
      rw [hrho]
      refine le_antisymm ?_ ?_
      · obtain ⟨e, he⟩ := hne
        exact (hf e.1 e.2 (mem_nonzeroEntryPairs.mp he)).symm.le.trans
          (Finset.le_sup' (f := fun p : V × V ↦ diagShiftPairBound A t p.1 p.2) he)
      · rw [Finset.sup'_le_iff]
        intro e he
        exact (hf e.1 e.2 (mem_nonzeroEntryPairs.mp he)).le

end UpperEquality

end Papers.arxiv_1507_07059
