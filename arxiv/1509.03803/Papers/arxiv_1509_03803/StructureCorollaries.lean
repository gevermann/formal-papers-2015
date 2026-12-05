module

public import Papers.arxiv_1509_03803.StructureTheorem
public import Papers.arxiv_1509_03803.SymmetricSeries

/-!
# Composite Fiber Factorization, Two-Variable `Q_α(x_1, x_2)`, and Running-Example Witness

Formalization of the composite 12-rpp fiber bijection, the generating-function factorization
(Corollary 7.7, Eq. (13)), the one-to-one correspondence between `ceq` and `seplist` on 12-rpps,
the explicit product formula for the two-variable coefficients `Q_α(x_1, x_2)` (Eq. (9)), and the
running-example cardinality witness from Sections 7.1–7.2 of Pavel Galashin, Darij Grinberg, and
Gaku Liu, *Refined dual stable Grothendieck polynomials and generalized Bender-Knuth involutions*
(`arXiv:1509.03803v2`, `groth1.tex`).

## Main declarations

- `rpp12FiberEquivComponents`, `rpp12FiberEquivComponents_apply`: canonical bijection between a
  representable 12-rpp fiber `RPP12Fiber inner outer ν` and the product of the irreducible
  component fibers.
- `sum_ircont_rpp12Fiber_of_isRepresentable`: Corollary 7.7 (Eq. (13)).
- `BoundedSkewRPP.ceq_add_count_nrList`, `BoundedSkewRPP.ceq_eq_iff_nrList_eq`: bijection between
  `ceq` and `nrList` for 12-rpps.
- `twoVarRefinedGrothendieck`, `twoVarCoeffQ`, `coeff_coeff_twoVarRefinedGrothendieck`,
  `twoVarCoeffQ_eq_sum_rpp12Fiber`, `twoVarCoeffQ_eq_zero_or_prod` (Eq. (9)),
  `twoVarCoeffQ_isSymmetric`: two-variable specialization and product formula for `Q_α(x_1, x_2)`.
- `runningExample_rpp12Fiber_summary`: concrete non-vacuity and running-example verification for
  `λ = (7, 7, 7, 4, 4)`, `μ = (5, 3, 2)`, `ν = (4, 3, 3, 2)` (0-indexed `[3, 2, 2, 1]`).

## Source correspondence (`groth1.tex`, Section 7)

- Section 7 opening (Eq. (9), lines 2712–2729): `twoVarRefinedGrothendieck`,
  `twoVarCoeffQ`, `twoVarCoeffQ_eq_zero_or_prod`.
- Section 7.2 (Corollary 7.7, Eq. (13), lines 2990–3008): `rpp12FiberEquivComponents`,
  `sum_ircont_rpp12Fiber_of_isRepresentable`, `BoundedSkewRPP.ceq_add_count_nrList`,
  `BoundedSkewRPP.ceq_eq_iff_nrList_eq`, `twoVarCoeffQ_eq_sum_rpp12Fiber`.
- Section 7.2 (Figure 3, Example 7.6, lines 2750–2772 and 2948–2986):
  `runningExample_rpp12Fiber_summary`.
-/

public section

namespace Papers.arxiv_1509_03803

/-! ### Component Restriction Bijection and Corollary 7.7 -/

section CompositeFiber

variable {inner outer : YoungDiagram}

private lemma compEnd_lt_compStart_of_lt' {M : ℕ} (d : TightDecomp M) {k₁ k₂ : ℕ} (h12 : k₁ < k₂)
    (hk2 : k₂ ≤ d.blocks.length) : d.compEnd k₁ < d.compStart k₂ := by
  have hk1 : k₁ < d.blocks.length := lt_of_lt_of_le h12 hk2
  have h1 := d.compEnd_lt_compStart_succ hk1
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt h12) with rfl | hlt
  · exact h1
  · rw [TightDecomp.compStart_succ d hk1] at h1
    rw [TightDecomp.compStart_def, dite_eq_left (show 0 < k₂ ∧ k₂ ≤ d.blocks.length by omega)]
    have hord := (List.pairwise_iff_getElem.mp d.ordered) k₁ (k₂ - 1) hk1 (by omega) (by omega)
    exact lt_trans h1 (lt_trans hord (d.nonempty_block _ (List.getElem_mem _)))

private lemma exists_comp_or_block {M : ℕ} (d : TightDecomp M) {j : ℕ} (hj : j < M) :
    (∃ k : Fin (d.blocks.length + 1), d.compStart k.1 ≤ j ∧ j < d.compEnd k.1) ∨
      (∃ m : Fin d.blocks.length, (d.blocks[m.1]'m.isLt).1 ≤ j ∧ j < (d.blocks[m.1]'m.isLt).2) := by
  have hmem : j ∈ d.compUnion ∪ d.blockUnion := by
    rw [TightDecomp.compUnion_union_blockUnion]; exact Set.mem_Ico.mpr ⟨Nat.zero_le j, hj⟩
  rcases hmem with hc | hb
  · obtain ⟨k, hk, h1, h2⟩ := (TightDecomp.mem_compUnion d).mp hc
    exact Or.inl ⟨⟨k, Nat.lt_succ_of_le hk⟩, h1, h2⟩
  · obtain ⟨p, hp, h1, h2⟩ := (TightDecomp.mem_blockUnion d).mp hb
    obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp hp
    exact Or.inr ⟨⟨m, hm⟩, h1, h2⟩

private lemma comp_unique {M : ℕ} (d : TightDecomp M) {k₁ k₂ : Fin (d.blocks.length + 1)} {j : ℕ}
    (h1 : d.compStart k₁.1 ≤ j ∧ j < d.compEnd k₁.1)
    (h2 : d.compStart k₂.1 ≤ j ∧ j < d.compEnd k₂.1) : k₁ = k₂ := by
  by_contra hne
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
  · have := compEnd_lt_compStart_of_lt' d hlt (Nat.le_of_lt_succ k₂.isLt); omega
  · have := compEnd_lt_compStart_of_lt' d hlt (Nat.le_of_lt_succ k₁.isLt); omega

private lemma block_unique {M : ℕ} (d : TightDecomp M) {m₁ m₂ : Fin d.blocks.length} {j : ℕ}
    (h1 : (d.blocks[m₁.1]'m₁.isLt).1 ≤ j ∧ j < (d.blocks[m₁.1]'m₁.isLt).2)
    (h2 : (d.blocks[m₂.1]'m₂.isLt).1 ≤ j ∧ j < (d.blocks[m₂.1]'m₂.isLt).2) : m₁ = m₂ := by
  by_contra hne
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
  · have := (List.pairwise_iff_getElem.mp d.ordered) m₁.1 m₂.1 m₁.isLt m₂.isLt hlt; omega
  · have := (List.pairwise_iff_getElem.mp d.ordered) m₂.1 m₁.1 m₂.isLt m₁.isLt hlt; omega

private lemma comp_disjoint_block {M : ℕ} (d : TightDecomp M) {k : Fin (d.blocks.length + 1)}
    {m : Fin d.blocks.length} {j : ℕ}
    (hc : d.compStart k.1 ≤ j ∧ j < d.compEnd k.1)
    (hb : (d.blocks[m.1]'m.isLt).1 ≤ j ∧ j < (d.blocks[m.1]'m.isLt).2) : False :=
  Set.disjoint_left.mp (TightDecomp.disjoint_compUnion_blockUnion d)
    ((TightDecomp.mem_compUnion d).mpr ⟨k.1, Nat.le_of_lt_succ k.isLt, hc.1, hc.2⟩)
    ((TightDecomp.mem_blockUnion d).mpr ⟨d.blocks[m.1]'m.isLt, List.getElem_mem m.isLt, hb.1, hb.2⟩)

private lemma rowSupport_inter_comp_iff {ν : List ℕ} (hrep : IsRepresentable inner outer ν)
    (T : RPP12Fiber inner outer ν) (k : Fin ((tightDecomp inner outer ν).blocks.length + 1))
    {j : ℕ} (hjM : j < outer.rowLen 0) (hmix : T.1.toTwelveTable.colType j = .mixed) :
    ((tightDecomp inner outer ν).compStart k.1 < (tightDecomp inner outer ν).compEnd k.1 ∧
        inner.rowLen (T.1.toTwelveTable.sep j - 1) < (tightDecomp inner outer ν).compEnd k.1 ∧
        (tightDecomp inner outer ν).compStart k.1 < outer.rowLen (T.1.toTwelveTable.sep j)) ↔
      (tightDecomp inner outer ν).compStart k.1 ≤ j ∧
        j < (tightDecomp inner outer ν).compEnd k.1 := by
  let d := tightDecomp inner outer ν
  change (d.compStart k.1 < d.compEnd k.1 ∧
      inner.rowLen (T.1.toTwelveTable.sep j - 1) < d.compEnd k.1 ∧
      d.compStart k.1 < outer.rowLen (T.1.toTwelveTable.sep j)) ↔
    d.compStart k.1 ≤ j ∧ j < d.compEnd k.1
  have hpos := T.1.toTwelveTable.zero_lt_sep hmix
  have hmem_rs : j ∈ rowSupport inner outer (T.1.toTwelveTable.sep j - 1) := by
    rw [mem_rowSupport]
    exact ⟨T.1.toTwelveTable.pred_sep_mem_sdiff hmix,
      by rw [Nat.sub_add_cancel hpos]; exact T.1.toTwelveTable.sep_mem_sdiff hmix⟩
  rw [rowSupport_def, Finset.mem_Ico, Nat.sub_add_cancel hpos] at hmem_rs
  constructor
  · rintro ⟨hk_lt, hlt_end, hlt_start⟩
    rcases exists_comp_or_block d hjM with ⟨k', hk'1, hk'2⟩ | ⟨m, hm1, hm2⟩
    · by_cases hkk' : k = k'
      · subst hkk'; exact ⟨hk'1, hk'2⟩
      · exfalso
        have hsep_blk : ∀ {u v : Fin (d.blocks.length + 1)}, u.1 < v.1 →
            ∀ x ∈ Set.Ico (d.compStart u.1) (d.compEnd u.1),
            ∀ y ∈ Set.Ico (d.compStart v.1) (d.compEnd v.1),
            ∃ m : Fin d.blocks.length, x < (d.blocks[m.1]'m.isLt).1 ∧
              (d.blocks[m.1]'m.isLt).2 ≤ y := by
          intro u v huv x hx y hy
          have hu_lt : u.1 < d.blocks.length := by omega
          refine ⟨⟨u.1, hu_lt⟩, ?_, ?_⟩
          · have heu := TightDecomp.compEnd_of_lt d hu_lt
            exact lt_of_lt_of_le hx.2 (by rw [heu])
          · have hsu := TightDecomp.compStart_succ d hu_lt
            rcases eq_or_lt_of_le (Nat.succ_le_of_lt huv) with hv_eq | hv_lt
            · have hst : d.compStart v.1 = (d.blocks[u.1]'hu_lt).2 := by rw [← hv_eq, hsu]
              exact hst ▸ hy.1
            · have h1 := compEnd_lt_compStart_of_lt' d (k₁ := u.1 + 1) (k₂ := v.1) (by omega)
                (Nat.le_of_lt_succ v.isLt)
              have h2 := d.compStart_le_compEnd (k := u.1 + 1) (by omega)
              rw [hsu] at h2
              exact le_trans (le_trans h2 h1.le) hy.1
        have hcontra_block : ∀ m : Fin d.blocks.length,
            inner.rowLen (T.1.toTwelveTable.sep j - 1) < (d.blocks[m.1]'m.isLt).1 →
            (d.blocks[m.1]'m.isLt).2 < outer.rowLen (T.1.toTwelveTable.sep j) → False := by
          intro m hL hR
          have hp := List.getElem_mem m.isLt
          have hne := d.nonempty_block _ hp
          have ht := tightDecomp_blocks_tight hrep _ hp
          have h0lt : 0 < (subInterval inner outer ν
              (d.blocks[m.1]'m.isLt).1 (d.blocks[m.1]'m.isLt).2).length := by
            omega
          obtain ⟨_, _, hlo, hhi⟩ := mem_subInterval_iff.mp (List.getElem_mem h0lt)
          set s₀ := (subInterval inner outer ν
            (d.blocks[m.1]'m.isLt).1 (d.blocks[m.1]'m.isLt).2)[0]'h0lt
          set s := T.1.toTwelveTable.sep j - 1
          have hanti1 := rowSupport_endpoints_anti inner outer (i₁ := s₀) (i₂ := s)
          have hanti2 := rowSupport_endpoints_anti inner outer (i₁ := s) (i₂ := s₀)
          have hadd : s + 1 = T.1.toTwelveTable.sep j := Nat.sub_add_cancel hpos
          rcases le_total s s₀ with hle | hle
          · have := (hanti1 hle).1; omega
          · have := (hanti2 hle).2; rw [hadd] at this; omega
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hkk') with hlt | hlt
        · have hpt_lt : max (d.compStart k.1) (inner.rowLen (T.1.toTwelveTable.sep j - 1)) <
              d.compEnd k.1 := max_lt hk_lt hlt_end
          obtain ⟨m, hmL, hmR⟩ := hsep_blk hlt
            (max (d.compStart k.1) (inner.rowLen (T.1.toTwelveTable.sep j - 1)))
            ⟨le_max_left _ _, hpt_lt⟩ j ⟨hk'1, hk'2⟩
          exact hcontra_block m (lt_of_le_of_lt (le_max_right _ _) hmL)
            (lt_of_le_of_lt hmR hmem_rs.2)
        · have hpt_ge : d.compStart k.1 <
              min (d.compEnd k.1) (outer.rowLen (T.1.toTwelveTable.sep j)) := lt_min hk_lt hlt_start
          obtain ⟨m, hmL, hmR⟩ := hsep_blk hlt j ⟨hk'1, hk'2⟩
            (min (d.compEnd k.1) (outer.rowLen (T.1.toTwelveTable.sep j)) - 1)
            ⟨by omega, by omega⟩
          exact hcontra_block m (lt_of_le_of_lt hmem_rs.1 hmL) (by omega)
    · exfalso
      have hp := List.getElem_mem m.isLt
      have hne := d.nonempty_block _ hp
      have ht := tightDecomp_blocks_tight hrep _ hp
      have hsep := (colType_and_sep_of_tight T hne ht hm1 hm2).2
      have hsub_mem := List.getElem_mem (show j - (d.blocks[m.1]'m.isLt).1 <
        (subInterval inner outer ν (d.blocks[m.1]'m.isLt).1 (d.blocks[m.1]'m.isLt).2).length by
          omega)
      obtain ⟨_, _, hlo, hhi⟩ := mem_subInterval_iff.mp hsub_mem
      rw [← hsep] at hlo hhi
      rw [Nat.sub_add_cancel hpos] at hhi
      have hdisj := Set.disjoint_left.mp (TightDecomp.disjoint_compUnion_blockUnion d)
      rcases lt_or_ge (d.compStart k.1) (d.blocks[m.1]'m.isLt).1 with hL | hL
      · have : (d.blocks[m.1]'m.isLt).1 < d.compEnd k.1 := lt_of_le_of_lt hlo hlt_end
        exact hdisj ((TightDecomp.mem_compUnion d).mpr ⟨k.1, Nat.le_of_lt_succ k.isLt,
          le_of_lt hL, this⟩) ((TightDecomp.mem_blockUnion d).mpr ⟨_, hp, le_rfl, hne⟩)
      · have : d.compStart k.1 < (d.blocks[m.1]'m.isLt).2 := lt_of_lt_of_le hlt_start hhi
        exact hdisj ((TightDecomp.mem_compUnion d).mpr ⟨k.1, Nat.le_of_lt_succ k.isLt,
          le_rfl, hk_lt⟩) ((TightDecomp.mem_blockUnion d).mpr ⟨_, hp, hL, this⟩)
  · rintro ⟨h1, h2⟩
    exact ⟨lt_of_le_of_lt h1 h2, lt_of_le_of_lt hmem_rs.1 h2, lt_of_le_of_lt h1 hmem_rs.2⟩

/-- Restricting `T ∈ RPP12Fiber inner outer ν` (`ν` representable) to the `k`-th irreducible
component `[compStart k, compEnd k)` yields `nrList = intersectInterval inner outer ν (compStart k)
(compEnd k)`. -/
theorem nrList_restrictCols_component {ν : List ℕ} (hrep : IsRepresentable inner outer ν)
    (T : RPP12Fiber inner outer ν) (k : Fin ((tightDecomp inner outer ν).blocks.length + 1)) :
    (T.1.restrictCols ((tightDecomp inner outer ν).compStart k.1)
      ((tightDecomp inner outer ν).compEnd k.1)).nrList =
      intersectInterval inner outer ν ((tightDecomp inner outer ν).compStart k.1)
        ((tightDecomp inner outer ν).compEnd k.1) := by
  let d := tightDecomp inner outer ν
  change (T.1.restrictCols (d.compStart k.1) (d.compEnd k.1)).nrList =
    intersectInterval inner outer ν (d.compStart k.1) (d.compEnd k.1)
  have hle_end := d.compEnd_le_bound (Nat.le_of_lt_succ k.isLt)
  have hle_se := d.compStart_le_compEnd (Nat.le_of_lt_succ k.isLt)
  rw [BoundedSkewRPP.nrList_restrictCols _ hle_end, intersectInterval_def]
  by_cases hlt : d.compStart k.1 < d.compEnd k.1
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt h]
    have hTnr : (ν.filter fun i ↦
          decide (inner.rowLen i < d.compEnd k.1 ∧ d.compStart k.1 < outer.rowLen (i + 1))) =
        (T.1.nrList.filter fun i ↦
          decide (inner.rowLen i < d.compEnd k.1 ∧ d.compStart k.1 < outer.rowLen (i + 1))) := by
      rw [T.2]
    rw [hTnr]
    rw [BoundedSkewRPP.nrList_eq_map_filter, List.filter_map]
    have hfilt : ((List.range (outer.rowLen 0)).filter
        fun j ↦ decide (T.1.toTwelveTable.colType j = .mixed)).filter
          ((fun i ↦ decide (inner.rowLen i < d.compEnd k.1 ∧
            d.compStart k.1 < outer.rowLen (i + 1))) ∘
            fun j ↦ T.1.toTwelveTable.sep j - 1) =
        ((List.range (outer.rowLen 0)).filter
          fun j ↦ decide (T.1.toTwelveTable.colType j = .mixed)).filter
            fun j ↦ decide (d.compStart k.1 ≤ j ∧ j < d.compEnd k.1) := by
      refine List.filter_congr fun j hj ↦ ?_
      rw [List.mem_filter, List.mem_range] at hj
      have hmix : T.1.toTwelveTable.colType j = .mixed := decide_eq_true_eq.mp hj.2
      have hpos := T.1.toTwelveTable.zero_lt_sep hmix
      simp only [Function.comp_apply, Nat.sub_add_cancel hpos, decide_eq_decide]
      have hiff := rowSupport_inter_comp_iff hrep T k hj.1 hmix
      exact ⟨fun h ↦ hiff.mp ⟨hlt, h⟩, fun h ↦ (hiff.mpr h).2⟩
    rw [hfilt]
    congr 1
    have hr : (List.range (outer.rowLen 0)).filter
        (fun j ↦ decide (d.compStart k.1 ≤ j ∧ j < d.compEnd k.1)) =
        List.range' (d.compStart k.1) (d.compEnd k.1 - d.compStart k.1) := by
      have hsplit : outer.rowLen 0 =
          d.compStart k.1 + (d.compEnd k.1 - d.compStart k.1) +
            (outer.rowLen 0 - d.compEnd k.1) := by omega
      have hrange : List.range (outer.rowLen 0) =
          List.range (d.compStart k.1 + (d.compEnd k.1 - d.compStart k.1) +
            (outer.rowLen 0 - d.compEnd k.1)) := congrArg List.range hsplit
      rw [hrange, List.range_add, List.range_add, List.filter_append, List.filter_append]
      have h1 : (List.range (d.compStart k.1)).filter
          (fun j ↦ decide (d.compStart k.1 ≤ j ∧ j < d.compEnd k.1)) = [] :=
        List.filter_eq_nil_iff.mpr fun j hj ↦ by rw [List.mem_range] at hj; simp; omega
      have h3 : ((List.range (outer.rowLen 0 - d.compEnd k.1)).map
          (d.compStart k.1 + (d.compEnd k.1 - d.compStart k.1) + ·)).filter
          (fun j ↦ decide (d.compStart k.1 ≤ j ∧ j < d.compEnd k.1)) = [] :=
        List.filter_eq_nil_iff.mpr fun j hj ↦ by
          rw [List.mem_map] at hj; obtain ⟨_, _, rfl⟩ := hj; simp; omega
      have h2 : ((List.range (d.compEnd k.1 - d.compStart k.1)).map (d.compStart k.1 + ·)).filter
          (fun j ↦ decide (d.compStart k.1 ≤ j ∧ j < d.compEnd k.1)) =
          List.range' (d.compStart k.1) (d.compEnd k.1 - d.compStart k.1) := by
        rw [List.filter_eq_self.mpr fun j hj ↦ ?_, ← List.range'_eq_map_range]
        rw [List.mem_map] at hj; obtain ⟨t, ht, rfl⟩ := hj
        rw [List.mem_range] at ht; simp; omega
      rw [h1, h2, h3, List.nil_append, List.append_nil]
    rw [← hr, List.filter_filter, List.filter_filter]
    congr 1; funext x; exact Bool.and_comm _ _
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hlt,
      show d.compEnd k.1 - d.compStart k.1 = 0 by omega]
    simp

private noncomputable def glueCompEntry {ν : List ℕ} (d : TightDecomp (outer.rowLen 0))
    (f : ∀ k : Fin (d.blocks.length + 1),
      RPP12Fiber (restrictCols inner outer (d.compStart k.1) (d.compEnd k.1)).1
        (restrictCols inner outer (d.compStart k.1) (d.compEnd k.1)).2
        (intersectInterval inner outer ν (d.compStart k.1) (d.compEnd k.1)))
    (i j : ℕ) : ℕ := by
  classical
  exact if (i, j) ∈ outer.cells \ inner.cells then
    if hc : ∃ k : Fin (d.blocks.length + 1), d.compStart k.1 ≤ j ∧ j < d.compEnd k.1 then
      (f hc.choose).1.1 i (j - d.compStart hc.choose.1)
    else if hb : ∃ m : Fin d.blocks.length,
        (d.blocks[m.1]'m.isLt).1 ≤ j ∧ j < (d.blocks[m.1]'m.isLt).2 then
      if (subInterval inner outer ν (d.blocks[hb.choose.1]'hb.choose.isLt).1
            (d.blocks[hb.choose.1]'hb.choose.isLt).2).getD
          (j - (d.blocks[hb.choose.1]'hb.choose.isLt).1) 0 + 1 ≤ i then 1 else 0
    else 0
  else 0

private lemma glueCompEntry_of_notMem {ν : List ℕ} (d : TightDecomp (outer.rowLen 0))
    (f : ∀ k : Fin (d.blocks.length + 1),
      RPP12Fiber (restrictCols inner outer (d.compStart k.1) (d.compEnd k.1)).1
        (restrictCols inner outer (d.compStart k.1) (d.compEnd k.1)).2
        (intersectInterval inner outer ν (d.compStart k.1) (d.compEnd k.1)))
    {i j : ℕ} (hnot : (i, j) ∉ outer.cells \ inner.cells) : glueCompEntry d f i j = 0 := by
  classical
  simp only [glueCompEntry, hnot, ↓reduceIte]

private lemma glueCompEntry_of_comp {ν : List ℕ} (d : TightDecomp (outer.rowLen 0))
    (f : ∀ k : Fin (d.blocks.length + 1),
      RPP12Fiber (restrictCols inner outer (d.compStart k.1) (d.compEnd k.1)).1
        (restrictCols inner outer (d.compStart k.1) (d.compEnd k.1)).2
        (intersectInterval inner outer ν (d.compStart k.1) (d.compEnd k.1)))
    {i j : ℕ} (hc : (i, j) ∈ outer.cells \ inner.cells)
    (k : Fin (d.blocks.length + 1)) (h1 : d.compStart k.1 ≤ j) (h2 : j < d.compEnd k.1) :
    glueCompEntry d f i j = (f k).1.1 i (j - d.compStart k.1) := by
  classical
  have hex : ∃ k' : Fin (d.blocks.length + 1), d.compStart k'.1 ≤ j ∧ j < d.compEnd k'.1 :=
    ⟨k, h1, h2⟩
  simp only [glueCompEntry, hc, ↓reduceIte, hex, ↓reduceDIte]
  have heq : hex.choose = k := comp_unique d hex.choose_spec ⟨h1, h2⟩
  subst heq; rfl

private lemma glueCompEntry_of_block {ν : List ℕ} (d : TightDecomp (outer.rowLen 0))
    (f : ∀ k : Fin (d.blocks.length + 1),
      RPP12Fiber (restrictCols inner outer (d.compStart k.1) (d.compEnd k.1)).1
        (restrictCols inner outer (d.compStart k.1) (d.compEnd k.1)).2
        (intersectInterval inner outer ν (d.compStart k.1) (d.compEnd k.1)))
    {i j : ℕ} (hc : (i, j) ∈ outer.cells \ inner.cells)
    (m : Fin d.blocks.length) (h1 : (d.blocks[m.1]'m.isLt).1 ≤ j)
    (h2 : j < (d.blocks[m.1]'m.isLt).2) :
    glueCompEntry d f i j =
      if (subInterval inner outer ν (d.blocks[m.1]'m.isLt).1 (d.blocks[m.1]'m.isLt).2).getD
          (j - (d.blocks[m.1]'m.isLt).1) 0 + 1 ≤ i then 1 else 0 := by
  classical
  have hnc : ¬ ∃ k : Fin (d.blocks.length + 1), d.compStart k.1 ≤ j ∧ j < d.compEnd k.1 := by
    rintro ⟨k, hk1, hk2⟩; exact comp_disjoint_block d ⟨hk1, hk2⟩ ⟨h1, h2⟩
  have hex : ∃ m' : Fin d.blocks.length,
      (d.blocks[m'.1]'m'.isLt).1 ≤ j ∧ j < (d.blocks[m'.1]'m'.isLt).2 := ⟨m, h1, h2⟩
  simp only [glueCompEntry, hc, ↓reduceIte, hnc, hex, ↓reduceDIte]
  have heq : hex.choose = m := block_unique d hex.choose_spec ⟨h1, h2⟩
  subst heq; rfl

private lemma list_range_eq_alternating {M : ℕ} (d : TightDecomp M) :
    List.range M =
      (List.finRange d.blocks.length).flatMap (fun m ↦
        List.range' (d.compStart m.1) (d.compEnd m.1 - d.compStart m.1) ++
          List.range' (d.blocks[m.1]'m.isLt).1
            ((d.blocks[m.1]'m.isLt).2 - (d.blocks[m.1]'m.isLt).1)) ++
      List.range' (d.compStart d.blocks.length) (M - d.compStart d.blocks.length) := by
  have haux : ∀ n (hn : n ≤ d.blocks.length),
      ((List.finRange d.blocks.length).take n).flatMap (fun m ↦
        List.range' (d.compStart m.1) (d.compEnd m.1 - d.compStart m.1) ++
          List.range' (d.blocks[m.1]'m.isLt).1
            ((d.blocks[m.1]'m.isLt).2 - (d.blocks[m.1]'m.isLt).1)) =
        List.range (d.compStart n) := by
    intro n
    induction n with
    | zero => intro _; simp [TightDecomp.compStart_zero]
    | succ n ih =>
      intro hn
      have hlt : n < d.blocks.length := Nat.lt_of_succ_le hn
      have htake : (List.finRange d.blocks.length).take (n + 1) =
          (List.finRange d.blocks.length).take n ++ [⟨n, hlt⟩] := by
        rw [List.take_succ_eq_append_getElem (by rw [List.length_finRange]; exact hlt)]
        simp
      rw [htake, List.flatMap_append, List.flatMap_singleton, ih (Nat.le_of_lt hlt),
        TightDecomp.compEnd_of_lt d hlt, TightDecomp.compStart_succ d hlt]
      have hle1 := d.compStart_le_compEnd (k := n) (Nat.le_of_lt hlt)
      rw [TightDecomp.compEnd_of_lt d hlt] at hle1
      have hlt2 := d.nonempty_block _ (List.getElem_mem hlt)
      rw [← List.append_assoc, List.range_eq_range',
        show List.range' 0 (d.compStart n) ++
            List.range' (d.compStart n) ((d.blocks[n]'hlt).1 - d.compStart n) =
          List.range' 0 (d.blocks[n]'hlt).1 by
          have := List.range'_append (s := 0) (m := d.compStart n)
            (n := (d.blocks[n]'hlt).1 - d.compStart n) (step := 1)
          simpa only [Nat.zero_add, Nat.one_mul, Nat.add_sub_cancel' hle1] using this,
        show List.range' 0 (d.blocks[n]'hlt).1 ++
            List.range' (d.blocks[n]'hlt).1 ((d.blocks[n]'hlt).2 - (d.blocks[n]'hlt).1) =
          List.range' 0 (d.blocks[n]'hlt).2 by
          have := List.range'_append (s := 0) (m := (d.blocks[n]'hlt).1)
            (n := (d.blocks[n]'hlt).2 - (d.blocks[n]'hlt).1) (step := 1)
          simpa only [Nat.zero_add, Nat.one_mul, Nat.add_sub_cancel' hlt2.le] using this,
        ← List.range_eq_range']
  have hfull := haux d.blocks.length le_rfl
  rw [List.take_of_length_le (by rw [List.length_finRange])] at hfull
  rw [hfull, List.range_eq_range', List.range_eq_range']
  have hle := d.compStart_le_compEnd (k := d.blocks.length) le_rfl
  rw [TightDecomp.compEnd_length] at hle
  have := (List.range'_append (s := 0) (m := d.compStart d.blocks.length)
    (n := M - d.compStart d.blocks.length) (step := 1)).symm
  simpa only [Nat.zero_add, Nat.one_mul, Nat.add_sub_cancel' hle] using this

private noncomputable def glueComponents {ν : List ℕ} (hle : inner ≤ outer)
    (hrep : IsRepresentable inner outer ν)
    (f : ∀ k : Fin ((tightDecomp inner outer ν).blocks.length + 1),
      RPP12Fiber
        (restrictCols inner outer ((tightDecomp inner outer ν).compStart k.1)
          ((tightDecomp inner outer ν).compEnd k.1)).1
        (restrictCols inner outer ((tightDecomp inner outer ν).compStart k.1)
          ((tightDecomp inner outer ν).compEnd k.1)).2
        (intersectInterval inner outer ν ((tightDecomp inner outer ν).compStart k.1)
          ((tightDecomp inner outer ν).compEnd k.1))) :
    RPP12Fiber inner outer ν := by
  let d := tightDecomp inner outer ν
  have hbd : ∀ {i j}, (i, j) ∈ outer.cells \ inner.cells → j < outer.rowLen 0 := fun {i _} hc ↦
    (mem_sdiff_iff_rowLen.mp hc).2.trans_le (outer.rowLen_anti 0 i (Nat.zero_le _))
  have hlt2 : ∀ {i j}, (i, j) ∈ outer.cells \ inner.cells → glueCompEntry d f i j < 2 := by
    intro i j hc
    rcases exists_comp_or_block d (hbd hc) with ⟨k, h1, h2⟩ | ⟨m, h1, h2⟩
    · rw [glueCompEntry_of_comp d f hc k h1 h2]
      exact (f k).1.entry_lt (mem_restrictCols_sdiff_iff.mpr
        ⟨by dsimp only [d] at h1 h2 ⊢; omega,
         by dsimp only [d] at h1 ⊢; rwa [Nat.add_sub_cancel' h1]⟩)
    · rw [glueCompEntry_of_block d f hc m h1 h2]; split_ifs <;> omega
  have hadj : ∀ {i j}, (i, j) ∈ outer.cells \ inner.cells →
      (i, j + 1) ∈ outer.cells \ inner.cells →
      glueCompEntry d f i j ≤ glueCompEntry d f i (j + 1) := by
    intro i j hc1 hc2
    rcases exists_comp_or_block d (hbd hc1) with ⟨k1, hk1a, hk1b⟩ | ⟨m1, hm1a, hm1b⟩
    · rcases exists_comp_or_block d (hbd hc2) with ⟨k2, hk2a, hk2b⟩ | ⟨m2, hm2a, hm2b⟩
      · have heq : k1 = k2 := by
          by_contra hne
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
          · have := compEnd_lt_compStart_of_lt' d hlt (Nat.le_of_lt_succ k2.isLt); omega
          · have := compEnd_lt_compStart_of_lt' d hlt (Nat.le_of_lt_succ k1.isLt); omega
        subst heq
        rw [glueCompEntry_of_comp d f hc1 k1 hk1a hk1b,
          glueCompEntry_of_comp d f hc2 k1 hk2a hk2b]
        have hc1' : (i, j - d.compStart k1.1) ∈
            (restrictCols inner outer (d.compStart k1.1) (d.compEnd k1.1)).2.cells \
              (restrictCols inner outer (d.compStart k1.1) (d.compEnd k1.1)).1.cells :=
          mem_restrictCols_sdiff_iff.mpr ⟨by omega, by rwa [Nat.add_sub_cancel' hk1a]⟩
        have hc2' : (i, j + 1 - d.compStart k1.1) ∈
            (restrictCols inner outer (d.compStart k1.1) (d.compEnd k1.1)).2.cells \
              (restrictCols inner outer (d.compStart k1.1) (d.compEnd k1.1)).1.cells :=
          mem_restrictCols_sdiff_iff.mpr ⟨by omega, by rwa [Nat.add_sub_cancel' hk2a]⟩
        exact (f k1).1.1.row_weak' (by omega) (Finset.mem_sdiff.mp hc1').2
          (Finset.mem_sdiff.mp hc2').1
      · rw [glueCompEntry_of_block d f hc2 m2 hm2a hm2b]
        have hlt2_l := hlt2 hc1
        split_ifs with hle_i
        · omega
        · exfalso
          have hp := List.getElem_mem m2.isLt
          have hne := d.nonempty_block _ hp
          have ht := tightDecomp_blocks_tight hrep _ hp
          have hja : j + 1 = (d.blocks[m2.1]'m2.isLt).1 := by
            by_contra hneq
            exact comp_disjoint_block d (k := k1) (m := m2) ⟨hk1a, hk1b⟩ ⟨by omega, by omega⟩
          have h0lt : 0 < (subInterval inner outer ν
              (d.blocks[m2.1]'m2.isLt).1 (d.blocks[m2.1]'m2.isLt).2).length := by omega
          rw [show j + 1 - (d.blocks[m2.1]'m2.isLt).1 = 0 by omega,
            List.getD_eq_getElem _ _ h0lt] at hle_i
          exact notMem_sdiff_left_of_tight hne ht (by omega) (x := i) (by omega)
            (by rwa [show (d.blocks[m2.1]'m2.isLt).1 - 1 = j by omega])
    · rcases exists_comp_or_block d (hbd hc2) with ⟨k2, hk2a, hk2b⟩ | ⟨m2, hm2a, hm2b⟩
      · rw [glueCompEntry_of_block d f hc1 m1 hm1a hm1b]
        split_ifs with hle_i
        · exfalso
          have hp := List.getElem_mem m1.isLt
          have hne := d.nonempty_block _ hp
          have ht := tightDecomp_blocks_tight hrep _ hp
          have hjb : j + 1 = (d.blocks[m1.1]'m1.isLt).2 := by
            by_contra hneq
            exact comp_disjoint_block d (k := k2) (m := m1) ⟨hk2a, hk2b⟩ ⟨by omega, by omega⟩
          have hlt_sub : j - (d.blocks[m1.1]'m1.isLt).1 <
              (subInterval inner outer ν
                (d.blocks[m1.1]'m1.isLt).1 (d.blocks[m1.1]'m1.isLt).2).length := by omega
          rw [List.getD_eq_getElem _ _ hlt_sub] at hle_i
          have hidx : (subInterval inner outer ν
              (d.blocks[m1.1]'m1.isLt).1 (d.blocks[m1.1]'m1.isLt).2).length - 1 =
              j - (d.blocks[m1.1]'m1.isLt).1 := by omega
          exact notMem_sdiff_right_of_tight hne ht (x := i)
            (by simpa only [hidx] using hle_i) (by rwa [← hjb])
        · exact Nat.zero_le _
      · have heq : m1 = m2 := by
          by_contra hne
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
          · have := (List.pairwise_iff_getElem.mp d.ordered) m1.1 m2.1 m1.isLt m2.isLt hlt; omega
          · have := (List.pairwise_iff_getElem.mp d.ordered) m2.1 m1.1 m2.isLt m1.isLt hlt; omega
        subst heq
        rw [glueCompEntry_of_block d f hc1 m1 hm1a hm1b,
          glueCompEntry_of_block d f hc2 m1 hm2a hm2b]
        have hp := List.getElem_mem m1.isLt
        have ht := tightDecomp_blocks_tight hrep _ hp
        have hlt1 : j - (d.blocks[m1.1]'m1.isLt).1 <
            (subInterval inner outer ν
              (d.blocks[m1.1]'m1.isLt).1 (d.blocks[m1.1]'m1.isLt).2).length := by omega
        have hlt2' : j + 1 - (d.blocks[m1.1]'m1.isLt).1 <
            (subInterval inner outer ν
              (d.blocks[m1.1]'m1.isLt).1 (d.blocks[m1.1]'m1.isLt).2).length := by omega
        rw [List.getD_eq_getElem _ _ hlt1, List.getD_eq_getElem _ _ hlt2']
        have hpw := ((isAdmissibleSep_def _ _ _).mp
          (subInterval_isAdmissibleSep ((isRepresentable_def _ _ _).mp hrep).1
            (d.blocks[m1.1]'m1.isLt).1 (d.blocks[m1.1]'m1.isLt).2)).1
        have hge := List.pairwise_iff_getElem.mp hpw (j - (d.blocks[m1.1]'m1.isLt).1)
          (j + 1 - (d.blocks[m1.1]'m1.isLt).1) hlt1 hlt2' (by omega)
        split_ifs <;> omega
  let T : BoundedSkewRPP 2 inner outer :=
    ⟨{ entry := glueCompEntry d f, le := hle
       row_weak' := fun {i j₁ j₂} hj h₁ h₂ ↦ by
         have hcell : ∀ j, j₁ ≤ j → j ≤ j₂ → (i, j) ∈ outer.cells \ inner.cells := fun j h1 h2 ↦
           Finset.mem_sdiff.mpr ⟨outer.up_left_mem le_rfl h2 h₂,
             fun hin ↦ h₁ (inner.up_left_mem le_rfl h1 hin)⟩
         induction j₂, hj using Nat.le_induction with
         | base => exact hadj (hcell j₁ le_rfl (Nat.le_succ _)) (hcell _ (Nat.le_succ _) le_rfl)
         | succ j hle_j ih =>
           exact (ih (outer.up_left_mem le_rfl (Nat.le_succ j) h₂) fun t ht1 ht2 ↦
             hcell t ht1 (ht2.trans (Nat.le_succ j))).trans
             (hadj (hcell j (le_of_lt hle_j) (Nat.le_succ j))
               (hcell (j + 1) (by omega) le_rfl))
       col_weak' := fun {i₁ i₂ j} hi h₁ h₂ ↦ by
         have hc1 : (i₁, j) ∈ outer.cells \ inner.cells :=
           Finset.mem_sdiff.mpr ⟨outer.up_left_mem hi.le le_rfl h₂, h₁⟩
         have hc2 : (i₂, j) ∈ outer.cells \ inner.cells :=
           Finset.mem_sdiff.mpr ⟨h₂, fun hin ↦ h₁ (inner.up_left_mem hi.le le_rfl hin)⟩
         rcases exists_comp_or_block d (hbd hc1) with ⟨k, hk1, hk2⟩ | ⟨m, hm1, hm2⟩
         · rw [glueCompEntry_of_comp d f hc1 k hk1 hk2,
             glueCompEntry_of_comp d f hc2 k hk1 hk2]
           have hc1' : (i₁, j - d.compStart k.1) ∈
               (restrictCols inner outer (d.compStart k.1) (d.compEnd k.1)).2.cells \
                 (restrictCols inner outer (d.compStart k.1) (d.compEnd k.1)).1.cells :=
             mem_restrictCols_sdiff_iff.mpr ⟨by omega, by rwa [Nat.add_sub_cancel' hk1]⟩
           have hc2' : (i₂, j - d.compStart k.1) ∈
               (restrictCols inner outer (d.compStart k.1) (d.compEnd k.1)).2.cells \
                 (restrictCols inner outer (d.compStart k.1) (d.compEnd k.1)).1.cells :=
             mem_restrictCols_sdiff_iff.mpr ⟨by omega, by rwa [Nat.add_sub_cancel' hk1]⟩
           exact (f k).1.1.col_weak' hi (Finset.mem_sdiff.mp hc1').2
             (Finset.mem_sdiff.mp hc2').1
         · rw [glueCompEntry_of_block d f hc1 m hm1 hm2,
             glueCompEntry_of_block d f hc2 m hm1 hm2]
           split_ifs <;> omega
       zeros_inner' := fun {i j} hin ↦
         glueCompEntry_of_notMem d f fun h ↦ (Finset.mem_sdiff.mp h).2 hin
       zeros' := fun {i j} ho ↦
         glueCompEntry_of_notMem d f fun h ↦ ho (Finset.mem_sdiff.mp h).1 },
     fun _ _ hc ↦ hlt2 hc⟩
  have hcomp_res : ∀ k : Fin (d.blocks.length + 1),
      T.restrictCols (d.compStart k.1) (d.compEnd k.1) = (f k).1 := fun k ↦ by
    refine BoundedSkewRPP.ext fun i j' hj' ↦ ?_
    obtain ⟨hjb, hc'⟩ := mem_restrictCols_sdiff_iff.mp hj'
    rw [BoundedSkewRPP.restrictCols_apply, ite_eq_left_iff.mpr fun h ↦ absurd hjb h]
    change glueCompEntry d f i (d.compStart k.1 + j') = (f k).1.1 i j'
    rw [glueCompEntry_of_comp d f hc' k (Nat.le_add_right _ _) hjb, Nat.add_sub_cancel_left]
  have hblk_nr : ∀ m : Fin d.blocks.length,
      (T.restrictCols (d.blocks[m.1]'m.isLt).1 (d.blocks[m.1]'m.isLt).2).nrList =
        subInterval inner outer ν (d.blocks[m.1]'m.isLt).1 (d.blocks[m.1]'m.isLt).2 := fun m ↦ by
    have hp := List.getElem_mem m.isLt
    have hne := d.nonempty_block _ hp
    have ht := tightDecomp_blocks_tight hrep _ hp
    have hle_b := d.le_bound _ hp
    have hcol : ∀ j (h1 : (d.blocks[m.1]'m.isLt).1 ≤ j) (h2 : j < (d.blocks[m.1]'m.isLt).2),
        T.toTwelveTable.colType j = .mixed ∧
          T.toTwelveTable.sep j - 1 =
            (subInterval inner outer ν (d.blocks[m.1]'m.isLt).1
              (d.blocks[m.1]'m.isLt).2)[j - (d.blocks[m.1]'m.isLt).1]'(by omega) := by
      intro j h1 h2
      have hidx : j - (d.blocks[m.1]'m.isLt).1 <
          (subInterval inner outer ν (d.blocks[m.1]'m.isLt).1
            (d.blocks[m.1]'m.isLt).2).length := by omega
      have hsup := mem_rowSupport_of_tight hrep ht (t := j - (d.blocks[m.1]'m.isLt).1) hidx
      rw [Nat.add_sub_cancel' h1] at hsup
      obtain ⟨h0, h1'⟩ := mem_rowSupport.mp hsup
      set s := (subInterval inner outer ν (d.blocks[m.1]'m.isLt).1
        (d.blocks[m.1]'m.isLt).2)[j - (d.blocks[m.1]'m.isLt).1]'hidx
      have hv0 : T.toTwelveTable s j = 0 := by
        rw [BoundedSkewRPP.toTwelveTable_apply]
        change glueCompEntry d f s j = 0
        rw [glueCompEntry_of_block d f h0 m h1 h2, List.getD_eq_getElem _ _ hidx]
        exact ite_eq_right_iff.mpr fun _ ↦ by omega
      have hv1 : T.toTwelveTable (s + 1) j = 1 := by
        rw [BoundedSkewRPP.toTwelveTable_apply]
        change glueCompEntry d f (s + 1) j = 1
        rw [glueCompEntry_of_block d f h1' m h1 h2, List.getD_eq_getElem _ _ hidx,
          ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h]
      have hmix : T.toTwelveTable.colType j = .mixed :=
        (T.toTwelveTable.colType_eq_mixed_iff j).mpr ⟨⟨s, h0, hv0⟩, ⟨s + 1, h1', hv1⟩⟩
      have := (T.toTwelveTable.apply_eq_zero_iff_lt_sep hmix h0).mp hv0
      have := (T.toTwelveTable.apply_eq_one_iff_sep_le hmix h1').mp hv1
      exact ⟨hmix, by omega⟩
    rw [T.nrList_restrictCols hle_b, List.filter_eq_self.mpr fun j hj ↦ by
      simp only [List.mem_range', Nat.one_mul] at hj
      exact decide_eq_true (hcol j (by omega) (by omega)).1]
    refine List.ext_getElem (by rw [List.length_map, List.length_range', ht]) fun idx _ _ ↦ ?_
    rw [List.getElem_map, List.getElem_range']
    simpa using (hcol ((d.blocks[m.1]'m.isLt).1 + idx) (Nat.le_add_right _ _) (by omega)).2
  have hnr : T.nrList = ν := by
    rw [BoundedSkewRPP.nrList_eq_map_filter, list_range_eq_alternating d, List.filter_append,
      List.map_append, List.filter_flatMap, List.map_flatMap, tightDecomp_concat_eq hrep,
      decompConcat_def]
    congr 1
    · refine List.flatMap_congr fun m _ ↦ ?_
      rw [List.filter_append, List.map_append,
        ← T.nrList_restrictCols (d.compEnd_le_bound (Nat.le_of_lt m.isLt)),
        ← T.nrList_restrictCols (d.le_bound _ (List.getElem_mem m.isLt)),
        hcomp_res ⟨m.1, Nat.lt_succ_of_lt m.isLt⟩, (f ⟨m.1, Nat.lt_succ_of_lt m.isLt⟩).2,
        hblk_nr m, TightDecomp.compEnd_of_lt d m.isLt, TightDecomp.compStart_succ d m.isLt]
    · have htail := T.nrList_restrictCols (a := d.compStart d.blocks.length)
        (b := d.compEnd d.blocks.length) (by rw [TightDecomp.compEnd_length])
      have hres_last := hcomp_res ⟨d.blocks.length, Nat.lt_succ_self _⟩
      have hnr_last := (f ⟨d.blocks.length, Nat.lt_succ_self _⟩).2
      have htail' : ((List.range' (d.compStart d.blocks.length)
            (outer.rowLen 0 - d.compStart d.blocks.length)).filter
          fun k ↦ decide (T.toTwelveTable.colType k = .mixed)).map
          (fun k ↦ T.toTwelveTable.sep k - 1) =
          (T.restrictCols (d.compStart d.blocks.length) (d.compEnd d.blocks.length)).nrList := by
        simpa only [TightDecomp.compEnd_length] using htail.symm
      rw [htail', hres_last, hnr_last]
  exact ⟨T, hnr⟩

private lemma glueComponents_apply {ν : List ℕ} (hle : inner ≤ outer)
    (hrep : IsRepresentable inner outer ν)
    (f : ∀ k : Fin ((tightDecomp inner outer ν).blocks.length + 1),
      RPP12Fiber
        (restrictCols inner outer ((tightDecomp inner outer ν).compStart k.1)
          ((tightDecomp inner outer ν).compEnd k.1)).1
        (restrictCols inner outer ((tightDecomp inner outer ν).compStart k.1)
          ((tightDecomp inner outer ν).compEnd k.1)).2
        (intersectInterval inner outer ν ((tightDecomp inner outer ν).compStart k.1)
          ((tightDecomp inner outer ν).compEnd k.1))) (i j : ℕ) :
    (glueComponents hle hrep f).1.1 i j = glueCompEntry (tightDecomp inner outer ν) f i j := (rfl)

/-- The canonical bijection between a representable 12-rpp fiber `RPP12Fiber inner outer ν` and the
product of the irreducible component fibers (Corollary 7.7). -/
noncomputable def rpp12FiberEquivComponents {ν : List ℕ} (hle : inner ≤ outer)
    (hrep : IsRepresentable inner outer ν) :
    RPP12Fiber inner outer ν ≃
      ∀ k : Fin ((tightDecomp inner outer ν).blocks.length + 1),
        RPP12Fiber
          (restrictCols inner outer ((tightDecomp inner outer ν).compStart k.1)
            ((tightDecomp inner outer ν).compEnd k.1)).1
          (restrictCols inner outer ((tightDecomp inner outer ν).compStart k.1)
            ((tightDecomp inner outer ν).compEnd k.1)).2
          (intersectInterval inner outer ν ((tightDecomp inner outer ν).compStart k.1)
            ((tightDecomp inner outer ν).compEnd k.1)) where
  toFun T k := ⟨T.1.restrictCols _ _, nrList_restrictCols_component hrep T k⟩
  invFun f := glueComponents hle hrep f
  left_inv T := RPP12Fiber.ext fun i j hc ↦ by
    let d := tightDecomp inner outer ν
    have hjM : j < outer.rowLen 0 :=
      (mem_sdiff_iff_rowLen.mp hc).2.trans_le (outer.rowLen_anti 0 i (Nat.zero_le _))
    rw [glueComponents_apply]
    rcases exists_comp_or_block d hjM with ⟨k, h1, h2⟩ | ⟨m, h1, h2⟩
    · rw [glueCompEntry_of_comp d _ hc k h1 h2]
      dsimp only [d] at h1 h2 ⊢
      rw [BoundedSkewRPP.restrictCols_apply, ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h,
        Nat.add_sub_cancel' h1]
    · rw [glueCompEntry_of_block d _ hc m h1 h2]
      have hp := List.getElem_mem m.isLt
      have hne := d.nonempty_block _ hp
      have ht := tightDecomp_blocks_tight hrep _ hp
      rw [entry_eq_of_tight T hne ht hc h1 h2, List.getD_eq_getElem _ _ (by omega)]
  right_inv f := funext fun k ↦ RPP12Fiber.ext fun i j' hj' ↦ by
    let d := tightDecomp inner outer ν
    obtain ⟨hjb, hc'⟩ := mem_restrictCols_sdiff_iff.mp hj'
    dsimp only
    rw [BoundedSkewRPP.restrictCols_apply, ite_eq_left_iff.mpr fun h ↦ absurd hjb h,
      glueComponents_apply, glueCompEntry_of_comp d f hc' k (Nat.le_add_right _ _) hjb,
      Nat.add_sub_cancel_left]

@[simp]
theorem rpp12FiberEquivComponents_apply {ν : List ℕ} (hle : inner ≤ outer)
    (hrep : IsRepresentable inner outer ν) (T : RPP12Fiber inner outer ν)
    (k : Fin ((tightDecomp inner outer ν).blocks.length + 1)) :
    (rpp12FiberEquivComponents hle hrep T k).1 =
      T.1.restrictCols ((tightDecomp inner outer ν).compStart k.1)
        ((tightDecomp inner outer ν).compEnd k.1) := (rfl)

/-- Splitting the count of `0`-pure columns of `T ∈ RPP12Fiber inner outer ν` across the irreducible
components (tight blocks contain only mixed columns). -/
theorem card_pureZeroCols_eq_sum_components {ν : List ℕ} (hrep : IsRepresentable inner outer ν)
    (T : RPP12Fiber inner outer ν) :
    T.1.pureZeroCols.card =
      ∑ k : Fin ((tightDecomp inner outer ν).blocks.length + 1),
        (T.1.restrictCols ((tightDecomp inner outer ν).compStart k.1)
          ((tightDecomp inner outer ν).compEnd k.1)).pureZeroCols.card := by
  let d := tightDecomp inner outer ν
  change T.1.pureZeroCols.card = ∑ k : Fin (d.blocks.length + 1),
    (T.1.restrictCols (d.compStart k.1) (d.compEnd k.1)).pureZeroCols.card
  rw [Finset.sum_congr rfl fun k _ ↦
    T.1.card_pureZeroCols_restrictCols (d.compEnd_le_bound (Nat.le_of_lt_succ k.isLt)),
    ← Finset.card_biUnion]
  · refine congrArg Finset.card (Finset.ext fun j ↦ ?_)
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
    constructor
    · intro hj
      obtain ⟨hjM, hj0⟩ := BoundedSkewRPP.mem_pureZeroCols.mp hj
      rcases exists_comp_or_block d hjM with ⟨k, h1, h2⟩ | ⟨m, h1, h2⟩
      · exact ⟨k, hj, h1, h2⟩
      · have hp := List.getElem_mem m.isLt
        have hm := (colType_and_sep_of_tight T (d.nonempty_block _ hp)
          (tightDecomp_blocks_tight hrep _ hp) h1 h2).1
        rw [hj0] at hm; exact absurd hm (by decide)
    · rintro ⟨_, hj, _, _⟩; exact hj
  · intro k₁ _ k₂ _ hne
    refine Finset.disjoint_left.mpr fun j h1 h2 ↦ hne (comp_unique d
      (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2)

/-- Splitting the count of `1`-pure columns of `T ∈ RPP12Fiber inner outer ν` across the irreducible
components (tight blocks contain only mixed columns). -/
theorem card_pureOneCols_eq_sum_components {ν : List ℕ} (hrep : IsRepresentable inner outer ν)
    (T : RPP12Fiber inner outer ν) :
    T.1.pureOneCols.card =
      ∑ k : Fin ((tightDecomp inner outer ν).blocks.length + 1),
        (T.1.restrictCols ((tightDecomp inner outer ν).compStart k.1)
          ((tightDecomp inner outer ν).compEnd k.1)).pureOneCols.card := by
  let d := tightDecomp inner outer ν
  change T.1.pureOneCols.card = ∑ k : Fin (d.blocks.length + 1),
    (T.1.restrictCols (d.compStart k.1) (d.compEnd k.1)).pureOneCols.card
  rw [Finset.sum_congr rfl fun k _ ↦
    T.1.card_pureOneCols_restrictCols (d.compEnd_le_bound (Nat.le_of_lt_succ k.isLt)),
    ← Finset.card_biUnion]
  · refine congrArg Finset.card (Finset.ext fun j ↦ ?_)
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
    constructor
    · intro hj
      obtain ⟨hjM, hj1⟩ := BoundedSkewRPP.mem_pureOneCols.mp hj
      rcases exists_comp_or_block d hjM with ⟨k, h1, h2⟩ | ⟨m, h1, h2⟩
      · exact ⟨k, hj, h1, h2⟩
      · have hp := List.getElem_mem m.isLt
        have hm := (colType_and_sep_of_tight T (d.nonempty_block _ hp)
          (tightDecomp_blocks_tight hrep _ hp) h1 h2).1
        rw [hj1] at hm; exact absurd hm (by decide)
    · rintro ⟨_, hj, _, _⟩; exact hj
  · intro k₁ _ k₂ _ hne
    refine Finset.disjoint_left.mpr fun j h1 h2 ↦ hne (comp_unique d
      (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2)

private lemma sum_pure_empty_component (hle : inner ≤ outer) {a : ℕ} :
    ∑ T : RPP12Fiber (restrictCols inner outer a a).1 (restrictCols inner outer a a).2 [],
      (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℤ) ^ T.1.pureZeroCols.card *
        MvPolynomial.X (1 : Fin 2) ^ T.1.pureOneCols.card = 1 := by
  have hle' := restrictColsInner_le_restrictColsOuter (a := a) (b := a) hle
  have hM0 : (restrictCols inner outer a a).2.rowLen 0 = 0 := by
    rw [restrictCols_snd, rowLen_restrictColsOuter]; omega
  have hempty : (restrictCols inner outer a a).2.cells \
      (restrictCols inner outer a a).1.cells = ∅ :=
    Finset.eq_empty_iff_forall_notMem.mpr fun ⟨i, j⟩ hc ↦ by
      have := (mem_sdiff_iff_rowLen.mp hc).2
      have := (restrictCols inner outer a a).2.rowLen_anti 0 i (Nat.zero_le _); omega
  let T₀ : RPP12Fiber (restrictCols inner outer a a).1 (restrictCols inner outer a a).2 [] :=
    ⟨constZeroRPP hle', by rw [BoundedSkewRPP.nrList_eq_map_filter, hM0]; simp⟩
  have huniq : ∀ T : RPP12Fiber (restrictCols inner outer a a).1
      (restrictCols inner outer a a).2 [], T = T₀ := fun T ↦
    RPP12Fiber.ext fun _ _ hc ↦ absurd (hempty ▸ hc) (Finset.notMem_empty _)
  let _ : Unique (RPP12Fiber (restrictCols inner outer a a).1
      (restrictCols inner outer a a).2 []) := ⟨⟨T₀⟩, huniq⟩
  rw [Fintype.sum_unique]
  have hz : (default : RPP12Fiber (restrictCols inner outer a a).1
      (restrictCols inner outer a a).2 []).1.pureZeroCols.card = 0 := by
    rw [BoundedSkewRPP.pureZeroCols_def, hM0]; simp
  have ho : (default : RPP12Fiber (restrictCols inner outer a a).1
      (restrictCols inner outer a a).2 []).1.pureOneCols.card = 0 := by
    rw [BoundedSkewRPP.pureOneCols_def, hM0]; simp
  rw [hz, ho, pow_zero, pow_zero, mul_one]

private lemma sum_pure_component {ν : List ℕ} (hle : inner ≤ outer)
    (hnec : HasNoEmptyCols inner outer)
    (hconn : SchurQ.IsConnectedDiagram (outer.cells \ inner.cells))
    (hrep : IsRepresentable inner outer ν)
    (k : Fin ((tightDecomp inner outer ν).blocks.length + 1)) :
    ∑ T : RPP12Fiber
        (restrictCols inner outer ((tightDecomp inner outer ν).compStart k.1)
          ((tightDecomp inner outer ν).compEnd k.1)).1
        (restrictCols inner outer ((tightDecomp inner outer ν).compStart k.1)
          ((tightDecomp inner outer ν).compEnd k.1)).2
        (intersectInterval inner outer ν ((tightDecomp inner outer ν).compStart k.1)
          ((tightDecomp inner outer ν).compEnd k.1)),
      (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℤ) ^ T.1.pureZeroCols.card *
        MvPolynomial.X (1 : Fin 2) ^ T.1.pureOneCols.card =
      symHomogTwo (compDegree inner outer ν (tightDecomp inner outer ν) k.1) := by
  let d := tightDecomp inner outer ν
  change ∑ T : RPP12Fiber (restrictCols inner outer (d.compStart k.1) (d.compEnd k.1)).1
      (restrictCols inner outer (d.compStart k.1) (d.compEnd k.1)).2
      (intersectInterval inner outer ν (d.compStart k.1) (d.compEnd k.1)),
    (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℤ) ^ T.1.pureZeroCols.card *
      MvPolynomial.X (1 : Fin 2) ^ T.1.pureOneCols.card =
    symHomogTwo (compDegree inner outer ν d k.1)
  have hab_le := d.compStart_le_compEnd (Nat.le_of_lt_succ k.isLt)
  have hb_le := d.compEnd_le_bound (Nat.le_of_lt_succ k.isLt)
  rcases eq_or_lt_of_le hab_le with hab_eq | hab_lt
  · have hdeg0 : compDegree inner outer ν d k.1 = 0 := by
      rw [compDegree_def, ← hab_eq]; simp
    have hint_nil : intersectInterval inner outer ν (d.compStart k.1) (d.compEnd k.1) = [] := by
      rw [← hab_eq, intersectInterval_def]; simp
    rw [hdeg0, symHomogTwo_zero]
    rw [← hab_eq] at hint_nil ⊢
    generalize intersectInterval inner outer ν (d.compStart k.1) (d.compStart k.1) = ν'
      at hint_nil ⊢
    subst hint_nil
    exact sum_pure_empty_component (inner := inner) (outer := outer) hle (a := d.compStart k.1)
  · have hJ_le :=
      restrictColsInner_le_restrictColsOuter (a := d.compStart k.1) (b := d.compEnd k.1) hle
    have hJ_nec :=
      restrictCols_hasNoEmptyCols (a := d.compStart k.1) (b := d.compEnd k.1) hnec
    have hJ_conn := restrictCols_isConnectedDiagram (a := d.compStart k.1) (b := d.compEnd k.1)
      hab_lt hb_le hnec hconn
    have hJ_irr := tightDecomp_component_isIrreducible hrep k.1 (Nat.le_of_lt_succ k.isLt)
    have hsum := sum_ircont_rpp12Fiber_of_isIrreducible hJ_le hJ_nec hJ_conn hJ_irr
    have hdeg_eq : (restrictCols inner outer (d.compStart k.1) (d.compEnd k.1)).2.rowLen 0 -
        (intersectInterval inner outer ν (d.compStart k.1) (d.compEnd k.1)).length =
        compDegree inner outer ν d k.1 := by
      rw [rowLen_restrictColsOuter_zero hb_le, compDegree_def]
    rw [hdeg_eq] at hsum
    have hne : ((MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℤ) *
        MvPolynomial.X (1 : Fin 2)) ^
        (intersectInterval inner outer ν (d.compStart k.1) (d.compEnd k.1)).length ≠ 0 :=
      pow_ne_zero _ (mul_ne_zero (MvPolynomial.X_ne_zero 0) (MvPolynomial.X_ne_zero 1))
    refine mul_left_cancel₀ hne ?_
    rw [← hsum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    have h0 := T.1.ircont_zero_eq_card_pureZeroCols_add
    have h1 := T.1.ircont_one_eq_card_pureOneCols_add
    rw [T.2] at h0 h1
    rw [h0, h1, mul_pow, pow_add, pow_add]; ring

/-- **Corollary 7.7 (Eq. (13))**: for a connected skew
diagram with no empty columns and a representable separator partition `ν`, the generating polynomial
of `ircont` over `RPP12Fiber inner outer ν` factors as
`(x_1 x_2)^{#ν} ∏_{k=0}^r P_{n_k}(x_1, x_2)`. -/
theorem sum_ircont_rpp12Fiber_of_isRepresentable {ν : List ℕ} (hle : inner ≤ outer)
    (hnec : HasNoEmptyCols inner outer)
    (hconn : SchurQ.IsConnectedDiagram (outer.cells \ inner.cells))
    (hrep : IsRepresentable inner outer ν) :
    ∑ T : RPP12Fiber inner outer ν,
      (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℤ) ^ T.1.1.ircont 0 *
        MvPolynomial.X (1 : Fin 2) ^ T.1.1.ircont 1 =
      (MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2)) ^ ν.length *
        ∏ k : Fin ((tightDecomp inner outer ν).blocks.length + 1),
          symHomogTwo (compDegree inner outer ν (tightDecomp inner outer ν) k.1) := by
  let d := tightDecomp inner outer ν
  have hterm : ∀ T : RPP12Fiber inner outer ν,
      (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℤ) ^ T.1.1.ircont 0 *
        MvPolynomial.X (1 : Fin 2) ^ T.1.1.ircont 1 =
      (MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2)) ^ ν.length *
        ∏ k : Fin (d.blocks.length + 1),
          (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℤ) ^
              (rpp12FiberEquivComponents hle hrep T k).1.pureZeroCols.card *
            MvPolynomial.X (1 : Fin 2) ^
              (rpp12FiberEquivComponents hle hrep T k).1.pureOneCols.card := fun T ↦ by
    have h0 := T.1.ircont_zero_eq_card_pureZeroCols_add
    have h1 := T.1.ircont_one_eq_card_pureOneCols_add
    rw [T.2, card_pureZeroCols_eq_sum_components hrep T] at h0
    rw [T.2, card_pureOneCols_eq_sum_components hrep T] at h1
    rw [h0, h1, Finset.prod_mul_distrib, mul_pow, pow_add, pow_add,
      Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum]
    simp only [rpp12FiberEquivComponents_apply]; ring
  simp_rw [hterm, ← Finset.mul_sum]
  congr 1
  rw [Fintype.sum_equiv (rpp12FiberEquivComponents hle hrep) _
    (fun f ↦ ∏ k : Fin (d.blocks.length + 1),
      (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℤ) ^ (f k).1.pureZeroCols.card *
        MvPolynomial.X (1 : Fin 2) ^ (f k).1.pureOneCols.card) (fun _ ↦ rfl),
    ← Fintype.prod_sum (fun (k : Fin (d.blocks.length + 1))
      (T : RPP12Fiber (restrictCols inner outer (d.compStart k.1) (d.compEnd k.1)).1
        (restrictCols inner outer (d.compStart k.1) (d.compEnd k.1)).2
        (intersectInterval inner outer ν (d.compStart k.1) (d.compEnd k.1))) ↦
      (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℤ) ^ T.1.pureZeroCols.card *
        MvPolynomial.X (1 : Fin 2) ^ T.1.pureOneCols.card)]
  exact Finset.prod_congr rfl fun k _ ↦ sum_pure_component hle hnec hconn hrep k

end CompositeFiber

/-! ### `ceq`–`nrList` Correspondence and Two-Variable Coefficients `Q_α(x_1, x_2)` (Eq. (9)) -/

section TwoVarQ

variable {inner outer : YoungDiagram}

namespace BoundedSkewRPP

/-- For any 12-rpp `T` and any row `i`, the number of redundant cells in row `i` plus the
multiplicity of `i` in `T.nrList` equals the cardinality of `rowSupport inner outer i`. -/
theorem ceq_add_count_nrList (T : BoundedSkewRPP 2 inner outer) (i : ℕ) :
    T.1.ceq i + T.nrList.count i = (rowSupport inner outer i).card := by
  have hceq : T.1.ceq i =
      ((rowSupport inner outer i).filter fun j ↦ T.1 i j = T.1 (i + 1) j).card := by
    rw [SkewReversePlanePartition.ceq_apply]
    refine Finset.card_nbij' Prod.snd (fun j ↦ (i, j)) (fun c hc ↦ ?_) (fun j hj ↦ ?_)
      (fun c hc ↦ ?_) (fun _ _ ↦ rfl)
    · rw [Finset.mem_coe, Finset.mem_filter, SkewReversePlanePartition.mem_redundantCells] at hc
      rw [Finset.mem_coe, Finset.mem_filter, mem_rowSupport]
      rcases c with ⟨r, j⟩; simp only at hc
      rcases hc with ⟨⟨h1, h2, h3⟩, rfl⟩
      exact ⟨⟨h1, h2⟩, h3⟩
    · rw [Finset.mem_coe, Finset.mem_filter, mem_rowSupport] at hj
      rw [Finset.mem_coe, Finset.mem_filter, SkewReversePlanePartition.mem_redundantCells]
      exact ⟨⟨hj.1.1, hj.1.2, hj.2⟩, rfl⟩
    · rw [Finset.mem_coe, Finset.mem_filter] at hc; exact Prod.ext hc.2.symm rfl
  have hnr : T.nrList.count i =
      ((rowSupport inner outer i).filter fun j ↦ T.1 i j ≠ T.1 (i + 1) j).card := by
    rw [nrList_eq_map_filter, List.count_eq_countP, List.countP_map, List.countP_eq_length_filter,
      ← List.toFinset_card_of_nodup ((List.nodup_range.filter _).filter _)]
    refine congrArg Finset.card (Finset.ext fun j ↦ ?_)
    simp only [List.mem_toFinset, List.mem_filter, List.mem_range, Finset.mem_filter,
      mem_rowSupport, Function.comp_apply, decide_eq_true_eq, beq_iff_eq]
    constructor
    · rintro ⟨⟨_, hmix⟩, hsep⟩
      have hmem := (mem_nrCells_iff_mixed_sep (T := T)).mpr ⟨hmix, hsep.symm⟩
      obtain ⟨h0, h1, hv0, hv1⟩ := mem_nrCells.mp hmem
      dsimp only at hv0 hv1
      exact ⟨⟨h0, h1⟩, by omega⟩
    · rintro ⟨⟨h0, h1⟩, hne⟩
      have hlt0 := T.entry_lt h0
      have hlt1 := T.entry_lt h1
      have hwk := T.1.col_weak (Nat.lt_add_one i) (Finset.mem_sdiff.mp h1).1
      have hmem : (i, j) ∈ T.nrCells := by
        rw [mem_nrCells]; dsimp only; exact ⟨h0, h1, by omega, by omega⟩
      obtain ⟨hmix, hsep⟩ := (mem_nrCells_iff_mixed_sep (T := T)).mp hmem
      have hjM := (mem_sdiff_iff_rowLen.mp h0).2.trans_le (outer.rowLen_anti 0 i (Nat.zero_le _))
      exact ⟨⟨hjM, hmix⟩, hsep.symm⟩
  rw [hceq, hnr, Finset.card_filter_add_card_filter_not]

/-- Two 12-rpps of the same skew shape have equal `ceq` statistics iff they have equal `nrList`
separator partitions. -/
theorem ceq_eq_iff_nrList_eq (T U : BoundedSkewRPP 2 inner outer) :
    T.1.ceq = U.1.ceq ↔ T.nrList = U.nrList := by
  constructor
  · intro hceq
    have hperm : T.nrList.Perm U.nrList := List.perm_iff_count.mpr fun i ↦ by
      have h1 := T.ceq_add_count_nrList i
      have h2 := U.ceq_add_count_nrList i
      rw [hceq] at h1; omega
    exact List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 ↦ le_antisymm h2 h1)
      T.nrList_pairwise U.nrList_pairwise hperm
  · intro hnr
    ext i
    have h1 := T.ceq_add_count_nrList i
    have h2 := U.ceq_add_count_nrList i
    rw [hnr] at h1; omega

end BoundedSkewRPP

/-- The two-variable specialization `g̃_{λ/μ}(x_1, x_2, 0, 0, ...; t)` obtained by setting
`x_3 = x_4 = ... = 0` in `refinedDualGrothendieck`. -/
noncomputable def twoVarRefinedGrothendieck (inner outer : YoungDiagram) :
    MvPowerSeries (Fin 2) (MvPolynomial ℕ ℤ) :=
  MvPowerSeries.killCompl (Fin.valEmbedding : Fin 2 ↪ ℕ) (refinedDualGrothendieck inner outer)

theorem twoVarRefinedGrothendieck_def (inner outer : YoungDiagram) :
    twoVarRefinedGrothendieck inner outer =
      MvPowerSeries.killCompl (Fin.valEmbedding : Fin 2 ↪ ℕ)
        (refinedDualGrothendieck inner outer) := (rfl)

/-- The coefficient polynomial `Q_α(x_1, x_2) ∈ ℤ[x_1, x_2]` of `t^α` in the two-variable refined
dual stable Grothendieck polynomial `g̃_{λ/μ}(x_1, x_2, 0, 0, ...; t)`. -/
noncomputable def twoVarCoeffQ (inner outer : YoungDiagram) (α : ℕ →₀ ℕ) :
    MvPolynomial (Fin 2) ℤ :=
  ∑ T : {T : BoundedSkewRPP 2 inner outer // T.1.ceq = α},
    (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℤ) ^ T.1.1.ircont 0 *
      MvPolynomial.X (1 : Fin 2) ^ T.1.1.ircont 1

theorem twoVarCoeffQ_def (inner outer : YoungDiagram) (α : ℕ →₀ ℕ) :
    twoVarCoeffQ inner outer α =
      ∑ T : {T : BoundedSkewRPP 2 inner outer // T.1.ceq = α},
        (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℤ) ^ T.1.1.ircont 0 *
          MvPolynomial.X (1 : Fin 2) ^ T.1.1.ircont 1 := (rfl)

/-- Extracting the `t^α`-coefficient from the `x^β`-coefficient of `twoVarRefinedGrothendieck`
matches the `x^β`-coefficient of `twoVarCoeffQ inner outer α`. -/
theorem coeff_coeff_twoVarRefinedGrothendieck (inner outer : YoungDiagram) (α : ℕ →₀ ℕ)
    (β : Fin 2 →₀ ℕ) :
    (MvPowerSeries.coeff β (twoVarRefinedGrothendieck inner outer)).coeff α =
      (twoVarCoeffQ inner outer α).coeff β := by
  classical
  rw [twoVarRefinedGrothendieck_def, MvPowerSeries.coeff_killCompl,
    coeff_coeff_refinedDualGrothendieck, twoVarCoeffQ_def, MvPolynomial.coeff_sum]
  have hmon : ∀ (a b : ℕ),
      ((MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℤ) ^ a *
          MvPolynomial.X (1 : Fin 2) ^ b).coeff β =
        if β 0 = a ∧ β 1 = b then (1 : ℤ) else 0 := fun a b ↦ by
    have hX : (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℤ) ^ a *
        MvPolynomial.X (1 : Fin 2) ^ b =
        MvPolynomial.monomial (Finsupp.single (0 : Fin 2) a + Finsupp.single (1 : Fin 2) b) 1 := by
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
        MvPolynomial.monomial_mul_monomial, mul_one]
    rw [hX, MvPolynomial.coeff_monomial]
    have hiff : Finsupp.single (0 : Fin 2) a + Finsupp.single (1 : Fin 2) b = β ↔
        β 0 = a ∧ β 1 = b := by
      constructor
      · intro h
        exact ⟨by simpa using (Finsupp.ext_iff.mp h 0).symm,
          by simpa using (Finsupp.ext_iff.mp h 1).symm⟩
      · rintro ⟨h0, h1⟩; ext j; fin_cases j <;> simp [h0, h1]
    simp [hiff]
  simp_rw [hmon, Finset.sum_boole]
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  congr 1
  refine Nat.card_congr ?_
  refine Equiv.ofBijective
    (fun ⟨T, hβ, hα⟩ ↦ ⟨⟨⟨T, fun i j hij ↦ by
        have hpos : 0 < T.ircont (T i j) := by
          rw [SkewReversePlanePartition.ircont_apply]
          exact Finset.card_pos.mpr ⟨(j, T i j), Finset.mem_filter.mpr
            ⟨SkewReversePlanePartition.mem_colLetterPairs.mpr ⟨i, hij, rfl⟩, rfl⟩⟩
        have hsupp : T i j ∈ (Finsupp.embDomain Fin.valEmbedding β).support := by
          rw [← hβ, Finsupp.mem_support_iff]; exact hpos.ne'
        rw [Finsupp.support_embDomain, Finset.mem_map] at hsupp
        obtain ⟨k, _, hk⟩ := hsupp; exact hk ▸ k.isLt⟩, hα⟩,
      ⟨by simpa [hβ] using (Finsupp.embDomain_apply_self Fin.valEmbedding β 0).symm,
       by simpa [hβ] using (Finsupp.embDomain_apply_self Fin.valEmbedding β 1).symm⟩⟩) ?_
  refine ⟨fun ⟨_, _, _⟩ ⟨_, _, _⟩ h ↦ Subtype.ext (congrArg (fun x ↦ x.1.1.1) h),
    fun ⟨⟨⟨T, hlt⟩, hα⟩, h0, h1⟩ ↦ ⟨⟨T, ?_, hα⟩, rfl⟩⟩
  ext k
  rcases (show k = 0 ∨ k = 1 ∨ 2 ≤ k by omega) with rfl | rfl | hk2
  · simpa [h0] using (Finsupp.embDomain_apply_self Fin.valEmbedding β 0).symm
  · simpa [h1] using (Finsupp.embDomain_apply_self Fin.valEmbedding β 1).symm
  · have hnot : k ∉ Set.range (Fin.valEmbedding : Fin 2 ↪ ℕ) := by
      rintro ⟨j, hj⟩; change j.1 = k at hj; omega
    rw [Finsupp.embDomain_of_notMem_range _ _ _ hnot]
    rw [SkewReversePlanePartition.ircont_apply, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro ⟨j, a⟩ hp ha; simp only at ha; subst ha
    obtain ⟨i, hi, hval⟩ := SkewReversePlanePartition.mem_colLetterPairs.mp hp
    dsimp only at hi hval
    have := hlt i j hi; omega

/-- If `T₀` is any 12-rpp with `T₀.1.ceq = α`, then `twoVarCoeffQ inner outer α` equals the
generating polynomial over the fiber `RPP12Fiber inner outer T₀.nrList`. -/
theorem twoVarCoeffQ_eq_sum_rpp12Fiber {α : ℕ →₀ ℕ} (T₀ : BoundedSkewRPP 2 inner outer)
    (hT₀ : T₀.1.ceq = α) :
    twoVarCoeffQ inner outer α =
      ∑ T : RPP12Fiber inner outer T₀.nrList,
        (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℤ) ^ T.1.1.ircont 0 *
          MvPolynomial.X (1 : Fin 2) ^ T.1.1.ircont 1 := by
  rw [twoVarCoeffQ_def]
  let e : {T : BoundedSkewRPP 2 inner outer // T.1.ceq = α} ≃
      RPP12Fiber inner outer T₀.nrList :=
    { toFun := fun ⟨T, hT⟩ ↦ ⟨T, (T.ceq_eq_iff_nrList_eq T₀).mp (hT.trans hT₀.symm)⟩
      invFun := fun ⟨T, hT⟩ ↦ ⟨T, ((T.ceq_eq_iff_nrList_eq T₀).mpr hT).trans hT₀⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  exact Fintype.sum_equiv e _ _ (fun _ ↦ rfl)

/-- **Eq. (9)**: for a connected skew diagram with no empty columns, every
two-variable coefficient `Q_α(x_1, x_2)` is either `0` or equals
`(x_1 x_2)^{#ν} ∏_{k=0}^r P_{n_k}(x_1, x_2)` for a representable separator partition `ν` (matching
`α`). -/
theorem twoVarCoeffQ_eq_zero_or_prod (hle : inner ≤ outer) (hnec : HasNoEmptyCols inner outer)
    (hconn : SchurQ.IsConnectedDiagram (outer.cells \ inner.cells)) (α : ℕ →₀ ℕ) :
    twoVarCoeffQ inner outer α = 0 ∨
      ∃ ν : List ℕ, IsRepresentable inner outer ν ∧
        (∀ i, α i + ν.count i = (rowSupport inner outer i).card) ∧
        twoVarCoeffQ inner outer α =
          (MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2)) ^ ν.length *
            ∏ k : Fin ((tightDecomp inner outer ν).blocks.length + 1),
              symHomogTwo
                (compDegree inner outer ν (tightDecomp inner outer ν) k.1) := by
  by_cases hex : ∃ T₀ : BoundedSkewRPP 2 inner outer, T₀.1.ceq = α
  · obtain ⟨T₀, hT₀⟩ := hex
    refine Or.inr ⟨T₀.nrList, isRepresentable_nrList T₀, fun i ↦ ?_, ?_⟩
    · rw [← hT₀]; exact T₀.ceq_add_count_nrList i
    · rw [twoVarCoeffQ_eq_sum_rpp12Fiber T₀ hT₀]
      exact sum_ircont_rpp12Fiber_of_isRepresentable hle hnec hconn (isRepresentable_nrList T₀)
  · left
    rw [twoVarCoeffQ_def]
    have : IsEmpty {T : BoundedSkewRPP 2 inner outer // T.1.ceq = α} :=
      ⟨fun ⟨T, hT⟩ ↦ hex ⟨T, hT⟩⟩
    exact Fintype.sum_empty _

/-- For a connected skew diagram with no empty columns, every two-variable coefficient
`twoVarCoeffQ inner outer α` is symmetric in `(x_1, x_2)`. -/
theorem twoVarCoeffQ_isSymmetric (hle : inner ≤ outer) (hnec : HasNoEmptyCols inner outer)
    (hconn : SchurQ.IsConnectedDiagram (outer.cells \ inner.cells)) (α : ℕ →₀ ℕ) :
    (twoVarCoeffQ inner outer α).IsSymmetric := by
  rcases twoVarCoeffQ_eq_zero_or_prod hle hnec hconn α with h0 | ⟨ν, _, _, hprod⟩
  · rw [h0]; exact MvPolynomial.IsSymmetric.zero
  · rw [hprod]
    intro e
    have hxy : MvPolynomial.rename e
        ((MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℤ) * MvPolynomial.X 1) =
        MvPolynomial.X 0 * MvPolynomial.X 1 := by
      have hne : e 1 ≠ e 0 := e.injective.ne (by decide)
      rcases (show e 0 = 0 ∨ e 0 = 1 by omega) with he0 | he0
      · have he1 : e 1 = 1 := by omega
        simp [he0, he1]
      · have he1 : e 1 = 0 := by omega
        simp [he0, he1, mul_comm]
    rw [map_mul, map_pow, hxy, map_prod]
    congr 1
    exact Finset.prod_congr rfl fun k _ ↦ symHomogTwo_isSymmetric _ e

end TwoVarQ

/-! ### Running-Example Fiber Verification (Figure 3, Example 7.6) -/

section RunningExample

/-- Concrete verification of the paper's running example (`λ = (7, 7, 7, 4, 4)`, `μ = (5, 3, 2)`,
0-indexed `ν = [3, 2, 2, 1]`): the generating polynomial over `RPP12Fiber inner outer ν` equals
`(x_1 x_2)^4 P_1(x_1, x_2) P_2(x_1, x_2)` and the fiber contains exactly `6` 12-rpps. -/
theorem runningExample_rpp12Fiber_summary :
    let outer := YoungDiagram.ofRowLens [7, 7, 7, 4, 4] (by decide)
    let inner := YoungDiagram.ofRowLens [5, 3, 2] (by decide)
    let ν := [3, 2, 2, 1]
    ∑ T : RPP12Fiber inner outer ν,
        (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℤ) ^ T.1.1.ircont 0 *
          MvPolynomial.X (1 : Fin 2) ^ T.1.1.ircont 1 =
        (MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2)) ^ 4 *
          (symHomogTwo 1 * symHomogTwo 2) ∧
      Fintype.card (RPP12Fiber inner outer ν) = 6 := by
  let outer := YoungDiagram.ofRowLens [7, 7, 7, 4, 4] (by decide)
  let inner := YoungDiagram.ofRowLens [5, 3, 2] (by decide)
  let ν := [3, 2, 2, 1]
  obtain ⟨hle, hnec, hconn, hrep, _, hbl, hdeg0, hdeg1⟩ := witness_runningExample_decomp
  have hsum := sum_ircont_rpp12Fiber_of_isRepresentable hle hnec hconn hrep
  have hlen : (tightDecomp inner outer ν).blocks.length = 1 := by rw [hbl]; rfl
  have hprod : ∏ k : Fin ((tightDecomp inner outer ν).blocks.length + 1),
      symHomogTwo (compDegree inner outer ν (tightDecomp inner outer ν) k.1) =
      symHomogTwo 1 * symHomogTwo 2 := by
    let e : Fin 2 ≃ Fin ((tightDecomp inner outer ν).blocks.length + 1) :=
      finCongr (by rw [hlen])
    rw [← Fintype.prod_equiv e (fun k ↦ symHomogTwo (compDegree inner outer ν
      (tightDecomp inner outer ν) (e k).1)) _ (fun _ ↦ rfl), Fin.prod_univ_two]
    change symHomogTwo (compDegree inner outer ν (tightDecomp inner outer ν) 0) *
      symHomogTwo (compDegree inner outer ν (tightDecomp inner outer ν) 1) = _
    rw [hdeg0, hdeg1]
  have hpoly : ∑ T : RPP12Fiber inner outer ν,
      (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℤ) ^ T.1.1.ircont 0 *
        MvPolynomial.X (1 : Fin 2) ^ T.1.1.ircont 1 =
      (MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2)) ^ 4 *
        (symHomogTwo 1 * symHomogTwo 2) := by
    rw [hsum, hprod]; rfl
  refine ⟨hpoly, ?_⟩
  have hev := congrArg (MvPolynomial.eval (fun _ : Fin 2 ↦ (1 : ℤ))) hpoly
  simp only [map_sum, map_add, map_zero, map_mul, map_pow, MvPolynomial.eval_X, one_pow, mul_one,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, one_mul, symHomogTwo_def,
    Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at hev
  norm_num at hev
  exact_mod_cast hev

end RunningExample

end Papers.arxiv_1509_03803
