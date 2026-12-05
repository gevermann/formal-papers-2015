module

public import Papers.arxiv_1509_03803.StructureFibers

/-!
# Structural Theorem for Irreducible 12-RPPs

Formalization of the column-ordering lemma and the structural classification of 12-rpps in an
irreducible seplist fiber from Sections 7.2–7.3 of Pavel Galashin, Darij Grinberg, and Gaku Liu,
*Refined dual stable Grothendieck polynomials and generalized Bender-Knuth involutions*
(`arXiv:1509.03803v2`, `groth1.tex`).

## Main declarations

- `pureZero_lt_pureOne_of_isIrreducible` (Lemma 7.12).
- `glueCols`, `glueCols_restrictCols_left`, `glueCols_restrictCols_right`, `ext_of_restrictCols`,
  `nrList_restrictCols_of_tight`, `glue_leftTight_cross`, `glue_rightTight_cross`.
- `existsUnique_rpp12_of_isIrreducible` (Theorem 7.5), `card_cols_of_rpp12Fiber`,
  `sum_ircont_rpp12Fiber_of_isIrreducible` (Eq. (12)).

## Source correspondence (`groth1.tex`, Section 7)

- Section 7.3 (Lemma 7.12, lines 3047–3054): `pureZero_lt_pureOne_of_isIrreducible`.
- Sections 7.2–7.3 (Theorem 7.5, Eq. (12), lines 2939–2946 and 3057–3066):
  `existsUnique_rpp12_of_isIrreducible`, `card_cols_of_rpp12Fiber`,
  `sum_ircont_rpp12Fiber_of_isIrreducible`.
-/

public section

namespace Papers.arxiv_1509_03803

/-! ### Column Ordering Lemma (Lemma 7.12) -/

section LeftRight

variable {inner outer : YoungDiagram}

private lemma inner_rowLen_ge_of_onePure_lt_mixed (T : BoundedSkewRPP 2 inner outer)
    {a k : ℕ} (hak : a < k) (ha : T.toTwelveTable.colType a = .onePure)
    (hk : T.toTwelveTable.colType k = .mixed) :
    a + 1 ≤ inner.rowLen (T.toTwelveTable.sep k - 1) := by
  by_contra hlt; have hpred := T.toTwelveTable.pred_sep_mem_sdiff hk
  have h1 := ((T.toTwelveTable.colType_eq_onePure_iff a).mp ha).2 _
    (Finset.mem_sdiff.mpr ⟨outer.up_left_mem le_rfl hak.le (Finset.mem_sdiff.mp hpred).1,
      by rw [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen]; omega⟩)
  have h0 := T.toTwelveTable.apply_eq_zero_of_lt_sep hk
    (Nat.sub_lt (T.toTwelveTable.zero_lt_sep hk) Nat.one_pos)
  rw [BoundedSkewRPP.toTwelveTable_apply] at h1 h0
  have := T.1.row_weak hak (Finset.mem_sdiff.mp hpred).1; omega

private lemma outer_rowLen_le_of_mixed_lt_zeroPure (T : BoundedSkewRPP 2 inner outer)
    {k b : ℕ} (hkb : k < b) (hk : T.toTwelveTable.colType k = .mixed)
    (hb : T.toTwelveTable.colType b = .zeroPure) :
    outer.rowLen (T.toTwelveTable.sep k) ≤ b := by
  by_contra hlt; have hsep := T.toTwelveTable.sep_mem_sdiff hk
  have hb_out : (T.toTwelveTable.sep k, b) ∈ outer :=
    YoungDiagram.mem_iff_lt_rowLen.mpr (Nat.lt_of_not_le hlt)
  have h0 := ((T.toTwelveTable.colType_eq_zeroPure_iff b).mp hb).2 _ (Finset.mem_sdiff.mpr
    ⟨hb_out, fun hin ↦ (Finset.mem_sdiff.mp hsep).2 (inner.up_left_mem le_rfl hkb.le hin)⟩)
  have h1 := T.toTwelveTable.apply_eq_one_of_sep_le hk le_rfl hsep
  rw [BoundedSkewRPP.toTwelveTable_apply] at h0 h1; have := T.1.row_weak hkb hb_out; omega

private lemma not_all_mixed_subInterval {ν : List ℕ} (hirr : IsIrreducible inner outer ν)
    (T : RPP12Fiber inner outer ν) {a b : ℕ} (hab : a < b) (hbM : b ≤ outer.rowLen 0)
    (hmix : ∀ k, a ≤ k → k < b → T.1.toTwelveTable.colType k = .mixed)
    (hsub : ∀ k, a ≤ k → k < b →
      a ≤ inner.rowLen (T.1.toTwelveTable.sep k - 1) ∧
        outer.rowLen (T.1.toTwelveTable.sep k) ≤ b) : False := by
  have hsub_eq := filter_subInterval_nrList_eq T.1 hab; rw [T.2] at hsub_eq
  have hlen_ge : b - a ≤ (subInterval inner outer ν a b).length := by
    rw [hsub_eq, List.length_map,
      ← List.toFinset_card_of_nodup ((List.nodup_range.filter _).filter _)]
    conv_lhs => rw [← Nat.card_Ico a b]
    refine Finset.card_le_card fun k hk ↦ ?_; obtain ⟨hk1, hk2⟩ := Finset.mem_Ico.mp hk
    rw [List.mem_toFinset, List.mem_filter, List.mem_filter, List.mem_range]
    exact ⟨⟨lt_of_lt_of_le hk2 hbM, decide_eq_true (hmix k hk1 hk2)⟩,
      decide_eq_true (hsub k hk1 hk2)⟩
  have := ((isIrreducible_def _ _ _).mp hirr).2 a b hab; omega

private lemma exists_shared_row_of_connected (hnec : HasNoEmptyCols inner outer)
    (hconn : SchurQ.IsConnectedDiagram (outer.cells \ inner.cells))
    {a : ℕ} (ha : a + 1 < outer.rowLen 0) :
    ∃ r, (r, a) ∈ outer.cells \ inner.cells ∧ (r, a + 1) ∈ outer.cells \ inner.cells := by
  have hcol := (hasNoEmptyCols_iff_colLen inner outer).mp hnec
  have hca := hcol a (by omega); have hcb := hcol (a + 1) ha
  by_cases hlt : inner.colLen a < outer.colLen (a + 1)
  · exact ⟨inner.colLen a, mem_sdiff_iff_colLen.mpr ⟨le_rfl, hca⟩,
      mem_sdiff_iff_colLen.mpr ⟨inner.colLen_anti a (a + 1) (Nat.le_succ a), hlt⟩⟩
  · exfalso; let i := outer.colLen (a + 1) - 1
    have hmin := SchurQ.minRow_le (show (i, a + 1) ∈ outer.cells \ inner.cells from
      mem_sdiff_iff_colLen.mpr ⟨by omega, by omega⟩)
    have hmax := SchurQ.le_maxRow (show (inner.colLen a, a) ∈ outer.cells \ inner.cells from
      mem_sdiff_iff_colLen.mpr ⟨le_rfl, hca⟩)
    have := rowSupport_nonempty_iff.mp
      (((isConnectedDiagram_sdiff_iff inner outer).mp hconn).2 i hmin (by omega))
    have := YoungDiagram.mem_iff_lt_rowLen.mp
      (show (i, a) ∈ inner from YoungDiagram.mem_iff_lt_colLen.mpr (by omega))
    have : outer.rowLen (i + 1) ≤ a + 1 := by
      by_contra hgt
      have := YoungDiagram.mem_iff_lt_colLen.mp
        (YoungDiagram.mem_iff_lt_rowLen.mpr (Nat.lt_of_not_le hgt)); omega
    omega

/-- **Lemma 7.12**: in any 12-rpp `T` whose seplist-partition `ν` is irreducible
on a connected skew shape with no empty columns, every `0`-pure column lies strictly to the left
of every `1`-pure column. -/
theorem pureZero_lt_pureOne_of_isIrreducible (hnec : HasNoEmptyCols inner outer)
    (hconn : SchurQ.IsConnectedDiagram (outer.cells \ inner.cells)) {ν : List ℕ}
    (hirr : IsIrreducible inner outer ν) (T : RPP12Fiber inner outer ν)
    {j₁ j₂ : ℕ} (h₁ : j₁ ∈ T.1.pureZeroCols) (h₂ : j₂ ∈ T.1.pureOneCols) : j₁ < j₂ := by
  have hne : j₁ ≠ j₂ := by rintro rfl; simp_all
  by_contra hnot; classical
  have hex : ∃ d, ∃ a b, a ∈ T.1.pureOneCols ∧ b ∈ T.1.pureZeroCols ∧ a < b ∧ b - a = d :=
    ⟨j₁ - j₂, j₂, j₁, h₂, h₁, by omega, rfl⟩
  let d₀ := Nat.find hex; obtain ⟨a, b, ha, hb, hab, hdiff⟩ := Nat.find_spec hex
  have hmin : ∀ a' b', a' ∈ T.1.pureOneCols → b' ∈ T.1.pureZeroCols → a' < b' → d₀ ≤ b' - a' :=
    fun a' b' ha' hb' hlt' ↦ Nat.find_min' hex ⟨a', b', ha', hb', hlt', rfl⟩
  obtain ⟨haM, ha_one⟩ := BoundedSkewRPP.mem_pureOneCols.mp ha
  obtain ⟨hbM, hb_zero⟩ := BoundedSkewRPP.mem_pureZeroCols.mp hb
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hab) with hba | hgap
  · obtain rfl : b = a + 1 := hba.symm
    obtain ⟨r, hra, hrb⟩ := exists_shared_row_of_connected hnec hconn hbM
    have h1 := ((T.1.toTwelveTable.colType_eq_onePure_iff a).mp ha_one).2 r hra
    have h0 := ((T.1.toTwelveTable.colType_eq_zeroPure_iff (a + 1)).mp hb_zero).2 r hrb
    have := T.1.1.row_weak (Nat.lt_add_one a) (Finset.mem_sdiff.mp hrb).1
    rw [BoundedSkewRPP.toTwelveTable_apply] at h1 h0; omega
  · have hmid_mix : ∀ k, a + 1 ≤ k → k < b → T.1.toTwelveTable.colType k = .mixed :=
      fun k hk1 hk2 ↦ by
      have hkM : k < outer.rowLen 0 := lt_trans hk2 hbM
      cases hc : T.1.toTwelveTable.colType k with
      | empty => exact absurd hc (T.1.colType_ne_empty_of_hasNoEmptyCols hnec hkM)
      | zeroPure =>
        have := hmin a k ha (BoundedSkewRPP.mem_pureZeroCols.mpr ⟨hkM, hc⟩) (by omega); omega
      | onePure =>
        have := hmin k b (BoundedSkewRPP.mem_pureOneCols.mpr ⟨hkM, hc⟩) hb hk2; omega
      | mixed => rfl
    exact not_all_mixed_subInterval hirr T hgap hbM.le hmid_mix fun k hk1 hk2 ↦
      ⟨inner_rowLen_ge_of_onePure_lt_mixed T.1 (by omega) ha_one (hmid_mix k hk1 hk2),
       outer_rowLen_le_of_mixed_lt_zeroPure T.1 hk2 (hmid_mix k hk1 hk2) hb_zero⟩

end LeftRight

/-! ### Main Structural Theorem (Theorem 7.5) and Generating Identity (Eq. (12)) -/

section StructuralTheorem

variable {inner outer : YoungDiagram}

private def constOneRPP (hle : inner ≤ outer) : BoundedSkewRPP 2 inner outer :=
  ⟨{ entry := fun i j ↦ if (i, j) ∈ outer.cells \ inner.cells then 1 else 0, le := hle
     row_weak' := fun {i j₁ j₂} hj h₁ h₂ ↦ by
       have hc : (i, j₂) ∈ outer.cells \ inner.cells :=
         Finset.mem_sdiff.mpr ⟨h₂, fun hin ↦ h₁ (inner.up_left_mem le_rfl hj.le hin)⟩
       simp only [hc, ↓reduceIte]; split_ifs <;> omega
     col_weak' := fun {i₁ i₂ j} hi h₁ h₂ ↦ by
       have hc : (i₂, j) ∈ outer.cells \ inner.cells :=
         Finset.mem_sdiff.mpr ⟨h₂, fun hin ↦ h₁ (inner.up_left_mem hi.le le_rfl hin)⟩
       simp only [hc, ↓reduceIte]; split_ifs <;> omega
     zeros_inner' := fun hin ↦ ite_eq_right_iff.mpr fun hc ↦ absurd hin (Finset.mem_sdiff.mp hc).2
     zeros' := fun ho ↦ ite_eq_right_iff.mpr fun hc ↦ absurd (Finset.mem_sdiff.mp hc).1 ho },
   fun _ _ hc ↦ by change (if _ then 1 else 0) < 2; simp only [hc, ↓reduceIte]; omega⟩

private lemma constZeroRPP_colType (hle : inner ≤ outer) (hnec : HasNoEmptyCols inner outer)
    {k : ℕ} (hk : k < outer.rowLen 0) : (constZeroRPP hle).toTwelveTable.colType k = .zeroPure :=
  ((constZeroRPP hle).toTwelveTable.colType_eq_zeroPure_iff k).mpr
    ⟨(hasNoEmptyCols_def inner outer).mp hnec k hk,
      fun _ _ ↦ by rw [BoundedSkewRPP.toTwelveTable_apply, constZeroRPP_apply]⟩

private lemma constOneRPP_colType (hle : inner ≤ outer) (hnec : HasNoEmptyCols inner outer)
    {k : ℕ} (hk : k < outer.rowLen 0) : (constOneRPP hle).toTwelveTable.colType k = .onePure :=
  ((constOneRPP hle).toTwelveTable.colType_eq_onePure_iff k).mpr
    ⟨(hasNoEmptyCols_def inner outer).mp hnec k hk, fun r hr ↦ by
      rw [BoundedSkewRPP.toTwelveTable_apply]
      change (if (r, k) ∈ outer.cells \ inner.cells then 1 else 0) = 1
      simp only [hr, ↓reduceIte]⟩

/-- Glue two 12-rpps on `[0, c)` and `[c, outer.rowLen 0)` across column cut `c` given row-weakness
across the cut. -/
def glueCols (hle : inner ≤ outer) {c : ℕ}
    (TL : BoundedSkewRPP 2 (restrictCols inner outer 0 c).1 (restrictCols inner outer 0 c).2)
    (TR : BoundedSkewRPP 2 (restrictCols inner outer c (outer.rowLen 0)).1
      (restrictCols inner outer c (outer.rowLen 0)).2)
    (hcross : ∀ {i j₁ j₂}, j₁ < c → c ≤ j₂ → (i, j₁) ∉ inner → (i, j₂) ∈ outer →
      TL.1 i j₁ ≤ TR.1 i (j₂ - c)) : BoundedSkewRPP 2 inner outer :=
  have hmemI : ∀ {a b i j'}, (i, j') ∈ (restrictCols inner outer a b).1 → (i, a + j') ∈ inner := by
    intro a b i j' h; simp only [restrictCols_fst, mem_restrictColsInner] at h
    exact YoungDiagram.mem_iff_lt_rowLen.mpr (by omega)
  have hmemO : ∀ {a b i j'}, (i, j') ∈ (restrictCols inner outer a b).2 → (i, a + j') ∈ outer := by
    intro a b i j' h; simp only [restrictCols_snd, mem_restrictColsOuter] at h
    exact YoungDiagram.mem_iff_lt_rowLen.mpr (by omega)
  have hOR : ∀ {i j}, c ≤ j → (i, j) ∈ outer →
      (i, j - c) ∈ (restrictCols inner outer c (outer.rowLen 0)).2 := fun {i _} hj h₂ ↦ by
    simp only [restrictCols_snd, mem_restrictColsOuter]
    have := (YoungDiagram.mem_iff_lt_rowLen.mp h₂).trans_le (outer.rowLen_anti 0 i (Nat.zero_le _))
    have := YoungDiagram.mem_iff_lt_rowLen.mp h₂; omega
  have hOL : ∀ {i j}, j < c → (i, j) ∈ outer → (i, j) ∈ (restrictCols inner outer 0 c).2 :=
    fun hj h₂ ↦ by
      simp only [restrictCols_snd, mem_restrictColsOuter]
      have := YoungDiagram.mem_iff_lt_rowLen.mp h₂; omega
  ⟨{ entry := fun i j ↦ if j < c then TL.1 i j else TR.1 i (j - c), le := hle
     row_weak' := fun {i j₁ j₂} hj h₁ h₂ ↦ by
       split_ifs with h1c h2c
       · exact TL.1.row_weak' hj (fun h ↦ h₁ (by simpa using hmemI h)) (hOL h2c h₂)
       · exact hcross h1c (not_lt.mp h2c) h₁ h₂
       · omega
       · exact TR.1.row_weak' (by omega)
           (fun h ↦ h₁ (Nat.add_sub_cancel' (not_lt.mp h1c) ▸ hmemI h)) (hOR (by omega) h₂)
     col_weak' := fun {i₁ i₂ j} hi h₁ h₂ ↦ by
       split_ifs with hjc
       · exact TL.1.col_weak' hi (fun h ↦ h₁ (by simpa using hmemI h)) (hOL hjc h₂)
       · exact TR.1.col_weak' hi
           (fun h ↦ h₁ (Nat.add_sub_cancel' (not_lt.mp hjc) ▸ hmemI h)) (hOR (not_lt.mp hjc) h₂)
     zeros_inner' := fun {i j} hin ↦ by
       have := YoungDiagram.mem_iff_lt_rowLen.mp hin; split_ifs with hjc
       · exact TL.1.zeros_of_mem_inner
           (by simp only [restrictCols_fst, mem_restrictColsInner]; omega)
       · exact TR.1.zeros_of_mem_inner (by
           simp only [restrictCols_fst, mem_restrictColsInner]
           have := YoungDiagram.rowLen_le_of_le hle i
           have := outer.rowLen_anti 0 i (Nat.zero_le _); omega)
     zeros' := fun {i j} ho ↦ by
       split_ifs with hjc
       · exact TL.1.zeros fun h ↦ ho (by simpa using hmemO h)
       · exact TR.1.zeros fun h ↦ ho (Nat.add_sub_cancel' (not_lt.mp hjc) ▸ hmemO h) },
   fun i j hij ↦ by
     change (if j < c then TL.1 i j else TR.1 i (j - c)) < 2; split_ifs with hjc
     · exact TL.entry_lt (mem_restrictCols_sdiff_iff.mpr ⟨by omega, by simpa using hij⟩)
     · have := (mem_sdiff_iff_rowLen.mp hij).2.trans_le (outer.rowLen_anti 0 i (Nat.zero_le _))
       exact TR.entry_lt (mem_restrictCols_sdiff_iff.mpr
         ⟨by omega, by rwa [Nat.add_sub_cancel' (not_lt.mp hjc)]⟩)⟩

/-- Left restriction of `glueCols` recovers the left factor. -/
theorem glueCols_restrictCols_left (hle : inner ≤ outer) {c : ℕ} (TL TR hcross) :
    (glueCols hle (c := c) TL TR hcross).restrictCols 0 c = TL :=
  BoundedSkewRPP.ext fun i j' hj' ↦ by
    have hjc : j' < c := by simpa using (mem_restrictCols_sdiff_iff.mp hj').1
    rw [BoundedSkewRPP.restrictCols_apply, ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h]
    change (if 0 + j' < c then TL.1 i (0 + j') else TR.1 i (0 + j' - c)) = TL.1 i j'; simp [hjc]

/-- Right restriction of `glueCols` recovers the right factor. -/
theorem glueCols_restrictCols_right (hle : inner ≤ outer) {c : ℕ} (TL TR hcross) :
    (glueCols hle (c := c) TL TR hcross).restrictCols c (outer.rowLen 0) = TR :=
  BoundedSkewRPP.ext fun i j' hj' ↦ by
    have hjM := (mem_restrictCols_sdiff_iff.mp hj').1
    rw [BoundedSkewRPP.restrictCols_apply, ite_eq_left_iff.mpr fun h ↦ absurd hjM h]
    change (if c + j' < c then TL.1 i (c + j') else TR.1 i (c + j' - c)) = TR.1 i j'; simp

/-- Two 12-rpps agreeing on `[0, c)` and `[c, outer.rowLen 0)` are equal. -/
theorem ext_of_restrictCols {T U : BoundedSkewRPP 2 inner outer} {c : ℕ}
    (hL : T.restrictCols 0 c = U.restrictCols 0 c)
    (hR : T.restrictCols c (outer.rowLen 0) = U.restrictCols c (outer.rowLen 0)) : T = U :=
  BoundedSkewRPP.ext fun i j hj ↦ by
    by_cases hjc : j < c
    · simpa [BoundedSkewRPP.restrictCols_apply, hjc] using
        congrFun (DFunLike.congr_fun (congrArg Subtype.val hL) i) j
    · have hjM := (mem_sdiff_iff_rowLen.mp hj).2.trans_le (outer.rowLen_anti 0 i (Nat.zero_le _))
      simpa [BoundedSkewRPP.restrictCols_apply, Nat.add_sub_cancel' (not_lt.mp hjc), hjM] using
        congrFun (DFunLike.congr_fun (congrArg Subtype.val hR) i) (j - c)

private lemma mem_restrictCols_left_sdiff {c i j₁ j₂ : ℕ} (h1 : j₁ < c) (h2 : c ≤ j₂)
    (hi1 : (i, j₁) ∉ inner) (ho2 : (i, j₂) ∈ outer) :
    (i, j₁) ∈ (restrictCols inner outer 0 c).2.cells \ (restrictCols inner outer 0 c).1.cells :=
  mem_restrictCols_sdiff_iff.mpr ⟨by omega, by
    simpa only [Nat.zero_add] using
      Finset.mem_sdiff.mpr ⟨outer.up_left_mem le_rfl (by omega : j₁ ≤ j₂) ho2, hi1⟩⟩

private lemma mem_restrictCols_right_sdiff {c i j₁ j₂ : ℕ} (h1 : j₁ < c) (h2 : c ≤ j₂)
    (hi1 : (i, j₁) ∉ inner) (ho2 : (i, j₂) ∈ outer) :
    (i, j₂ - c) ∈ (restrictCols inner outer c (outer.rowLen 0)).2.cells \
      (restrictCols inner outer c (outer.rowLen 0)).1.cells :=
  have := (YoungDiagram.mem_iff_lt_rowLen.mp ho2).trans_le (outer.rowLen_anti 0 i (Nat.zero_le _))
  mem_restrictCols_sdiff_iff.mpr ⟨by omega, by
    rw [Nat.add_sub_cancel' h2]
    exact Finset.mem_sdiff.mpr ⟨ho2, fun hin ↦ hi1 (inner.up_left_mem le_rfl (by omega) hin)⟩⟩

private lemma subInterval_eq_of_iff {inner₁ outer₁ inner₂ outer₂ : YoungDiagram} {ν : List ℕ}
    {a₁ b₁ a₂ b₂ : ℕ} (h₁ : a₁ < b₁) (h₂ : a₂ < b₂)
    (hiff : ∀ i ∈ ν, (a₁ ≤ inner₁.rowLen i ∧ outer₁.rowLen (i + 1) ≤ b₁) ↔
      (a₂ ≤ inner₂.rowLen i ∧ outer₂.rowLen (i + 1) ≤ b₂)) :
    subInterval inner₁ outer₁ ν a₁ b₁ = subInterval inner₂ outer₂ ν a₂ b₂ := by
  rw [subInterval_def, ite_eq_left_iff.mpr fun h ↦ absurd h₁ h,
    subInterval_def, ite_eq_left_iff.mpr fun h ↦ absurd h₂ h]
  exact List.filter_congr fun i hi ↦ decide_eq_decide.mpr (hiff i hi)

private lemma subInterval_restrictCols_self {ν : List ℕ} {a b : ℕ} (hab : a < b) :
    subInterval (restrictCols inner outer a b).1 (restrictCols inner outer a b).2
      (subInterval inner outer ν a b) 0 (b - a) = subInterval inner outer ν a b := by
  rw [subInterval_def, ite_eq_left_iff.mpr fun h ↦ absurd (Nat.sub_pos_of_lt hab) h]
  exact List.filter_eq_self.mpr fun _ hr ↦ by
    obtain ⟨_, _, _, _⟩ := mem_subInterval_iff.mp hr
    rw [restrictCols_snd, rowLen_restrictColsOuter]; simp; omega

private lemma isRepresentable_restrictCols_of_tight {ν : List ℕ}
    (hrep : IsRepresentable inner outer ν) {a b : ℕ} :
    IsRepresentable (restrictCols inner outer a b).1 (restrictCols inner outer a b).2
      (subInterval inner outer ν a b) := by
  obtain ⟨hadm, hbd⟩ := (isRepresentable_def _ _ _).mp hrep
  rw [isRepresentable_def, isAdmissibleSep_def]
  refine ⟨⟨((isAdmissibleSep_def _ _ _).mp hadm).1.sublist (subInterval_sublist _ _ _ _ _),
    fun i hi ↦ ?_⟩, fun c' d' hcd' ↦ ?_⟩
  · obtain ⟨_, hiν, _, _⟩ := mem_subInterval_iff.mp hi
    have := rowSupport_nonempty_iff.mp (((isAdmissibleSep_def _ _ _).mp hadm).2 i hiν)
    rw [rowSupport_nonempty_iff, restrictCols_fst, restrictCols_snd,
      rowLen_restrictColsInner, rowLen_restrictColsOuter]; omega
  · have hsub : List.Sublist
        (subInterval (restrictCols inner outer a b).1 (restrictCols inner outer a b).2
          (subInterval inner outer ν a b) c' d')
        (subInterval inner outer ν (a + c') (a + d')) := by
      conv_lhs => rw [subInterval_def, ite_eq_left_iff.mpr fun h ↦ absurd hcd' h]
      conv_rhs => rw [subInterval_def, ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h]
      refine List.Sublist.trans ?_ ((subInterval_sublist inner outer ν a b).filter
        fun i ↦ decide (a + c' ≤ inner.rowLen i ∧ outer.rowLen (i + 1) ≤ a + d'))
      rw [List.filter_congr fun i hi ↦ ?_]; obtain ⟨_, hiν, _, _⟩ := mem_subInterval_iff.mp hi
      have := rowSupport_nonempty_iff.mp (((isAdmissibleSep_def _ _ _).mp hadm).2 i hiν)
      simp only [restrictCols_fst, restrictCols_snd, rowLen_restrictColsInner,
        rowLen_restrictColsOuter, decide_eq_decide]; omega
    have := hsub.length_le.trans (hbd (a + c') (a + d') (by omega)); omega

private lemma isIrreducible_of_tightDecomp_blocks_nil {ν : List ℕ}
    (hrep : IsRepresentable inner outer ν) (hnil : (tightDecomp inner outer ν).blocks = []) :
    IsIrreducible inner outer ν := by
  obtain ⟨hadm, hbd⟩ := (isRepresentable_def _ _ _).mp hrep
  refine (isIrreducible_def _ _ _).mpr ⟨hadm, fun a b hab ↦
    lt_of_le_of_ne (hbd a b hab) fun heq ↦ ?_⟩
  have ha := Ico_subset_tightDecomp_blockUnion hrep heq (Set.mem_Ico.mpr ⟨le_rfl, hab⟩)
  rw [TightDecomp.mem_blockUnion, hnil] at ha; obtain ⟨_, hp, _⟩ := ha; exact List.not_mem_nil hp

private lemma leftDrop_rep_and_blocks {ν : List ℕ} (hirr : IsIrreducible inner outer ν) :
    let J := restrictCols inner outer 1 (outer.rowLen 0)
    IsRepresentable J.1 J.2 ν ∧ ((tightDecomp J.1 J.2 ν).blocks = [] ∨
      ∃ t, 0 < t ∧ t ≤ outer.rowLen 0 - 1 ∧ (tightDecomp J.1 J.2 ν).blocks = [(0, t)]) := by
  intro J; obtain ⟨hadm, hlt_irr⟩ := (isIrreducible_def _ _ _).mp hirr
  have hout_gt1 : ∀ i ∈ ν, 1 < outer.rowLen (i + 1) := fun i hi ↦ by
    by_contra hle
    have := List.length_pos_of_mem (mem_subInterval_iff.mpr
      ⟨Nat.zero_lt_one, hi, Nat.zero_le _, by omega⟩ : i ∈ subInterval inner outer ν 0 1)
    have := hlt_irr 0 1 Nat.zero_lt_one; omega
  have hsub_pos : ∀ c' d', 0 < c' → c' < d' →
      subInterval J.1 J.2 ν c' d' = subInterval inner outer ν (1 + c') (1 + d') :=
    fun c' d' hc hcd ↦ subInterval_eq_of_iff hcd (by omega) fun i hi ↦ by
      have := hout_gt1 i hi; have hanti := outer.rowLen_anti 0 (i + 1) (Nat.zero_le _)
      have hsupp := rowSupport_nonempty_iff.mp (((isAdmissibleSep_def _ _ _).mp hadm).2 i hi)
      simp only [J, restrictCols_fst, restrictCols_snd, rowLen_restrictColsInner,
        rowLen_restrictColsOuter, min_eq_left hanti,
        min_eq_left (le_of_lt (lt_of_lt_of_le hsupp hanti))]; omega
  have hsub_zero : ∀ d', 0 < d' →
      subInterval J.1 J.2 ν 0 d' = subInterval inner outer ν 0 (1 + d') :=
    fun d' hd ↦ subInterval_eq_of_iff hd (by omega) fun i hi ↦ by
      have := hout_gt1 i hi; have hanti := outer.rowLen_anti 0 (i + 1) (Nat.zero_le _)
      simp only [J, restrictCols_fst, restrictCols_snd, rowLen_restrictColsInner,
        rowLen_restrictColsOuter, min_eq_left hanti, Nat.zero_le, true_and]; omega
  have hrep : IsRepresentable J.1 J.2 ν := by
    rw [isRepresentable_def, isAdmissibleSep_def]
    refine ⟨⟨((isAdmissibleSep_def _ _ _).mp hadm).1, fun i hi ↦ ?_⟩, fun c' d' hcd' ↦ ?_⟩
    · have := hout_gt1 i hi; have := outer.rowLen_anti 0 (i + 1) (Nat.zero_le _)
      have := rowSupport_nonempty_iff.mp (((isAdmissibleSep_def _ _ _).mp hadm).2 i hi)
      rw [rowSupport_nonempty_iff, restrictCols_fst, restrictCols_snd,
        rowLen_restrictColsInner, rowLen_restrictColsOuter]; omega
    · rcases Nat.eq_zero_or_pos c' with rfl | hc'
      · rw [hsub_zero d' hcd']; have := hlt_irr 0 (1 + d') (by omega); omega
      · rw [hsub_pos c' d' hc' hcd']; have := hlt_irr (1 + c') (1 + d') (by omega); omega
  refine ⟨hrep, ?_⟩; let d := tightDecomp J.1 J.2 ν
  have hp0 : ∀ p ∈ d.blocks, p.1 = 0 := fun p hp ↦ by
    by_contra hne; have hne_b := d.nonempty_block p hp
    have ht := tightDecomp_blocks_tight hrep p hp
    rw [hsub_pos p.1 p.2 (Nat.pos_of_ne_zero hne) hne_b] at ht
    have := hlt_irr (1 + p.1) (1 + p.2) (by omega); omega
  match hbl : d.blocks with
  | [] => exact Or.inl rfl
  | [p] =>
    have hp := hbl ▸ List.mem_cons_self; have hp1 := hp0 p hp; have := d.nonempty_block p hp
    have hle_b := d.le_bound p hp; rw [rowLen_restrictColsOuter_zero le_rfl] at hle_b
    exact Or.inr ⟨p.2, by omega, hle_b, congrArg (· :: []) (Prod.ext hp1 rfl)⟩
  | _ :: q :: _ =>
    have := (List.pairwise_cons.mp (hbl ▸ d.ordered)).1 q List.mem_cons_self
    have := hp0 q (hbl ▸ List.mem_cons_of_mem _ List.mem_cons_self); omega

private lemma rightDrop_rep_and_blocks {ν : List ℕ} (hirr : IsIrreducible inner outer ν)
    (hM : 2 ≤ outer.rowLen 0) :
    let M := outer.rowLen 0; let J := restrictCols inner outer 0 (M - 1)
    IsRepresentable J.1 J.2 ν ∧ ((tightDecomp J.1 J.2 ν).blocks = [] ∨
      ∃ s, s < M - 1 ∧ (tightDecomp J.1 J.2 ν).blocks = [(s, M - 1)]) := by
  intro M J; obtain ⟨hadm, hlt_irr⟩ := (isIrreducible_def _ _ _).mp hirr
  have hin_lt : ∀ i ∈ ν, inner.rowLen i < M - 1 := fun i hi ↦ by
    by_contra hge
    have := List.length_pos_of_mem (mem_subInterval_iff.mpr
      ⟨by omega, hi, by omega, outer.rowLen_anti 0 (i + 1) (Nat.zero_le _)⟩ :
      i ∈ subInterval inner outer ν (M - 1) M)
    have := hlt_irr (M - 1) M (by omega); omega
  have hsub_lt : ∀ c' d', c' < d' → d' < M - 1 →
      subInterval J.1 J.2 ν c' d' = subInterval inner outer ν c' d' :=
    fun c' d' hcd hd ↦ subInterval_eq_of_iff hcd hcd fun i hi ↦ by
      simp only [J, restrictCols_fst, restrictCols_snd, rowLen_restrictColsInner,
        rowLen_restrictColsOuter, Nat.sub_zero, min_eq_left (le_of_lt (hin_lt i hi))]; omega
  have hsub_ge : ∀ c' d', c' < M - 1 → M - 1 ≤ d' →
      subInterval J.1 J.2 ν c' d' = subInterval inner outer ν c' M :=
    fun c' d' hc hd ↦ subInterval_eq_of_iff (by omega) (by omega) fun i hi ↦ by
      have := outer.rowLen_anti 0 (i + 1) (Nat.zero_le _)
      simp only [J, restrictCols_fst, restrictCols_snd, rowLen_restrictColsInner,
        rowLen_restrictColsOuter, Nat.sub_zero, min_eq_left (le_of_lt (hin_lt i hi))]; omega
  have hrep : IsRepresentable J.1 J.2 ν := by
    rw [isRepresentable_def, isAdmissibleSep_def]
    refine ⟨⟨((isAdmissibleSep_def _ _ _).mp hadm).1, fun i hi ↦ ?_⟩, fun c' d' hcd' ↦ ?_⟩
    · have := hin_lt i hi
      have := rowSupport_nonempty_iff.mp (((isAdmissibleSep_def _ _ _).mp hadm).2 i hi)
      rw [rowSupport_nonempty_iff, restrictCols_fst, restrictCols_snd,
        rowLen_restrictColsInner, rowLen_restrictColsOuter]; omega
    · by_cases hd' : d' < M - 1
      · rw [hsub_lt c' d' hcd' hd']; exact le_of_lt (hlt_irr c' d' hcd')
      · by_cases hc' : c' < M - 1
        · rw [hsub_ge c' d' hc' (not_lt.mp hd')]; have := hlt_irr c' M (by omega); omega
        · have hnil : subInterval J.1 J.2 ν c' d' = [] := by
            rw [subInterval_def, ite_eq_left_iff.mpr fun h ↦ absurd hcd' h, List.filter_eq_nil_iff]
            intro i hi hsat; have := hin_lt i hi
            simp only [J, restrictCols_fst, rowLen_restrictColsInner, Nat.sub_zero,
              decide_eq_true_eq] at hsat; omega
          rw [hnil, List.length_nil]; exact Nat.zero_le _
  refine ⟨hrep, ?_⟩; let d := tightDecomp J.1 J.2 ν
  have hp2 : ∀ p ∈ d.blocks, p.2 = M - 1 := fun p hp ↦ by
    have hle_b := d.le_bound p hp
    rw [rowLen_restrictColsOuter_zero (by omega), Nat.sub_zero] at hle_b
    by_contra hne; have ht := tightDecomp_blocks_tight hrep p hp
    rw [hsub_lt p.1 p.2 (d.nonempty_block p hp) (by omega)] at ht
    have := hlt_irr p.1 p.2 (d.nonempty_block p hp); omega
  match hbl : d.blocks with
  | [] => exact Or.inl rfl
  | [p] =>
    have hp := hbl ▸ List.mem_cons_self; have hp2' := hp2 p hp; have := d.nonempty_block p hp
    exact Or.inr ⟨p.1, by omega, congrArg (· :: []) (Prod.ext rfl hp2')⟩
  | p :: q :: _ =>
    have := (List.pairwise_cons.mp (hbl ▸ d.ordered)).1 q List.mem_cons_self
    have := d.nonempty_block q (hbl ▸ List.mem_cons_of_mem _ List.mem_cons_self)
    have := hp2 p (hbl ▸ List.mem_cons_self)
    have := hp2 q (hbl ▸ List.mem_cons_of_mem _ List.mem_cons_self); omega

private lemma colZero_zeroPure_of_pos (hnec : HasNoEmptyCols inner outer)
    (hconn : SchurQ.IsConnectedDiagram (outer.cells \ inner.cells)) {ν : List ℕ}
    (hirr : IsIrreducible inner outer ν) (T : RPP12Fiber inner outer ν)
    (hpos : 0 < T.1.pureZeroCols.card) : T.1.toTwelveTable.colType 0 = .zeroPure := by
  have hne := Finset.card_pos.mp hpos; let q := T.1.pureZeroCols.min' hne
  obtain ⟨hqM, hq0⟩ := BoundedSkewRPP.mem_pureZeroCols.mp (Finset.min'_mem _ hne)
  rcases Nat.eq_zero_or_pos q with hq_eq | hq_pos
  · exact hq_eq ▸ hq0
  · have hmix : ∀ k, 0 ≤ k → k < q → T.1.toTwelveTable.colType k = .mixed := fun k _ hk ↦ by
      have hkM : k < outer.rowLen 0 := lt_trans hk hqM
      cases hc : T.1.toTwelveTable.colType k with
      | empty => exact absurd hc (T.1.colType_ne_empty_of_hasNoEmptyCols hnec hkM)
      | zeroPure =>
        have := Finset.min'_le _ k (BoundedSkewRPP.mem_pureZeroCols.mpr ⟨hkM, hc⟩); omega
      | onePure =>
        have := pureZero_lt_pureOne_of_isIrreducible hnec hconn hirr T (Finset.min'_mem _ hne)
          (BoundedSkewRPP.mem_pureOneCols.mpr ⟨hkM, hc⟩); omega
      | mixed => rfl
    exact False.elim <| not_all_mixed_subInterval hirr T hq_pos hqM.le hmix fun k _ hk ↦
      ⟨Nat.zero_le _, outer_rowLen_le_of_mixed_lt_zeroPure T.1 hk (hmix k (Nat.zero_le _) hk) hq0⟩

private lemma colLast_onePure_of_lt (hnec : HasNoEmptyCols inner outer)
    (hconn : SchurQ.IsConnectedDiagram (outer.cells \ inner.cells)) {ν : List ℕ}
    (hirr : IsIrreducible inner outer ν) (T : RPP12Fiber inner outer ν)
    (hlt : T.1.pureZeroCols.card < outer.rowLen 0 - ν.length) :
    T.1.toTwelveTable.colType (outer.rowLen 0 - 1) = .onePure := by
  have hsum := T.1.card_pureZeroCols_add_pureOneCols hnec; rw [T.2] at hsum
  have hne : T.1.pureOneCols.Nonempty := Finset.card_pos.mp (by omega)
  let q := T.1.pureOneCols.max' hne
  obtain ⟨hqM, hq1⟩ := BoundedSkewRPP.mem_pureOneCols.mp (Finset.max'_mem _ hne)
  rcases eq_or_lt_of_le (Nat.le_sub_one_of_lt hqM) with hq_eq | hq_lt
  · exact hq_eq ▸ hq1
  · have hmix : ∀ k, q + 1 ≤ k → k < outer.rowLen 0 → T.1.toTwelveTable.colType k = .mixed :=
      fun k _ hkM ↦ by
      cases hc : T.1.toTwelveTable.colType k with
      | empty => exact absurd hc (T.1.colType_ne_empty_of_hasNoEmptyCols hnec hkM)
      | onePure =>
        have := Finset.le_max' _ k (BoundedSkewRPP.mem_pureOneCols.mpr ⟨hkM, hc⟩); omega
      | zeroPure =>
        have := pureZero_lt_pureOne_of_isIrreducible hnec hconn hirr T
          (BoundedSkewRPP.mem_pureZeroCols.mpr ⟨hkM, hc⟩) (Finset.max'_mem _ hne); omega
      | mixed => rfl
    exact False.elim <| not_all_mixed_subInterval hirr T (by omega) le_rfl hmix fun k hk1 hkM ↦
      ⟨inner_rowLen_ge_of_onePure_lt_mixed T.1 (by omega) hq1 (hmix k hk1 hkM),
       outer.rowLen_anti 0 _ (Nat.zero_le _)⟩

/-- Restricting `U ∈ RPP12Fiber inner outer ν` to a tight interval `[a, b)` gives
`subInterval inner outer ν a b` as its `nrList`. -/
theorem nrList_restrictCols_of_tight {ν : List ℕ} (U : RPP12Fiber inner outer ν) {a b : ℕ}
    (hab : a < b) (hb : b ≤ outer.rowLen 0)
    (htight : (subInterval inner outer ν a b).length = b - a) :
    (U.1.restrictCols a b).nrList = subInterval inner outer ν a b := by
  rw [BoundedSkewRPP.nrList_restrictCols _ hb, List.filter_eq_self.mpr fun k hk ↦ by
    rw [List.mem_range'] at hk
    exact decide_eq_true (colType_and_sep_of_tight U hab htight (by omega) (by omega)).1]
  refine List.ext_getElem (by rw [List.length_map, List.length_range', htight]) fun idx _ _ ↦ ?_
  rw [List.getElem_map, List.getElem_range']
  simpa using (colType_and_sep_of_tight U hab htight (j := a + idx) (by omega) (by omega)).2

/-- Row-weakness across a cut `t` when `[0, t)` is a tight block filled by `TL`. -/
theorem glue_leftTight_cross {ν : List ℕ} (hrep : IsRepresentable inner outer ν)
    {t : ℕ} (ht0 : 0 < t) (htight : (subInterval inner outer ν 0 t).length = t)
    (TL : BoundedSkewRPP 2 (restrictCols inner outer 0 t).1 (restrictCols inner outer 0 t).2)
    (hTL : TL.nrList = subInterval inner outer ν 0 t)
    (TR : BoundedSkewRPP 2 (restrictCols inner outer t (outer.rowLen 0)).1
      (restrictCols inner outer t (outer.rowLen 0)).2)
    {i j₁ j₂ : ℕ} (h1t : j₁ < t) (ht2 : t ≤ j₂) (h₁ : (i, j₁) ∉ inner) (h₂ : (i, j₂) ∈ outer) :
    TL.1 i j₁ ≤ TR.1 i (j₂ - t) := by
  have hsub_eq := subInterval_restrictCols_self (inner := inner) (outer := outer) (ν := ν) ht0
  rw [Nat.sub_zero] at hsub_eq
  have hte := entry_eq_of_tight ⟨TL, hTL⟩ ht0 (by rw [hsub_eq, Nat.sub_zero]; exact htight)
    (mem_restrictCols_left_sdiff h1t ht2 h₁ h₂) (Nat.zero_le _) h1t
  simp only [hsub_eq, Nat.sub_zero] at hte; rw [hte]; split_ifs with hle
  · exfalso
    have hpw := ((isAdmissibleSep_def _ _ _).mp
      (subInterval_isAdmissibleSep ((isRepresentable_def _ _ _).mp hrep).1 0 t)).1
    have hlast_le : (subInterval inner outer ν 0 t)[t - 1]'(by omega) ≤
        (subInterval inner outer ν 0 t)[j₁]'(by omega) :=
      if h : j₁ = t - 1 then by subst h; exact le_rfl
      else List.pairwise_iff_getElem.mp hpw j₁ (t - 1) (by omega) (by omega) (by omega)
    exact notMem_sdiff_right_of_tight ht0 (by simpa using htight) (x := i)
      (by simp only [htight]; omega) (Finset.mem_sdiff.mpr ⟨outer.up_left_mem le_rfl ht2 h₂,
        fun hin ↦ h₁ (inner.up_left_mem le_rfl h1t.le hin)⟩)
  · exact Nat.zero_le _

/-- Row-weakness across a cut `s` when `[s, outer.rowLen 0)` is a tight block filled by `TR`. -/
theorem glue_rightTight_cross {ν : List ℕ} (hrep : IsRepresentable inner outer ν)
    {s : ℕ} (hs0 : 0 < s) (hsM : s < outer.rowLen 0)
    (htight : (subInterval inner outer ν s (outer.rowLen 0)).length = outer.rowLen 0 - s)
    (TL : BoundedSkewRPP 2 (restrictCols inner outer 0 s).1 (restrictCols inner outer 0 s).2)
    (TR : BoundedSkewRPP 2 (restrictCols inner outer s (outer.rowLen 0)).1
      (restrictCols inner outer s (outer.rowLen 0)).2)
    (hTR : TR.nrList = subInterval inner outer ν s (outer.rowLen 0))
    {i j₁ j₂ : ℕ} (h1s : j₁ < s) (hs2 : s ≤ j₂) (h₁ : (i, j₁) ∉ inner) (h₂ : (i, j₂) ∈ outer) :
    TL.1 i j₁ ≤ TR.1 i (j₂ - s) := by
  have hj2M := (YoungDiagram.mem_iff_lt_rowLen.mp h₂).trans_le
    (outer.rowLen_anti 0 i (Nat.zero_le _))
  have hsub_eq := subInterval_restrictCols_self (inner := inner) (outer := outer) (ν := ν) hsM
  have hte := entry_eq_of_tight ⟨TR, hTR⟩ (by omega : 0 < outer.rowLen 0 - s)
    (by rw [hsub_eq, Nat.sub_zero]; exact htight)
    (mem_restrictCols_right_sdiff h1s hs2 h₁ h₂) (Nat.zero_le _) (by omega)
  simp only [hsub_eq, Nat.sub_zero] at hte; rw [hte]; split_ifs with hle
  · have := TL.entry_lt (mem_restrictCols_left_sdiff h1s hs2 h₁ h₂); omega
  · exfalso
    have hpw := ((isAdmissibleSep_def _ _ _).mp
      (subInterval_isAdmissibleSep ((isRepresentable_def _ _ _).mp hrep).1 s (outer.rowLen 0))).1
    have hle0 : (subInterval inner outer ν s (outer.rowLen 0))[j₂ - s]'(by omega) ≤
        (subInterval inner outer ν s (outer.rowLen 0))[0]'(by omega) :=
      if h : j₂ - s = 0 then by simp [h]
      else List.pairwise_iff_getElem.mp hpw 0 (j₂ - s) (by omega) (by omega) (by omega)
    exact notMem_sdiff_left_of_tight hsM htight hs0 (x := i) (by omega)
      (Finset.mem_sdiff.mpr ⟨outer.up_left_mem le_rfl (by omega : s - 1 ≤ j₂) h₂,
        fun hin ↦ h₁ (inner.up_left_mem le_rfl (by omega : j₁ ≤ s - 1) hin)⟩)

private lemma decompConcat_singleton {ν : List ℕ} (hrep : IsRepresentable inner outer ν)
    {a b : ℕ} (hbl : (tightDecomp inner outer ν).blocks = [(a, b)]) :
    ν = intersectInterval inner outer ν 0 a ++ subInterval inner outer ν a b ++
      intersectInterval inner outer ν b (outer.rowLen 0) :=
  (tightDecomp_concat_eq hrep).trans <| by
    have : ∀ (d : TightDecomp (outer.rowLen 0)), d.blocks = [(a, b)] →
        decompConcat inner outer ν d = intersectInterval inner outer ν 0 a ++
          subInterval inner outer ν a b ++ intersectInterval inner outer ν b (outer.rowLen 0) := by
      rintro ⟨_, _, _, _⟩ rfl; rw [decompConcat_def]
      simp [TightDecomp.compStart_def, TightDecomp.compEnd_def, List.finRange_succ]
    exact this _ hbl

private lemma allMixed_fiber_existsUnique {ν : List ℕ} (hle : inner ≤ outer)
    (hnec : HasNoEmptyCols inner outer) (hrep : IsRepresentable inner outer ν)
    (hlen : ν.length = outer.rowLen 0) :
    ∃! T : RPP12Fiber inner outer ν, T.1.pureZeroCols.card = 0 := by
  obtain ⟨T0, hT0, hT0_u⟩ := existsUnique_rpp12_of_allMixed hle hrep hlen
  have hT0_z : T0.pureZeroCols.card = 0 := by
    have := T0.card_pureZeroCols_add_pureOneCols hnec; rw [hT0, hlen] at this; omega
  exact ⟨⟨T0, hT0⟩, hT0_z, fun U _ ↦ Subtype.ext (hT0_u U.1 U.2)⟩

private lemma entry_eq_one_of_singleCol (hnec : HasNoEmptyCols inner outer)
    (hM1 : outer.rowLen 0 = 1) (T : RPP12Fiber inner outer []) (h0 : T.1.pureZeroCols.card = 0)
    {i : ℕ} (hc : (i, 0) ∈ outer.cells \ inner.cells) : T.1.1 i 0 = 1 := by
  have := T.1.card_pureZeroCols_add_pureOneCols hnec; rw [T.2, List.length_nil] at this
  obtain ⟨k, hk⟩ := Finset.card_pos.mp (by omega : 0 < T.1.pureOneCols.card)
  obtain ⟨hkM, hk1⟩ := BoundedSkewRPP.mem_pureOneCols.mp hk
  have h1p : T.1.toTwelveTable.colType 0 = .onePure := (show k = 0 by omega) ▸ hk1
  simpa only [BoundedSkewRPP.toTwelveTable_apply] using
    ((T.1.toTwelveTable.colType_eq_onePure_iff 0).mp h1p).2 i hc

private lemma entry_eq_zero_of_singleCol (hM1 : outer.rowLen 0 = 1)
    (T : BoundedSkewRPP 2 inner outer) (hpos : 0 < T.pureZeroCols.card)
    {i : ℕ} (hc : (i, 0) ∈ outer.cells \ inner.cells) : T.1 i 0 = 0 := by
  obtain ⟨k, hk⟩ := Finset.card_pos.mp hpos
  obtain ⟨hkM, hk0⟩ := BoundedSkewRPP.mem_pureZeroCols.mp hk
  have h0p : T.toTwelveTable.colType 0 = .zeroPure := (show k = 0 by omega) ▸ hk0
  simpa only [BoundedSkewRPP.toTwelveTable_apply] using
    ((T.toTwelveTable.colType_eq_zeroPure_iff 0).mp h0p).2 i hc

private lemma singleCol_constOne_existsUnique (hle : inner ≤ outer)
    (hnec : HasNoEmptyCols inner outer) (hM1 : outer.rowLen 0 = 1) :
    ∃! T : RPP12Fiber inner outer [], T.1.pureZeroCols.card = 0 := by
  refine ⟨⟨constOneRPP hle, by
      rw [BoundedSkewRPP.nrList_eq_map_filter, List.map_eq_nil_iff, List.filter_eq_nil_iff]
      exact fun k hk ↦ by simp [constOneRPP_colType hle hnec (List.mem_range.mp hk)]⟩,
    by
      dsimp only; rw [BoundedSkewRPP.pureZeroCols_def, Finset.card_eq_zero,
        Finset.filter_eq_empty_iff]
      exact fun k hk ↦ by simp [constOneRPP_colType hle hnec (Finset.mem_range.mp hk)],
    fun U hU ↦ RPP12Fiber.ext fun i j hc ↦ ?_⟩
  obtain rfl : j = 0 := by
    have := (mem_sdiff_iff_rowLen.mp hc).2; have := outer.rowLen_anti 0 i (Nat.zero_le _); omega
  rw [entry_eq_one_of_singleCol hnec hM1 U hU hc]
  change 1 = if (i, 0) ∈ _ then 1 else 0; simp only [hc, ↓reduceIte]

private lemma singleCol_constZero_existsUnique (hle : inner ≤ outer)
    (hnec : HasNoEmptyCols inner outer) (hM1 : outer.rowLen 0 = 1) :
    ∃! T : RPP12Fiber inner outer [], T.1.pureZeroCols.card = 1 := by
  refine ⟨⟨constZeroRPP hle, by
      rw [BoundedSkewRPP.nrList_eq_map_filter, List.map_eq_nil_iff, List.filter_eq_nil_iff]
      exact fun k hk ↦ by simp [constZeroRPP_colType hle hnec (List.mem_range.mp hk)]⟩,
    by
      dsimp only; rw [BoundedSkewRPP.pureZeroCols_def, Finset.filter_true_of_mem
        fun k hk ↦ constZeroRPP_colType hle hnec (Finset.mem_range.mp hk), Finset.card_range, hM1],
    fun U hU ↦ RPP12Fiber.ext fun i j hc ↦ ?_⟩
  obtain rfl : j = 0 := by
    have := (mem_sdiff_iff_rowLen.mp hc).2; have := outer.rowLen_anti 0 i (Nat.zero_le _); omega
  exact (entry_eq_zero_of_singleCol hM1 U.1 (by omega) hc).trans (constZeroRPP_apply hle i 0).symm

private lemma restrictCols_nrList_nil_of_ne_mixed (T : BoundedSkewRPP 2 inner outer) {a b : ℕ}
    (hb : b ≤ outer.rowLen 0) (hba : b = a + 1) (hne : T.toTwelveTable.colType a ≠ .mixed) :
    (T.restrictCols a b).nrList = [] := by
  rw [T.nrList_restrictCols hb, List.map_eq_nil_iff, List.filter_eq_nil_iff]
  intro k hk; rw [List.mem_range'] at hk
  simp only [show k = a by omega, decide_eq_true_eq]; exact hne

private lemma existsUnique_glueCols {ν νL νR : List ℕ} {c mL mR : ℕ}
    (hle : inner ≤ outer) (hc : c ≤ outer.rowLen 0) (hcat : ν = νL ++ νR)
    (hL : ∃! TL : RPP12Fiber (restrictCols inner outer 0 c).1
        (restrictCols inner outer 0 c).2 νL, TL.1.pureZeroCols.card = mL)
    (hR : ∃! TR : RPP12Fiber (restrictCols inner outer c (outer.rowLen 0)).1
        (restrictCols inner outer c (outer.rowLen 0)).2 νR, TR.1.pureZeroCols.card = mR)
    (hcross : ∀ (TL : RPP12Fiber (restrictCols inner outer 0 c).1
          (restrictCols inner outer 0 c).2 νL)
        (TR : RPP12Fiber (restrictCols inner outer c (outer.rowLen 0)).1
          (restrictCols inner outer c (outer.rowLen 0)).2 νR),
      TL.1.pureZeroCols.card = mL → TR.1.pureZeroCols.card = mR →
      ∀ {i j₁ j₂}, j₁ < c → c ≤ j₂ → (i, j₁) ∉ inner → (i, j₂) ∈ outer →
        TL.1.1 i j₁ ≤ TR.1.1 i (j₂ - c))
    (hsplit : ∀ U : RPP12Fiber inner outer ν, U.1.pureZeroCols.card = mL + mR →
      (U.1.restrictCols 0 c).nrList = νL ∧ (U.1.restrictCols 0 c).pureZeroCols.card = mL) :
    ∃! T : RPP12Fiber inner outer ν, T.1.pureZeroCols.card = mL + mR := by
  obtain ⟨⟨TL, hTL⟩, hTLm, hTL_u⟩ := hL; obtain ⟨⟨TR, hTR⟩, hTRm, hTR_u⟩ := hR
  have hcr := fun {i j₁ j₂} ↦
    hcross ⟨TL, hTL⟩ ⟨TR, hTR⟩ hTLm hTRm (i := i) (j₁ := j₁) (j₂ := j₂)
  refine ⟨⟨glueCols hle TL TR hcr, by
      rw [(glueCols hle TL TR hcr).nrList_eq_append_restrictCols hc,
        glueCols_restrictCols_left, glueCols_restrictCols_right, hTL, hTR]; exact hcat.symm⟩,
    by dsimp only; rw [(glueCols hle TL TR hcr).card_pureZeroCols_eq_add_restrictCols hc,
      glueCols_restrictCols_left, glueCols_restrictCols_right, hTLm, hTRm],
    fun U hUm ↦ Subtype.ext ?_⟩
  obtain ⟨hUL_nr, hUL_m⟩ := hsplit U hUm
  have hUR_nr : (U.1.restrictCols c (outer.rowLen 0)).nrList = νR := by
    have hsp := U.1.nrList_eq_append_restrictCols hc
    rw [U.2, hUL_nr] at hsp; exact List.append_cancel_left (hsp.symm.trans hcat)
  have hUR_m : (U.1.restrictCols c (outer.rowLen 0)).pureZeroCols.card = mR := by
    have := U.1.card_pureZeroCols_eq_add_restrictCols hc; omega
  exact ext_of_restrictCols
    ((congrArg Subtype.val (hTL_u ⟨U.1.restrictCols 0 c, hUL_nr⟩ hUL_m)).trans
      (glueCols_restrictCols_left hle TL TR hcr).symm)
    ((congrArg Subtype.val (hTR_u ⟨U.1.restrictCols c (outer.rowLen 0), hUR_nr⟩ hUR_m)).trans
      (glueCols_restrictCols_right hle TL TR hcr).symm)

/-- **Theorem 7.5**: for a connected skew diagram `outer / inner` with no empty columns
and an irreducible separator partition `ν`, for every `m ≤ outer.rowLen 0 - ν.length` there is a
unique 12-rpp `T ∈ RPP12Fiber inner outer ν` having `m` `0`-pure columns. -/
theorem existsUnique_rpp12_of_isIrreducible {ν : List ℕ} {m : ℕ} (hle : inner ≤ outer)
    (hnec : HasNoEmptyCols inner outer)
    (hconn : SchurQ.IsConnectedDiagram (outer.cells \ inner.cells))
    (hirr : IsIrreducible inner outer ν) (hm : m ≤ outer.rowLen 0 - ν.length) :
    ∃! T : RPP12Fiber inner outer ν, T.1.pureZeroCols.card = m := by
  induction hM_eq : outer.rowLen 0 using Nat.strong_induction_on generalizing inner outer ν m with
  | ind M ih =>
    have hM_pos : 0 < M := by
      obtain ⟨⟨i, _⟩, hc⟩ := ((isConnectedDiagram_sdiff_iff inner outer).mp hconn).1
      have := (mem_sdiff_iff_rowLen.mp hc).2; have := outer.rowLen_anti 0 i (Nat.zero_le _); omega
    have hν_lt : ν.length < M := hM_eq ▸ length_lt_rowLen_zero_of_isIrreducible hirr (by omega)
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hM_pos) with hM1 | hM2
    · obtain rfl : ν = [] := List.eq_nil_of_length_eq_zero (by omega)
      rcases Nat.eq_zero_or_pos m with rfl | hmpos
      · exact singleCol_constOne_existsUnique hle hnec (by omega)
      · exact (show m = 1 by omega) ▸ singleCol_constZero_existsUnique hle hnec (by omega)
    · have hM_ge2 : 2 ≤ outer.rowLen 0 := by omega
      rcases Nat.eq_zero_or_pos m with rfl | hmpos
      · let J := restrictCols inner outer 0 (outer.rowLen 0 - 1)
        have hJM : J.2.rowLen 0 = M - 1 := by
          rw [rowLen_restrictColsOuter_zero (Nat.sub_le _ _), Nat.sub_zero, hM_eq]
        have hJle := restrictColsInner_le_restrictColsOuter (a := 0) (b := outer.rowLen 0 - 1) hle
        have hJnec := restrictCols_hasNoEmptyCols (a := 0) (b := outer.rowLen 0 - 1) hnec
        have hJconn := restrictCols_isConnectedDiagram (a := 0) (b := outer.rowLen 0 - 1)
          (by omega) (Nat.sub_le _ _) hnec hconn
        obtain ⟨hJrep, hJbl⟩ := rightDrop_rep_and_blocks hirr hM_ge2
        change IsRepresentable J.1 J.2 ν at hJrep
        have hJ_uniq : ∃! TJ : RPP12Fiber J.1 J.2 ν, TJ.1.pureZeroCols.card = 0 := by
          rcases hJbl with hnil | ⟨s, hs_lt, hbl⟩
          · exact ih (M - 1) (by omega) hJle hJnec hJconn
              (isIrreducible_of_tightDecomp_blocks_nil hJrep hnil) (Nat.zero_le _) hJM
          · have hJM' : J.2.rowLen 0 = outer.rowLen 0 - 1 := by omega
            have hbl' : (tightDecomp J.1 J.2 ν).blocks = [(s, J.2.rowLen 0)] :=
              hbl.trans (by rw [hJM'])
            have hs_tight : (subInterval J.1 J.2 ν s (J.2.rowLen 0)).length = J.2.rowLen 0 - s :=
              tightDecomp_blocks_tight hJrep (s, J.2.rowLen 0) (by rw [hbl']; simp)
            have hcat := decompConcat_singleton hJrep hbl'
            rw [show intersectInterval J.1 J.2 ν (J.2.rowLen 0) (J.2.rowLen 0) = [] by
              rw [intersectInterval_def]; simp, List.append_nil] at hcat
            rcases Nat.eq_zero_or_pos s with rfl | hs_pos
            · rw [show intersectInterval J.1 J.2 ν 0 0 = [] by rw [intersectInterval_def]; simp,
                List.nil_append] at hcat
              exact allMixed_fiber_existsUnique hJle hJnec hJrep (by rw [hcat]; omega)
            · have hsJ : s < J.2.rowLen 0 := by omega
              have hJL_irr : IsIrreducible (restrictCols J.1 J.2 0 s).1
                  (restrictCols J.1 J.2 0 s).2 (intersectInterval J.1 J.2 ν 0 s) := by
                have h0 := tightDecomp_component_isIrreducible hJrep 0 (Nat.zero_le _)
                have he0 := (tightDecomp J.1 J.2 ν).compEnd_of_lt (k := 0) (by rw [hbl']; simp)
                rw [show (tightDecomp J.1 J.2 ν).blocks[0]'(by rw [hbl']; simp) =
                  (s, J.2.rowLen 0) by simp [hbl']] at he0; simpa [he0] using h0
              refine existsUnique_glueCols (c := s) (mL := 0) (mR := 0) hJle hsJ.le hcat
                (ih s (by omega) (restrictColsInner_le_restrictColsOuter hJle)
                  (restrictCols_hasNoEmptyCols hJnec)
                  (restrictCols_isConnectedDiagram hs_pos hsJ.le hJnec hJconn) hJL_irr
                  (Nat.zero_le _) (by rw [rowLen_restrictColsOuter_zero hsJ.le, Nat.sub_zero]))
                (allMixed_fiber_existsUnique (restrictColsInner_le_restrictColsOuter hJle)
                  (restrictCols_hasNoEmptyCols hJnec)
                  (isRepresentable_restrictCols_of_tight hJrep (a := s) (b := J.2.rowLen 0))
                  (by rw [rowLen_restrictColsOuter_zero le_rfl]; exact hs_tight))
                (fun TL TR _ _ ↦ glue_rightTight_cross hJrep hs_pos hsJ hs_tight TL.1 TR.1 TR.2)
                fun U hU0 ↦ ?_
              have hsp := U.1.nrList_eq_append_restrictCols hsJ.le
              rw [U.2, nrList_restrictCols_of_tight U hsJ le_rfl hs_tight] at hsp
              have := U.1.card_pureZeroCols_eq_add_restrictCols hsJ.le
              exact ⟨List.append_cancel_right (hsp.symm.trans hcat), by omega⟩
        refine existsUnique_glueCols (c := outer.rowLen 0 - 1) (mL := 0) (mR := 0) hle
          (Nat.sub_le _ _) (List.append_nil ν).symm hJ_uniq
          (singleCol_constOne_existsUnique (restrictColsInner_le_restrictColsOuter hle)
            (restrictCols_hasNoEmptyCols hnec)
            (by rw [rowLen_restrictColsOuter_zero le_rfl]; omega))
          (fun TL TR _ hTR0 {i j₁ j₂} h1 h2 hi1 ho2 ↦ ?_) fun U hU0 ↦ ?_
        · have hj2M := (YoungDiagram.mem_iff_lt_rowLen.mp ho2).trans_le
            (outer.rowLen_anti 0 i (Nat.zero_le _))
          have h1R : (restrictCols inner outer (outer.rowLen 0 - 1)
              (outer.rowLen 0)).2.rowLen 0 = 1 := by
            rw [rowLen_restrictColsOuter_zero le_rfl]; omega
          have := TL.1.entry_lt (mem_restrictCols_left_sdiff h1 h2 hi1 ho2)
          have h0eq : j₂ - (outer.rowLen 0 - 1) = 0 := by omega
          have hc2 := mem_restrictCols_right_sdiff h1 h2 hi1 ho2; rw [h0eq] at hc2
          rw [h0eq, entry_eq_one_of_singleCol (restrictCols_hasNoEmptyCols hnec) h1R TR hTR0 hc2]
          omega
        · have hsp := U.1.nrList_eq_append_restrictCols (Nat.sub_le (outer.rowLen 0) 1)
          rw [U.2, restrictCols_nrList_nil_of_ne_mixed U.1 le_rfl (by omega) (by
            rw [colLast_onePure_of_lt hnec hconn hirr U (by omega)]; simp), List.append_nil] at hsp
          have := U.1.card_pureZeroCols_eq_add_restrictCols (Nat.sub_le (outer.rowLen 0) 1)
          exact ⟨hsp.symm, by omega⟩
      · let J := restrictCols inner outer 1 (outer.rowLen 0)
        have hJM : J.2.rowLen 0 = M - 1 := by rw [rowLen_restrictColsOuter_zero le_rfl, hM_eq]
        have hJle := restrictColsInner_le_restrictColsOuter (a := 1) (b := outer.rowLen 0) hle
        have hJnec := restrictCols_hasNoEmptyCols (a := 1) (b := outer.rowLen 0) hnec
        have hJconn := restrictCols_isConnectedDiagram (a := 1) (b := outer.rowLen 0)
          (by omega) le_rfl hnec hconn
        obtain ⟨hJrep, hJbl⟩ := leftDrop_rep_and_blocks hirr
        change IsRepresentable J.1 J.2 ν at hJrep
        have hJ_uniq : ∃! TJ : RPP12Fiber J.1 J.2 ν, TJ.1.pureZeroCols.card = m - 1 := by
          rcases hJbl with hnil | ⟨t, ht_pos, ht_le, hbl⟩
          · exact ih (M - 1) (by omega) hJle hJnec hJconn
              (isIrreducible_of_tightDecomp_blocks_nil hJrep hnil) (by omega) hJM
          · change (tightDecomp J.1 J.2 ν).blocks = [(0, t)] at hbl
            have ht_tight : (subInterval J.1 J.2 ν 0 t).length = t := by
              simpa using tightDecomp_blocks_tight hJrep (0, t) (by rw [hbl]; simp)
            have hcat := decompConcat_singleton hJrep hbl
            rw [show intersectInterval J.1 J.2 ν 0 0 = [] by rw [intersectInterval_def]; simp,
              List.nil_append] at hcat
            rcases eq_or_lt_of_le (show t ≤ M - 1 by omega) with rfl | ht_lt
            · rw [hJM, show intersectInterval J.1 J.2 ν (M - 1) (M - 1) = [] by
                rw [intersectInterval_def]; simp, List.append_nil] at hcat
              have hlen_J : ν.length = J.2.rowLen 0 := by rw [hcat, hJM]; omega
              exact (show m - 1 = 0 by omega) ▸ allMixed_fiber_existsUnique hJle hJnec hJrep hlen_J
            · have htJ : t < J.2.rowLen 0 := by omega
              have hJR_irr : IsIrreducible (restrictCols J.1 J.2 t (J.2.rowLen 0)).1
                  (restrictCols J.1 J.2 t (J.2.rowLen 0)).2
                  (intersectInterval J.1 J.2 ν t (J.2.rowLen 0)) := by
                have h1 := tightDecomp_component_isIrreducible hJrep 1 (by rw [hbl]; simp)
                have hs1 := (tightDecomp J.1 J.2 ν).compStart_succ (k := 0) (by rw [hbl]; simp)
                have he1 := (tightDecomp J.1 J.2 ν).compEnd_length
                rw [show (tightDecomp J.1 J.2 ν).blocks[0]'(by rw [hbl]; simp) = (0, t) by
                  simp [hbl]] at hs1
                rw [show (tightDecomp J.1 J.2 ν).blocks.length = 1 by rw [hbl]; rfl] at he1
                simpa [hs1, he1] using h1
              have hJR_M : (restrictCols J.1 J.2 t (J.2.rowLen 0)).2.rowLen 0 = M - 1 - t := by
                rw [rowLen_restrictColsOuter_zero le_rfl, hJM]
              have hlen_cat : ν.length =
                  t + (intersectInterval J.1 J.2 ν t (J.2.rowLen 0)).length := by
                have := congrArg List.length hcat; rwa [List.length_append, ht_tight] at this
              rw [← Nat.zero_add (m - 1)]
              refine existsUnique_glueCols (c := t) (mL := 0) (mR := m - 1) hJle htJ.le hcat
                (allMixed_fiber_existsUnique (restrictColsInner_le_restrictColsOuter hJle)
                  (restrictCols_hasNoEmptyCols hJnec)
                  (isRepresentable_restrictCols_of_tight hJrep (a := 0) (b := t))
                  (by rw [rowLen_restrictColsOuter_zero htJ.le, Nat.sub_zero]; exact ht_tight))
                (ih (M - 1 - t) (by omega) (restrictColsInner_le_restrictColsOuter hJle)
                  (restrictCols_hasNoEmptyCols hJnec)
                  (restrictCols_isConnectedDiagram htJ le_rfl hJnec hJconn)
                  hJR_irr (by rw [hJR_M]; omega) hJR_M)
                (fun TL TR _ _ ↦ glue_leftTight_cross hJrep ht_pos ht_tight TL.1 TL.2 TR.1)
                fun U _ ↦ ?_
              have hUL_nr := nrList_restrictCols_of_tight U ht_pos htJ.le (by simpa using ht_tight)
              have := (U.1.restrictCols 0 t).card_pureZeroCols_add_pureOneCols
                (restrictCols_hasNoEmptyCols hJnec)
              rw [hUL_nr, rowLen_restrictColsOuter_zero htJ.le, Nat.sub_zero] at this
              exact ⟨hUL_nr, by omega⟩
        rw [show m = 1 + (m - 1) by omega]
        refine existsUnique_glueCols (c := 1) (mL := 1) (mR := m - 1) hle (by omega)
          (List.nil_append ν).symm
          (singleCol_constZero_existsUnique (restrictColsInner_le_restrictColsOuter hle)
            (restrictCols_hasNoEmptyCols hnec)
            (by rw [rowLen_restrictColsOuter_zero (by omega)]))
          hJ_uniq (fun TL TR hTL1 _ {i j₁ j₂} h1 h2 hi1 ho2 ↦ ?_) fun U hUm ↦ ?_
        · obtain rfl : j₁ = 0 := by omega
          have h1L : (restrictCols inner outer 0 1).2.rowLen 0 = 1 := by
            rw [rowLen_restrictColsOuter_zero (by omega)]
          rw [entry_eq_zero_of_singleCol h1L TL.1 (by omega)
            (mem_restrictCols_left_sdiff h1 h2 hi1 ho2)]; exact Nat.zero_le _
        · have h0p := colZero_zeroPure_of_pos hnec hconn hirr U (by omega)
          refine ⟨restrictCols_nrList_nil_of_ne_mixed U.1 (by omega) rfl (by rw [h0p]; simp), ?_⟩
          rw [U.1.card_pureZeroCols_restrictCols (by omega),
            show (U.1.pureZeroCols.filter fun k ↦ 0 ≤ k ∧ k < 1) = {0} by
              ext k; simp only [Finset.mem_filter, BoundedSkewRPP.mem_pureZeroCols,
                Finset.mem_singleton, Nat.zero_le, true_and]
              exact ⟨fun h ↦ by omega, by rintro rfl; exact ⟨⟨by omega, h0p⟩, Nat.zero_lt_one⟩⟩,
            Finset.card_singleton]

/-- Column-count summary for every element of a 12-rpp fiber when `outer / inner` has no empty
columns: `mixedCols.card = ν.length`, `pureZeroCols.card ≤ outer.rowLen 0 - ν.length`, and
`pureOneCols.card = outer.rowLen 0 - ν.length - pureZeroCols.card`. -/
theorem card_cols_of_rpp12Fiber (hnec : HasNoEmptyCols inner outer) {ν : List ℕ}
    (T : RPP12Fiber inner outer ν) :
    T.1.mixedCols.card = ν.length ∧ T.1.pureZeroCols.card ≤ outer.rowLen 0 - ν.length ∧
      T.1.pureOneCols.card = outer.rowLen 0 - ν.length - T.1.pureZeroCols.card := by
  have hm := T.1.length_nrList_eq_card_mixedCols
  have hs := T.1.card_pureZeroCols_add_pureOneCols hnec; rw [T.2] at hm hs; omega

/-- **Eq. (12)**: for a connected skew diagram with no empty columns and an
irreducible separator partition `ν`, the generating polynomial of `ircont` over
`RPP12Fiber inner outer ν` equals `(x_1 x_2)^{#ν} P_{λ_1 - #ν}(x_1, x_2)`. -/
theorem sum_ircont_rpp12Fiber_of_isIrreducible {ν : List ℕ} (hle : inner ≤ outer)
    (hnec : HasNoEmptyCols inner outer)
    (hconn : SchurQ.IsConnectedDiagram (outer.cells \ inner.cells))
    (hirr : IsIrreducible inner outer ν) :
    ∑ T : RPP12Fiber inner outer ν,
      (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℤ) ^ T.1.1.ircont 0 *
        MvPolynomial.X (1 : Fin 2) ^ T.1.1.ircont 1 =
      (MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2)) ^ ν.length *
        symHomogTwo (outer.rowLen 0 - ν.length) := by
  set N := outer.rowLen 0 - ν.length; classical
  let ex (m : ℕ) (hm : m ≤ N) := existsUnique_rpp12_of_isIrreducible hle hnec hconn hirr hm
  rw [symHomogTwo_def, Finset.mul_sum]
  refine Finset.sum_nbij' (fun T ↦ T.1.pureOneCols.card)
    (fun k ↦ if hk : k ≤ N then (ex (N - k) (by omega)).choose else (ex 0 (Nat.zero_le _)).choose)
    (fun T _ ↦ Finset.mem_range.mpr (by have := (card_cols_of_rpp12Fiber hnec T).2.2; omega))
    (fun _ _ ↦ Finset.mem_univ _) (fun T _ ↦ ?_) (fun k hk ↦ ?_) (fun T _ ↦ ?_)
  · have hc := card_cols_of_rpp12Fiber hnec T
    simp only [show T.1.pureOneCols.card ≤ N by omega, ↓reduceDIte]
    exact ((ex (N - T.1.pureOneCols.card) (by omega)).choose_spec.2 T (by omega)).symm
  · have hk' : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    simp only [hk', ↓reduceDIte]
    have h1 := (ex (N - k) (by omega)).choose_spec.1
    have := card_cols_of_rpp12Fiber hnec (ex (N - k) (by omega)).choose; omega
  · have hc := card_cols_of_rpp12Fiber hnec T
    have h0 := T.1.ircont_zero_eq_card_pureZeroCols_add
    have h1 := T.1.ircont_one_eq_card_pureOneCols_add; rw [T.2] at h0 h1
    rw [h0, h1, show T.1.pureZeroCols.card = N - T.1.pureOneCols.card by omega,
      mul_pow, pow_add, pow_add]; ring

end StructuralTheorem

end Papers.arxiv_1509_03803
