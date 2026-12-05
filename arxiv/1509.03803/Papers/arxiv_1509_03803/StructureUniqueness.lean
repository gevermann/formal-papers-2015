module

public import Papers.arxiv_1509_03803.StructureCorollaries

/-!
# Uniqueness of Bender-Knuth Involutions and Confluence on 12-RPP Fibers

Formalization of the Section 7.2 uniqueness and confluence corollaries of the structural theorem
for 12-rpps (Theorem 7.5) from Pavel Galashin, Darij Grinberg, and Gaku Liu, *Refined dual stable
Grothendieck polynomials and generalized Bender-Knuth involutions* (`arXiv:1509.03803v2`,
`groth1.tex`, Section 7.2, lines 3020–3043).

Rows, columns, and entries follow the 0-indexed conventions of `TwelveTable` and `StructureFibers`
(`0` and `1` correspond to `{1, 2}` in the source paper).

## Main declarations

- `twelveBKFiber`, `twelveBKFiber_val`, `twelveBKFiber_involutive`, `ircont_twelveBKFiber`: the
  restriction of `BoundedSkewRPP.twelveBK` to a 12-rpp fiber `RPP12Fiber inner outer ν`.
- `existsUnique_ircont_swap_of_isIrreducible`, `involutive_of_ircont_swap_of_isIrreducible`,
  `eq_twelveBKFiber_of_ircont_swap_of_isIrreducible`: Corollary 7.9 — existence, uniqueness,
  involutivity, and identification with `twelveBKFiber` of the `ircont`-swapping map on an
  irreducible fiber.
- `nrList_of_resStar_flip`, `eq_of_resStar_flip_of_isIrreducible`,
  `eq_twelveBK_of_resStar_flip_of_isIrreducible`: Corollary 7.10 — direct diamond-free confluence
  of descent resolution from `flipBenign` on an irreducible fiber.
- `descent_mem_component_of_seplist`, `resStar_card_comp_pureZeroCols`,
  `resStar_card_comp_pureOneCols`, `card_pureZeroCols_restrictCols_twelveBK`,
  `card_pureOneCols_restrictCols_twelveBK`, `eq_twelveBKFiber_of_interchanging_component_pureCols`,
  `existsUnique_involution_interchanging_component_pureCols`: Corollary 7.11 — descents stay inside
  individual irreducible components, so `twelveBKFiber` is the unique map (and hence unique
  involution) interchanging the counts of `0`-pure and `1`-pure columns inside each irreducible
  component.

## Source correspondence (`groth1.tex`, Section 7.2)

- Corollary 7.9 (lines 3022–3027): `existsUnique_ircont_swap_of_isIrreducible`,
  `involutive_of_ircont_swap_of_isIrreducible`, `eq_twelveBKFiber_of_ircont_swap_of_isIrreducible`.
- Corollary 7.10 (lines 3031–3037): `nrList_of_resStar_flip`,
  `eq_of_resStar_flip_of_isIrreducible`, `eq_twelveBK_of_resStar_flip_of_isIrreducible`.
- Corollary 7.11 (lines 3039–3043): `descent_mem_component_of_seplist`,
  `resStar_card_comp_pureZeroCols`, `resStar_card_comp_pureOneCols`,
  `card_pureZeroCols_restrictCols_twelveBK`, `card_pureOneCols_restrictCols_twelveBK`,
  `eq_twelveBKFiber_of_interchanging_component_pureCols`,
  `existsUnique_involution_interchanging_component_pureCols`.
-/

public section

namespace Papers.arxiv_1509_03803

/-! ### Helper Lemmas on `ircont` and `RPP12Fiber` -/

section IrreducibleUniqueness

variable {inner outer : YoungDiagram}

private lemma ircont_swap_iff_card_pureZeroCols {ν : List ℕ} (hnec : HasNoEmptyCols inner outer)
    (T U : RPP12Fiber inner outer ν) :
    U.1.1.ircont = T.1.1.ircont.equivMapDomain (Equiv.swap 0 1) ↔
      U.1.pureZeroCols.card = T.1.pureOneCols.card := by
  have hU0 := U.1.ircont_zero_eq_card_pureZeroCols_add
  have hU1 := U.1.ircont_one_eq_card_pureOneCols_add
  have hT0 := T.1.ircont_zero_eq_card_pureZeroCols_add
  have hT1 := T.1.ircont_one_eq_card_pureOneCols_add
  have hUs := U.1.card_pureZeroCols_add_pureOneCols hnec
  have hTs := T.1.card_pureZeroCols_add_pureOneCols hnec
  rw [U.2] at hU0 hU1 hUs
  rw [T.2] at hT0 hT1 hTs
  constructor
  · intro h
    have h0 : U.1.1.ircont 0 = T.1.1.ircont 1 := by
      have := DFunLike.congr_fun h 0
      simpa [Finsupp.equivMapDomain_apply] using this
    omega
  · intro hcard
    ext k
    rw [Finsupp.equivMapDomain_apply]
    rcases eq_or_ne k 0 with rfl | hk0
    · simp only [Equiv.symm_swap, Equiv.swap_apply_left]; omega
    · rcases eq_or_ne k 1 with rfl | hk1
      · simp only [Equiv.symm_swap, Equiv.swap_apply_right]; omega
      · have hk2 : 2 ≤ k := by omega
        rw [Equiv.symm_swap, Equiv.swap_apply_of_ne_of_ne hk0 hk1,
          ← TwelveTable.ircont_toTwelveTable U.1, ← TwelveTable.ircont_toTwelveTable T.1,
          U.1.toTwelveTable.ircont_eq_zero_of_two_le hk2,
          T.1.toTwelveTable.ircont_eq_zero_of_two_le hk2]

/-- The restriction of `BoundedSkewRPP.twelveBK` to a 12-rpp fiber `RPP12Fiber inner outer ν`. -/
noncomputable def twelveBKFiber {ν : List ℕ} (T : RPP12Fiber inner outer ν) :
    RPP12Fiber inner outer ν :=
  ⟨T.1.twelveBK, T.1.nrList_twelveBK.trans T.2⟩

/-- The underlying 12-rpp of `twelveBKFiber T` is `T.1.twelveBK`. -/
@[simp, grind =]
theorem twelveBKFiber_val {ν : List ℕ} (T : RPP12Fiber inner outer ν) :
    (twelveBKFiber T).1 = T.1.twelveBK := (rfl)

/-- `twelveBKFiber` is an involution on every 12-rpp fiber `RPP12Fiber inner outer ν`. -/
theorem twelveBKFiber_involutive (inner outer : YoungDiagram) (ν : List ℕ) :
    Function.Involutive (twelveBKFiber (inner := inner) (outer := outer) (ν := ν)) :=
  fun T ↦ Subtype.ext T.1.twelveBK_twelveBK

/-- `twelveBKFiber` swaps the `0` and `1` entries of `ircont`. -/
theorem ircont_twelveBKFiber {ν : List ℕ} (T : RPP12Fiber inner outer ν) :
    (twelveBKFiber T).1.1.ircont = T.1.1.ircont.equivMapDomain (Equiv.swap 0 1) :=
  T.1.ircont_twelveBK

/-- **Corollary 7.9, part 1**: on an irreducible fiber `RPP12Fiber inner outer ν` over
a connected skew diagram with no empty columns, there is a unique map `b` swapping the first two
entries of `ircont`. Proved directly from `existsUnique_rpp12_of_isIrreducible`. -/
theorem existsUnique_ircont_swap_of_isIrreducible {ν : List ℕ} (hle : inner ≤ outer)
    (hnec : HasNoEmptyCols inner outer)
    (hconn : SchurQ.IsConnectedDiagram (outer.cells \ inner.cells))
    (hirr : IsIrreducible inner outer ν) :
    ∃! b : RPP12Fiber inner outer ν → RPP12Fiber inner outer ν,
      ∀ T : RPP12Fiber inner outer ν,
        (b T).1.1.ircont = T.1.1.ircont.equivMapDomain (Equiv.swap 0 1) := by
  have hex : ∀ T : RPP12Fiber inner outer ν,
      ∃! U : RPP12Fiber inner outer ν,
        U.1.pureZeroCols.card = T.1.pureOneCols.card := fun T ↦ by
    have hle_m : T.1.pureOneCols.card ≤ outer.rowLen 0 - ν.length := by
      have := (card_cols_of_rpp12Fiber hnec T).2.2; omega
    exact existsUnique_rpp12_of_isIrreducible hle hnec hconn hirr hle_m
  refine ⟨fun T ↦ (hex T).choose, fun T ↦ ?_, fun b hb ↦ funext fun T ↦ ?_⟩
  · exact (ircont_swap_iff_card_pureZeroCols hnec T (hex T).choose).mpr (hex T).choose_spec.1
  · exact (hex T).unique ((ircont_swap_iff_card_pureZeroCols hnec T (b T)).mp (hb T))
      (hex T).choose_spec.1

/-- **Corollary 7.9, part 2**: any map on an irreducible fiber that swaps the first
two entries of `ircont` is automatically an involution. -/
theorem involutive_of_ircont_swap_of_isIrreducible {ν : List ℕ} (hle : inner ≤ outer)
    (hnec : HasNoEmptyCols inner outer)
    (hconn : SchurQ.IsConnectedDiagram (outer.cells \ inner.cells))
    (hirr : IsIrreducible inner outer ν)
    {b : RPP12Fiber inner outer ν → RPP12Fiber inner outer ν}
    (hb : ∀ T : RPP12Fiber inner outer ν,
      (b T).1.1.ircont = T.1.1.ircont.equivMapDomain (Equiv.swap 0 1)) :
    Function.Involutive b := by
  intro T
  have h1 : (b T).1.pureZeroCols.card = T.1.pureOneCols.card :=
    (ircont_swap_iff_card_pureZeroCols hnec T (b T)).mp (hb T)
  have h2 : (b (b T)).1.pureZeroCols.card = (b T).1.pureOneCols.card :=
    (ircont_swap_iff_card_pureZeroCols hnec (b T) (b (b T))).mp (hb (b T))
  have hTs := (card_cols_of_rpp12Fiber hnec T).2
  have hbTs := (card_cols_of_rpp12Fiber hnec (b T)).2
  have heq : (b (b T)).1.pureZeroCols.card = T.1.pureZeroCols.card := by omega
  exact (existsUnique_rpp12_of_isIrreducible hle hnec hconn hirr hTs.1).unique heq rfl

/-- **Corollary 7.9, identification**: the unique `ircont`-swapping map on an
irreducible fiber is `twelveBKFiber`. -/
theorem eq_twelveBKFiber_of_ircont_swap_of_isIrreducible {ν : List ℕ} (hle : inner ≤ outer)
    (hnec : HasNoEmptyCols inner outer)
    (hconn : SchurQ.IsConnectedDiagram (outer.cells \ inner.cells))
    (hirr : IsIrreducible inner outer ν)
    {b : RPP12Fiber inner outer ν → RPP12Fiber inner outer ν}
    (hb : ∀ T : RPP12Fiber inner outer ν,
      (b T).1.1.ircont = T.1.1.ircont.equivMapDomain (Equiv.swap 0 1)) :
    b = twelveBKFiber :=
  (existsUnique_ircont_swap_of_isIrreducible hle hnec hconn hirr).unique hb ircont_twelveBKFiber

end IrreducibleUniqueness

/-! ### Direct Confluence on Irreducible Fibers (Corollary 7.10) -/

section IrreducibleConfluence

variable {inner outer : YoungDiagram}

/-- Any 12-rpp `T'` reached by descent resolution from `T.1.toBenignTable.flipBenign` lies in the
same `nrList`-fiber `ν` and has `ircont` obtained from `T`'s by swapping `0` and `1`. -/
theorem nrList_of_resStar_flip {ν : List ℕ} (T : RPP12Fiber inner outer ν)
    {T' : BoundedSkewRPP 2 inner outer}
    (hres : ResStar T.1.toBenignTable.flipBenign T'.toBenignTable) :
    T'.nrList = ν ∧ T'.1.ircont = T.1.1.ircont.equivMapDomain (Equiv.swap 0 1) := by
  have hsep : T'.toTwelveTable.seplist = T.1.toTwelveTable.seplist := by
    have h1 := hres.seplist_eq
    simpa only [BoundedSkewRPP.coe_toBenignTable, BenignTable.coe_flipBenign,
      TwelveTable.seplist_flip] using h1
  have hir : T'.1.ircont = T.1.1.ircont.equivMapDomain (Equiv.swap 0 1) := by
    have h1 := hres.ircont_eq
    simpa only [BoundedSkewRPP.coe_toBenignTable, BenignTable.coe_flipBenign,
      TwelveTable.ircont_flip, TwelveTable.ircont_toTwelveTable] using h1
  exact ⟨by rw [BoundedSkewRPP.nrList_def, hsep, ← BoundedSkewRPP.nrList_def, T.2], hir⟩

/-- **Corollary 7.10, part 1**: on an irreducible fiber over a connected skew diagram
with no empty columns, any two 12-rpps reached from `flipBenign` by resolving descents in arbitrary
orders are equal. Proved directly from `existsUnique_rpp12_of_isIrreducible` without appealing to
the diamond lemma. -/
theorem eq_of_resStar_flip_of_isIrreducible {ν : List ℕ} (hle : inner ≤ outer)
    (hnec : HasNoEmptyCols inner outer)
    (hconn : SchurQ.IsConnectedDiagram (outer.cells \ inner.cells))
    (hirr : IsIrreducible inner outer ν) (T : RPP12Fiber inner outer ν)
    {T₁ T₂ : BoundedSkewRPP 2 inner outer}
    (h₁ : ResStar T.1.toBenignTable.flipBenign T₁.toBenignTable)
    (h₂ : ResStar T.1.toBenignTable.flipBenign T₂.toBenignTable) :
    T₁ = T₂ := by
  obtain ⟨hnr₁, hir₁⟩ := nrList_of_resStar_flip T h₁
  obtain ⟨hnr₂, hir₂⟩ := nrList_of_resStar_flip T h₂
  have h1c : (⟨T₁, hnr₁⟩ : RPP12Fiber inner outer ν).1.pureZeroCols.card = T.1.pureOneCols.card :=
    (ircont_swap_iff_card_pureZeroCols hnec T ⟨T₁, hnr₁⟩).mp hir₁
  have h2c : (⟨T₂, hnr₂⟩ : RPP12Fiber inner outer ν).1.pureZeroCols.card = T.1.pureOneCols.card :=
    (ircont_swap_iff_card_pureZeroCols hnec T ⟨T₂, hnr₂⟩).mp hir₂
  have hle_m : T.1.pureOneCols.card ≤ outer.rowLen 0 - ν.length := by
    have := (card_cols_of_rpp12Fiber hnec T).2.2; omega
  exact congrArg Subtype.val
    ((existsUnique_rpp12_of_isIrreducible hle hnec hconn hirr hle_m).unique h1c h2c)

/-- **Corollary 7.10, part 2**: on an irreducible fiber over a connected skew diagram
with no empty columns, any 12-rpp reached from `T.1.toBenignTable.flipBenign` by descent resolution
equals `T.1.twelveBK`. -/
theorem eq_twelveBK_of_resStar_flip_of_isIrreducible {ν : List ℕ} (hle : inner ≤ outer)
    (hnec : HasNoEmptyCols inner outer)
    (hconn : SchurQ.IsConnectedDiagram (outer.cells \ inner.cells))
    (hirr : IsIrreducible inner outer ν) (T : RPP12Fiber inner outer ν)
    {T' : BoundedSkewRPP 2 inner outer}
    (hres : ResStar T.1.toBenignTable.flipBenign T'.toBenignTable) :
    T' = T.1.twelveBK := by
  have hnorm : ResStar T.1.toBenignTable.flipBenign T.1.twelveBK.toBenignTable := by
    rw [BoundedSkewRPP.twelveBK_def]; exact BenignTable.norm_spec T.1.toBenignTable.flipBenign
  exact eq_of_resStar_flip_of_isIrreducible hle hnec hconn hirr T hres hnorm

end IrreducibleConfluence

/-! ### Component Independence of Descents and General Fiber Uniqueness -/

section ComponentUniqueness

variable {inner outer : YoungDiagram}

private lemma exists_comp_or_block_local {M : ℕ} (d : TightDecomp M) {j : ℕ} (hj : j < M) :
    (∃ c : Fin (d.blocks.length + 1), d.compStart c.1 ≤ j ∧ j < d.compEnd c.1) ∨
      (∃ m : Fin d.blocks.length, (d.blocks[m.1]'m.isLt).1 ≤ j ∧ j < (d.blocks[m.1]'m.isLt).2) := by
  have hmem : j ∈ d.compUnion ∪ d.blockUnion := by
    rw [TightDecomp.compUnion_union_blockUnion]; exact Set.mem_Ico.mpr ⟨Nat.zero_le j, hj⟩
  rcases hmem with hc | hb
  · obtain ⟨k, hk, h1, h2⟩ := (TightDecomp.mem_compUnion d).mp hc
    exact Or.inl ⟨⟨k, Nat.lt_succ_of_le hk⟩, h1, h2⟩
  · obtain ⟨p, hp, h1, h2⟩ := (TightDecomp.mem_blockUnion d).mp hb
    obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp hp
    exact Or.inr ⟨⟨m, hm⟩, h1, h2⟩

private lemma compEnd_lt_compStart_of_lt_local {M : ℕ} (d : TightDecomp M) {k₁ k₂ : ℕ}
    (h12 : k₁ < k₂) (hk2 : k₂ ≤ d.blocks.length) : d.compEnd k₁ < d.compStart k₂ := by
  have hk1 : k₁ < d.blocks.length := lt_of_lt_of_le h12 hk2
  have h1 := d.compEnd_lt_compStart_succ hk1
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt h12) with rfl | hlt
  · exact h1
  · rw [TightDecomp.compStart_succ d hk1] at h1
    rw [TightDecomp.compStart_def, dite_eq_left (show 0 < k₂ ∧ k₂ ≤ d.blocks.length by omega)]
    have hord := (List.pairwise_iff_getElem.mp d.ordered) k₁ (k₂ - 1) hk1 (by omega) (by omega)
    exact lt_trans h1 (lt_trans hord (d.nonempty_block _ (List.getElem_mem _)))

private lemma colType_res_eq_swap_local (P : BenignTable inner outer) {k : ℕ}
    (hk : P.1.IsDescent k) (j : ℕ) :
    (BenignTable.res P k hk).1.colType j = P.1.colType (Equiv.swap k (k + 1) j) := by
  rcases eq_or_ne j k with rfl | hj1
  · rw [Equiv.swap_apply_left, BenignTable.colType_res_self]
  · rcases eq_or_ne j (k + 1) with rfl | hj2
    · rw [Equiv.swap_apply_right, BenignTable.colType_res_succ]
    · rw [Equiv.swap_apply_of_ne_of_ne hj1 hj2]
      have hcol : ∀ i, (BenignTable.res P k hk).1 i j = P.1 i j :=
        fun _ ↦ BenignTable.res_apply_of_ne P k hk ⟨hj1, hj2⟩
      simp only [TwelveTable.colType_def, hcol]

/-- For a representable partition `ν` and any benign 12-table `P` whose shifted separator list
equals `ν`, every descent `(k, k + 1)` of `P` lies strictly inside a single irreducible component
`[compStart c, compEnd c)` of `tightDecomp inner outer ν`. -/
theorem descent_mem_component_of_seplist {ν : List ℕ} (hrep : IsRepresentable inner outer ν)
    (P : BenignTable inner outer) (hsep : P.1.seplist.map (· - 1) = ν) {k : ℕ}
    (hk : P.1.IsDescent k) :
    ∃ c : Fin ((tightDecomp inner outer ν).blocks.length + 1),
      (tightDecomp inner outer ν).compStart c.1 ≤ k ∧
        k + 1 < (tightDecomp inner outer ν).compEnd c.1 := by
  let d := tightDecomp inner outer ν
  change ∃ c : Fin (d.blocks.length + 1), d.compStart c.1 ≤ k ∧ k + 1 < d.compEnd c.1
  obtain ⟨r, hr₁, hr₂, hv₁, hv₂⟩ := (P.1.isDescent_def k).mp hk
  have hk1M : k + 1 < outer.rowLen 0 :=
    (mem_sdiff_iff_rowLen.mp hr₂).2.trans_le (outer.rowLen_anti 0 r (Nat.zero_le _))
  have hkM : k < outer.rowLen 0 := Nat.lt_of_succ_lt hk1M
  have hnot_blk_left : ¬ ∃ m : Fin d.blocks.length,
      (d.blocks[m.1]'m.isLt).1 ≤ k ∧ k < (d.blocks[m.1]'m.isLt).2 := by
    rintro ⟨m, hm1, hm2⟩
    have hp := List.getElem_mem m.isLt
    have hne := d.nonempty_block _ hp
    have ht := tightDecomp_blocks_tight hrep _ hp
    obtain ⟨hmix_k, hsep_k⟩ := P.1.colType_and_sep_of_tight hsep hne ht hm1 hm2
    rcases lt_or_eq_of_le (Nat.succ_le_of_lt hm2) with hlt_b | heq_b
    · have hmix_k1 := (P.1.colType_and_sep_of_tight hsep hne ht (by omega) hlt_b).1
      exact P.1.not_both_mixed_of_isDescent P.2 hk ⟨hmix_k, hmix_k1⟩
    · have hpos := P.1.zero_lt_sep hmix_k
      have hsr : P.1.sep k ≤ r := (P.1.apply_eq_one_iff_sep_le hmix_k hr₁).mp hv₁
      have hidx : (subInterval inner outer ν (d.blocks[m.1]'m.isLt).1
            (d.blocks[m.1]'m.isLt).2).length - 1 = k - (d.blocks[m.1]'m.isLt).1 := by omega
      have hle_r : (subInterval inner outer ν (d.blocks[m.1]'m.isLt).1
            (d.blocks[m.1]'m.isLt).2)[(subInterval inner outer ν (d.blocks[m.1]'m.isLt).1
              (d.blocks[m.1]'m.isLt).2).length - 1]'(by omega) + 1 ≤ r := by
        simpa only [hidx] using (show (subInterval inner outer ν (d.blocks[m.1]'m.isLt).1
          (d.blocks[m.1]'m.isLt).2)[k - (d.blocks[m.1]'m.isLt).1]'(by omega) + 1 ≤ r by omega)
      exact notMem_sdiff_right_of_tight hne ht hle_r (heq_b ▸ hr₂)
  have hnot_blk_right : ¬ ∃ m : Fin d.blocks.length,
      (d.blocks[m.1]'m.isLt).1 ≤ k + 1 ∧ k + 1 < (d.blocks[m.1]'m.isLt).2 := by
    rintro ⟨m, hm1, hm2⟩
    have hp := List.getElem_mem m.isLt
    have hne := d.nonempty_block _ hp
    have ht := tightDecomp_blocks_tight hrep _ hp
    obtain ⟨hmix_k1, hsep_k1⟩ := P.1.colType_and_sep_of_tight hsep hne ht hm1 hm2
    rcases lt_or_eq_of_le hm1 with hlt_a | heq_a
    · have hmix_k := (P.1.colType_and_sep_of_tight hsep hne ht (j := k) (by omega) (by omega)).1
      exact P.1.not_both_mixed_of_isDescent P.2 hk ⟨hmix_k, hmix_k1⟩
    · have hpos := P.1.zero_lt_sep hmix_k1
      have hrs : r < P.1.sep (k + 1) := (P.1.apply_eq_zero_iff_lt_sep hmix_k1 hr₂).mp hv₂
      have hidx : k + 1 - (d.blocks[m.1]'m.isLt).1 = 0 := by omega
      have hle_s0 : r ≤ (subInterval inner outer ν (d.blocks[m.1]'m.isLt).1
          (d.blocks[m.1]'m.isLt).2)[0]'(by omega) := by
        simp only [hidx] at hsep_k1; omega
      have ha_pos : 0 < (d.blocks[m.1]'m.isLt).1 := by omega
      exact notMem_sdiff_left_of_tight hne ht ha_pos hle_s0
        (by rwa [show (d.blocks[m.1]'m.isLt).1 - 1 = k by omega])
  rcases exists_comp_or_block_local d hkM with ⟨c₁, hc₁1, hc₁2⟩ | hb
  · rcases exists_comp_or_block_local d hk1M with ⟨c₂, hc₂1, hc₂2⟩ | hb
    · have heq : c₁ = c₂ := by
        by_contra hne
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
        · have := compEnd_lt_compStart_of_lt_local d hlt (Nat.le_of_lt_succ c₂.isLt); omega
        · have := compEnd_lt_compStart_of_lt_local d hlt (Nat.le_of_lt_succ c₁.isLt); omega
      subst heq
      exact ⟨c₁, hc₁1, hc₂2⟩
    · exact absurd hb hnot_blk_right
  · exact absurd hb hnot_blk_left

private lemma card_comp_colType_resStep {ν : List ℕ} (hrep : IsRepresentable inner outer ν)
    {P Q : BenignTable inner outer} (hsep : P.1.seplist.map (· - 1) = ν)
    (hstep : ResStep P Q) (ct : ColType)
    (c : Fin ((tightDecomp inner outer ν).blocks.length + 1)) :
    ((Finset.Ico ((tightDecomp inner outer ν).compStart c.1)
        ((tightDecomp inner outer ν).compEnd c.1)).filter fun j ↦ Q.1.colType j = ct).card =
      ((Finset.Ico ((tightDecomp inner outer ν).compStart c.1)
        ((tightDecomp inner outer ν).compEnd c.1)).filter fun j ↦ P.1.colType j = ct).card := by
  let d := tightDecomp inner outer ν
  change ((Finset.Ico (d.compStart c.1) (d.compEnd c.1)).filter fun j ↦ Q.1.colType j = ct).card =
    ((Finset.Ico (d.compStart c.1) (d.compEnd c.1)).filter fun j ↦ P.1.colType j = ct).card
  obtain ⟨k, hstepAt⟩ := (resStep_def P Q).mp hstep
  obtain ⟨hk, rfl⟩ := (resStepAt_def k P Q).mp hstepAt
  obtain ⟨c₀, hc₀1, hc₀2⟩ := descent_mem_component_of_seplist hrep P hsep hk
  change d.compStart c₀.1 ≤ k at hc₀1
  change k + 1 < d.compEnd c₀.1 at hc₀2
  by_cases hcc : c = c₀
  · subst hcc
    have hswap_mem : ∀ j ∈ Finset.Ico (d.compStart c.1) (d.compEnd c.1),
        Equiv.swap k (k + 1) j ∈ Finset.Ico (d.compStart c.1) (d.compEnd c.1) := fun j hj ↦ by
      rw [Finset.mem_Ico] at hj ⊢
      rcases eq_or_ne j k with rfl | hj1
      · rw [Equiv.swap_apply_left]; omega
      · rcases eq_or_ne j (k + 1) with rfl | hj2
        · rw [Equiv.swap_apply_right]; omega
        · rwa [Equiv.swap_apply_of_ne_of_ne hj1 hj2]
    refine Finset.card_nbij' (Equiv.swap k (k + 1)) (Equiv.swap k (k + 1))
      (fun j hj ↦ ?_) (fun j hj ↦ ?_)
      (fun j _ ↦ Equiv.swap_apply_self _ _ _) (fun j _ ↦ Equiv.swap_apply_self _ _ _)
    · rw [Finset.mem_coe, Finset.mem_filter] at hj ⊢
      exact ⟨hswap_mem j hj.1, (colType_res_eq_swap_local P hk j).symm.trans hj.2⟩
    · rw [Finset.mem_coe, Finset.mem_filter] at hj ⊢
      refine ⟨hswap_mem j hj.1, ?_⟩
      rw [colType_res_eq_swap_local P hk, Equiv.swap_apply_self]; exact hj.2
  · refine congrArg Finset.card (Finset.filter_congr fun j hj ↦ ?_)
    rw [Finset.mem_Ico] at hj
    have hne : j ≠ k ∧ j ≠ k + 1 := by
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hcc) with hlt | hlt
      · have := compEnd_lt_compStart_of_lt_local d hlt (Nat.le_of_lt_succ c₀.isLt); omega
      · have := compEnd_lt_compStart_of_lt_local d hlt (Nat.le_of_lt_succ c.isLt); omega
    rw [colType_res_eq_swap_local P hk j, Equiv.swap_apply_of_ne_of_ne hne.1 hne.2]

private lemma card_comp_colType_resStar {ν : List ℕ} (hrep : IsRepresentable inner outer ν)
    {P Q : BenignTable inner outer} (hsep : P.1.seplist.map (· - 1) = ν)
    (hres : ResStar P Q) (ct : ColType)
    (c : Fin ((tightDecomp inner outer ν).blocks.length + 1)) :
    ((Finset.Ico ((tightDecomp inner outer ν).compStart c.1)
        ((tightDecomp inner outer ν).compEnd c.1)).filter fun j ↦ Q.1.colType j = ct).card =
      ((Finset.Ico ((tightDecomp inner outer ν).compStart c.1)
        ((tightDecomp inner outer ν).compEnd c.1)).filter fun j ↦ P.1.colType j = ct).card := by
  rw [resStar_def] at hres
  induction hres with
  | refl => rfl
  | @tail R S hPR hRS ih =>
    have hsepR : R.1.seplist.map (· - 1) = ν := by
      have hPR' : ResStar P R := (resStar_def P R).mpr hPR
      rw [hPR'.seplist_eq, hsep]
    exact (card_comp_colType_resStep hrep hsepR hRS ct c).trans ih

/-- Multi-step descent resolution preserves the number of `0`-pure columns inside every irreducible
component of `tightDecomp inner outer ν`. -/
theorem resStar_card_comp_pureZeroCols {ν : List ℕ} (hrep : IsRepresentable inner outer ν)
    {P Q : BenignTable inner outer} (hsep : P.1.seplist.map (· - 1) = ν)
    (hres : ResStar P Q) (c : Fin ((tightDecomp inner outer ν).blocks.length + 1)) :
    ((Finset.Ico ((tightDecomp inner outer ν).compStart c.1)
        ((tightDecomp inner outer ν).compEnd c.1)).filter fun j ↦ Q.1.colType j = .zeroPure).card =
      ((Finset.Ico ((tightDecomp inner outer ν).compStart c.1)
        ((tightDecomp inner outer ν).compEnd c.1)).filter fun j ↦
          P.1.colType j = .zeroPure).card :=
  card_comp_colType_resStar hrep hsep hres .zeroPure c

/-- Multi-step descent resolution preserves the number of `1`-pure columns inside every irreducible
component of `tightDecomp inner outer ν`. -/
theorem resStar_card_comp_pureOneCols {ν : List ℕ} (hrep : IsRepresentable inner outer ν)
    {P Q : BenignTable inner outer} (hsep : P.1.seplist.map (· - 1) = ν)
    (hres : ResStar P Q) (c : Fin ((tightDecomp inner outer ν).blocks.length + 1)) :
    ((Finset.Ico ((tightDecomp inner outer ν).compStart c.1)
        ((tightDecomp inner outer ν).compEnd c.1)).filter fun j ↦ Q.1.colType j = .onePure).card =
      ((Finset.Ico ((tightDecomp inner outer ν).compStart c.1)
        ((tightDecomp inner outer ν).compEnd c.1)).filter fun j ↦
          P.1.colType j = .onePure).card :=
  card_comp_colType_resStar hrep hsep hres .onePure c

private lemma card_pureZeroCols_restrictCols_eq_Ico (T : BoundedSkewRPP 2 inner outer)
    {a b : ℕ} (hb : b ≤ outer.rowLen 0) :
    (T.restrictCols a b).pureZeroCols.card =
      ((Finset.Ico a b).filter fun j ↦ T.toTwelveTable.colType j = .zeroPure).card := by
  rw [T.card_pureZeroCols_restrictCols hb]
  refine congrArg Finset.card (Finset.ext fun j ↦ ?_)
  simp only [Finset.mem_filter, BoundedSkewRPP.mem_pureZeroCols, Finset.mem_Ico]
  exact ⟨fun ⟨⟨_, hj⟩, h1, h2⟩ ↦ ⟨⟨h1, h2⟩, hj⟩,
    fun ⟨⟨h1, h2⟩, hj⟩ ↦ ⟨⟨lt_of_lt_of_le h2 hb, hj⟩, h1, h2⟩⟩

private lemma card_pureOneCols_restrictCols_eq_Ico (T : BoundedSkewRPP 2 inner outer)
    {a b : ℕ} (hb : b ≤ outer.rowLen 0) :
    (T.restrictCols a b).pureOneCols.card =
      ((Finset.Ico a b).filter fun j ↦ T.toTwelveTable.colType j = .onePure).card := by
  rw [T.card_pureOneCols_restrictCols hb]
  refine congrArg Finset.card (Finset.ext fun j ↦ ?_)
  simp only [Finset.mem_filter, BoundedSkewRPP.mem_pureOneCols, Finset.mem_Ico]
  exact ⟨fun ⟨⟨_, hj⟩, h1, h2⟩ ↦ ⟨⟨h1, h2⟩, hj⟩,
    fun ⟨⟨h1, h2⟩, hj⟩ ↦ ⟨⟨lt_of_lt_of_le h2 hb, hj⟩, h1, h2⟩⟩

/-- Inside every irreducible component of a representable partition `ν`, `T.1.twelveBK` has as many
`0`-pure columns as `T.1` has `1`-pure columns. -/
theorem card_pureZeroCols_restrictCols_twelveBK {ν : List ℕ}
    (hrep : IsRepresentable inner outer ν) (T : RPP12Fiber inner outer ν)
    (c : Fin ((tightDecomp inner outer ν).blocks.length + 1)) :
    (T.1.twelveBK.restrictCols ((tightDecomp inner outer ν).compStart c.1)
        ((tightDecomp inner outer ν).compEnd c.1)).pureZeroCols.card =
      (T.1.restrictCols ((tightDecomp inner outer ν).compStart c.1)
        ((tightDecomp inner outer ν).compEnd c.1)).pureOneCols.card := by
  let d := tightDecomp inner outer ν
  have hb := d.compEnd_le_bound (Nat.le_of_lt_succ c.isLt)
  change (T.1.twelveBK.restrictCols (d.compStart c.1) (d.compEnd c.1)).pureZeroCols.card =
    (T.1.restrictCols (d.compStart c.1) (d.compEnd c.1)).pureOneCols.card
  rw [card_pureZeroCols_restrictCols_eq_Ico T.1.twelveBK hb,
    card_pureOneCols_restrictCols_eq_Ico T.1 hb]
  have hsep_flip : T.1.toBenignTable.flipBenign.1.seplist.map (· - 1) = ν := by
    rw [BenignTable.coe_flipBenign, TwelveTable.seplist_flip, BoundedSkewRPP.coe_toBenignTable,
      ← BoundedSkewRPP.nrList_def]
    exact T.2
  have hres : ResStar T.1.toBenignTable.flipBenign T.1.twelveBK.toBenignTable := by
    rw [BoundedSkewRPP.twelveBK_def]; exact BenignTable.norm_spec T.1.toBenignTable.flipBenign
  have hcount := resStar_card_comp_pureZeroCols hrep hsep_flip hres c
  change ((Finset.Ico (d.compStart c.1) (d.compEnd c.1)).filter fun j ↦
      T.1.twelveBK.toBenignTable.1.colType j = .zeroPure).card =
    ((Finset.Ico (d.compStart c.1) (d.compEnd c.1)).filter fun j ↦
      T.1.toBenignTable.flipBenign.1.colType j = .zeroPure).card at hcount
  rw [BoundedSkewRPP.coe_toBenignTable, BenignTable.coe_flipBenign,
    BoundedSkewRPP.coe_toBenignTable] at hcount
  rw [hcount]
  refine congrArg Finset.card (Finset.filter_congr fun j _ ↦ ?_)
  rw [TwelveTable.colType_flip]
  cases T.1.toTwelveTable.colType j <;> simp

/-- Inside every irreducible component of a representable partition `ν`, `T.1.twelveBK` has as many
`1`-pure columns as `T.1` has `0`-pure columns. -/
theorem card_pureOneCols_restrictCols_twelveBK {ν : List ℕ}
    (hrep : IsRepresentable inner outer ν) (T : RPP12Fiber inner outer ν)
    (c : Fin ((tightDecomp inner outer ν).blocks.length + 1)) :
    (T.1.twelveBK.restrictCols ((tightDecomp inner outer ν).compStart c.1)
        ((tightDecomp inner outer ν).compEnd c.1)).pureOneCols.card =
      (T.1.restrictCols ((tightDecomp inner outer ν).compStart c.1)
        ((tightDecomp inner outer ν).compEnd c.1)).pureZeroCols.card := by
  let d := tightDecomp inner outer ν
  have hb := d.compEnd_le_bound (Nat.le_of_lt_succ c.isLt)
  change (T.1.twelveBK.restrictCols (d.compStart c.1) (d.compEnd c.1)).pureOneCols.card =
    (T.1.restrictCols (d.compStart c.1) (d.compEnd c.1)).pureZeroCols.card
  rw [card_pureOneCols_restrictCols_eq_Ico T.1.twelveBK hb,
    card_pureZeroCols_restrictCols_eq_Ico T.1 hb]
  have hsep_flip : T.1.toBenignTable.flipBenign.1.seplist.map (· - 1) = ν := by
    rw [BenignTable.coe_flipBenign, TwelveTable.seplist_flip, BoundedSkewRPP.coe_toBenignTable,
      ← BoundedSkewRPP.nrList_def]
    exact T.2
  have hres : ResStar T.1.toBenignTable.flipBenign T.1.twelveBK.toBenignTable := by
    rw [BoundedSkewRPP.twelveBK_def]; exact BenignTable.norm_spec T.1.toBenignTable.flipBenign
  have hcount := resStar_card_comp_pureOneCols hrep hsep_flip hres c
  change ((Finset.Ico (d.compStart c.1) (d.compEnd c.1)).filter fun j ↦
      T.1.twelveBK.toBenignTable.1.colType j = .onePure).card =
    ((Finset.Ico (d.compStart c.1) (d.compEnd c.1)).filter fun j ↦
      T.1.toBenignTable.flipBenign.1.colType j = .onePure).card at hcount
  rw [BoundedSkewRPP.coe_toBenignTable, BenignTable.coe_flipBenign,
    BoundedSkewRPP.coe_toBenignTable] at hcount
  rw [hcount]
  refine congrArg Finset.card (Finset.filter_congr fun j _ ↦ ?_)
  rw [TwelveTable.colType_flip]
  cases T.1.toTwelveTable.colType j <;> simp

private lemma component_rpp12_eq_of_pureZeroCols_eq {ν : List ℕ} (hle : inner ≤ outer)
    (hnec : HasNoEmptyCols inner outer)
    (hconn : SchurQ.IsConnectedDiagram (outer.cells \ inner.cells))
    (hrep : IsRepresentable inner outer ν)
    (c : Fin ((tightDecomp inner outer ν).blocks.length + 1))
    (U₁ U₂ : RPP12Fiber
      (restrictCols inner outer ((tightDecomp inner outer ν).compStart c.1)
        ((tightDecomp inner outer ν).compEnd c.1)).1
      (restrictCols inner outer ((tightDecomp inner outer ν).compStart c.1)
        ((tightDecomp inner outer ν).compEnd c.1)).2
      (intersectInterval inner outer ν ((tightDecomp inner outer ν).compStart c.1)
        ((tightDecomp inner outer ν).compEnd c.1)))
    (hcard : U₁.1.pureZeroCols.card = U₂.1.pureZeroCols.card) :
    U₁ = U₂ := by
  let d := tightDecomp inner outer ν
  have hab_le := d.compStart_le_compEnd (Nat.le_of_lt_succ c.isLt)
  have hb_le := d.compEnd_le_bound (Nat.le_of_lt_succ c.isLt)
  rcases eq_or_lt_of_le hab_le with hab_eq | hab_lt
  · refine RPP12Fiber.ext fun i j hc ↦ ?_
    exfalso
    have hM0 : (restrictCols inner outer (d.compStart c.1) (d.compEnd c.1)).2.rowLen 0 = 0 := by
      rw [rowLen_restrictColsOuter_zero hb_le]; omega
    have h1 := (mem_sdiff_iff_rowLen.mp hc).2
    have h2 := (restrictCols inner outer (d.compStart c.1) (d.compEnd c.1)).2.rowLen_anti 0 i
      (Nat.zero_le _)
    change j < (restrictCols inner outer (d.compStart c.1) (d.compEnd c.1)).2.rowLen i at h1
    omega
  · have hJ_le :=
      restrictColsInner_le_restrictColsOuter (a := d.compStart c.1) (b := d.compEnd c.1) hle
    have hJ_nec :=
      restrictCols_hasNoEmptyCols (a := d.compStart c.1) (b := d.compEnd c.1) hnec
    have hJ_conn := restrictCols_isConnectedDiagram (a := d.compStart c.1) (b := d.compEnd c.1)
      hab_lt hb_le hnec hconn
    have hJ_irr := tightDecomp_component_isIrreducible hrep c.1 (Nat.le_of_lt_succ c.isLt)
    have hm_le := (card_cols_of_rpp12Fiber hJ_nec U₂).2.1
    exact (existsUnique_rpp12_of_isIrreducible hJ_le hJ_nec hJ_conn hJ_irr hm_le).unique hcard rfl

/-- Strong component-level uniqueness of `twelveBKFiber`: for a connected skew diagram with no
empty columns and a representable partition `ν`, any map
`b : RPP12Fiber inner outer ν → RPP12Fiber inner outer ν` that interchanges the counts of `0`-pure
and `1`-pure columns inside every irreducible component equals `twelveBKFiber` (without assuming
involutivity). -/
theorem eq_twelveBKFiber_of_interchanging_component_pureCols {ν : List ℕ} (hle : inner ≤ outer)
    (hnec : HasNoEmptyCols inner outer)
    (hconn : SchurQ.IsConnectedDiagram (outer.cells \ inner.cells))
    (hrep : IsRepresentable inner outer ν)
    {b : RPP12Fiber inner outer ν → RPP12Fiber inner outer ν}
    (hb : ∀ (T : RPP12Fiber inner outer ν)
      (c : Fin ((tightDecomp inner outer ν).blocks.length + 1)),
      ((b T).1.restrictCols ((tightDecomp inner outer ν).compStart c.1)
          ((tightDecomp inner outer ν).compEnd c.1)).pureZeroCols.card =
        (T.1.restrictCols ((tightDecomp inner outer ν).compStart c.1)
          ((tightDecomp inner outer ν).compEnd c.1)).pureOneCols.card ∧
      ((b T).1.restrictCols ((tightDecomp inner outer ν).compStart c.1)
          ((tightDecomp inner outer ν).compEnd c.1)).pureOneCols.card =
        (T.1.restrictCols ((tightDecomp inner outer ν).compStart c.1)
          ((tightDecomp inner outer ν).compEnd c.1)).pureZeroCols.card) :
    b = twelveBKFiber := by
  funext T
  apply (rpp12FiberEquivComponents hle hrep).injective
  funext c
  refine component_rpp12_eq_of_pureZeroCols_eq hle hnec hconn hrep c _ _ ?_
  rw [rpp12FiberEquivComponents_apply, rpp12FiberEquivComponents_apply, twelveBKFiber_val,
    (hb T c).1, card_pureZeroCols_restrictCols_twelveBK hrep T c]

/-- Component-level canonicality of `twelveBKFiber`: for a connected skew diagram with no empty
columns and a representable partition `ν`, there is a unique involution
`b : RPP12Fiber inner outer ν → RPP12Fiber inner outer ν` (namely `twelveBKFiber`) that
interchanges the number of `0`-pure columns with the number of `1`-pure columns inside each
irreducible component. -/
theorem existsUnique_involution_interchanging_component_pureCols {ν : List ℕ}
    (hle : inner ≤ outer) (hnec : HasNoEmptyCols inner outer)
    (hconn : SchurQ.IsConnectedDiagram (outer.cells \ inner.cells))
    (hrep : IsRepresentable inner outer ν) :
    ∃! b : RPP12Fiber inner outer ν → RPP12Fiber inner outer ν,
      Function.Involutive b ∧
      ∀ (T : RPP12Fiber inner outer ν)
        (c : Fin ((tightDecomp inner outer ν).blocks.length + 1)),
        ((b T).1.restrictCols ((tightDecomp inner outer ν).compStart c.1)
            ((tightDecomp inner outer ν).compEnd c.1)).pureZeroCols.card =
          (T.1.restrictCols ((tightDecomp inner outer ν).compStart c.1)
            ((tightDecomp inner outer ν).compEnd c.1)).pureOneCols.card ∧
        ((b T).1.restrictCols ((tightDecomp inner outer ν).compStart c.1)
            ((tightDecomp inner outer ν).compEnd c.1)).pureOneCols.card =
          (T.1.restrictCols ((tightDecomp inner outer ν).compStart c.1)
            ((tightDecomp inner outer ν).compEnd c.1)).pureZeroCols.card :=
  ⟨twelveBKFiber,
    ⟨twelveBKFiber_involutive inner outer ν, fun T c ↦
      ⟨card_pureZeroCols_restrictCols_twelveBK hrep T c,
        card_pureOneCols_restrictCols_twelveBK hrep T c⟩⟩,
    fun _ hb ↦ eq_twelveBKFiber_of_interchanging_component_pureCols hle hnec hconn hrep hb.2⟩

end ComponentUniqueness

end Papers.arxiv_1509_03803
