module

public import Papers.arxiv_1509_03803.StructureCorollaries
public import Papers.arxiv_1509_03803.GeneralizedBK

/-!
# Standing-Assumption Reductions and Structure-Theoretic Symmetry of `g̃_{λ/μ}`

Formalization of the standing-assumption reductions (empty-column trimming and connected-component
factorization) and the independent second proof of the symmetry of `g̃_{λ/μ}(x; t)` via the
two-variable structure theorem from Section 7 of Pavel Galashin, Darij Grinberg, and Gaku Liu,
*Refined dual stable Grothendieck polynomials and generalized Bender-Knuth involutions*
(`arXiv:1509.03803v2`, `groth1.tex`).

The symmetry proof in this module uses `twoVarCoeffQ_isSymmetric` (from `StructureCorollaries`)
together with empty-column trimming, disconnected-component factorization, and strip
decomposition, without using any Bender-Knuth involutions.

## Main declarations

- **Containment reduction & empty-column trimming**: `twoVarCoeffQ_eq_zero_of_not_le`,
  `twoVarCoeffQ_inf_left`, `exists_mem_col_of_isConnected`, `trimCols_hasNoEmptyCols`,
  `trimCols_isConnectedDiagram`, `twoVarCoeffQ_eq_trimCols`,
  `twoVarCoeffQ_isSymmetric_of_isConnected`.
- **Disconnected-shape factorization**: `splitTopOuter`, `splitTopInner`, `splitBotInner`,
  `splitTop_sdiff`, `splitBot_sdiff`, `col_sep_of_rowSupport_empty`, `splitSkewRPPEquiv`,
  `ircont_splitSkewRPPEquiv`, `ceq_splitSkewRPPEquiv`, `splitBoundedSkewRPP2Equiv`,
  `refinedDualGrothendieck_eq_mul_of_rowSupport_empty`,
  `twoVarCoeffQ_eq_zero_of_rowSupport_empty`, `twoVarCoeffQ_eq_mul_of_rowSupport_empty`.
- **General two-variable symmetry**: `twoVarCoeffQ_isSymmetric_general`.
- **Structure-theoretic symmetry of `g̃_{λ/μ}`**:
  `rename_swap_succ_refinedDualGrothendieck_via_structure`,
  `refinedDualGrothendieck_isSymmetricFunction_via_structure`.

## Source correspondence (`groth1.tex`, Section 7)

- Section 7.1 standing-assumption reduction (lines 2783–2790):
  `trimCols_hasNoEmptyCols`, `trimCols_isConnectedDiagram`, `twoVarCoeffQ_eq_trimCols`,
  `splitTopOuter`, `splitTopInner`, `splitBotInner`, `splitSkewRPPEquiv`,
  `refinedDualGrothendieck_eq_mul_of_rowSupport_empty`, `twoVarCoeffQ_eq_mul_of_rowSupport_empty`.
- Section 7.2, Corollary 7.8 (lines 3010–3016):
  `twoVarCoeffQ_isSymmetric_general`,
  `rename_swap_succ_refinedDualGrothendieck_via_structure`,
  `refinedDualGrothendieck_isSymmetricFunction_via_structure`.
-/

public section

namespace Papers.arxiv_1509_03803

/-! ### Containment Reduction and Empty-Column Trimming for Connected Skew Diagrams -/

section EmptyColTrimming

/-- When `inner` is not contained in `outer`, there are no 12-rpps of shape `outer / inner`, so
`twoVarCoeffQ inner outer α = 0`. -/
theorem twoVarCoeffQ_eq_zero_of_not_le {inner outer : YoungDiagram} (h : ¬ inner ≤ outer)
    (α : ℕ →₀ ℕ) : twoVarCoeffQ inner outer α = 0 := by
  rw [twoVarCoeffQ_def]
  have : IsEmpty {T : BoundedSkewRPP 2 inner outer // T.1.ceq = α} := ⟨fun T ↦ h T.1.1.le⟩
  exact Fintype.sum_empty _

/-- When `inner ≤ outer`, `twoVarCoeffQ (inner ⊓ outer) outer α = twoVarCoeffQ inner outer α`. -/
theorem twoVarCoeffQ_inf_left {inner outer : YoungDiagram} (hle : inner ≤ outer) (α : ℕ →₀ ℕ) :
    twoVarCoeffQ (inner ⊓ outer) outer α = twoVarCoeffQ inner outer α := by
  rw [inf_eq_left.mpr hle]

/-- Every column between `minCol` and `maxCol` of a connected skew diagram `outer / inner` is
nonempty. -/
theorem exists_mem_col_of_isConnected {inner outer : YoungDiagram}
    (hconn : SchurQ.IsConnectedDiagram (outer.cells \ inner.cells))
    {c : ℕ} (hlo : SchurQ.minCol (outer.cells \ inner.cells) ≤ c)
    (hhi : c ≤ SchurQ.maxCol (outer.cells \ inner.cells)) :
    ∃ i : ℕ, (i, c) ∈ outer.cells \ inner.cells := by
  set D := outer.cells \ inner.cells
  have hne : D.Nonempty := ((SchurQ.isConnectedDiagram_def D).mp hconn).1
  by_contra hempty; push Not at hempty
  obtain ⟨p, hp, hpc⟩ := SchurQ.exists_mem_minCol hne
  obtain ⟨q, hq, hqc⟩ := SchurQ.exists_mem_maxCol hne
  have hlt_pc : p.2 < c :=
    (eq_or_lt_of_le (hpc.symm ▸ hlo)).elim (fun h ↦ absurd (h ▸ hp) (hempty p.1)) id
  have hlt_cq : c < q.2 :=
    (eq_or_lt_of_le (hqc.symm ▸ hhi)).elim (fun h ↦ absurd (h ▸ hq) (hempty q.1)) id
  refine ((SchurQ.isConnectedDiagram_def D).mp hconn).2
    ⟨D.filter (c < ·.2), D.filter (·.2 < c),
      ⟨q, Finset.mem_filter.mpr ⟨hq, hlt_cq⟩⟩, ⟨p, Finset.mem_filter.mpr ⟨hp, hlt_pc⟩⟩, ?_,
      fun a ha b hb ↦ ?_⟩
  · ext x; simp only [Finset.mem_union, Finset.mem_filter]
    refine ⟨fun hx ↦ ?_, fun h ↦ h.elim And.left And.left⟩
    have hne_c : x.2 ≠ c := fun h ↦ hempty x.1 (h ▸ hx)
    exact (lt_or_gt_of_ne hne_c).elim (fun h ↦ .inr ⟨hx, h⟩) (fun h ↦ .inl ⟨hx, h⟩)
  · rcases Finset.mem_filter.mp ha with ⟨haD, ha2⟩
    rcases Finset.mem_filter.mp hb with ⟨hbD, hb2⟩
    refine ⟨?_, by omega⟩
    by_contra hle
    exact hempty a.1 (SchurQ.isSkewDiagram_sdiff inner outer b hbD a haD (a.1, c)
      (by omega) le_rfl (by omega) (by omega))

/-- Trimming empty left and right columns from a connected skew diagram `outer / inner` via
`restrictCols` produces a skew diagram with no empty columns. -/
theorem trimCols_hasNoEmptyCols {inner outer : YoungDiagram}
    (hconn : SchurQ.IsConnectedDiagram (outer.cells \ inner.cells)) :
    HasNoEmptyCols
      (restrictCols inner outer (SchurQ.minCol (outer.cells \ inner.cells))
        (SchurQ.maxCol (outer.cells \ inner.cells) + 1)).1
      (restrictCols inner outer (SchurQ.minCol (outer.cells \ inner.cells))
        (SchurQ.maxCol (outer.cells \ inner.cells) + 1)).2 := by
  rw [hasNoEmptyCols_def]; intro j' hj'
  rw [restrictCols_snd, rowLen_restrictColsOuter] at hj'
  obtain ⟨i, hi⟩ := exists_mem_col_of_isConnected hconn
    (Nat.le_add_right (SchurQ.minCol (outer.cells \ inner.cells)) j') (by omega)
  exact ⟨i, mem_restrictCols_sdiff_iff.mpr ⟨by omega, hi⟩⟩

/-- Trimming empty left and right columns from a connected skew diagram `outer / inner` preserves
connectedness. -/
theorem trimCols_isConnectedDiagram {inner outer : YoungDiagram}
    (hconn : SchurQ.IsConnectedDiagram (outer.cells \ inner.cells)) :
    SchurQ.IsConnectedDiagram
      ((restrictCols inner outer (SchurQ.minCol (outer.cells \ inner.cells))
          (SchurQ.maxCol (outer.cells \ inner.cells) + 1)).2.cells \
        (restrictCols inner outer (SchurQ.minCol (outer.cells \ inner.cells))
          (SchurQ.maxCol (outer.cells \ inner.cells) + 1)).1.cells) := by
  set D := outer.cells \ inner.cells
  set c₀ := SchurQ.minCol D
  set c₁ := SchurQ.maxCol D + 1
  set D' := (restrictCols inner outer c₀ c₁).2.cells \ (restrictCols inner outer c₀ c₁).1.cells
  have hne : D.Nonempty := ((SchurQ.isConnectedDiagram_def D).mp hconn).1
  have hcell : ∀ i j', (i, j') ∈ D' ↔ (i, c₀ + j') ∈ D := fun i j' ↦ by
    rw [mem_restrictCols_sdiff_iff]
    exact ⟨And.right, fun h ↦ ⟨Nat.lt_succ_of_le (SchurQ.le_maxCol h), h⟩⟩
  have hne' : D'.Nonempty := by
    obtain ⟨p, hp⟩ := hne
    exact ⟨(p.1, p.2 - c₀), (hcell p.1 (p.2 - c₀)).mpr
      (by rwa [Nat.add_sub_cancel' (SchurQ.minCol_le hp)])⟩
  have hmin : SchurQ.minRow D' = SchurQ.minRow D := by
    obtain ⟨p, hp, hpr⟩ := SchurQ.exists_mem_minRow hne
    exact SchurQ.minRow_eq_of_bounds
      (fun q hq ↦ SchurQ.minRow_le (p := (q.1, c₀ + q.2)) ((hcell q.1 q.2).mp hq))
      ⟨(p.1, p.2 - c₀), (hcell p.1 (p.2 - c₀)).mpr
        (by rwa [Nat.add_sub_cancel' (SchurQ.minCol_le hp)]), hpr⟩
  have hmax : SchurQ.maxRow D' = SchurQ.maxRow D := by
    obtain ⟨p, hp, hpr⟩ := SchurQ.exists_mem_maxRow hne
    exact SchurQ.maxRow_eq_of_bounds
      (fun q hq ↦ SchurQ.le_maxRow (p := (q.1, c₀ + q.2)) ((hcell q.1 q.2).mp hq))
      ⟨(p.1, p.2 - c₀), (hcell p.1 (p.2 - c₀)).mpr
        (by rwa [Nat.add_sub_cancel' (SchurQ.minCol_le hp)]), hpr⟩
  refine (isConnectedDiagram_sdiff_iff _ _).mpr ⟨hne', fun i hlo hhi ↦ ?_⟩
  rw [hmin] at hlo; rw [hmax] at hhi
  obtain ⟨j, hj⟩ := ((isConnectedDiagram_sdiff_iff inner outer).mp hconn).2 i hlo hhi
  obtain ⟨hj0, hj1⟩ := mem_rowSupport.mp hj
  have hge : c₀ ≤ j := SchurQ.minCol_le hj0
  exact ⟨j - c₀, mem_rowSupport.mpr
    ⟨(hcell i (j - c₀)).mpr (by rwa [Nat.add_sub_cancel' hge]),
     (hcell (i + 1) (j - c₀)).mpr (by rwa [Nat.add_sub_cancel' hge])⟩⟩

private def unrestrictColsRPP {inner outer : YoungDiagram} {c₀ c₁ : ℕ} (hle : inner ≤ outer)
    (hlo : ∀ c ∈ outer.cells \ inner.cells, c₀ ≤ c.2)
    (hhi : ∀ c ∈ outer.cells \ inner.cells, c.2 < c₁)
    (U : BoundedSkewRPP 2 (restrictCols inner outer c₀ c₁).1 (restrictCols inner outer c₀ c₁).2) :
    BoundedSkewRPP 2 inner outer :=
  ⟨{ entry := fun i j ↦ if (i, j) ∈ outer.cells \ inner.cells then U.1 i (j - c₀) else 0
     le := hle
     row_weak' := fun {i j₁ j₂} hj h₁ h₂ ↦ by
       have hc₁ : (i, j₁) ∈ outer.cells \ inner.cells :=
         Finset.mem_sdiff.mpr ⟨outer.up_left_mem le_rfl hj.le h₂, h₁⟩
       have hc₂ : (i, j₂) ∈ outer.cells \ inner.cells :=
         Finset.mem_sdiff.mpr ⟨h₂, fun hin ↦ h₁ (inner.up_left_mem le_rfl hj.le hin)⟩
       simp only [hc₁, hc₂, ↓reduceIte]
       have hge₁ := hlo (i, j₁) hc₁; have hlt₂ := hhi (i, j₂) hc₂
       have hc₁' : (i, j₁ - c₀) ∈ (restrictCols inner outer c₀ c₁).2.cells \
           (restrictCols inner outer c₀ c₁).1.cells :=
         mem_restrictCols_sdiff_iff.mpr ⟨by omega, by rwa [Nat.add_sub_cancel' hge₁]⟩
       have hc₂' : (i, j₂ - c₀) ∈ (restrictCols inner outer c₀ c₁).2.cells \
           (restrictCols inner outer c₀ c₁).1.cells :=
         mem_restrictCols_sdiff_iff.mpr ⟨by omega, by rwa [Nat.add_sub_cancel' (hge₁.trans hj.le)]⟩
       exact U.1.row_weak' (by omega) (Finset.mem_sdiff.mp hc₁').2 (Finset.mem_sdiff.mp hc₂').1
     col_weak' := fun {i₁ i₂ j} hi h₁ h₂ ↦ by
       have hc₁ : (i₁, j) ∈ outer.cells \ inner.cells :=
         Finset.mem_sdiff.mpr ⟨outer.up_left_mem hi.le le_rfl h₂, h₁⟩
       have hc₂ : (i₂, j) ∈ outer.cells \ inner.cells :=
         Finset.mem_sdiff.mpr ⟨h₂, fun hin ↦ h₁ (inner.up_left_mem hi.le le_rfl hin)⟩
       simp only [hc₁, hc₂, ↓reduceIte]
       have hge := hlo (i₁, j) hc₁; have hlt := hhi (i₁, j) hc₁
       have hc₁' : (i₁, j - c₀) ∈ (restrictCols inner outer c₀ c₁).2.cells \
           (restrictCols inner outer c₀ c₁).1.cells :=
         mem_restrictCols_sdiff_iff.mpr ⟨by omega, by rwa [Nat.add_sub_cancel' hge]⟩
       have hc₂' : (i₂, j - c₀) ∈ (restrictCols inner outer c₀ c₁).2.cells \
           (restrictCols inner outer c₀ c₁).1.cells :=
         mem_restrictCols_sdiff_iff.mpr ⟨by omega, by rwa [Nat.add_sub_cancel' hge]⟩
       exact U.1.col_weak' hi (Finset.mem_sdiff.mp hc₁').2 (Finset.mem_sdiff.mp hc₂').1
     zeros_inner' := fun {i j} hin ↦ by
       have hn : (i, j) ∉ outer.cells \ inner.cells := fun h ↦ (Finset.mem_sdiff.mp h).2 hin
       simp only [hn, ↓reduceIte]
     zeros' := fun {i j} ho ↦ by
       have hn : (i, j) ∉ outer.cells \ inner.cells := fun h ↦ ho (Finset.mem_sdiff.mp h).1
       simp only [hn, ↓reduceIte] },
   fun i j hc ↦ by
     change (if (i, j) ∈ outer.cells \ inner.cells then U.1 i (j - c₀) else 0) < 2
     simp only [hc, ↓reduceIte]
     have hge := hlo (i, j) hc; have hlt := hhi (i, j) hc
     exact U.entry_lt (mem_restrictCols_sdiff_iff.mpr
       ⟨by omega, by rwa [Nat.add_sub_cancel' hge]⟩)⟩

private def restrictColsEquivOfBounds {inner outer : YoungDiagram} {c₀ c₁ : ℕ} (hle : inner ≤ outer)
    (hlo : ∀ c ∈ outer.cells \ inner.cells, c₀ ≤ c.2)
    (hhi : ∀ c ∈ outer.cells \ inner.cells, c.2 < c₁) :
    BoundedSkewRPP 2 inner outer ≃
      BoundedSkewRPP 2 (restrictCols inner outer c₀ c₁).1 (restrictCols inner outer c₀ c₁).2 where
  toFun T := T.restrictCols c₀ c₁
  invFun U := unrestrictColsRPP hle hlo hhi U
  left_inv T := BoundedSkewRPP.ext fun i j hc ↦ by
    have hge := hlo (i, j) hc; have hlt := hhi (i, j) hc
    change (if (i, j) ∈ outer.cells \ inner.cells then
      (T.restrictCols c₀ c₁).1 i (j - c₀) else 0) = T.1 i j
    simp only [hc, ↓reduceIte, BoundedSkewRPP.restrictCols_apply, Nat.add_sub_cancel' hge, hlt]
  right_inv U := BoundedSkewRPP.ext fun i j' hj' ↦ by
    obtain ⟨hjb, hc⟩ := mem_restrictCols_sdiff_iff.mp hj'
    rw [BoundedSkewRPP.restrictCols_apply, ite_eq_left_iff.mpr fun h ↦ absurd hjb h]
    change (if (i, c₀ + j') ∈ outer.cells \ inner.cells then
      U.1 i (c₀ + j' - c₀) else 0) = U.1 i j'
    simp only [hc, ↓reduceIte, Nat.add_sub_cancel_left]

private lemma ircont_restrictCols_of_bounds {inner outer : YoungDiagram} {c₀ c₁ : ℕ}
    (hlo : ∀ c ∈ outer.cells \ inner.cells, c₀ ≤ c.2)
    (hhi : ∀ c ∈ outer.cells \ inner.cells, c.2 < c₁)
    (T : BoundedSkewRPP 2 inner outer) (k : ℕ) :
    (T.restrictCols c₀ c₁).1.ircont k = T.1.ircont k := by
  rw [SkewReversePlanePartition.ircont_apply, SkewReversePlanePartition.ircont_apply]
  refine Finset.card_nbij' (fun p ↦ (c₀ + p.1, p.2)) (fun p ↦ (p.1 - c₀, p.2))
    (fun p hp ↦ ?_) (fun p hp ↦ ?_) (fun p _ ↦ Prod.ext (Nat.add_sub_cancel_left c₀ p.1) rfl)
    (fun p hp ↦ ?_)
  · rw [Finset.mem_coe, Finset.mem_filter, SkewReversePlanePartition.mem_colLetterPairs] at hp ⊢
    obtain ⟨⟨i, hi, hval⟩, hpk⟩ := hp
    obtain ⟨hjb, hc⟩ := mem_restrictCols_sdiff_iff.mp hi
    rw [BoundedSkewRPP.restrictCols_apply, ite_eq_left_iff.mpr fun h ↦ absurd hjb h] at hval
    exact ⟨⟨i, hc, hval⟩, hpk⟩
  · rw [Finset.mem_coe, Finset.mem_filter, SkewReversePlanePartition.mem_colLetterPairs] at hp ⊢
    obtain ⟨⟨i, hi, hval⟩, hpk⟩ := hp
    have hge := hlo (i, p.1) hi; have hlt := hhi (i, p.1) hi
    have hadd : c₀ + (p.1 - c₀) = p.1 := Nat.add_sub_cancel' hge
    dsimp only
    refine ⟨⟨i, mem_restrictCols_sdiff_iff.mpr ⟨by omega, by rwa [hadd]⟩, ?_⟩, hpk⟩
    rw [BoundedSkewRPP.restrictCols_apply, hadd, ite_eq_left_iff.mpr fun h ↦ absurd hlt h]
    exact hval
  · rw [Finset.mem_coe, Finset.mem_filter, SkewReversePlanePartition.mem_colLetterPairs] at hp
    obtain ⟨i, hi, _⟩ := hp.1
    exact Prod.ext (Nat.add_sub_cancel' (hlo (i, p.1) hi)) rfl

private lemma ceq_restrictCols_of_bounds {inner outer : YoungDiagram} {c₀ c₁ : ℕ}
    (hlo : ∀ c ∈ outer.cells \ inner.cells, c₀ ≤ c.2)
    (hhi : ∀ c ∈ outer.cells \ inner.cells, c.2 < c₁)
    (T : BoundedSkewRPP 2 inner outer) :
    (T.restrictCols c₀ c₁).1.ceq = T.1.ceq := by
  ext r; rw [SkewReversePlanePartition.ceq_apply, SkewReversePlanePartition.ceq_apply]
  refine Finset.card_nbij' (fun c ↦ (c.1, c₀ + c.2)) (fun c ↦ (c.1, c.2 - c₀))
    (fun c hc ↦ ?_) (fun c hc ↦ ?_) (fun c _ ↦ Prod.ext rfl (Nat.add_sub_cancel_left c₀ c.2))
    (fun c hc ↦ ?_)
  · rw [Finset.mem_coe, Finset.mem_filter, SkewReversePlanePartition.mem_redundantCells] at hc ⊢
    obtain ⟨⟨h1, h2, heq⟩, hr⟩ := hc
    obtain ⟨hjb, hc1⟩ := mem_restrictCols_sdiff_iff.mp h1
    obtain ⟨_, hc2⟩ := mem_restrictCols_sdiff_iff.mp h2
    simp only [BoundedSkewRPP.restrictCols_apply, hjb, ↓reduceIte] at heq
    exact ⟨⟨hc1, hc2, heq⟩, hr⟩
  · rw [Finset.mem_coe, Finset.mem_filter, SkewReversePlanePartition.mem_redundantCells] at hc ⊢
    obtain ⟨⟨h1, h2, heq⟩, hr⟩ := hc
    have hge := hlo c h1; have hlt := hhi c h1
    have hadd : c₀ + (c.2 - c₀) = c.2 := Nat.add_sub_cancel' hge
    dsimp only
    have h1' : (c.1, c.2 - c₀) ∈ (restrictCols inner outer c₀ c₁).2.cells \
        (restrictCols inner outer c₀ c₁).1.cells :=
      mem_restrictCols_sdiff_iff.mpr ⟨by omega, by rwa [hadd]⟩
    have h2' : (c.1 + 1, c.2 - c₀) ∈ (restrictCols inner outer c₀ c₁).2.cells \
        (restrictCols inner outer c₀ c₁).1.cells :=
      mem_restrictCols_sdiff_iff.mpr ⟨by omega, by rwa [hadd]⟩
    refine ⟨⟨h1', h2', ?_⟩, hr⟩
    simp only [BoundedSkewRPP.restrictCols_apply, hadd, hlt, ↓reduceIte]
    exact heq
  · rw [Finset.mem_coe, Finset.mem_filter, SkewReversePlanePartition.mem_redundantCells] at hc
    exact Prod.ext rfl (Nat.add_sub_cancel' (hlo c hc.1.1))

/-- Trimming empty left and right columns preserves `twoVarCoeffQ inner outer α`. -/
theorem twoVarCoeffQ_eq_trimCols {inner outer : YoungDiagram} (hle : inner ≤ outer) (α : ℕ →₀ ℕ) :
    twoVarCoeffQ inner outer α =
      twoVarCoeffQ
        (restrictCols inner outer (SchurQ.minCol (outer.cells \ inner.cells))
          (SchurQ.maxCol (outer.cells \ inner.cells) + 1)).1
        (restrictCols inner outer (SchurQ.minCol (outer.cells \ inner.cells))
          (SchurQ.maxCol (outer.cells \ inner.cells) + 1)).2 α := by
  set D := outer.cells \ inner.cells
  set c₀ := SchurQ.minCol D
  set c₁ := SchurQ.maxCol D + 1
  have hlo : ∀ c ∈ D, c₀ ≤ c.2 := fun _ hc ↦ SchurQ.minCol_le hc
  have hhi : ∀ c ∈ D, c.2 < c₁ := fun _ hc ↦ Nat.lt_succ_of_le (SchurQ.le_maxCol hc)
  let e0 := restrictColsEquivOfBounds hle hlo hhi
  let e : {T : BoundedSkewRPP 2 inner outer // T.1.ceq = α} ≃
      {U : BoundedSkewRPP 2 (restrictCols inner outer c₀ c₁).1
        (restrictCols inner outer c₀ c₁).2 // U.1.ceq = α} :=
    { toFun := fun ⟨T, hT⟩ ↦ ⟨e0 T, (ceq_restrictCols_of_bounds hlo hhi T).trans hT⟩
      invFun := fun ⟨U, hU⟩ ↦ ⟨e0.symm U, by
        have h1 : (e0 (e0.symm U)).1.ceq = (e0.symm U).1.ceq :=
          ceq_restrictCols_of_bounds hlo hhi (e0.symm U)
        rw [Equiv.apply_symm_apply] at h1
        exact h1.symm.trans hU⟩
      left_inv := fun ⟨T, _⟩ ↦ Subtype.ext (e0.left_inv T)
      right_inv := fun ⟨U, _⟩ ↦ Subtype.ext (e0.right_inv U) }
  rw [twoVarCoeffQ_def, twoVarCoeffQ_def]
  exact Fintype.sum_equiv e _ _ fun ⟨T, _⟩ ↦ by
    change (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℤ) ^ T.1.ircont 0 *
        MvPolynomial.X 1 ^ T.1.ircont 1 =
      MvPolynomial.X 0 ^ (T.restrictCols c₀ c₁).1.ircont 0 *
        MvPolynomial.X 1 ^ (T.restrictCols c₀ c₁).1.ircont 1
    rw [ircont_restrictCols_of_bounds hlo hhi T 0, ircont_restrictCols_of_bounds hlo hhi T 1]

/-- For any connected skew diagram `outer / inner` (without requiring `HasNoEmptyCols`), every
two-variable coefficient `twoVarCoeffQ inner outer α` is symmetric in `(x_1, x_2)`. -/
theorem twoVarCoeffQ_isSymmetric_of_isConnected {inner outer : YoungDiagram} (hle : inner ≤ outer)
    (hconn : SchurQ.IsConnectedDiagram (outer.cells \ inner.cells)) (α : ℕ →₀ ℕ) :
    (twoVarCoeffQ inner outer α).IsSymmetric := by
  rw [twoVarCoeffQ_eq_trimCols hle α]
  exact twoVarCoeffQ_isSymmetric (restrictColsInner_le_restrictColsOuter hle)
    (trimCols_hasNoEmptyCols hconn) (trimCols_isConnectedDiagram hconn) α

end EmptyColTrimming

/-! ### Disconnected Skew Diagram Factorization -/

section DisconnectedSplit

/-- Upper truncation of a Young diagram `outer` retaining rows `0, ..., r`. -/
def splitTopOuter (outer : YoungDiagram) (r : ℕ) : YoungDiagram where
  cells := outer.cells.filter fun c ↦ c.1 ≤ r
  isLowerSet := by
    rintro ⟨i₂, j₂⟩ ⟨i₁, j₁⟩ ⟨hi : i₁ ≤ i₂, hj : j₁ ≤ j₂⟩ hc₂
    rw [Finset.mem_coe, Finset.mem_filter, YoungDiagram.mem_cells] at hc₂ ⊢
    exact ⟨outer.up_left_mem hi hj hc₂.1, hi.trans hc₂.2⟩

theorem splitTopOuter_def (outer : YoungDiagram) (r : ℕ) :
    (splitTopOuter outer r).cells = outer.cells.filter fun c ↦ c.1 ≤ r := (rfl)

@[simp, grind =]
theorem mem_splitTopOuter {outer : YoungDiagram} {r : ℕ} {c : ℕ × ℕ} :
    c ∈ splitTopOuter outer r ↔ c ∈ outer ∧ c.1 ≤ r := by
  rw [← YoungDiagram.mem_cells, splitTopOuter_def, Finset.mem_filter, YoungDiagram.mem_cells]

/-- Inner diagram of the top piece when splitting `outer / inner` between rows `r` and `r + 1`. -/
def splitTopInner (inner outer : YoungDiagram) (r : ℕ) : YoungDiagram :=
  inner ⊓ splitTopOuter outer r

/-- Inner diagram of the bottom piece when splitting `outer / inner` between rows `r` and
`r + 1`. -/
def splitBotInner (inner outer : YoungDiagram) (r : ℕ) : YoungDiagram :=
  inner ⊔ splitTopOuter outer r

theorem splitTopInner_def (inner outer : YoungDiagram) (r : ℕ) :
    splitTopInner inner outer r = inner ⊓ splitTopOuter outer r := (rfl)

theorem splitBotInner_def (inner outer : YoungDiagram) (r : ℕ) :
    splitBotInner inner outer r = inner ⊔ splitTopOuter outer r := (rfl)

@[simp, grind =]
theorem mem_splitTopInner {inner outer : YoungDiagram} {r : ℕ} {c : ℕ × ℕ} :
    c ∈ splitTopInner inner outer r ↔ c ∈ inner ∧ c ∈ outer ∧ c.1 ≤ r := by
  rw [splitTopInner_def, YoungDiagram.mem_inf, mem_splitTopOuter]

@[simp, grind =]
theorem mem_splitBotInner {inner outer : YoungDiagram} {r : ℕ} {c : ℕ × ℕ} :
    c ∈ splitBotInner inner outer r ↔ c ∈ inner ∨ (c ∈ outer ∧ c.1 ≤ r) := by
  rw [splitBotInner_def, YoungDiagram.mem_sup, mem_splitTopOuter]

theorem splitTopInner_le_splitTopOuter (inner outer : YoungDiagram) (r : ℕ) :
    splitTopInner inner outer r ≤ splitTopOuter outer r := inf_le_right

theorem splitBotInner_le_outer {inner outer : YoungDiagram} (hle : inner ≤ outer) (r : ℕ) :
    splitBotInner inner outer r ≤ outer :=
  sup_le hle fun _ hc ↦ (mem_splitTopOuter.mp hc).1

/-- The top skew cells are precisely the skew cells of `outer / inner` in rows `≤ r`. -/
theorem splitTop_sdiff (inner outer : YoungDiagram) (r : ℕ) :
    (splitTopOuter outer r).cells \ (splitTopInner inner outer r).cells =
      (outer.cells \ inner.cells).filter fun c ↦ c.1 ≤ r := by
  ext c; simp only [Finset.mem_sdiff, Finset.mem_filter, YoungDiagram.mem_cells,
    mem_splitTopOuter, mem_splitTopInner]; tauto

/-- The bottom skew cells are precisely the skew cells of `outer / inner` in rows `> r`. -/
theorem splitBot_sdiff (inner outer : YoungDiagram) (r : ℕ) :
    outer.cells \ (splitBotInner inner outer r).cells =
      (outer.cells \ inner.cells).filter fun c ↦ r < c.1 := by
  ext c; simp only [Finset.mem_sdiff, Finset.mem_filter, YoungDiagram.mem_cells, mem_splitBotInner]
  exact ⟨fun ⟨ho, hnot⟩ ↦ ⟨⟨ho, fun hi ↦ hnot (.inl hi)⟩,
      Nat.lt_of_not_ge fun hle ↦ hnot (.inr ⟨ho, hle⟩)⟩,
    fun ⟨⟨ho, hi⟩, hgt⟩ ↦ ⟨ho, fun h ↦ h.elim hi fun h' ↦ by omega⟩⟩

/-- When `rowSupport inner outer r = ∅`, top skew cells lie in columns `≥ inner.rowLen r` and
bottom skew cells lie in columns `< inner.rowLen r`. -/
theorem col_sep_of_rowSupport_empty {inner outer : YoungDiagram} {r : ℕ}
    (hgap : rowSupport inner outer r = ∅) :
    (∀ c ∈ (splitTopOuter outer r).cells \ (splitTopInner inner outer r).cells,
      inner.rowLen r ≤ c.2) ∧
    (∀ c ∈ outer.cells \ (splitBotInner inner outer r).cells, c.2 < inner.rowLen r) := by
  have hle_gap : outer.rowLen (r + 1) ≤ inner.rowLen r :=
    not_lt.mp fun hlt ↦ (rowSupport_nonempty_iff.mpr hlt).ne_empty hgap
  refine ⟨fun c hc ↦ ?_, fun c hc ↦ ?_⟩
  · rw [splitTop_sdiff, Finset.mem_filter] at hc
    exact (inner.rowLen_anti c.1 r hc.2).trans (mem_sdiff_iff_rowLen.mp hc.1).1
  · rw [splitBot_sdiff, Finset.mem_filter] at hc
    exact ((mem_sdiff_iff_rowLen.mp hc.1).2.trans_le
      (outer.rowLen_anti (r + 1) c.1 hc.2)).trans_le hle_gap

/-- Restricting a skew reverse plane partition to the top piece (rows `≤ r`). -/
def splitTopRPP {inner outer : YoungDiagram} (T : SkewReversePlanePartition inner outer) (r : ℕ) :
    SkewReversePlanePartition (splitTopInner inner outer r) (splitTopOuter outer r) where
  entry i j := if i ≤ r then T i j else 0
  le := splitTopInner_le_splitTopOuter inner outer r
  row_weak' {i j₁ j₂} hj h₁ h₂ := by
    rw [mem_splitTopOuter] at h₂
    simp only [h₂.2, ↓reduceIte]
    exact T.row_weak' hj
      (fun hin ↦ h₁ (mem_splitTopInner.mpr ⟨hin, outer.up_left_mem le_rfl hj.le h₂.1, h₂.2⟩)) h₂.1
  col_weak' {i₁ i₂ j} hi h₁ h₂ := by
    rw [mem_splitTopOuter] at h₂
    have hi₁ : i₁ ≤ r := hi.le.trans h₂.2
    simp only [hi₁, h₂.2, ↓reduceIte]
    exact T.col_weak' hi
      (fun hin ↦ h₁ (mem_splitTopInner.mpr ⟨hin, outer.up_left_mem hi.le le_rfl h₂.1, hi₁⟩)) h₂.1
  zeros_inner' {i j} h := by
    rw [mem_splitTopInner] at h; simp only [h.2.2, ↓reduceIte, T.zeros_of_mem_inner h.1]
  zeros' {i j} h := by
    split_ifs with hr
    · exact T.zeros fun ho ↦ h (mem_splitTopOuter.mpr ⟨ho, hr⟩)
    · rfl

/-- Restricting a skew reverse plane partition to the bottom piece (rows `> r`). -/
def splitBotRPP {inner outer : YoungDiagram} (T : SkewReversePlanePartition inner outer) (r : ℕ) :
    SkewReversePlanePartition (splitBotInner inner outer r) outer where
  entry i j := if r < i then T i j else 0
  le := splitBotInner_le_outer T.le r
  row_weak' {i j₁ j₂} hj h₁ h₂ := by
    have hr : r < i := Nat.lt_of_not_ge fun hle ↦
      h₁ (mem_splitBotInner.mpr (.inr ⟨outer.up_left_mem le_rfl hj.le h₂, hle⟩))
    simp only [hr, ↓reduceIte]
    exact T.row_weak' hj (fun hin ↦ h₁ (mem_splitBotInner.mpr (.inl hin))) h₂
  col_weak' {i₁ i₂ j} hi h₁ h₂ := by
    have hr₁ : r < i₁ := Nat.lt_of_not_ge fun hle ↦
      h₁ (mem_splitBotInner.mpr (.inr ⟨outer.up_left_mem hi.le le_rfl h₂, hle⟩))
    simp only [hr₁, hr₁.trans hi, ↓reduceIte]
    exact T.col_weak' hi (fun hin ↦ h₁ (mem_splitBotInner.mpr (.inl hin))) h₂
  zeros_inner' {i j} h := by
    rcases mem_splitBotInner.mp h with hi | ⟨_, hle⟩
    · simp only [T.zeros_of_mem_inner hi, ite_self]
    · exact ite_eq_right_iff.mpr fun hgt ↦ absurd hgt (not_lt_of_ge hle)
  zeros' {i j} h := by simp only [T.zeros h, ite_self]

/-- Gluing a top and bottom skew reverse plane partition across an empty row-support gap
`rowSupport inner outer r = ∅`. -/
def glueSplitRPP {inner outer : YoungDiagram} {r : ℕ} (hle : inner ≤ outer)
    (hgap : rowSupport inner outer r = ∅)
    (T₁ : SkewReversePlanePartition (splitTopInner inner outer r) (splitTopOuter outer r))
    (T₂ : SkewReversePlanePartition (splitBotInner inner outer r) outer) :
    SkewReversePlanePartition inner outer where
  entry i j := if i ≤ r then T₁ i j else T₂ i j
  le := hle
  row_weak' {i j₁ j₂} hj h₁ h₂ := by
    split_ifs with hr
    · exact T₁.row_weak' hj (fun h ↦ h₁ (mem_splitTopInner.mp h).1)
        (mem_splitTopOuter.mpr ⟨h₂, hr⟩)
    · exact T₂.row_weak' hj
        (fun h ↦ (mem_splitBotInner.mp h).elim h₁ (fun h' ↦ absurd h'.2 hr)) h₂
  col_weak' {i₁ i₂ j} hi h₁ h₂ := by
    by_cases h1r : i₁ ≤ r
    · by_cases h2r : i₂ ≤ r
      · simp only [h1r, h2r, ↓reduceIte]
        exact T₁.col_weak' hi (fun h ↦ h₁ (mem_splitTopInner.mp h).1)
          (mem_splitTopOuter.mpr ⟨h₂, h2r⟩)
      · exfalso
        have hsep := col_sep_of_rowSupport_empty hgap
        have := hsep.1 (i₁, j) ((splitTop_sdiff inner outer r).symm ▸ Finset.mem_filter.mpr
          ⟨Finset.mem_sdiff.mpr ⟨outer.up_left_mem hi.le le_rfl h₂, h₁⟩, h1r⟩)
        have := hsep.2 (i₂, j) ((splitBot_sdiff inner outer r).symm ▸ Finset.mem_filter.mpr
          ⟨Finset.mem_sdiff.mpr ⟨h₂, fun hin ↦ h₁ (inner.up_left_mem hi.le le_rfl hin)⟩,
            Nat.lt_of_not_le h2r⟩)
        omega
    · simp only [h1r, show ¬ i₂ ≤ r by omega, ↓reduceIte]
      exact T₂.col_weak' hi
        (fun h ↦ (mem_splitBotInner.mp h).elim h₁ (fun h' ↦ absurd h'.2 h1r)) h₂
  zeros_inner' {i j} h := by
    split_ifs with hr
    · exact T₁.zeros_of_mem_inner (mem_splitTopInner.mpr ⟨h, hle h, hr⟩)
    · exact T₂.zeros_of_mem_inner (mem_splitBotInner.mpr (.inl h))
  zeros' {i j} h := by
    split_ifs with hr
    · exact T₁.zeros fun h' ↦ h (mem_splitTopOuter.mp h').1
    · exact T₂.zeros h

/-- Canonical bijection splitting a skew reverse plane partition across a row `r` with
`rowSupport inner outer r = ∅`. -/
def splitSkewRPPEquiv {inner outer : YoungDiagram} {r : ℕ} (hle : inner ≤ outer)
    (hgap : rowSupport inner outer r = ∅) :
    SkewReversePlanePartition inner outer ≃
      SkewReversePlanePartition (splitTopInner inner outer r) (splitTopOuter outer r) ×
        SkewReversePlanePartition (splitBotInner inner outer r) outer where
  toFun T := (splitTopRPP T r, splitBotRPP T r)
  invFun p := glueSplitRPP hle hgap p.1 p.2
  left_inv T := SkewReversePlanePartition.ext fun i j ↦ by
    change (if i ≤ r then (if i ≤ r then T i j else 0) else (if r < i then T i j else 0)) = T i j
    split_ifs with h1 h2
    · rfl
    · rfl
    · omega
  right_inv p := Prod.ext
    (SkewReversePlanePartition.ext fun i j ↦ by
      change (if i ≤ r then (if i ≤ r then p.1 i j else p.2 i j) else 0) = p.1 i j
      split_ifs with hr
      · rfl
      · exact (p.1.zeros fun h ↦ hr (mem_splitTopOuter.mp h).2).symm)
    (SkewReversePlanePartition.ext fun i j ↦ by
      change (if r < i then (if i ≤ r then p.1 i j else p.2 i j) else 0) = p.2 i j
      split_ifs with hr1 hr2
      · omega
      · rfl
      · by_cases ho : (i, j) ∈ outer
        · exact (p.2.zeros_of_mem_inner
            (mem_splitBotInner.mpr (.inr ⟨ho, Nat.le_of_not_lt hr1⟩))).symm
        · exact (p.2.zeros ho).symm)

/-- Under `splitSkewRPPEquiv`, `ircont` splits additively because the top and bottom pieces occupy
disjoint column ranges. -/
theorem ircont_splitSkewRPPEquiv {inner outer : YoungDiagram} {r : ℕ}
    (hgap : rowSupport inner outer r = ∅) (T : SkewReversePlanePartition inner outer) :
    T.ircont = (splitTopRPP T r).ircont + (splitBotRPP T r).ircont := by
  have hsep := col_sep_of_rowSupport_empty hgap
  have hdisj : Disjoint (splitTopRPP T r).colLetterPairs (splitBotRPP T r).colLetterPairs :=
    Finset.disjoint_left.mpr fun p h1 h2 ↦ by
      obtain ⟨i₁, hi₁, _⟩ := SkewReversePlanePartition.mem_colLetterPairs.mp h1
      obtain ⟨i₂, hi₂, _⟩ := SkewReversePlanePartition.mem_colLetterPairs.mp h2
      have := hsep.1 _ hi₁; have := hsep.2 _ hi₂; omega
  have hunion : T.colLetterPairs =
      (splitTopRPP T r).colLetterPairs ∪ (splitBotRPP T r).colLetterPairs := by
    ext ⟨j, k⟩; simp only [Finset.mem_union, SkewReversePlanePartition.mem_colLetterPairs]
    constructor
    · rintro ⟨i, hi, hval⟩
      by_cases hr : i ≤ r
      · refine .inl ⟨i, (splitTop_sdiff inner outer r).symm ▸ Finset.mem_filter.mpr ⟨hi, hr⟩, ?_⟩
        change (if i ≤ r then T i j else 0) = k; simpa only [hr, ↓reduceIte] using hval
      · have hgt : r < i := Nat.lt_of_not_le hr
        refine .inr ⟨i, (splitBot_sdiff inner outer r).symm ▸ Finset.mem_filter.mpr ⟨hi, hgt⟩, ?_⟩
        change (if r < i then T i j else 0) = k; simpa only [hgt, ↓reduceIte] using hval
    · rintro (⟨i, hi, hval⟩ | ⟨i, hi, hval⟩)
      · rw [splitTop_sdiff, Finset.mem_filter] at hi
        change (if i ≤ r then T i j else 0) = k at hval
        simp only [hi.2, ↓reduceIte] at hval; exact ⟨i, hi.1, hval⟩
      · rw [splitBot_sdiff, Finset.mem_filter] at hi
        change (if r < i then T i j else 0) = k at hval
        simp only [hi.2, ↓reduceIte] at hval; exact ⟨i, hi.1, hval⟩
  ext k
  rw [Finsupp.add_apply, SkewReversePlanePartition.ircont_apply,
    SkewReversePlanePartition.ircont_apply, SkewReversePlanePartition.ircont_apply,
    hunion, Finset.filter_union, Finset.card_union_of_disjoint
      (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]

/-- When `rowSupport inner outer r = ∅`, `T.ceq` vanishes at `r` and splits into top (`< r`) and
bottom (`> r`) pieces summing to `T.ceq`. -/
theorem ceq_splitSkewRPPEquiv {inner outer : YoungDiagram} {r : ℕ}
    (hgap : rowSupport inner outer r = ∅) (T : SkewReversePlanePartition inner outer) :
    T.ceq = (splitTopRPP T r).ceq + (splitBotRPP T r).ceq ∧
      T.ceq r = 0 ∧
      (∀ i, r ≤ i → (splitTopRPP T r).ceq i = 0) ∧
      (∀ i, i ≤ r → (splitBotRPP T r).ceq i = 0) := by
  have hred_top : (splitTopRPP T r).redundantCells =
      T.redundantCells.filter fun c ↦ c.1 < r := by
    ext ⟨i, j⟩
    simp only [SkewReversePlanePartition.mem_redundantCells, Finset.mem_filter, splitTop_sdiff]
    constructor
    · rintro ⟨⟨h1, hi1⟩, ⟨h2, hi2⟩, heq⟩
      change (if i ≤ r then T i j else 0) = (if i + 1 ≤ r then T (i + 1) j else 0) at heq
      simp only [hi1, hi2, ↓reduceIte] at heq; exact ⟨⟨h1, h2, heq⟩, by omega⟩
    · rintro ⟨⟨h1, h2, heq⟩, hlt⟩
      refine ⟨⟨h1, by omega⟩, ⟨h2, by omega⟩, ?_⟩
      change (if i ≤ r then T i j else 0) = (if i + 1 ≤ r then T (i + 1) j else 0)
      simp only [show i ≤ r by omega, show i + 1 ≤ r by omega, ↓reduceIte, heq]
  have hred_bot : (splitBotRPP T r).redundantCells =
      T.redundantCells.filter fun c ↦ r < c.1 := by
    ext ⟨i, j⟩
    simp only [SkewReversePlanePartition.mem_redundantCells, Finset.mem_filter, splitBot_sdiff]
    constructor
    · rintro ⟨⟨h1, hi1⟩, ⟨h2, hi2⟩, heq⟩
      change (if r < i then T i j else 0) = (if r < i + 1 then T (i + 1) j else 0) at heq
      simp only [hi1, hi2, ↓reduceIte] at heq; exact ⟨⟨h1, h2, heq⟩, hi1⟩
    · rintro ⟨⟨h1, h2, heq⟩, hgt⟩
      refine ⟨⟨h1, hgt⟩, ⟨h2, by omega⟩, ?_⟩
      change (if r < i then T i j else 0) = (if r < i + 1 then T (i + 1) j else 0)
      simp only [hgt, show r < i + 1 by omega, ↓reduceIte, heq]
  have htop_zero : ∀ i, r ≤ i → (splitTopRPP T r).ceq i = 0 := fun i hi ↦ by
    rw [SkewReversePlanePartition.ceq_apply, hred_top, Finset.card_eq_zero,
      Finset.filter_eq_empty_iff]
    intro c hc hci; rw [Finset.mem_filter] at hc; omega
  have hbot_zero : ∀ i, i ≤ r → (splitBotRPP T r).ceq i = 0 := fun i hi ↦ by
    rw [SkewReversePlanePartition.ceq_apply, hred_bot, Finset.card_eq_zero,
      Finset.filter_eq_empty_iff]
    intro c hc hci; rw [Finset.mem_filter] at hc; omega
  have hr_zero : T.ceq r = 0 := by
    rw [SkewReversePlanePartition.ceq_apply, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro c hc hr
    obtain ⟨h1, h2, _⟩ := SkewReversePlanePartition.mem_redundantCells.mp hc
    have hmem : c.2 ∈ rowSupport inner outer r := mem_rowSupport.mpr ⟨hr ▸ h1, hr ▸ h2⟩
    rw [hgap] at hmem; exact Finset.notMem_empty _ hmem
  refine ⟨?_, hr_zero, htop_zero, hbot_zero⟩
  ext i; rw [Finsupp.add_apply]
  rcases lt_trichotomy i r with hlt | rfl | hgt
  · rw [hbot_zero i hlt.le, add_zero, SkewReversePlanePartition.ceq_apply,
      SkewReversePlanePartition.ceq_apply, hred_top]
    congr 1; ext c; simp only [Finset.mem_filter]
    exact ⟨fun ⟨hc, hci⟩ ↦ ⟨⟨hc, hci ▸ hlt⟩, hci⟩, fun ⟨⟨hc, _⟩, hci⟩ ↦ ⟨hc, hci⟩⟩
  · rw [hr_zero, htop_zero i le_rfl, hbot_zero i le_rfl]
  · rw [htop_zero i hgt.le, zero_add, SkewReversePlanePartition.ceq_apply,
      SkewReversePlanePartition.ceq_apply, hred_bot]
    congr 1; ext c; simp only [Finset.mem_filter]
    exact ⟨fun ⟨hc, hci⟩ ↦ ⟨⟨hc, hci ▸ hgt⟩, hci⟩, fun ⟨⟨hc, _⟩, hci⟩ ↦ ⟨hc, hci⟩⟩

/-- Two-variable (`BoundedSkewRPP 2`) counterpart of `splitSkewRPPEquiv`. -/
def splitBoundedSkewRPP2Equiv {inner outer : YoungDiagram} {r : ℕ} (hle : inner ≤ outer)
    (hgap : rowSupport inner outer r = ∅) :
    BoundedSkewRPP 2 inner outer ≃
      BoundedSkewRPP 2 (splitTopInner inner outer r) (splitTopOuter outer r) ×
        BoundedSkewRPP 2 (splitBotInner inner outer r) outer where
  toFun T :=
    (⟨splitTopRPP T.1 r, fun i j hc ↦ by
      rw [splitTop_sdiff, Finset.mem_filter] at hc
      change (if i ≤ r then T.1 i j else 0) < 2
      simpa only [hc.2, ↓reduceIte] using T.entry_lt hc.1⟩,
     ⟨splitBotRPP T.1 r, fun i j hc ↦ by
      rw [splitBot_sdiff, Finset.mem_filter] at hc
      change (if r < i then T.1 i j else 0) < 2
      simpa only [hc.2, ↓reduceIte] using T.entry_lt hc.1⟩)
  invFun p :=
    ⟨glueSplitRPP hle hgap p.1.1 p.2.1, fun i j hc ↦ by
      change (if i ≤ r then p.1.1 i j else p.2.1 i j) < 2
      split_ifs with hr
      · exact p.1.entry_lt ((splitTop_sdiff inner outer r).symm ▸ Finset.mem_filter.mpr ⟨hc, hr⟩)
      · exact p.2.entry_lt ((splitBot_sdiff inner outer r).symm ▸
          Finset.mem_filter.mpr ⟨hc, Nat.lt_of_not_le hr⟩)⟩
  left_inv T := Subtype.ext ((splitSkewRPPEquiv hle hgap).left_inv T.1)
  right_inv p := Prod.ext
    (Subtype.ext (congrArg Prod.fst ((splitSkewRPPEquiv hle hgap).right_inv (p.1.1, p.2.1))))
    (Subtype.ext (congrArg Prod.snd ((splitSkewRPPEquiv hle hgap).right_inv (p.1.1, p.2.1))))

/-- **Disconnected factorization of `g̃_{λ/μ}`**: whenever `inner ≤ outer` and
`rowSupport inner outer r = ∅`, the refined dual stable Grothendieck polynomial factors as the
product of those of the top and bottom pieces. -/
theorem refinedDualGrothendieck_eq_mul_of_rowSupport_empty {inner outer : YoungDiagram} {r : ℕ}
    (hle : inner ≤ outer) (hgap : rowSupport inner outer r = ∅) :
    refinedDualGrothendieck inner outer =
      refinedDualGrothendieck (splitTopInner inner outer r) (splitTopOuter outer r) *
        refinedDualGrothendieck (splitBotInner inner outer r) outer := by
  classical
  refine MvPowerSeries.ext fun β ↦ MvPolynomial.ext_iff.mpr fun α ↦ ?_
  rw [coeff_coeff_refinedDualGrothendieck, MvPowerSeries.coeff_mul, MvPolynomial.coeff_sum]
  have hterm : ∀ p ∈ Finset.antidiagonal β,
      (MvPowerSeries.coeff p.1
          (refinedDualGrothendieck (splitTopInner inner outer r) (splitTopOuter outer r)) *
        MvPowerSeries.coeff p.2
          (refinedDualGrothendieck (splitBotInner inner outer r) outer)).coeff α =
      ∑ q ∈ Finset.antidiagonal α,
        (Nat.card ({T₁ : SkewReversePlanePartition (splitTopInner inner outer r)
            (splitTopOuter outer r) // T₁.ircont = p.1 ∧ T₁.ceq = q.1} ×
          {T₂ : SkewReversePlanePartition (splitBotInner inner outer r) outer //
            T₂.ircont = p.2 ∧ T₂.ceq = q.2}) : ℤ) := fun p _ ↦ by
    rw [MvPolynomial.coeff_mul]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [coeff_coeff_refinedDualGrothendieck, coeff_coeff_refinedDualGrothendieck, ← Nat.cast_mul,
      Nat.card_prod]
  rw [Finset.sum_congr rfl hterm]
  simp_rw [← Nat.cast_sum]
  congr 1
  rw [← Finset.sum_product']
  let S := Finset.antidiagonal β ×ˢ Finset.antidiagonal α
  let _ : ∀ x : S, Fintype
      ({T₁ : SkewReversePlanePartition (splitTopInner inner outer r) (splitTopOuter outer r) //
        T₁.ircont = x.1.1.1 ∧ T₁.ceq = x.1.2.1} ×
      {T₂ : SkewReversePlanePartition (splitBotInner inner outer r) outer //
        T₂.ircont = x.1.1.2 ∧ T₂.ceq = x.1.2.2}) := fun x ↦ by
    have : Finite {T₁ : SkewReversePlanePartition (splitTopInner inner outer r)
        (splitTopOuter outer r) // T₁.ircont = x.1.1.1 ∧ T₁.ceq = x.1.2.1} :=
      Finite.of_injective (β := {T₁ : SkewReversePlanePartition (splitTopInner inner outer r)
          (splitTopOuter outer r) // T₁.ircont = x.1.1.1})
        (fun T ↦ ⟨T.1, T.2.1⟩) (fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h))
    have : Finite {T₂ : SkewReversePlanePartition (splitBotInner inner outer r) outer //
        T₂.ircont = x.1.1.2 ∧ T₂.ceq = x.1.2.2} :=
      Finite.of_injective (β := {T₂ : SkewReversePlanePartition (splitBotInner inner outer r)
          outer // T₂.ircont = x.1.1.2})
        (fun T ↦ ⟨T.1, T.2.1⟩) (fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h))
    exact Fintype.ofFinite _
  let e : (Σ x : S,
        {T₁ : SkewReversePlanePartition (splitTopInner inner outer r) (splitTopOuter outer r) //
          T₁.ircont = x.1.1.1 ∧ T₁.ceq = x.1.2.1} ×
        {T₂ : SkewReversePlanePartition (splitBotInner inner outer r) outer //
          T₂.ircont = x.1.1.2 ∧ T₂.ceq = x.1.2.2}) ≃
      {T : SkewReversePlanePartition inner outer // T.ircont = β ∧ T.ceq = α} :=
    Equiv.ofBijective
      (fun ⟨⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, hmem⟩, ⟨T₁, hβ1, hα1⟩, ⟨T₂, hβ2, hα2⟩⟩ ↦
        ⟨glueSplitRPP hle hgap T₁ T₂, by
          have hp := (splitSkewRPPEquiv hle hgap).right_inv (T₁, T₂)
          have htop : splitTopRPP (glueSplitRPP hle hgap T₁ T₂) r = T₁ := congrArg Prod.fst hp
          have hbot : splitBotRPP (glueSplitRPP hle hgap T₁ T₂) r = T₂ := congrArg Prod.snd hp
          obtain ⟨hβm, hαm⟩ := Finset.mem_product.mp hmem
          exact ⟨by rw [ircont_splitSkewRPPEquiv hgap, htop, hbot, hβ1, hβ2,
              Finset.mem_antidiagonal.mp hβm],
            by rw [(ceq_splitSkewRPPEquiv hgap _).1, htop, hbot, hα1, hα2,
              Finset.mem_antidiagonal.mp hαm]⟩⟩)
      ⟨fun ⟨⟨⟨⟨β₁, β₂⟩, ⟨α₁, α₂⟩⟩, hm⟩, ⟨T₁, hβ1, hα1⟩, ⟨T₂, hβ2, hα2⟩⟩
          ⟨⟨⟨⟨β₁', β₂'⟩, ⟨α₁', α₂'⟩⟩, hm'⟩, ⟨T₁', hβ1', hα1'⟩, ⟨T₂', hβ2', hα2'⟩⟩ h ↦ by
        have hg : glueSplitRPP hle hgap T₁ T₂ = glueSplitRPP hle hgap T₁' T₂' :=
          congrArg Subtype.val h
        have h1 : T₁ = T₁' := by
          have ha : splitTopRPP (glueSplitRPP hle hgap T₁ T₂) r = T₁ :=
            congrArg Prod.fst ((splitSkewRPPEquiv hle hgap).right_inv (T₁, T₂))
          have hb : splitTopRPP (glueSplitRPP hle hgap T₁' T₂') r = T₁' :=
            congrArg Prod.fst ((splitSkewRPPEquiv hle hgap).right_inv (T₁', T₂'))
          rw [← ha, hg, hb]
        have h2 : T₂ = T₂' := by
          have ha : splitBotRPP (glueSplitRPP hle hgap T₁ T₂) r = T₂ :=
            congrArg Prod.snd ((splitSkewRPPEquiv hle hgap).right_inv (T₁, T₂))
          have hb : splitBotRPP (glueSplitRPP hle hgap T₁' T₂') r = T₂' :=
            congrArg Prod.snd ((splitSkewRPPEquiv hle hgap).right_inv (T₁', T₂'))
          rw [← ha, hg, hb]
        subst h1; subst h2; cases hβ1; cases hβ2; cases hα1; cases hα2
        cases hβ1'; cases hβ2'; cases hα1'; cases hα2'; rfl,
      fun ⟨T, hβ, hα⟩ ↦
        ⟨⟨⟨(((splitTopRPP T r).ircont, (splitBotRPP T r).ircont),
            ((splitTopRPP T r).ceq, (splitBotRPP T r).ceq)),
          Finset.mem_product.mpr
            ⟨Finset.mem_antidiagonal.mpr ((ircont_splitSkewRPPEquiv hgap T).symm.trans hβ),
             Finset.mem_antidiagonal.mpr ((ceq_splitSkewRPPEquiv hgap T).1.symm.trans hα)⟩⟩,
         (⟨splitTopRPP T r, rfl, rfl⟩, ⟨splitBotRPP T r, rfl, rfl⟩)⟩,
        Subtype.ext ((splitSkewRPPEquiv hle hgap).left_inv T)⟩⟩
  rw [Nat.card_congr e.symm, Nat.card_eq_fintype_card, Fintype.card_sigma, ← Finset.sum_coe_sort S]
  refine Finset.sum_congr rfl fun x _ ↦ (Nat.card_eq_fintype_card).symm

/-- When `rowSupport inner outer r = ∅` and `α r ≠ 0`, `twoVarCoeffQ inner outer α = 0`. -/
theorem twoVarCoeffQ_eq_zero_of_rowSupport_empty {inner outer : YoungDiagram} {r : ℕ}
    (hgap : rowSupport inner outer r = ∅) {α : ℕ →₀ ℕ} (hα : α r ≠ 0) :
    twoVarCoeffQ inner outer α = 0 := by
  rw [twoVarCoeffQ_def]
  have : IsEmpty {T : BoundedSkewRPP 2 inner outer // T.1.ceq = α} :=
    ⟨fun ⟨T, hT⟩ ↦ hα (hT ▸ (ceq_splitSkewRPPEquiv hgap T.1).2.1)⟩
  exact Fintype.sum_empty _

/-- **Disconnected factorization of `Q_α(x_1, x_2)`**: whenever `inner ≤ outer`,
`rowSupport inner outer r = ∅`, and `α r = 0`, `twoVarCoeffQ inner outer α` factors as the product
of `twoVarCoeffQ` on the top piece (with `α` restricted to `< r`) and the bottom piece (with `α`
restricted to `> r`). -/
theorem twoVarCoeffQ_eq_mul_of_rowSupport_empty {inner outer : YoungDiagram} {r : ℕ}
    (hle : inner ≤ outer) (hgap : rowSupport inner outer r = ∅) {α : ℕ →₀ ℕ} (hα : α r = 0) :
    twoVarCoeffQ inner outer α =
      twoVarCoeffQ (splitTopInner inner outer r) (splitTopOuter outer r)
          (α.filter (· < r)) *
        twoVarCoeffQ (splitBotInner inner outer r) outer (α.filter (r < ·)) := by
  classical
  have hα_split : α = α.filter (· < r) + α.filter (r < ·) := by
    ext i; rw [Finsupp.add_apply, Finsupp.filter_apply, Finsupp.filter_apply]
    rcases lt_trichotomy i r with hlt | rfl | hgt
    · simp [hlt, not_lt_of_gt hlt]
    · simp [hα]
    · simp [hgt, not_lt_of_gt hgt]
  let e0 := splitBoundedSkewRPP2Equiv hle hgap
  let e : {T : BoundedSkewRPP 2 inner outer // T.1.ceq = α} ≃
      {T₁ : BoundedSkewRPP 2 (splitTopInner inner outer r) (splitTopOuter outer r) //
        T₁.1.ceq = α.filter (· < r)} ×
      {T₂ : BoundedSkewRPP 2 (splitBotInner inner outer r) outer //
        T₂.1.ceq = α.filter (r < ·)} :=
    { toFun := fun ⟨T, hT⟩ ↦
        let hceq := ceq_splitSkewRPPEquiv hgap T.1
        (⟨(e0 T).1, by
          ext i; rw [Finsupp.filter_apply]; split_ifs with hlt
          · have hsum := Finsupp.ext_iff.mp (hT.symm.trans hceq.1) i
            rw [Finsupp.add_apply, hceq.2.2.2 i hlt.le, add_zero] at hsum; exact hsum.symm
          · exact hceq.2.2.1 i (Nat.le_of_not_lt hlt)⟩,
         ⟨(e0 T).2, by
          ext i; rw [Finsupp.filter_apply]; split_ifs with hgt
          · have hsum := Finsupp.ext_iff.mp (hT.symm.trans hceq.1) i
            rw [Finsupp.add_apply, hceq.2.2.1 i hgt.le, zero_add] at hsum; exact hsum.symm
          · exact hceq.2.2.2 i (Nat.le_of_not_lt hgt)⟩)
      invFun := fun ⟨⟨T₁, h1⟩, ⟨T₂, h2⟩⟩ ↦
        ⟨e0.symm (T₁, T₂), by
          have hp := (splitSkewRPPEquiv hle hgap).right_inv (T₁.1, T₂.1)
          have htop : splitTopRPP (e0.symm (T₁, T₂)).1 r = T₁.1 := congrArg Prod.fst hp
          have hbot : splitBotRPP (e0.symm (T₁, T₂)).1 r = T₂.1 := congrArg Prod.snd hp
          rw [(ceq_splitSkewRPPEquiv hgap (e0.symm (T₁, T₂)).1).1, htop, hbot, h1, h2,
            ← hα_split]⟩
      left_inv := fun ⟨T, _⟩ ↦ Subtype.ext (e0.left_inv T)
      right_inv := fun ⟨⟨T₁, _⟩, ⟨T₂, _⟩⟩ ↦
        let h := e0.right_inv (T₁, T₂)
        Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h)) }
  rw [twoVarCoeffQ_def, twoVarCoeffQ_def, twoVarCoeffQ_def, Finset.sum_mul_sum,
    ← Finset.sum_product']
  refine (Fintype.sum_equiv e _
    (fun q ↦ ((MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℤ) ^ q.1.1.1.ircont 0 *
        MvPolynomial.X 1 ^ q.1.1.1.ircont 1) *
      ((MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℤ) ^ q.2.1.1.ircont 0 *
        MvPolynomial.X 1 ^ q.2.1.1.ircont 1)) fun ⟨T, hT⟩ ↦ ?_).trans rfl
  have hir := ircont_splitSkewRPPEquiv hgap T.1
  have h0 : T.1.ircont 0 = (e0 T).1.1.ircont 0 + (e0 T).2.1.ircont 0 := Finsupp.ext_iff.mp hir 0
  have h1 : T.1.ircont 1 = (e0 T).1.1.ircont 1 + (e0 T).2.1.ircont 1 := Finsupp.ext_iff.mp hir 1
  change (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℤ) ^ T.1.ircont 0 *
      MvPolynomial.X 1 ^ T.1.ircont 1 =
    (MvPolynomial.X 0 ^ (e0 T).1.1.ircont 0 * MvPolynomial.X 1 ^ (e0 T).1.1.ircont 1) *
    (MvPolynomial.X 0 ^ (e0 T).2.1.ircont 0 * MvPolynomial.X 1 ^ (e0 T).2.1.ircont 1)
  rw [h0, h1, pow_add, pow_add]; ring

end DisconnectedSplit

/-! ### General Two-Variable Symmetry -/

section GeneralTwoVarSymmetry

private theorem twoVarCoeffQ_isSymmetric_of_le_aux :
    ∀ n : ℕ, ∀ (inner outer : YoungDiagram), inner ≤ outer →
      (outer.cells \ inner.cells).card = n →
      ∀ α : ℕ →₀ ℕ, (twoVarCoeffQ inner outer α).IsSymmetric := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro inner outer hle hcard α
    by_cases hempty : outer.cells \ inner.cells = ∅
    · have hEq : inner = outer := le_antisymm hle fun c hc ↦ by
        by_contra hnot
        have : c ∈ outer.cells \ inner.cells := Finset.mem_sdiff.mpr ⟨hc, hnot⟩
        rw [hempty] at this; exact Finset.notMem_empty _ this
      subst hEq; rw [twoVarCoeffQ_def]
      have hceq0 : ∀ T : BoundedSkewRPP 2 inner inner, T.1.ceq = 0 := fun T ↦ by
        rw [SkewReversePlanePartition.ceq_eq_zero_iff, Finset.eq_empty_iff_forall_notMem]
        intro c hc; have := (SkewReversePlanePartition.mem_redundantCells.mp hc).1; simp at this
      by_cases hα : α = 0
      · subst hα
        let T₀ : {T : BoundedSkewRPP 2 inner inner // T.1.ceq = 0} := ⟨default, hceq0 default⟩
        let _ : Unique {T : BoundedSkewRPP 2 inner inner // T.1.ceq = 0} :=
          ⟨⟨T₀⟩, fun T ↦ Subtype.ext (Subsingleton.elim T.1 default)⟩
        rw [Fintype.sum_unique]
        have hir : ∀ k, T₀.1.1.ircont k = 0 := fun k ↦ by
          rw [SkewReversePlanePartition.ircont_apply, Finset.card_eq_zero,
            Finset.filter_eq_empty_iff]
          intro p hp _; obtain ⟨_, hi, _⟩ := SkewReversePlanePartition.mem_colLetterPairs.mp hp
          simp at hi
        change ((MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℤ) ^ T₀.1.1.ircont 0 *
          MvPolynomial.X 1 ^ T₀.1.1.ircont 1).IsSymmetric
        rw [hir 0, hir 1, pow_zero, pow_zero, mul_one]; exact MvPolynomial.IsSymmetric.one
      · have : IsEmpty {T : BoundedSkewRPP 2 inner inner // T.1.ceq = α} :=
          ⟨fun ⟨T, hT⟩ ↦ hα (hT.symm.trans (hceq0 T))⟩
        rw [Fintype.sum_empty]; exact MvPolynomial.IsSymmetric.zero
    · have hne : (outer.cells \ inner.cells).Nonempty := Finset.nonempty_iff_ne_empty.mpr hempty
      by_cases hconn : SchurQ.IsConnectedDiagram (outer.cells \ inner.cells)
      · exact twoVarCoeffQ_isSymmetric_of_isConnected hle hconn α
      · rw [isConnectedDiagram_sdiff_iff] at hconn; push Not at hconn
        obtain ⟨r, hlo, hhi, hgap⟩ := hconn hne
        by_cases hαr : α r = 0
        · rw [twoVarCoeffQ_eq_mul_of_rowSupport_empty hle hgap hαr]
          obtain ⟨p, hp, hpr⟩ := SchurQ.exists_mem_minRow hne
          obtain ⟨q, hq, hqr⟩ := SchurQ.exists_mem_maxRow hne
          have htop_ssub :
              (splitTopOuter outer r).cells \ (splitTopInner inner outer r).cells ⊂
                outer.cells \ inner.cells := by
            rw [splitTop_sdiff]
            refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, fun heq ↦ ?_⟩
            have := (Finset.mem_filter.mp (heq ▸ hq)).2; omega
          have hbot_ssub :
              outer.cells \ (splitBotInner inner outer r).cells ⊂ outer.cells \ inner.cells := by
            rw [splitBot_sdiff]
            refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, fun heq ↦ ?_⟩
            have := (Finset.mem_filter.mp (heq ▸ hp)).2; omega
          exact (ih _ (hcard ▸ Finset.card_lt_card htop_ssub)
            (splitTopInner inner outer r) (splitTopOuter outer r)
            (splitTopInner_le_splitTopOuter inner outer r) rfl (α.filter (· < r))).mul
            (ih _ (hcard ▸ Finset.card_lt_card hbot_ssub)
              (splitBotInner inner outer r) outer
              (splitBotInner_le_outer hle r) rfl (α.filter (r < ·)))
        · rw [twoVarCoeffQ_eq_zero_of_rowSupport_empty hgap hαr]
          exact MvPolynomial.IsSymmetric.zero

/-- **General two-variable symmetry**: for arbitrary Young diagrams `inner`, `outer` (with no
connectedness, non-empty-column, or containment assumptions) and every `α : ℕ →₀ ℕ`, the
two-variable coefficient `twoVarCoeffQ inner outer α` is symmetric in `(x_1, x_2)`. -/
theorem twoVarCoeffQ_isSymmetric_general (inner outer : YoungDiagram) (α : ℕ →₀ ℕ) :
    (twoVarCoeffQ inner outer α).IsSymmetric := by
  by_cases hle : inner ≤ outer
  · exact twoVarCoeffQ_isSymmetric_of_le_aux (outer.cells \ inner.cells).card inner outer hle rfl α
  · rw [twoVarCoeffQ_eq_zero_of_not_le hle α]; exact MvPolynomial.IsSymmetric.zero

end GeneralTwoVarSymmetry

/-! ### Independent Second Proof of Symmetry of `g̃_{λ/μ}` via Strip Decomposition -/

section StructureSymmetry

/-- Frame data capturing everything outside the `{i, i + 1}` strip of a skew reverse plane
partition `T` whose entries are bounded by `M`. -/
private abbrev StripFrame (inner outer : YoungDiagram) (M : ℕ) : Type :=
  {μ : YoungDiagram // μ ≤ outer} × {ν : YoungDiagram // ν ≤ outer} ×
    (↥(outer.cells \ inner.cells) → Fin M)

private def stripFrameOf {inner outer : YoungDiagram} {M : ℕ} (hM : 0 < M) (i : ℕ)
    (T : BoundedSkewRPP M inner outer) : StripFrame inner outer M :=
  (⟨T.1.stripInner i, (T.1.stripInner_le_stripOuter i).trans (T.1.stripOuter_le_outer i)⟩,
   ⟨T.1.stripOuter i, T.1.stripOuter_le_outer i⟩,
   fun c ↦ if c.1 ∈ (T.1.stripOuter i).cells \ (T.1.stripInner i).cells then ⟨0, hM⟩
     else ⟨T.1 c.1.1 c.1.2, T.entry_lt c.2⟩)

private def replaceStripEntry {inner outer : YoungDiagram}
    (T : SkewReversePlanePartition inner outer) (i : ℕ)
    (U : BoundedSkewRPP 2 (T.stripInner i) (T.stripOuter i)) (r c : ℕ) : ℕ :=
  if (r, c) ∈ (T.stripOuter i).cells \ (T.stripInner i).cells then U.1 r c + i else T r c

private lemma replaceStripEntry_le_of_le {inner outer : YoungDiagram}
    (T : SkewReversePlanePartition inner outer) (i : ℕ)
    (U : BoundedSkewRPP 2 (T.stripInner i) (T.stripOuter i))
    {r₁ r₂ c₁ c₂ : ℕ} (hr : r₁ ≤ r₂) (hc : c₁ ≤ c₂)
    (h₁ : (r₁, c₁) ∉ inner) (h₂ : (r₂, c₂) ∈ outer) :
    replaceStripEntry T i U r₁ c₁ ≤ replaceStripEntry T i U r₂ c₂ := by
  by_cases hs₁ : (r₁, c₁) ∈ (T.stripOuter i).cells \ (T.stripInner i).cells
  · by_cases hs₂ : (r₂, c₂) ∈ (T.stripOuter i).cells \ (T.stripInner i).cells
    · simp only [replaceStripEntry, hs₁, hs₂, ↓reduceIte]
      exact Nat.add_le_add_right
        (U.1.entry_le_of_le hr hc (Finset.mem_sdiff.mp hs₂).1) i
    · simp only [replaceStripEntry, hs₁, hs₂, ↓reduceIte]
      have hU : U.1 r₁ c₁ < 2 := U.entry_lt hs₁
      have hnot_in₂ : (r₂, c₂) ∉ T.stripInner i := fun hin ↦
        (Finset.mem_sdiff.mp hs₁).2 ((T.stripInner i).up_left_mem hr hc hin)
      have hnot_out₂ : (r₂, c₂) ∉ T.stripOuter i := fun hout ↦
        hs₂ (Finset.mem_sdiff.mpr ⟨hout, hnot_in₂⟩)
      have hgt : i + 1 < T r₂ c₂ := Nat.lt_of_not_ge fun hle ↦
        hnot_out₂ (T.mem_stripOuter.mpr ⟨h₂, .inr hle⟩)
      omega
  · by_cases hs₂ : (r₂, c₂) ∈ (T.stripOuter i).cells \ (T.stripInner i).cells
    · simp only [replaceStripEntry, hs₁, hs₂, ↓reduceIte]
      have hin₁ : (r₁, c₁) ∈ T.stripInner i := by_contra fun hnot ↦
        hs₁ (Finset.mem_sdiff.mpr
          ⟨(T.stripOuter i).up_left_mem hr hc (Finset.mem_sdiff.mp hs₂).1, hnot⟩)
      have hlt : T r₁ c₁ < i := ((T.mem_stripInner.mp hin₁).2).resolve_left h₁
      omega
    · simp only [replaceStripEntry, hs₁, hs₂, ↓reduceIte]
      exact T.entry_le_of_le hr hc h₂

private def replaceStrip {inner outer : YoungDiagram}
    (T : SkewReversePlanePartition inner outer) (i : ℕ)
    (U : BoundedSkewRPP 2 (T.stripInner i) (T.stripOuter i)) :
    SkewReversePlanePartition inner outer where
  entry := replaceStripEntry T i U
  le := T.le
  row_weak' hj h₁ h₂ := replaceStripEntry_le_of_le T i U le_rfl hj.le h₁ h₂
  col_weak' hi h₁ h₂ := replaceStripEntry_le_of_le T i U hi.le le_rfl h₁ h₂
  zeros_inner' {r c} h := by
    have hs : (r, c) ∉ (T.stripOuter i).cells \ (T.stripInner i).cells :=
      fun hc ↦ (Finset.mem_sdiff.mp hc).2 (T.inner_le_stripInner i h)
    simp only [replaceStripEntry, hs, ↓reduceIte, T.zeros_of_mem_inner h]
  zeros' {r c} h := by
    have hs : (r, c) ∉ (T.stripOuter i).cells \ (T.stripInner i).cells :=
      fun hc ↦ h (T.stripOuter_le_outer i (Finset.mem_sdiff.mp hc).1)
    simp only [replaceStripEntry, hs, ↓reduceIte, T.zeros h]

private lemma stripInner_replaceStrip {inner outer : YoungDiagram}
    (T : SkewReversePlanePartition inner outer) (i : ℕ)
    (U : BoundedSkewRPP 2 (T.stripInner i) (T.stripOuter i)) :
    (replaceStrip T i U).stripInner i = T.stripInner i := by
  refine SetLike.ext fun c ↦ ?_
  rw [SkewReversePlanePartition.mem_stripInner, SkewReversePlanePartition.mem_stripInner]
  by_cases hs : c ∈ (T.stripOuter i).cells \ (T.stripInner i).cells
  · have hnot : c ∉ T.stripInner i := (Finset.mem_sdiff.mp hs).2
    have hnot_in : c ∉ inner := fun hin ↦ hnot (T.inner_le_stripInner i hin)
    have hval : replaceStrip T i U c.1 c.2 = U.1 c.1 c.2 + i := by
      change replaceStripEntry T i U c.1 c.2 = U.1 c.1 c.2 + i
      simp only [replaceStripEntry, hs, ↓reduceIte]
    have hge_T : ¬ T c.1 c.2 < i := fun hlt ↦
      hnot (T.mem_stripInner.mpr
        ⟨(Finset.mem_sdiff.mp (T.mem_strip_sdiff_iff.mp hs).1).1, .inr hlt⟩)
    simp only [hval, hnot_in, false_or]
    exact ⟨fun ⟨_, hlt⟩ ↦ by omega, fun ⟨_, hlt⟩ ↦ absurd hlt hge_T⟩
  · have hval : replaceStrip T i U c.1 c.2 = T c.1 c.2 := by
      change replaceStripEntry T i U c.1 c.2 = T c.1 c.2
      simp only [replaceStripEntry, hs, ↓reduceIte]
    rw [hval]

private lemma stripOuter_replaceStrip {inner outer : YoungDiagram}
    (T : SkewReversePlanePartition inner outer) (i : ℕ)
    (U : BoundedSkewRPP 2 (T.stripInner i) (T.stripOuter i)) :
    (replaceStrip T i U).stripOuter i = T.stripOuter i := by
  refine SetLike.ext fun c ↦ ?_
  rw [SkewReversePlanePartition.mem_stripOuter, SkewReversePlanePartition.mem_stripOuter]
  by_cases hs : c ∈ (T.stripOuter i).cells \ (T.stripInner i).cells
  · have hU : U.1 c.1 c.2 < 2 := U.entry_lt hs
    have hval : replaceStrip T i U c.1 c.2 = U.1 c.1 c.2 + i := by
      change replaceStripEntry T i U c.1 c.2 = U.1 c.1 c.2 + i
      simp only [replaceStripEntry, hs, ↓reduceIte]
    have hskew := T.mem_strip_sdiff_iff.mp hs
    have ho : c ∈ outer := (Finset.mem_sdiff.mp hskew.1).1
    have hT : T c.1 c.2 = i ∨ T c.1 c.2 = i + 1 := hskew.2
    simp only [hval, ho, true_and]
    exact ⟨fun _ ↦ .inr (by omega), fun _ ↦ .inr (by omega)⟩
  · have hval : replaceStrip T i U c.1 c.2 = T c.1 c.2 := by
      change replaceStripEntry T i U c.1 c.2 = T c.1 c.2
      simp only [replaceStripEntry, hs, ↓reduceIte]
    rw [hval]

private lemma extractStrip_replaceStrip {inner outer : YoungDiagram}
    (T : SkewReversePlanePartition inner outer) (i : ℕ)
    (U : BoundedSkewRPP 2 (T.stripInner i) (T.stripOuter i)) (r c : ℕ) :
    ((replaceStrip T i U).extractStrip i).1 r c = U.1 r c := by
  rw [SkewReversePlanePartition.extractStrip_apply, stripInner_replaceStrip,
    stripOuter_replaceStrip]
  by_cases hs : (r, c) ∈ (T.stripOuter i).cells \ (T.stripInner i).cells
  · simp only [hs, ↓reduceIte]
    change replaceStripEntry T i U r c - i = U.1 r c
    simp only [replaceStripEntry, hs, ↓reduceIte, Nat.add_sub_cancel]
  · simp only [hs, ↓reduceIte, U.1.zeros_of_notMem_sdiff hs]

private lemma ircont_replaceStrip_of_ne {inner outer : YoungDiagram}
    (T : SkewReversePlanePartition inner outer) (i : ℕ)
    (U : BoundedSkewRPP 2 (T.stripInner i) (T.stripOuter i))
    {k : ℕ} (hk0 : k ≠ i) (hk1 : k ≠ i + 1) :
    (replaceStrip T i U).ircont k = T.ircont k := by
  rw [SkewReversePlanePartition.ircont_apply, SkewReversePlanePartition.ircont_apply]
  congr 1; ext ⟨j, a⟩
  simp only [Finset.mem_filter, SkewReversePlanePartition.mem_colLetterPairs]
  refine and_congr_left fun ha ↦ ?_; subst ha
  constructor
  · rintro ⟨r, hr, hval⟩
    change replaceStripEntry T i U r j = a at hval
    by_cases hs : (r, j) ∈ (T.stripOuter i).cells \ (T.stripInner i).cells
    · exfalso; have hU := U.entry_lt hs
      simp only [replaceStripEntry, hs, ↓reduceIte] at hval; omega
    · simp only [replaceStripEntry, hs, ↓reduceIte] at hval; exact ⟨r, hr, hval⟩
  · rintro ⟨r, hr, hval⟩
    have hs : (r, j) ∉ (T.stripOuter i).cells \ (T.stripInner i).cells := fun h ↦ by
      have := (T.mem_strip_sdiff_iff.mp h).2; dsimp only at this; omega
    refine ⟨r, hr, ?_⟩
    change replaceStripEntry T i U r j = a; simp only [replaceStripEntry, hs, ↓reduceIte, hval]

private lemma ircont_replaceStrip_zero {inner outer : YoungDiagram}
    (T : SkewReversePlanePartition inner outer) (i : ℕ)
    (U : BoundedSkewRPP 2 (T.stripInner i) (T.stripOuter i)) :
    (replaceStrip T i U).ircont i = U.1.ircont 0 := by
  rw [← SkewReversePlanePartition.ircont_extractStrip_zero (replaceStrip T i U) i,
    SkewReversePlanePartition.ircont_apply, SkewReversePlanePartition.ircont_apply]
  congr 1; ext ⟨j, a⟩
  simp only [Finset.mem_filter, SkewReversePlanePartition.mem_colLetterPairs,
    stripInner_replaceStrip, stripOuter_replaceStrip, extractStrip_replaceStrip]

private lemma ircont_replaceStrip_one {inner outer : YoungDiagram}
    (T : SkewReversePlanePartition inner outer) (i : ℕ)
    (U : BoundedSkewRPP 2 (T.stripInner i) (T.stripOuter i)) :
    (replaceStrip T i U).ircont (i + 1) = U.1.ircont 1 := by
  rw [← SkewReversePlanePartition.ircont_extractStrip_one (replaceStrip T i U) i,
    SkewReversePlanePartition.ircont_apply, SkewReversePlanePartition.ircont_apply]
  congr 1; ext ⟨j, a⟩
  simp only [Finset.mem_filter, SkewReversePlanePartition.mem_colLetterPairs,
    stripInner_replaceStrip, stripOuter_replaceStrip, extractStrip_replaceStrip]

private def outerRedundantCells {inner outer : YoungDiagram}
    (T : SkewReversePlanePartition inner outer) (i : ℕ) : Finset (ℕ × ℕ) :=
  T.redundantCells.filter fun c ↦ c ∉ (T.stripOuter i).cells \ (T.stripInner i).cells

private lemma ceq_replaceStrip {inner outer : YoungDiagram}
    (T : SkewReversePlanePartition inner outer) (i : ℕ)
    (U : BoundedSkewRPP 2 (T.stripInner i) (T.stripOuter i)) :
    (replaceStrip T i U).ceq =
      U.1.ceq + ((outerRedundantCells T i).val.map Prod.fst).toFinsupp := by
  have hstrip : ((replaceStrip T i U).stripOuter i).cells \
      ((replaceStrip T i U).stripInner i).cells =
      (T.stripOuter i).cells \ (T.stripInner i).cells := by
    rw [stripInner_replaceStrip, stripOuter_replaceStrip]
  have hred_in : ((replaceStrip T i U).redundantCells.filter fun c ↦
      c ∈ (T.stripOuter i).cells \ (T.stripInner i).cells) = U.1.redundantCells := by
    ext c
    have he := Finset.ext_iff.mp ((replaceStrip T i U).redundantCells_extractStrip i) c
    rw [SkewReversePlanePartition.mem_redundantCells, Finset.mem_filter,
      extractStrip_replaceStrip, extractStrip_replaceStrip, hstrip] at he
    rw [Finset.mem_filter, ← he, SkewReversePlanePartition.mem_redundantCells]
  have hred_out : ((replaceStrip T i U).redundantCells.filter fun c ↦
      c ∉ (T.stripOuter i).cells \ (T.stripInner i).cells) = outerRedundantCells T i := by
    ext c
    simp only [outerRedundantCells, Finset.mem_filter, SkewReversePlanePartition.mem_redundantCells]
    refine and_congr_left fun hns ↦ ?_
    constructor
    · rintro ⟨h1, h2, heq⟩
      change replaceStripEntry T i U c.1 c.2 = replaceStripEntry T i U (c.1 + 1) c.2 at heq
      simp only [replaceStripEntry, hns, ↓reduceIte] at heq
      have hns2 : (c.1 + 1, c.2) ∉ (T.stripOuter i).cells \ (T.stripInner i).cells := fun hs2 ↦ by
        have hU := U.entry_lt hs2; simp only [hs2, ↓reduceIte] at heq
        exact hns (T.mem_strip_sdiff_iff.mpr ⟨h1, by omega⟩)
      simp only [hns2, ↓reduceIte] at heq; exact ⟨h1, h2, heq⟩
    · rintro ⟨h1, h2, heq⟩
      have hns2 : (c.1 + 1, c.2) ∉ (T.stripOuter i).cells \ (T.stripInner i).cells := fun hs2 ↦
        hns (T.mem_strip_sdiff_iff.mpr ⟨h1, heq ▸ (T.mem_strip_sdiff_iff.mp hs2).2⟩)
      refine ⟨h1, h2, ?_⟩
      change replaceStripEntry T i U c.1 c.2 = replaceStripEntry T i U (c.1 + 1) c.2
      simp only [replaceStripEntry, hns, hns2, ↓reduceIte, heq]
  ext r
  rw [Finsupp.add_apply, SkewReversePlanePartition.ceq_apply,
    SkewReversePlanePartition.ceq_apply, Multiset.toFinsupp_apply, Multiset.count_map]
  have hcard_out : (Multiset.filter (fun x : ℕ × ℕ ↦ r = x.1) (outerRedundantCells T i).val).card =
      ((outerRedundantCells T i).filter fun c ↦ c.1 = r).card := by
    simp [Finset.card, Finset.filter_val, eq_comm]
  rw [hcard_out, ← hred_in, ← hred_out, Finset.filter_comm, add_comm, Finset.filter_comm,
    add_comm, Finset.card_filter_add_card_filter_not]

private lemma eq_replaceStrip_of_same_frame {inner outer : YoungDiagram} {M : ℕ} (hM : 0 < M)
    (i : ℕ) {T₀ T : BoundedSkewRPP M inner outer}
    (hf : stripFrameOf hM i T = stripFrameOf hM i T₀) :
    ∃ U : BoundedSkewRPP 2 (T₀.1.stripInner i) (T₀.1.stripOuter i),
      T.1 = replaceStrip T₀.1 i U := by
  have hin : T.1.stripInner i = T₀.1.stripInner i := congrArg (fun F ↦ F.1.1) hf
  have hout : T.1.stripOuter i = T₀.1.stripOuter i := congrArg (fun F ↦ F.2.1.1) hf
  have hval : ∀ (c : ℕ × ℕ) (hc : c ∈ outer.cells \ inner.cells),
      c ∉ (T₀.1.stripOuter i).cells \ (T₀.1.stripInner i).cells →
      T.1 c.1 c.2 = T₀.1 c.1 c.2 := fun c hc hns ↦ by
    have hfun := congrArg (fun F ↦ (F.2.2 ⟨c, hc⟩).1) hf
    have hns' : c ∉ (T.1.stripOuter i).cells \ (T.1.stripInner i).cells := by rwa [hin, hout]
    simp only [stripFrameOf, hns, hns', ↓reduceIte] at hfun; exact hfun
  let U : BoundedSkewRPP 2 (T₀.1.stripInner i) (T₀.1.stripOuter i) :=
    ⟨{ entry := fun r c ↦ (T.1.extractStrip i).1 r c
       le := T₀.1.stripInner_le_stripOuter i
       row_weak' := fun hj h₁ h₂ ↦ (T.1.extractStrip i).1.row_weak' hj (hin ▸ h₁) (hout ▸ h₂)
       col_weak' := fun hi h₁ h₂ ↦ (T.1.extractStrip i).1.col_weak' hi (hin ▸ h₁) (hout ▸ h₂)
       zeros_inner' := fun h ↦ (T.1.extractStrip i).1.zeros_of_mem_inner (hin ▸ h)
       zeros' := fun h ↦ (T.1.extractStrip i).1.zeros (hout ▸ h) },
     fun r c hc ↦ (T.1.extractStrip i).entry_lt (hin ▸ hout ▸ hc)⟩
  refine ⟨U, SkewReversePlanePartition.ext fun r c ↦ ?_⟩
  change T.1 r c = replaceStripEntry T₀.1 i U r c
  by_cases hs : (r, c) ∈ (T₀.1.stripOuter i).cells \ (T₀.1.stripInner i).cells
  · simp only [replaceStripEntry, hs, ↓reduceIte]
    have hs' : (r, c) ∈ (T.1.stripOuter i).cells \ (T.1.stripInner i).cells := by rwa [hin, hout]
    change T.1 r c = (T.1.extractStrip i).1 r c + i
    rw [T.1.extractStrip_apply_of_mem_strip hs']
    have := (T.1.mem_strip_sdiff_iff.mp hs').2; dsimp only at this; omega
  · simp only [replaceStripEntry, hs, ↓reduceIte]
    by_cases hc : (r, c) ∈ outer.cells \ inner.cells
    · exact hval (r, c) hc hs
    · rw [T.1.zeros_of_notMem_sdiff hc, T₀.1.zeros_of_notMem_sdiff hc]

private lemma card_boundedSkewRPP2_eq_coeff_twoVarCoeffQ (μ' ν' : YoungDiagram) (α_in : ℕ →₀ ℕ)
    (a b : ℕ) :
    (Nat.card {U : BoundedSkewRPP 2 μ' ν' //
        U.1.ircont 0 = a ∧ U.1.ircont 1 = b ∧ U.1.ceq = α_in} : ℤ) =
      (twoVarCoeffQ μ' ν' α_in).coeff
        (Finsupp.single (0 : Fin 2) a + Finsupp.single (1 : Fin 2) b) := by
  classical
  set d : Fin 2 →₀ ℕ := Finsupp.single (0 : Fin 2) a + Finsupp.single (1 : Fin 2) b
  rw [twoVarCoeffQ_def, MvPolynomial.coeff_sum]
  have hterm : ∀ U : {U : BoundedSkewRPP 2 μ' ν' // U.1.ceq = α_in},
      ((MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℤ) ^ U.1.1.ircont 0 *
          MvPolynomial.X 1 ^ U.1.1.ircont 1).coeff d =
        if U.1.1.ircont 0 = a ∧ U.1.1.ircont 1 = b then (1 : ℤ) else 0 := fun U ↦ by
    have hX : (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℤ) ^ U.1.1.ircont 0 *
        MvPolynomial.X 1 ^ U.1.1.ircont 1 =
        MvPolynomial.monomial
          (Finsupp.single (0 : Fin 2) (U.1.1.ircont 0) +
            Finsupp.single (1 : Fin 2) (U.1.1.ircont 1)) 1 := by
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
        MvPolynomial.monomial_mul_monomial, mul_one]
    rw [hX, MvPolynomial.coeff_monomial]
    have hiff : Finsupp.single (0 : Fin 2) (U.1.1.ircont 0) +
        Finsupp.single (1 : Fin 2) (U.1.1.ircont 1) = d ↔
        U.1.1.ircont 0 = a ∧ U.1.1.ircont 1 = b :=
      ⟨fun h ↦ ⟨by simpa [d] using Finsupp.ext_iff.mp h 0,
          by simpa [d] using Finsupp.ext_iff.mp h 1⟩,
        fun ⟨h0, h1⟩ ↦ by rw [h0, h1]⟩
    simp only [hiff]
  simp_rw [hterm, Finset.sum_boole]
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  congr 1
  exact Nat.card_congr
    { toFun := fun ⟨U, h0, h1, hα⟩ ↦ ⟨⟨U, hα⟩, h0, h1⟩
      invFun := fun ⟨⟨U, hα⟩, h0, h1⟩ ↦ ⟨U, h0, h1, hα⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

private lemma coeff_twoVarCoeffQ_swap (μ' ν' : YoungDiagram) (α_in : ℕ →₀ ℕ) (a b : ℕ) :
    (twoVarCoeffQ μ' ν' α_in).coeff
        (Finsupp.single (0 : Fin 2) b + Finsupp.single (1 : Fin 2) a) =
      (twoVarCoeffQ μ' ν' α_in).coeff
        (Finsupp.single (0 : Fin 2) a + Finsupp.single (1 : Fin 2) b) := by
  have hsym := twoVarCoeffQ_isSymmetric_general μ' ν' α_in (Equiv.swap (0 : Fin 2) 1)
  have hcoeff := congrArg
    (fun p ↦ p.coeff (Finsupp.single (0 : Fin 2) b + Finsupp.single (1 : Fin 2) a)) hsym
  have hmap : Finsupp.mapDomain (Equiv.swap (0 : Fin 2) 1)
      (Finsupp.single (0 : Fin 2) a + Finsupp.single (1 : Fin 2) b) =
      Finsupp.single (0 : Fin 2) b + Finsupp.single (1 : Fin 2) a := by
    rw [Finsupp.mapDomain_add, Finsupp.mapDomain_single, Finsupp.mapDomain_single,
      Equiv.swap_apply_left, Equiv.swap_apply_right, add_comm]
  rw [← hcoeff, ← hmap, MvPolynomial.coeff_rename_mapDomain _ (Equiv.swap (0 : Fin 2) 1).injective]

private lemma card_frame_fiber_swap {inner outer : YoungDiagram} {M : ℕ} (hM : 0 < M)
    (i : ℕ) (hiM : i + 1 < M) (β α : ℕ →₀ ℕ) (F : StripFrame inner outer M) :
    Nat.card {T : BoundedSkewRPP M inner outer //
        T.1.ircont = β.equivMapDomain (Equiv.swap i (i + 1)) ∧ T.1.ceq = α ∧
          stripFrameOf hM i T = F} =
      Nat.card {T : BoundedSkewRPP M inner outer //
        T.1.ircont = β ∧ T.1.ceq = α ∧ stripFrameOf hM i T = F} := by
  classical
  set β' := β.equivMapDomain (Equiv.swap i (i + 1))
  have hβ'_i : β' i = β (i + 1) := by simp [β', Finsupp.equivMapDomain_apply]
  have hβ'_i1 : β' (i + 1) = β i := by simp [β', Finsupp.equivMapDomain_apply]
  have hβ'_ne : ∀ k, k ≠ i → k ≠ i + 1 → β' k = β k := fun k hk0 hk1 ↦ by
    simp [β', Finsupp.equivMapDomain_apply, Equiv.swap_apply_of_ne_of_ne hk0 hk1]
  have hcount : ∀ (T₀ : BoundedSkewRPP M inner outer) (_ : stripFrameOf hM i T₀ = F)
      (γ : ℕ →₀ ℕ),
      (Nat.card {T : BoundedSkewRPP M inner outer //
          T.1.ircont = γ ∧ T.1.ceq = α ∧ stripFrameOf hM i T = F} : ℤ) =
        if (∀ k, k ≠ i → k ≠ i + 1 → T₀.1.ircont k = γ k) ∧
            ((outerRedundantCells T₀.1 i).val.map Prod.fst).toFinsupp ≤ α then
          (twoVarCoeffQ (T₀.1.stripInner i) (T₀.1.stripOuter i)
            (α - ((outerRedundantCells T₀.1 i).val.map Prod.fst).toFinsupp)).coeff
            (Finsupp.single (0 : Fin 2) (γ i) + Finsupp.single (1 : Fin 2) (γ (i + 1)))
        else 0 := fun T₀ hT₀ γ ↦ by
    set c_out : ℕ →₀ ℕ := ((outerRedundantCells T₀.1 i).val.map Prod.fst).toFinsupp
    split_ifs with hcond
    · obtain ⟨houter, hle_c⟩ := hcond
      rw [← card_boundedSkewRPP2_eq_coeff_twoVarCoeffQ]
      congr 1
      refine Nat.card_congr (Equiv.ofBijective
        (fun ⟨U, hU0, hU1, hUceq⟩ ↦
          ⟨⟨replaceStrip T₀.1 i U, fun r c hc ↦ by
              change replaceStripEntry T₀.1 i U r c < M
              by_cases hs : (r, c) ∈ (T₀.1.stripOuter i).cells \ (T₀.1.stripInner i).cells
              · simp only [replaceStripEntry, hs, ↓reduceIte]; have := U.entry_lt hs; omega
              · simp only [replaceStripEntry, hs, ↓reduceIte]; exact T₀.entry_lt hc⟩,
            by
              ext k
              by_cases hk0 : k = i
              · rw [hk0]; exact (ircont_replaceStrip_zero T₀.1 i U).trans hU0
              · by_cases hk1 : k = i + 1
                · rw [hk1]; exact (ircont_replaceStrip_one T₀.1 i U).trans hU1
                · exact (ircont_replaceStrip_of_ne T₀.1 i U hk0 hk1).trans (houter k hk0 hk1),
            by rw [ceq_replaceStrip T₀.1 i U, hUceq, tsub_add_cancel_of_le hle_c],
            by
              rw [← hT₀]
              have h1 := stripInner_replaceStrip T₀.1 i U
              have h2 := stripOuter_replaceStrip T₀.1 i U
              simp only [stripFrameOf]
              refine Prod.ext (Subtype.ext h1) (Prod.ext (Subtype.ext h2) ?_)
              funext ⟨c, hc⟩; simp only [h1, h2]; split_ifs with hs
              · rfl
              · refine Fin.ext ?_
                change replaceStripEntry T₀.1 i U c.1 c.2 = T₀.1 c.1 c.2
                simp only [replaceStripEntry, hs, ↓reduceIte]⟩)
        ⟨fun ⟨U₁, _, _, _⟩ ⟨U₂, _, _, _⟩ h ↦ Subtype.ext (BoundedSkewRPP.ext fun r c hs ↦ by
            have hval : replaceStripEntry T₀.1 i U₁ r c = replaceStripEntry T₀.1 i U₂ r c :=
              congrArg (fun x ↦ x.1.1 r c) h
            simp only [replaceStripEntry, hs, ↓reduceIte] at hval
            exact Nat.add_right_cancel hval),
          fun ⟨T, hγ, hα, hF⟩ ↦ by
            obtain ⟨U, hTU⟩ := eq_replaceStrip_of_same_frame hM i (hF.trans hT₀.symm)
            have hU0 : U.1.ircont 0 = γ i := by
              rw [← ircont_replaceStrip_zero T₀.1 i U, ← hTU, hγ]
            have hU1 : U.1.ircont 1 = γ (i + 1) := by
              rw [← ircont_replaceStrip_one T₀.1 i U, ← hTU, hγ]
            have hUceq : U.1.ceq = α - c_out := by
              have hsum : U.1.ceq + c_out = α := by
                rw [← ceq_replaceStrip T₀.1 i U, ← hTU, hα]
              ext r; have := Finsupp.ext_iff.mp hsum r
              rw [Finsupp.add_apply] at this; rw [Finsupp.tsub_apply]; omega
            exact ⟨⟨U, hU0, hU1, hUceq⟩, Subtype.ext (Subtype.ext hTU.symm)⟩⟩).symm
    · have : IsEmpty {T : BoundedSkewRPP M inner outer //
          T.1.ircont = γ ∧ T.1.ceq = α ∧ stripFrameOf hM i T = F} :=
        ⟨fun ⟨T, hγ, hα, hF⟩ ↦ hcond ⟨fun k hk0 hk1 ↦ by
            obtain ⟨U, hTU⟩ := eq_replaceStrip_of_same_frame hM i (hF.trans hT₀.symm)
            rw [← hγ, hTU, ircont_replaceStrip_of_ne T₀.1 i U hk0 hk1],
          by
            obtain ⟨U, hTU⟩ := eq_replaceStrip_of_same_frame hM i (hF.trans hT₀.symm)
            rw [← hα, hTU, ceq_replaceStrip T₀.1 i U]; exact le_add_self⟩⟩
      simp
  by_cases hex : ∃ T₀ : BoundedSkewRPP M inner outer, stripFrameOf hM i T₀ = F
  · obtain ⟨T₀, hT₀⟩ := hex
    have hiff_outer : (∀ k, k ≠ i → k ≠ i + 1 → T₀.1.ircont k = β' k) ↔
        (∀ k, k ≠ i → k ≠ i + 1 → T₀.1.ircont k = β k) :=
      forall_congr' fun k ↦ forall_congr' fun hk0 ↦ forall_congr' fun hk1 ↦ by
        rw [hβ'_ne k hk0 hk1]
    have heq_int :
        (Nat.card {T : BoundedSkewRPP M inner outer //
            T.1.ircont = β' ∧ T.1.ceq = α ∧ stripFrameOf hM i T = F} : ℤ) =
        (Nat.card {T : BoundedSkewRPP M inner outer //
            T.1.ircont = β ∧ T.1.ceq = α ∧ stripFrameOf hM i T = F} : ℤ) := by
      rw [hcount T₀ hT₀ β', hcount T₀ hT₀ β]
      by_cases hcond : (∀ k, k ≠ i → k ≠ i + 1 → T₀.1.ircont k = β k) ∧
          ((outerRedundantCells T₀.1 i).val.map Prod.fst).toFinsupp ≤ α
      · have hcond' : (∀ k, k ≠ i → k ≠ i + 1 → T₀.1.ircont k = β' k) ∧
            ((outerRedundantCells T₀.1 i).val.map Prod.fst).toFinsupp ≤ α :=
          ⟨hiff_outer.mpr hcond.1, hcond.2⟩
        rw [ite_eq_left hcond', ite_eq_left hcond, hβ'_i, hβ'_i1]
        exact coeff_twoVarCoeffQ_swap _ _ _ (β i) (β (i + 1))
      · have hcond' : ¬ ((∀ k, k ≠ i → k ≠ i + 1 → T₀.1.ircont k = β' k) ∧
            ((outerRedundantCells T₀.1 i).val.map Prod.fst).toFinsupp ≤ α) :=
          fun h ↦ hcond ⟨hiff_outer.mp h.1, h.2⟩
        rw [ite_eq_right hcond', ite_eq_right hcond]
    exact_mod_cast heq_int
  · have : IsEmpty {T : BoundedSkewRPP M inner outer //
        T.1.ircont = β' ∧ T.1.ceq = α ∧ stripFrameOf hM i T = F} :=
      ⟨fun ⟨T, _, _, hF⟩ ↦ hex ⟨T, hF⟩⟩
    have : IsEmpty {T : BoundedSkewRPP M inner outer //
        T.1.ircont = β ∧ T.1.ceq = α ∧ stripFrameOf hM i T = F} :=
      ⟨fun ⟨T, _, _, hF⟩ ↦ hex ⟨T, hF⟩⟩
    simp

/-- Adjacent-swap invariance of `g̃_{λ/μ}(x; t)` via the two-variable structure theorem:
`g̃_{λ/μ}(x; t)` is invariant under every adjacent transposition `Equiv.swap i (i + 1)`, proved
purely via `twoVarCoeffQ_isSymmetric_general` and strip decomposition without Bender-Knuth
involutions. -/
theorem rename_swap_succ_refinedDualGrothendieck_via_structure
    (inner outer : YoungDiagram) (i : ℕ) :
    MvPowerSeries.rename (Equiv.swap i (i + 1)) (refinedDualGrothendieck inner outer) =
      refinedDualGrothendieck inner outer := by
  classical
  refine MvPowerSeries.ext fun β ↦ MvPolynomial.ext_iff.mpr fun α ↦ ?_
  rw [coeff_rename_perm, Equiv.symm_swap, coeff_coeff_refinedDualGrothendieck,
    coeff_coeff_refinedDualGrothendieck]
  congr 1
  set β' := β.equivMapDomain (Equiv.swap i (i + 1))
  let M : ℕ := max (β.support.sup id) (i + 1) + 1
  have hM : 0 < M := Nat.succ_pos _
  have hiM : i + 1 < M := Nat.lt_succ_of_le (le_max_right _ _)
  have hβ_bd : ∀ k ∈ β.support, k < M := fun k hk ↦
    Nat.lt_succ_of_le ((Finset.le_sup (f := id) hk).trans (le_max_left _ _))
  have hβ'_bd : ∀ k ∈ β'.support, k < M := fun k hk ↦ by
    rw [Finsupp.mem_support_iff] at hk
    have hswap : Equiv.swap i (i + 1) k ∈ β.support := by
      rw [Finsupp.mem_support_iff]; simpa [β', Finsupp.equivMapDomain_apply] using hk
    by_cases hk0 : k = i
    · subst hk0; omega
    · by_cases hk1 : k = i + 1
      · subst hk1; exact hiM
      · rw [Equiv.swap_apply_of_ne_of_ne hk0 hk1] at hswap; exact hβ_bd k hswap
  let eL : {T : SkewReversePlanePartition inner outer // T.ircont = β' ∧ T.ceq = α} ≃
      {T : BoundedSkewRPP M inner outer // T.1.ircont = β' ∧ T.1.ceq = α} :=
    { toFun := fun ⟨T, h1, h2⟩ ↦
        ⟨(SkewReversePlanePartition.ircontFiberEquivBounded hβ'_bd ⟨T, h1⟩).1,
          by rw [SkewReversePlanePartition.ircontFiberEquivBounded_apply]; exact h1,
          by rw [SkewReversePlanePartition.ircontFiberEquivBounded_apply]; exact h2⟩
      invFun := fun ⟨T, h1, h2⟩ ↦ ⟨T.1, h1, h2⟩
      left_inv := fun ⟨T, h1, _⟩ ↦
        Subtype.ext (SkewReversePlanePartition.ircontFiberEquivBounded_apply hβ'_bd ⟨T, h1⟩)
      right_inv := fun ⟨T, h1, _⟩ ↦ Subtype.ext (Subtype.ext
        (SkewReversePlanePartition.ircontFiberEquivBounded_apply hβ'_bd ⟨T.1, h1⟩)) }
  let eR : {T : SkewReversePlanePartition inner outer // T.ircont = β ∧ T.ceq = α} ≃
      {T : BoundedSkewRPP M inner outer // T.1.ircont = β ∧ T.1.ceq = α} :=
    { toFun := fun ⟨T, h1, h2⟩ ↦
        ⟨(SkewReversePlanePartition.ircontFiberEquivBounded hβ_bd ⟨T, h1⟩).1,
          by rw [SkewReversePlanePartition.ircontFiberEquivBounded_apply]; exact h1,
          by rw [SkewReversePlanePartition.ircontFiberEquivBounded_apply]; exact h2⟩
      invFun := fun ⟨T, h1, h2⟩ ↦ ⟨T.1, h1, h2⟩
      left_inv := fun ⟨T, h1, _⟩ ↦
        Subtype.ext (SkewReversePlanePartition.ircontFiberEquivBounded_apply hβ_bd ⟨T, h1⟩)
      right_inv := fun ⟨T, h1, _⟩ ↦ Subtype.ext (Subtype.ext
        (SkewReversePlanePartition.ircontFiberEquivBounded_apply hβ_bd ⟨T.1, h1⟩)) }
  rw [Nat.card_congr eL, Nat.card_congr eR]
  have : Finite {μ : YoungDiagram // μ ≤ outer} :=
    Finite.of_injective (β := ↥outer.cells.powerset)
      (fun μ ↦ ⟨μ.1.cells, Finset.mem_powerset.mpr (YoungDiagram.cells_subset_iff.mpr μ.2)⟩)
      (fun _ _ h ↦ Subtype.ext (YoungDiagram.ext (congrArg Subtype.val h)))
  let _ : Fintype (StripFrame inner outer M) := Fintype.ofFinite _
  let eSigL : {T : BoundedSkewRPP M inner outer // T.1.ircont = β' ∧ T.1.ceq = α} ≃
      Σ F : StripFrame inner outer M,
        {T : BoundedSkewRPP M inner outer //
          T.1.ircont = β' ∧ T.1.ceq = α ∧ stripFrameOf hM i T = F} :=
    { toFun := fun ⟨T, h1, h2⟩ ↦ ⟨stripFrameOf hM i T, ⟨T, h1, h2, rfl⟩⟩
      invFun := fun ⟨_, T, h1, h2, _⟩ ↦ ⟨T, h1, h2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨_, _, _, _, hF⟩ ↦ by subst hF; rfl }
  let eSigR : {T : BoundedSkewRPP M inner outer // T.1.ircont = β ∧ T.1.ceq = α} ≃
      Σ F : StripFrame inner outer M,
        {T : BoundedSkewRPP M inner outer //
          T.1.ircont = β ∧ T.1.ceq = α ∧ stripFrameOf hM i T = F} :=
    { toFun := fun ⟨T, h1, h2⟩ ↦ ⟨stripFrameOf hM i T, ⟨T, h1, h2, rfl⟩⟩
      invFun := fun ⟨_, T, h1, h2, _⟩ ↦ ⟨T, h1, h2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨_, _, _, _, hF⟩ ↦ by subst hF; rfl }
  rw [Nat.card_congr eSigL, Nat.card_congr eSigR, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card, Fintype.card_sigma, Fintype.card_sigma]
  refine Finset.sum_congr rfl fun F _ ↦ ?_
  rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
  exact card_frame_fiber_swap hM i hiM β α F

/-- Independent second proof of the symmetry of `g̃_{λ/μ}(x; t)`: for arbitrary Young diagrams
`inner`, `outer`, the refined dual stable Grothendieck polynomial `g̃_{λ/μ}(x; t)` is a symmetric
function in `x`, proved via the two-variable structure theorem without Bender-Knuth involutions. -/
theorem refinedDualGrothendieck_isSymmetricFunction_via_structure
    (inner outer : YoungDiagram) :
    IsSymmetricFunction (refinedDualGrothendieck inner outer) :=
  isSymmetricFunction_def.mpr
    ⟨isBoundedDegree_refinedDualGrothendieck inner outer,
      isFinPermSymmetric_of_swap_succ
        (rename_swap_succ_refinedDualGrothendieck_via_structure inner outer)⟩

end StructureSymmetry

end Papers.arxiv_1509_03803
