module

public import Papers.arxiv_1509_03803.TwelveTable

/-!
# Normalization of benign 12-tables and the generalized Bender-Knuth involution on 12-rpps

This module formalizes the descent-resolution rewriting system on benign 12-tables, its confluence
(diamond property) and termination, the resulting canonical normalization map, the generalized
Bender-Knuth involution `twelveBK` on 12-rpps, and independence of the skew representation
`(inner, outer)` with the same skew cell set, following Sections 3.3 and 5.4–5.6 of Pavel Galashin,
Darij Grinberg, and Gaku Liu, *Refined dual stable Grothendieck polynomials and generalized
Bender-Knuth involutions* (`arXiv:1509.03803v2`, `groth1.tex`).

As in `Papers.arxiv_1509_03803.TwelveTable`, rows, columns, and entries are 0-indexed (`0` and `1`
for the source alphabet `{1, 2}`), and in a mixed column `k` the separator `T.sep k` denotes the
smallest skew row with entry `1` (so the 0-indexed six-cells configuration in the adjacent diamond
case uses rows `s - 1` and `s` where `s = A.1.sep (u + 1)`).

## Main declarations

* `ResStepAt`, `ResStep`, `ResStar`: indexed single-step, single-step, and reflexive-transitive
  multi-step descent-resolution relations on `BenignTable`, with invariance, flip reversal, and
  signature-weight monotonicity.
* `ResStep.diamond`: local confluence (diamond lemma) for descent resolution on benign 12-tables.
* `existsUnique_resStar_rpp`, `BenignTable.norm`, `BenignTable.norm_spec`,
  `BenignTable.norm_eq_of_resStar`: unique normalization of every benign 12-table to a 12-rpp
  preserving `ceq`, `ircont`, and `seplist`.
* `BoundedSkewRPP.twelveBK`, `BoundedSkewRPP.twelveBK_involutive`, `BoundedSkewRPP.ceq_twelveBK`,
  `BoundedSkewRPP.ircont_twelveBK`, `BoundedSkewRPP.seplist_twelveBK`: the generalized
  Bender-Knuth involution on 12-rpps.
* `SkewReversePlanePartition.castCells`, `BoundedSkewRPP.castCells`, `TwelveTable.castCells`,
  `BenignTable.castCells`, `BoundedSkewRPP.twelveBK_castCells`: canonical equivalences between
  skew shapes having the same skew cell set `outer.cells \ inner.cells`, commuting with
  `flipBenign`, `res`, `ResStar`, `norm`, and `twelveBK`.

## Source correspondence (`groth1.tex`)

* Section 5.4 (Definition 5.5, Lemma 5.6, Lemma 5.7, Lemma 5.8, lines 1648–2033):
  `ResStepAt`, `ResStep`, `ResStar`, `ResStep.diamond`.
* Section 5.5 (Proposition 5.9, Definition 5.10, lines 2035–2371): `existsUnique_resStar_rpp`,
  `BenignTable.norm`.
* Sections 5.6 and 3.3 (Definition 5.11, Lemma 3.5, lines 2373–2418 and 711–715):
  `BoundedSkewRPP.twelveBK` and its involution and statistic properties.
* Section 3.3 footnote (line 723): `BoundedSkewRPP.castCells`, `TwelveTable.castCells`,
  `BenignTable.castCells`, `BoundedSkewRPP.twelveBK_castCells`.

## Implementation notes

Because `SkewReversePlanePartition`, `BoundedSkewRPP`, `TwelveTable`, and `BenignTable` carry
`inner ≤ outer` on every inhabitant, two skew pairs with equal skew cell sets require explicit
containments `inner₁ ≤ outer₁` and `inner₂ ≤ outer₂` in `castCells` to rule out empty-carrier versus
inhabited-empty-skew-shape mismatches.
-/

public section

namespace Papers.arxiv_1509_03803

private lemma coe_toBenignTable {inner outer : YoungDiagram} (T : BoundedSkewRPP 2 inner outer) :
    T.toBenignTable.1 = T.toTwelveTable := T.coe_toBenignTable

/-! ### Descent-resolution relations (`ResStepAt`, `ResStep`, `ResStar`) -/

section DescentResolution

variable {inner outer : YoungDiagram}

/-- Single-step descent resolution at column `k` on benign 12-tables: `Q` is obtained from `P`
by resolving a descent at column `k`. -/
def ResStepAt (k : ℕ) (P Q : BenignTable inner outer) : Prop :=
  ∃ hk : P.1.IsDescent k, Q = BenignTable.res P k hk

@[simp, grind =] theorem resStepAt_iff {k : ℕ} {P Q : BenignTable inner outer} :
    ResStepAt k P Q ↔ ∃ hk : P.1.IsDescent k, Q = BenignTable.res P k hk := Iff.rfl
theorem resStepAt_def (k : ℕ) (P Q : BenignTable inner outer) :
    ResStepAt k P Q ↔ ∃ hk : P.1.IsDescent k, Q = BenignTable.res P k hk := Iff.rfl

/-- Single-step descent resolution on benign 12-tables: `Q` is obtained from `P` by resolving
some descent. -/
def ResStep (P Q : BenignTable inner outer) : Prop := ∃ k : ℕ, ResStepAt k P Q

@[simp, grind =] theorem resStep_iff {P Q : BenignTable inner outer} :
    ResStep P Q ↔ ∃ k : ℕ, ResStepAt k P Q := Iff.rfl
theorem resStep_def (P Q : BenignTable inner outer) :
    ResStep P Q ↔ ∃ k : ℕ, ResStepAt k P Q := Iff.rfl

/-- Reflexive-transitive closure of single-step descent resolution on benign 12-tables. -/
def ResStar (P Q : BenignTable inner outer) : Prop :=
  Relation.ReflTransGen (ResStep (inner := inner) (outer := outer)) P Q

@[simp, grind =] theorem resStar_iff {P Q : BenignTable inner outer} :
    ResStar P Q ↔ Relation.ReflTransGen (ResStep (inner := inner) (outer := outer)) P Q := Iff.rfl
theorem resStar_def (P Q : BenignTable inner outer) :
    ResStar P Q ↔ Relation.ReflTransGen (ResStep (inner := inner) (outer := outer)) P Q := Iff.rfl

/-- Resolving a descent `k` of `P` yields a single descent-resolution step. -/
theorem ResStep.res {P : BenignTable inner outer} {k : ℕ} (hk : P.1.IsDescent k) :
    ResStep P (BenignTable.res P k hk) := ⟨k, hk, rfl⟩

/-- A single descent-resolution step gives a multi-step descent resolution. -/
theorem ResStep.toResStar {P Q : BenignTable inner outer} (h : ResStep P Q) : ResStar P Q :=
  Relation.ReflTransGen.single h

/-- Multi-step descent resolution is reflexive. -/
@[refl] theorem ResStar.refl (P : BenignTable inner outer) : ResStar P P :=
  Relation.ReflTransGen.refl

/-- Multi-step descent resolution is transitive. -/
theorem ResStar.trans {P Q R : BenignTable inner outer} (h₁ : ResStar P Q) (h₂ : ResStar Q R) :
    ResStar P R := Relation.ReflTransGen.trans h₁ h₂

/-- Prepending a single step to a multi-step descent resolution. -/
theorem ResStar.head {P Q R : BenignTable inner outer} (h₁ : ResStep P Q) (h₂ : ResStar Q R) :
    ResStar P R := Relation.ReflTransGen.head h₁ h₂

/-- Appending a single step to a multi-step descent resolution. -/
theorem ResStar.tail {P Q R : BenignTable inner outer} (h₁ : ResStar P Q) (h₂ : ResStep Q R) :
    ResStar P R := Relation.ReflTransGen.tail h₁ h₂

/-- Single-step descent resolution preserves the `ceq` statistic. -/
theorem ResStep.ceq_eq {P Q : BenignTable inner outer} (h : ResStep P Q) : Q.1.ceq = P.1.ceq := by
  obtain ⟨k, hk, rfl⟩ := h; exact BenignTable.ceq_res P k hk

/-- Single-step descent resolution preserves the `ircont` statistic. -/
theorem ResStep.ircont_eq {P Q : BenignTable inner outer} (h : ResStep P Q) :
    Q.1.ircont = P.1.ircont := by obtain ⟨k, hk, rfl⟩ := h; exact BenignTable.ircont_res P k hk

/-- Single-step descent resolution preserves the separator list `seplist`. -/
theorem ResStep.seplist_eq {P Q : BenignTable inner outer} (h : ResStep P Q) :
    Q.1.seplist = P.1.seplist := by obtain ⟨k, hk, rfl⟩ := h; exact BenignTable.seplist_res P k hk

/-- Single-step descent resolution reverses under `BenignTable.flipBenign`. -/
theorem ResStep.flipBenign {P Q : BenignTable inner outer} (h : ResStep P Q) :
    ResStep Q.flipBenign P.flipBenign := by
  obtain ⟨k, hk, rfl⟩ := h
  exact ⟨k, BenignTable.isDescent_flip_res P k hk, (BenignTable.res_flip_res P k hk).symm⟩

/-- Single-step descent resolution strictly decreases the signature weight `ell`. -/
theorem ResStep.ell_lt {P Q : BenignTable inner outer} (h : ResStep P Q) : Q.1.ell < P.1.ell := by
  obtain ⟨k, hk, rfl⟩ := h; exact BenignTable.ell_res_lt P k hk

/-- Multi-step descent resolution preserves the `ceq` statistic. -/
theorem ResStar.ceq_eq {P Q : BenignTable inner outer} (h : ResStar P Q) : Q.1.ceq = P.1.ceq := by
  rw [resStar_def] at h
  induction h with | refl => rfl | tail _ hstep ih => exact hstep.ceq_eq.trans ih

/-- Multi-step descent resolution preserves the `ircont` statistic. -/
theorem ResStar.ircont_eq {P Q : BenignTable inner outer} (h : ResStar P Q) :
    Q.1.ircont = P.1.ircont := by
  rw [resStar_def] at h
  induction h with | refl => rfl | tail _ hstep ih => exact hstep.ircont_eq.trans ih

/-- Multi-step descent resolution preserves the separator list `seplist`. -/
theorem ResStar.seplist_eq {P Q : BenignTable inner outer} (h : ResStar P Q) :
    Q.1.seplist = P.1.seplist := by
  rw [resStar_def] at h
  induction h with | refl => rfl | tail _ hstep ih => exact hstep.seplist_eq.trans ih

/-- Multi-step descent resolution reverses under `BenignTable.flipBenign`. -/
theorem ResStar.flipBenign {P Q : BenignTable inner outer} (h : ResStar P Q) :
    ResStar Q.flipBenign P.flipBenign := by
  rw [resStar_def] at h
  induction h with
  | refl => exact ResStar.refl _
  | tail _ hstep ih => exact ResStar.head hstep.flipBenign ih

/-- Multi-step descent resolution weakly decreases the signature weight `ell`. -/
theorem ResStar.ell_le {P Q : BenignTable inner outer} (h : ResStar P Q) : Q.1.ell ≤ P.1.ell := by
  rw [resStar_def] at h
  induction h with | refl => exact le_rfl | tail _ hstep ih => exact hstep.ell_lt.le.trans ih

end DescentResolution

/-! ### Diamond property for descent resolution -/

section Diamond

variable {inner outer : YoungDiagram}

private lemma colType_and_sep_congr {T₁ T₂ : TwelveTable inner outer} {k : ℕ}
    (h : ∀ i, T₁ i k = T₂ i k) : T₁.colType k = T₂.colType k ∧ T₁.sep k = T₂.sep k := by
  have hcol : T₁.colType k = T₂.colType k := by simp only [TwelveTable.colType_def, h]
  refine ⟨hcol, ?_⟩
  by_cases hm : T₁.colType k = .mixed
  · have hm₂ : T₂.colType k = .mixed := hcol ▸ hm
    have hpos := T₁.zero_lt_sep hm
    have hp := T₁.pred_sep_mem_sdiff hm
    have hs := T₁.sep_mem_sdiff hm
    have h0 : T₂ (T₁.sep k - 1) k = 0 := by
      rw [← h]; exact T₁.apply_eq_zero_of_lt_sep hm (Nat.sub_lt hpos Nat.one_pos)
    have h1 : T₂ (T₁.sep k) k = 1 := by
      rw [← h]; exact T₁.apply_eq_one_of_sep_le hm le_rfl hs
    have hlt := (T₂.apply_eq_zero_iff_lt_sep hm₂ hp).mp h0
    have hle := (T₂.apply_eq_one_iff_sep_le hm₂ hs).mp h1
    omega
  · have hm₂ : T₂.colType k ≠ .mixed := hcol ▸ hm
    simp only [TwelveTable.sep_def, hm, hm₂, ↓reduceDIte]

private lemma colType_and_sep_res_of_ne (P : BenignTable inner outer) {k j : ℕ}
    (hk : P.1.IsDescent k) (hj1 : j ≠ k) (hj2 : j ≠ k + 1) :
    (BenignTable.res P k hk).1.colType j = P.1.colType j ∧
      (BenignTable.res P k hk).1.sep j = P.1.sep j :=
  colType_and_sep_congr fun i ↦ BenignTable.res_eq_of_ne P k hk i j hj1 hj2

private lemma isDescent_res_of_disjoint (P : BenignTable inner outer) {u v : ℕ}
    (hu : P.1.IsDescent u) (hv : P.1.IsDescent v)
    (h1 : v ≠ u) (h2 : v ≠ u + 1) (h3 : v + 1 ≠ u) (h4 : v + 1 ≠ u + 1) :
    (BenignTable.res P u hu).1.IsDescent v := by
  rw [TwelveTable.isDescent_def] at hv ⊢
  obtain ⟨r, hr₁, hr₂, hv₁, hv₂⟩ := hv
  refine ⟨r, hr₁, hr₂, ?_, ?_⟩
  · rw [BenignTable.res_eq_of_ne P u hu r v h1 h2, hv₁]
  · rw [BenignTable.res_eq_of_ne P u hu r (v + 1) h3 h4, hv₂]

private lemma diamond_disjoint {A : BenignTable inner outer} {u v : ℕ} (huv : u + 1 < v)
    (hu : A.1.IsDescent u) (hv : A.1.IsDescent v) :
    ∃ D : BenignTable inner outer,
      ResStar (BenignTable.res A u hu) D ∧ ResStar (BenignTable.res A v hv) D := by
  have hvB : (BenignTable.res A u hu).1.IsDescent v :=
    isDescent_res_of_disjoint A hu hv (by omega) (by omega) (by omega) (by omega)
  have huC : (BenignTable.res A v hv).1.IsDescent u :=
    isDescent_res_of_disjoint A hv hu (by omega) (by omega) (by omega) (by omega)
  have heq : BenignTable.res (BenignTable.res A u hu) v hvB =
      BenignTable.res (BenignTable.res A v hv) u huC := by
    refine BenignTable.ext fun i j ↦ ?_
    by_cases hju : j = u ∨ j = u + 1
    · have hjv : j ≠ v ∧ j ≠ v + 1 := by omega
      rw [BenignTable.res_eq_of_ne _ v hvB i j hjv.1 hjv.2]
      have hcol := BenignTable.res_col_congr huC hu fun r' ↦
        ⟨BenignTable.res_eq_of_ne A v hv r' u (by omega) (by omega),
          BenignTable.res_eq_of_ne A v hv r' (u + 1) (by omega) (by omega)⟩
      rcases hju with rfl | rfl <;> [exact (hcol i).1.symm; exact (hcol i).2.symm]
    · push Not at hju
      by_cases hjv : j = v ∨ j = v + 1
      · rw [BenignTable.res_eq_of_ne _ u huC i j hju.1 hju.2]
        have hcol := BenignTable.res_col_congr hvB hv fun r' ↦
          ⟨BenignTable.res_eq_of_ne A u hu r' v (by omega) (by omega),
            BenignTable.res_eq_of_ne A u hu r' (v + 1) (by omega) (by omega)⟩
        rcases hjv with rfl | rfl <;> [exact (hcol i).1; exact (hcol i).2]
      · push Not at hjv
        rw [BenignTable.res_eq_of_ne _ v hvB i j hjv.1 hjv.2,
          BenignTable.res_eq_of_ne A u hu i j hju.1 hju.2,
          BenignTable.res_eq_of_ne _ u huC i j hju.1 hju.2,
          BenignTable.res_eq_of_ne A v hv i j hjv.1 hjv.2]
  exact ⟨BenignTable.res (BenignTable.res A u hu) v hvB,
    (ResStep.res hvB).toResStar, heq ▸ (ResStep.res huC).toResStar⟩

private lemma adjacent_descent_cols (A : BenignTable inner outer) {u : ℕ}
    (hu : A.1.IsDescent u) (hv : A.1.IsDescent (u + 1)) :
    A.1.colType u = .onePure ∧ A.1.colType (u + 1) = .mixed ∧
      A.1.colType (u + 2) = .zeroPure := by
  rcases A.1.descentCase A.2 hu with ⟨hu1, hu2⟩ | ⟨hu1, hu2⟩ | ⟨hu1, hu2⟩ <;>
    rcases A.1.descentCase A.2 hv with ⟨hv1, hv2⟩ | ⟨hv1, hv2⟩ | ⟨hv1, hv2⟩ <;> simp_all

private lemma six_cells_mem_sdiff (A : BenignTable inner outer) {u : ℕ}
    (hu : A.1.IsDescent u) (hv : A.1.IsDescent (u + 1))
    (hm : A.1.colType (u + 1) = .mixed) :
    let s := A.1.sep (u + 1)
    (s - 1, u) ∈ outer.cells \ inner.cells ∧ (s, u) ∈ outer.cells \ inner.cells ∧
      (s - 1, u + 1) ∈ outer.cells \ inner.cells ∧ (s, u + 1) ∈ outer.cells \ inner.cells ∧
      (s - 1, u + 2) ∈ outer.cells \ inner.cells ∧ (s, u + 2) ∈ outer.cells \ inner.cells := by
  intro s
  have hpos : 0 < s := A.1.zero_lt_sep hm
  have hpm := A.1.pred_sep_mem_sdiff hm
  have hsm := A.1.sep_mem_sdiff hm
  rw [TwelveTable.isDescent_def] at hu hv
  obtain ⟨r₁, hr₁₁, hr₁₂, _, h0₁⟩ := hu
  obtain ⟨r₂, hr₂₁, hr₂₂, h1₂, _⟩ := hv
  have hr₁_lt : r₁ < s := (A.1.apply_eq_zero_iff_lt_sep hm hr₁₂).mp h0₁
  have hs_le_r₂ : s ≤ r₂ := (A.1.apply_eq_one_iff_sep_le hm hr₂₁).mp h1₂
  refine ⟨?_, ?_, hpm, hsm, ?_, ?_⟩
  · exact Finset.mem_sdiff.mpr ⟨outer.up_left_mem le_rfl (Nat.le_succ u)
      (Finset.mem_sdiff.mp hpm).1,
      fun hin ↦ (Finset.mem_sdiff.mp hr₁₁).2 (inner.up_left_mem (by omega) le_rfl hin)⟩
  · exact Finset.mem_sdiff.mpr ⟨outer.up_left_mem le_rfl (Nat.le_succ u)
      (Finset.mem_sdiff.mp hsm).1,
      fun hin ↦ (Finset.mem_sdiff.mp hr₁₁).2 (inner.up_left_mem (by omega) le_rfl hin)⟩
  · exact Finset.mem_sdiff.mpr ⟨outer.up_left_mem (by omega) le_rfl (Finset.mem_sdiff.mp hr₂₂).1,
      fun hin ↦ (Finset.mem_sdiff.mp hpm).2 (inner.up_left_mem le_rfl (Nat.le_succ _) hin)⟩
  · exact Finset.mem_sdiff.mpr ⟨outer.up_left_mem hs_le_r₂ le_rfl (Finset.mem_sdiff.mp hr₂₂).1,
      fun hin ↦ (Finset.mem_sdiff.mp hsm).2 (inner.up_left_mem le_rfl (Nat.le_succ _) hin)⟩

private lemma isDescent_of_onePure_zeroPure (P : BenignTable inner outer) {k r : ℕ}
    (hr₁ : (r, k) ∈ outer.cells \ inner.cells) (hr₂ : (r, k + 1) ∈ outer.cells \ inner.cells)
    (h1 : P.1.colType k = .onePure) (h2 : P.1.colType (k + 1) = .zeroPure) :
    P.1.IsDescent k := by
  rw [TwelveTable.isDescent_def]
  exact ⟨r, hr₁, hr₂, ((P.1.colType_eq_onePure_iff k).mp h1).2 r hr₁,
    ((P.1.colType_eq_zeroPure_iff (k + 1)).mp h2).2 r hr₂⟩

private lemma diamond_adjacent {A : BenignTable inner outer} {u : ℕ}
    (hu : A.1.IsDescent u) (hv : A.1.IsDescent (u + 1)) :
    ∃ D : BenignTable inner outer,
      ResStar (BenignTable.res A u hu) D ∧ ResStar (BenignTable.res A (u + 1) hv) D := by
  obtain ⟨h1, hm, h2⟩ := adjacent_descent_cols A hu hv
  let s := A.1.sep (u + 1)
  have hs_pos : 0 < s := A.1.zero_lt_sep hm
  obtain ⟨_, hsl, hpr', hsm, hpr, hsr⟩ := six_cells_mem_sdiff A hu hv hm
  let B := BenignTable.res A u hu
  have hBc_u : B.1.colType u = .mixed := (BenignTable.colType_res_self A u hu).trans hm
  have hBc_u1 : B.1.colType (u + 1) = .onePure := (BenignTable.colType_res_succ A u hu).trans h1
  have hBcs_u2 := colType_and_sep_res_of_ne A hu (k := u) (j := u + 2) (by omega) (by omega)
  have hBc_u2 : B.1.colType (u + 2) = .zeroPure := hBcs_u2.1.trans h2
  have hBs_u : B.1.sep u = s := BenignTable.sep_res_self_of_2M A u hu h1 hm
  have hB : B.1.IsDescent (u + 1) := isDescent_of_onePure_zeroPure B hsm hsr hBc_u1 hBc_u2
  let B₁ := BenignTable.res B (u + 1) hB
  have hB1cs_u := colType_and_sep_res_of_ne B hB (k := u + 1) (j := u) (by omega) (by omega)
  have hB1c_u : B₁.1.colType u = .mixed := hB1cs_u.1.trans hBc_u
  have hB1s_u : B₁.1.sep u = s := hB1cs_u.2.trans hBs_u
  have hB1c_u1 : B₁.1.colType (u + 1) = .zeroPure :=
    (BenignTable.colType_res_self B (u + 1) hB).trans hBc_u2
  have hB1c_u2 : B₁.1.colType (u + 2) = .onePure :=
    (BenignTable.colType_res_succ B (u + 1) hB).trans hBc_u1
  have hB₁ : B₁.1.IsDescent u := by
    rw [TwelveTable.isDescent_def]
    exact ⟨s, hsl, hsm, B₁.1.apply_eq_one_of_sep_le hB1c_u hB1s_u.le hsl,
      ((B₁.1.colType_eq_zeroPure_iff (u + 1)).mp hB1c_u1).2 s hsm⟩
  let C := BenignTable.res A (u + 1) hv
  have hCcs_u := colType_and_sep_res_of_ne A hv (k := u + 1) (j := u) (by omega) (by omega)
  have hCc_u : C.1.colType u = .onePure := hCcs_u.1.trans h1
  have hCc_u1 : C.1.colType (u + 1) = .zeroPure :=
    (BenignTable.colType_res_self A (u + 1) hv).trans h2
  have hCc_u2 : C.1.colType (u + 2) = .mixed :=
    (BenignTable.colType_res_succ A (u + 1) hv).trans hm
  have hCs_u2 : C.1.sep (u + 2) = s := BenignTable.sep_res_succ_of_M1 A (u + 1) hv hm h2
  have hC : C.1.IsDescent u := isDescent_of_onePure_zeroPure C hsl hsm hCc_u hCc_u1
  let C₁ := BenignTable.res C u hC
  have hC1c_u : C₁.1.colType u = .zeroPure := (BenignTable.colType_res_self C u hC).trans hCc_u1
  have hC1c_u1 : C₁.1.colType (u + 1) = .onePure :=
    (BenignTable.colType_res_succ C u hC).trans hCc_u
  have hC1cs_u2 := colType_and_sep_res_of_ne C hC (k := u) (j := u + 2) (by omega) (by omega)
  have hC1c_u2 : C₁.1.colType (u + 2) = .mixed := hC1cs_u2.1.trans hCc_u2
  have hC1s_u2 : C₁.1.sep (u + 2) = s := hC1cs_u2.2.trans hCs_u2
  have hC₁ : C₁.1.IsDescent (u + 1) := by
    rw [TwelveTable.isDescent_def]
    exact ⟨s - 1, hpr', hpr,
      ((C₁.1.colType_eq_onePure_iff (u + 1)).mp hC1c_u1).2 (s - 1) hpr',
      C₁.1.apply_eq_zero_of_lt_sep hC1c_u2 (by rw [hC1s_u2]; exact Nat.sub_lt hs_pos Nat.one_pos)⟩
  let D₁ := BenignTable.res B₁ u hB₁
  let D₂ := BenignTable.res C₁ (u + 1) hC₁
  have hD : D₁ = D₂ := by
    refine BenignTable.ext fun i j ↦ ?_
    by_cases hc : (i, j) ∈ outer.cells \ inner.cells
    · by_cases hju : j = u
      · have hcu : (i, u) ∈ outer.cells \ inner.cells := hju ▸ hc
        rw [hju]
        have hL : D₁.1 i u = 0 := by simp [D₁, BenignTable.res_def, hcu, hB1c_u, hB1c_u1]
        have hR : D₂.1 i u = 0 := by
          rw [BenignTable.res_eq_of_ne C₁ (u + 1) hC₁ i u (by omega) (by omega)]
          exact ((C₁.1.colType_eq_zeroPure_iff u).mp hC1c_u).2 i hcu
        exact hL.trans hR.symm
      · by_cases hju1 : j = u + 1
        · have hcu1 : (i, u + 1) ∈ outer.cells \ inner.cells := hju1 ▸ hc
          rw [hju1]
          have hL : D₁.1 i (u + 1) = if i < s then 0 else 1 := by
            simp [D₁, BenignTable.res_def, hcu1, Nat.add_eq_left, hB1c_u, hB1c_u1, hB1s_u]
          have hR : D₂.1 i (u + 1) = if i < s then 0 else 1 := by
            simp [D₂, BenignTable.res_def, hcu1, hC1c_u1, hC1c_u2, hC1s_u2]
          exact hL.trans hR.symm
        · by_cases hju2 : j = u + 2
          · have hcu2 : (i, u + 2) ∈ outer.cells \ inner.cells := hju2 ▸ hc
            rw [hju2]
            have hL : D₁.1 i (u + 2) = 1 := by
              rw [BenignTable.res_eq_of_ne B₁ u hB₁ i (u + 2) (by omega) (by omega)]
              exact ((B₁.1.colType_eq_onePure_iff (u + 2)).mp hB1c_u2).2 i hcu2
            have hR : D₂.1 i (u + 2) = 1 := by
              simp [D₂, BenignTable.res_def, hcu2, show u + 2 = (u + 1) + 1 by omega,
                hC1c_u1, hC1c_u2]
            exact hL.trans hR.symm
          · rw [BenignTable.res_eq_of_ne B₁ u hB₁ i j hju hju1,
              BenignTable.res_eq_of_ne B (u + 1) hB i j hju1 hju2,
              BenignTable.res_eq_of_ne A u hu i j hju hju1,
              BenignTable.res_eq_of_ne C₁ (u + 1) hC₁ i j hju1 hju2,
              BenignTable.res_eq_of_ne C u hC i j hju hju1,
              BenignTable.res_eq_of_ne A (u + 1) hv i j hju1 hju2]
    · rw [D₁.1.zeros_of_notMem_sdiff hc, D₂.1.zeros_of_notMem_sdiff hc]
  exact ⟨D₁, ResStar.head (ResStep.res hB) (ResStep.res hB₁).toResStar,
    hD ▸ ResStar.head (ResStep.res hC) (ResStep.res hC₁).toResStar⟩

private lemma diamond_lt {A : BenignTable inner outer} {u v : ℕ} (huv : u < v)
    (hu : A.1.IsDescent u) (hv : A.1.IsDescent v) :
    ∃ D : BenignTable inner outer,
      ResStar (BenignTable.res A u hu) D ∧ ResStar (BenignTable.res A v hv) D := by
  rcases lt_or_eq_of_le (Nat.succ_le_of_lt huv) with huv' | huv'
  · exact diamond_disjoint huv' hu hv
  · subst huv'; exact diamond_adjacent hu hv

/-- **Diamond lemma**: single-step descent resolution on benign 12-tables satisfies the local
diamond property. -/
theorem ResStep.diamond {A B C : BenignTable inner outer}
    (hAB : ResStep A B) (hAC : ResStep A C) :
    ∃ D : BenignTable inner outer, ResStar B D ∧ ResStar C D := by
  obtain ⟨u, hu, rfl⟩ := hAB
  obtain ⟨v, hv, rfl⟩ := hAC
  rcases lt_trichotomy u v with huv | rfl | hvu
  · exact diamond_lt huv hu hv
  · exact ⟨_, ResStar.refl _, ResStar.refl _⟩
  · obtain ⟨D, hCD, hBD⟩ := diamond_lt hvu hv hu
    exact ⟨D, hBD, hCD⟩

end Diamond

/-! ### Normalization map -/

section NormalizationMap

variable {inner outer : YoungDiagram}

/-- Every benign 12-table resolves in finitely many steps to a unique 12-rpp. -/
theorem existsUnique_resStar_rpp (T : BenignTable inner outer) :
    ∃! N : BoundedSkewRPP 2 inner outer, ResStar T N.toBenignTable := by
  suffices h : ∀ n (P : BenignTable inner outer), P.1.ell = n →
      ∃! N : BoundedSkewRPP 2 inner outer, ResStar P N.toBenignTable from
    h T.1.ell T rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro P hP
    by_cases hdesc : ∃ k : ℕ, P.1.IsDescent k
    · obtain ⟨k, hk⟩ := hdesc
      let Z₀ := BenignTable.res P k hk
      have hPZ₀ : ResStep P Z₀ := ResStep.res hk
      have hZ₀_lt : Z₀.1.ell < n := hP ▸ hPZ₀.ell_lt
      obtain ⟨N₀, hZ₀N₀, huniq⟩ := ih Z₀.1.ell hZ₀_lt Z₀ rfl
      refine ⟨N₀, ResStar.head hPZ₀ hZ₀N₀, fun N hPN ↦ ?_⟩
      dsimp only at hPN
      rw [resStar_def] at hPN
      rcases Relation.ReflTransGen.cases_head hPN with hEq | ⟨Z, hPZ, hZN⟩
      · exfalso
        have hno : ∀ j, ¬ N.toTwelveTable.IsDescent j :=
          (TwelveTable.exists_toTwelveTable_iff_not_isDescent _).mp ⟨N, rfl⟩
        have hPZ_eq : P.1 = N.toTwelveTable :=
          (congrArg Subtype.val hEq).trans (coe_toBenignTable N)
        exact hno k (hPZ_eq ▸ hk)
      · obtain ⟨D, hZ₀D, hZD⟩ := hPZ₀.diamond hPZ
        have hD_lt : D.1.ell < n := (hZ₀D.ell_le).trans_lt hZ₀_lt
        obtain ⟨ND, hDND, _⟩ := ih D.1.ell hD_lt D rfl
        have hZ₀ND : ResStar Z₀ ND.toBenignTable := hZ₀D.trans hDND
        have hZND : ResStar Z ND.toBenignTable := hZD.trans hDND
        have hZ_lt : Z.1.ell < n := hP ▸ hPZ.ell_lt
        obtain ⟨_, _, huniqZ⟩ := ih Z.1.ell hZ_lt Z rfl
        exact (huniqZ N hZN).trans ((huniqZ ND hZND).symm.trans (huniq ND hZ₀ND))
    · push Not at hdesc
      obtain ⟨N₀, hN₀⟩ := (TwelveTable.exists_toTwelveTable_iff_not_isDescent P.1).mpr hdesc
      have hN₀_eq : N₀.toBenignTable = P := Subtype.ext ((coe_toBenignTable N₀).trans hN₀)
      refine ⟨N₀, hN₀_eq ▸ ResStar.refl P, fun N hPN ↦ ?_⟩
      dsimp only at hPN
      rw [resStar_def] at hPN
      rcases Relation.ReflTransGen.cases_head hPN with hEq | ⟨Z, ⟨k, hk, _⟩, _⟩
      · exact BoundedSkewRPP.toTwelveTable_injective
          (((coe_toBenignTable N).symm.trans (congrArg Subtype.val hEq).symm).trans hN₀.symm)
      · exact absurd hk (hdesc k)

namespace BenignTable

/-- The canonical 12-rpp obtained by normalizing a benign 12-table via descent resolution. -/
noncomputable def norm (T : BenignTable inner outer) : BoundedSkewRPP 2 inner outer :=
  (existsUnique_resStar_rpp T).exists.choose

/-- Unfolds `BenignTable.norm`. -/
theorem norm_def (T : BenignTable inner outer) :
    T.norm = (existsUnique_resStar_rpp T).exists.choose := (rfl)

/-- A benign 12-table resolves in finitely many steps to its normalization `T.norm`. -/
theorem norm_spec (T : BenignTable inner outer) : ResStar T (T.norm).toBenignTable :=
  (existsUnique_resStar_rpp T).exists.choose_spec

/-- Uniqueness characterization of `BenignTable.norm`: any 12-rpp reachable from `T` by descent
resolution equals `T.norm`. -/
theorem norm_eq_of_resStar {T : BenignTable inner outer} {N : BoundedSkewRPP 2 inner outer}
    (h : ResStar T N.toBenignTable) : T.norm = N :=
  (existsUnique_resStar_rpp T).unique (norm_spec T) h

/-- Normalizing an already valid 12-rpp returns it unchanged. -/
@[simp, grind =] theorem norm_toBenignTable (N : BoundedSkewRPP 2 inner outer) :
    N.toBenignTable.norm = N := norm_eq_of_resStar (ResStar.refl _)

/-- Single-step descent resolution preserves `norm`. -/
theorem norm_eq_of_resStep {P Q : BenignTable inner outer} (h : ResStep P Q) : P.norm = Q.norm :=
  norm_eq_of_resStar (ResStar.head h (norm_spec Q))

/-- Multi-step descent resolution preserves `norm`. -/
theorem norm_eq_of_resStar_table {P Q : BenignTable inner outer} (h : ResStar P Q) :
    P.norm = Q.norm := norm_eq_of_resStar (h.trans (norm_spec Q))

/-- Normalization preserves the `ceq` statistic. -/
@[simp, grind =] theorem ceq_norm (T : BenignTable inner outer) : T.norm.1.ceq = T.1.ceq := by
  rw [← TwelveTable.ceq_toTwelveTable, ← coe_toBenignTable]; exact (norm_spec T).ceq_eq

/-- Normalization preserves the `ircont` statistic. -/
@[simp, grind =] theorem ircont_norm (T : BenignTable inner outer) :
    T.norm.1.ircont = T.1.ircont := by
  rw [← TwelveTable.ircont_toTwelveTable, ← coe_toBenignTable]; exact (norm_spec T).ircont_eq

/-- Normalization preserves the separator list `seplist`. -/
@[simp, grind =] theorem seplist_norm (T : BenignTable inner outer) :
    T.norm.toTwelveTable.seplist = T.1.seplist := by
  rw [← coe_toBenignTable]; exact (norm_spec T).seplist_eq

end BenignTable

end NormalizationMap

/-! ### Generalized Bender-Knuth involution on 12-rpps -/

namespace BoundedSkewRPP

variable {inner outer : YoungDiagram}

/-- The **generalized Bender-Knuth involution** on 12-rpps: flip pure columns of the benign
12-table and normalize back to a 12-rpp. -/
noncomputable def twelveBK (T : BoundedSkewRPP 2 inner outer) : BoundedSkewRPP 2 inner outer :=
  (BenignTable.flipBenign T.toBenignTable).norm

/-- Unfolds `BoundedSkewRPP.twelveBK`. -/
theorem twelveBK_def (T : BoundedSkewRPP 2 inner outer) :
    T.twelveBK = (BenignTable.flipBenign T.toBenignTable).norm := (rfl)

/-- Applying `twelveBK` twice returns the original 12-rpp. -/
@[simp, grind =] theorem twelveBK_twelveBK (T : BoundedSkewRPP 2 inner outer) :
    T.twelveBK.twelveBK = T := by
  have h1 : ResStar (BenignTable.flipBenign T.toBenignTable) T.twelveBK.toBenignTable :=
    BenignTable.norm_spec _
  have h2 : ResStar (BenignTable.flipBenign T.twelveBK.toBenignTable) T.toBenignTable := by
    simpa only [BenignTable.flipBenign_flipBenign] using h1.flipBenign
  rw [twelveBK_def]; exact BenignTable.norm_eq_of_resStar h2

/-- `twelveBK` is an involution on 12-rpps of any skew shape `outer / inner`. -/
theorem twelveBK_involutive (inner outer : YoungDiagram) :
    Function.Involutive (twelveBK (inner := inner) (outer := outer)) := twelveBK_twelveBK

/-- `twelveBK` preserves the `ceq` statistic. -/
@[simp, grind =] theorem ceq_twelveBK (T : BoundedSkewRPP 2 inner outer) :
    T.twelveBK.1.ceq = T.1.ceq := by
  rw [twelveBK_def, BenignTable.ceq_norm, BenignTable.coe_flipBenign, TwelveTable.ceq_flip,
    coe_toBenignTable]
  exact TwelveTable.ceq_toTwelveTable T

/-- `twelveBK` swaps `ircont 0` and `ircont 1` (`0` and `1` correspond to `1` and `2`). -/
theorem ircont_twelveBK (T : BoundedSkewRPP 2 inner outer) :
    T.twelveBK.1.ircont = T.1.ircont.equivMapDomain (Equiv.swap 0 1) := by
  rw [twelveBK_def, BenignTable.ircont_norm, BenignTable.coe_flipBenign, TwelveTable.ircont_flip,
    coe_toBenignTable]
  exact congrArg (Finsupp.equivMapDomain (Equiv.swap 0 1)) (TwelveTable.ircont_toTwelveTable T)

/-- `twelveBK` sends `ircont 0` to `ircont 1`. -/
theorem ircont_twelveBK_zero (T : BoundedSkewRPP 2 inner outer) :
    T.twelveBK.1.ircont 0 = T.1.ircont 1 := by
  rw [ircont_twelveBK, Finsupp.equivMapDomain_apply]; simp

/-- `twelveBK` sends `ircont 1` to `ircont 0`. -/
theorem ircont_twelveBK_one (T : BoundedSkewRPP 2 inner outer) :
    T.twelveBK.1.ircont 1 = T.1.ircont 0 := by
  rw [ircont_twelveBK, Finsupp.equivMapDomain_apply]; simp

/-- `twelveBK` preserves the separator list `seplist`. -/
@[simp, grind =] theorem seplist_twelveBK (T : BoundedSkewRPP 2 inner outer) :
    T.twelveBK.toTwelveTable.seplist = T.toTwelveTable.seplist := by
  rw [twelveBK_def, BenignTable.seplist_norm, BenignTable.coe_flipBenign, TwelveTable.seplist_flip,
    coe_toBenignTable]

end BoundedSkewRPP

/-! ### Independence of skew representation `(inner, outer)` with equal skew cell sets -/

section CastCells

private lemma castCells_row_mem {inner₁ outer₁ inner₂ outer₂ : YoungDiagram}
    (h : outer₁.cells \ inner₁.cells = outer₂.cells \ inner₂.cells)
    {i j₁ j₂ : ℕ} (hj : j₁ < j₂) (h₁ : (i, j₁) ∉ inner₂) (h₂ : (i, j₂) ∈ outer₂) :
    (i, j₁) ∉ inner₁ ∧ (i, j₂) ∈ outer₁ := by
  have hc₁ : (i, j₁) ∈ outer₂.cells \ inner₂.cells :=
    Finset.mem_sdiff.mpr ⟨outer₂.up_left_mem le_rfl hj.le h₂, h₁⟩
  have hc₂ : (i, j₂) ∈ outer₂.cells \ inner₂.cells :=
    Finset.mem_sdiff.mpr ⟨h₂, fun hin ↦ h₁ (inner₂.up_left_mem le_rfl hj.le hin)⟩
  rw [← h, Finset.mem_sdiff, YoungDiagram.mem_cells, YoungDiagram.mem_cells] at hc₁ hc₂
  exact ⟨hc₁.2, hc₂.1⟩

private lemma castCells_col_mem {inner₁ outer₁ inner₂ outer₂ : YoungDiagram}
    (h : outer₁.cells \ inner₁.cells = outer₂.cells \ inner₂.cells)
    {i₁ i₂ j : ℕ} (hi : i₁ < i₂) (h₁ : (i₁, j) ∉ inner₂) (h₂ : (i₂, j) ∈ outer₂) :
    (i₁, j) ∉ inner₁ ∧ (i₂, j) ∈ outer₁ := by
  have hc₁ : (i₁, j) ∈ outer₂.cells \ inner₂.cells :=
    Finset.mem_sdiff.mpr ⟨outer₂.up_left_mem hi.le le_rfl h₂, h₁⟩
  have hc₂ : (i₂, j) ∈ outer₂.cells \ inner₂.cells :=
    Finset.mem_sdiff.mpr ⟨h₂, fun hin ↦ h₁ (inner₂.up_left_mem hi.le le_rfl hin)⟩
  rw [← h, Finset.mem_sdiff, YoungDiagram.mem_cells, YoungDiagram.mem_cells] at hc₁ hc₂
  exact ⟨hc₁.2, hc₂.1⟩

private lemma notMem_sdiff_of_mem_inner {inner₁ outer₁ inner₂ outer₂ : YoungDiagram}
    (h : outer₁.cells \ inner₁.cells = outer₂.cells \ inner₂.cells)
    {i j : ℕ} (hin : (i, j) ∈ inner₂) : (i, j) ∉ outer₁.cells \ inner₁.cells := by
  rw [h, Finset.mem_sdiff, YoungDiagram.mem_cells]; exact fun hc ↦ hc.2 hin

private lemma notMem_sdiff_of_notMem_outer {inner₁ outer₁ inner₂ outer₂ : YoungDiagram}
    (h : outer₁.cells \ inner₁.cells = outer₂.cells \ inner₂.cells)
    {i j : ℕ} (ho : (i, j) ∉ outer₂) : (i, j) ∉ outer₁.cells \ inner₁.cells := by
  rw [h, Finset.mem_sdiff, YoungDiagram.mem_cells]; exact fun hc ↦ ho hc.1

section CastCellsShared

variable {inner₁ outer₁ inner₂ outer₂ : YoungDiagram}
  (h : outer₁.cells \ inner₁.cells = outer₂.cells \ inner₂.cells)
  (hle₁ : inner₁ ≤ outer₁) (hle₂ : inner₂ ≤ outer₂)

namespace SkewReversePlanePartition

private def castCellsFun (h : outer₁.cells \ inner₁.cells = outer₂.cells \ inner₂.cells)
    (hle₂ : inner₂ ≤ outer₂) (T : SkewReversePlanePartition inner₁ outer₁) :
    SkewReversePlanePartition inner₂ outer₂ where
  entry := T
  le := hle₂
  row_weak' hj h₁ h₂ :=
    let ⟨h₁', h₂'⟩ := castCells_row_mem h hj h₁ h₂; T.row_weak' hj h₁' h₂'
  col_weak' hi h₁ h₂ :=
    let ⟨h₁', h₂'⟩ := castCells_col_mem h hi h₁ h₂; T.col_weak' hi h₁' h₂'
  zeros_inner' h₁ := T.zeros_of_notMem_sdiff (notMem_sdiff_of_mem_inner h h₁)
  zeros' h₁ := T.zeros_of_notMem_sdiff (notMem_sdiff_of_notMem_outer h h₁)

/-- Equivalence of skew reverse plane partitions between skew shapes having the same skew cell
set `outer.cells \ inner.cells`. -/
def castCells :
    SkewReversePlanePartition inner₁ outer₁ ≃ SkewReversePlanePartition inner₂ outer₂ where
  toFun := castCellsFun h hle₂
  invFun := castCellsFun h.symm hle₁
  left_inv _ := ext fun _ _ ↦ rfl
  right_inv _ := ext fun _ _ ↦ rfl

@[simp, grind =] theorem castCells_apply (T : SkewReversePlanePartition inner₁ outer₁) (i j : ℕ) :
    (castCells h hle₁ hle₂ T) i j = T i j := (rfl)
@[simp, grind =] theorem castCells_symm_apply (T : SkewReversePlanePartition inner₂ outer₂)
    (i j : ℕ) : ((castCells h hle₁ hle₂).symm T) i j = T i j := (rfl)
theorem castCells_symm : (castCells h hle₁ hle₂).symm = castCells h.symm hle₂ hle₁ := (rfl)

@[simp] theorem ceq_castCells (T : SkewReversePlanePartition inner₁ outer₁) :
    (castCells h hle₁ hle₂ T).ceq = T.ceq := by
  ext i; rw [ceq_apply, ceq_apply]
  refine congrArg Finset.card (congrArg (fun S : Finset (ℕ × ℕ) ↦ S.filter fun c ↦ c.1 = i) ?_)
  ext c; simp [mem_redundantCells, h]

@[simp] theorem ircont_castCells (T : SkewReversePlanePartition inner₁ outer₁) :
    (castCells h hle₁ hle₂ T).ircont = T.ircont := by
  ext k; rw [ircont_apply, ircont_apply]
  refine congrArg Finset.card (congrArg (fun S : Finset (ℕ × ℕ) ↦ S.filter fun p ↦ p.2 = k) ?_)
  ext p; simp [mem_colLetterPairs, h]

end SkewReversePlanePartition

end CastCellsShared

namespace BoundedSkewRPP

/-- Equivalence of bounded skew reverse plane partitions between skew shapes having the same skew
cell set `outer.cells \ inner.cells`. -/
def castCells {n : ℕ} {inner₁ outer₁ inner₂ outer₂ : YoungDiagram}
    (h : outer₁.cells \ inner₁.cells = outer₂.cells \ inner₂.cells)
    (hle₁ : inner₁ ≤ outer₁) (hle₂ : inner₂ ≤ outer₂) :
    BoundedSkewRPP n inner₁ outer₁ ≃ BoundedSkewRPP n inner₂ outer₂ where
  toFun T := ⟨SkewReversePlanePartition.castCells h hle₁ hle₂ T.1,
    fun _ _ hij ↦ T.entry_lt (h ▸ hij)⟩
  invFun T := ⟨(SkewReversePlanePartition.castCells h hle₁ hle₂).symm T.1,
    fun _ _ hij ↦ T.entry_lt (h.symm ▸ hij)⟩
  left_inv _ := ext fun _ _ _ ↦ rfl
  right_inv _ := ext fun _ _ _ ↦ rfl

@[simp, grind =] theorem castCells_apply {n : ℕ} {inner₁ outer₁ inner₂ outer₂ : YoungDiagram}
    (h : outer₁.cells \ inner₁.cells = outer₂.cells \ inner₂.cells)
    (hle₁ : inner₁ ≤ outer₁) (hle₂ : inner₂ ≤ outer₂)
    (T : BoundedSkewRPP n inner₁ outer₁) (i j : ℕ) :
    (castCells h hle₁ hle₂ T).1 i j = T.1 i j := (rfl)
@[simp, grind =] theorem castCells_symm_apply {n : ℕ} {inner₁ outer₁ inner₂ outer₂ : YoungDiagram}
    (h : outer₁.cells \ inner₁.cells = outer₂.cells \ inner₂.cells)
    (hle₁ : inner₁ ≤ outer₁) (hle₂ : inner₂ ≤ outer₂)
    (T : BoundedSkewRPP n inner₂ outer₂) (i j : ℕ) :
    ((castCells h hle₁ hle₂).symm T).1 i j = T.1 i j := (rfl)
theorem castCells_symm {n : ℕ} {inner₁ outer₁ inner₂ outer₂ : YoungDiagram}
    (h : outer₁.cells \ inner₁.cells = outer₂.cells \ inner₂.cells)
    (hle₁ : inner₁ ≤ outer₁) (hle₂ : inner₂ ≤ outer₂) :
    (castCells (n := n) h hle₁ hle₂).symm = castCells h.symm hle₂ hle₁ := (rfl)

end BoundedSkewRPP

section CastCellsShared2

variable {inner₁ outer₁ inner₂ outer₂ : YoungDiagram}
  (h : outer₁.cells \ inner₁.cells = outer₂.cells \ inner₂.cells)
  (hle₁ : inner₁ ≤ outer₁) (hle₂ : inner₂ ≤ outer₂)

namespace TwelveTable

private def castCellsFun (h : outer₁.cells \ inner₁.cells = outer₂.cells \ inner₂.cells)
    (hle₂ : inner₂ ≤ outer₂) (T : TwelveTable inner₁ outer₁) : TwelveTable inner₂ outer₂ where
  entry := T
  le := hle₂
  col_weak' hi h₁ h₂ :=
    let ⟨h₁', h₂'⟩ := castCells_col_mem h hi h₁ h₂; T.col_weak' hi h₁' h₂'
  zeros_inner' h₁ := T.zeros_of_notMem_sdiff (notMem_sdiff_of_mem_inner h h₁)
  zeros' h₁ := T.zeros_of_notMem_sdiff (notMem_sdiff_of_notMem_outer h h₁)
  entry_lt' hij := T.entry_lt (h ▸ hij)

/-- Equivalence of 12-tables between skew shapes having the same skew cell set
`outer.cells \ inner.cells`. -/
def castCells : TwelveTable inner₁ outer₁ ≃ TwelveTable inner₂ outer₂ where
  toFun := castCellsFun h hle₂
  invFun := castCellsFun h.symm hle₁
  left_inv _ := ext fun _ _ ↦ rfl
  right_inv _ := ext fun _ _ ↦ rfl

@[simp, grind =] theorem castCells_apply (T : TwelveTable inner₁ outer₁) (i j : ℕ) :
    (castCells h hle₁ hle₂ T) i j = T i j := (rfl)
@[simp, grind =] theorem castCells_symm_apply (T : TwelveTable inner₂ outer₂) (i j : ℕ) :
    ((castCells h hle₁ hle₂).symm T) i j = T i j := (rfl)
theorem castCells_symm : (castCells h hle₁ hle₂).symm = castCells h.symm hle₂ hle₁ := (rfl)

/-- `TwelveTable.castCells` preserves column types. -/
@[simp] theorem colType_castCells (T : TwelveTable inner₁ outer₁) (k : ℕ) :
    (castCells h hle₁ hle₂ T).colType k = T.colType k := by
  cases hc : T.colType k with
  | empty => rw [colType_eq_empty_iff] at hc ⊢; simpa only [← h] using hc
  | zeroPure => rw [colType_eq_zeroPure_iff] at hc ⊢; simpa only [← h, castCells_apply] using hc
  | onePure => rw [colType_eq_onePure_iff] at hc ⊢; simpa only [← h, castCells_apply] using hc
  | mixed => rw [colType_eq_mixed_iff] at hc ⊢; simpa only [← h, castCells_apply] using hc

/-- `TwelveTable.castCells` preserves column separators. -/
@[simp] theorem sep_castCells (T : TwelveTable inner₁ outer₁) (k : ℕ) :
    (castCells h hle₁ hle₂ T).sep k = T.sep k := by
  by_cases hm : T.colType k = .mixed
  · have hm' : (castCells h hle₁ hle₂ T).colType k = .mixed :=
      (colType_castCells h hle₁ hle₂ T k).trans hm
    have hpos := T.zero_lt_sep hm
    have hp : (T.sep k - 1, k) ∈ outer₂.cells \ inner₂.cells := h ▸ T.pred_sep_mem_sdiff hm
    have hs : (T.sep k, k) ∈ outer₂.cells \ inner₂.cells := h ▸ T.sep_mem_sdiff hm
    have h0 : (castCells h hle₁ hle₂ T) (T.sep k - 1) k = 0 := by
      rw [castCells_apply]; exact T.apply_eq_zero_of_lt_sep hm (Nat.sub_lt hpos Nat.one_pos)
    have h1 : (castCells h hle₁ hle₂ T) (T.sep k) k = 1 := by
      rw [castCells_apply]; exact T.apply_eq_one_of_sep_le hm le_rfl (T.sep_mem_sdiff hm)
    have hlt := ((castCells h hle₁ hle₂ T).apply_eq_zero_iff_lt_sep hm' hp).mp h0
    have hle := ((castCells h hle₁ hle₂ T).apply_eq_one_iff_sep_le hm' hs).mp h1
    omega
  · have hm' : (castCells h hle₁ hle₂ T).colType k ≠ .mixed := by
      rw [colType_castCells]; exact hm
    simp only [sep_def, hm, hm', ↓reduceDIte]

private lemma filter_range_mixed_eq_of_le {inner outer : YoungDiagram}
    (T : TwelveTable inner outer) {N : ℕ} (hN : outer.rowLen 0 ≤ N) :
    ((List.range N).filter fun k ↦ decide (T.colType k = .mixed)) =
      (List.range (outer.rowLen 0)).filter fun k ↦ decide (T.colType k = .mixed) := by
  have hsplit : N = outer.rowLen 0 + (N - outer.rowLen 0) := by omega
  conv_lhs => rw [hsplit, List.range_add, List.filter_append]
  have htail : ((List.range (N - outer.rowLen 0)).map (outer.rowLen 0 + ·)).filter
      (fun k ↦ decide (T.colType k = .mixed)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro k hk; rw [List.mem_map] at hk; obtain ⟨_, _, rfl⟩ := hk
    simp [T.colType_eq_empty_of_rowLen_le (Nat.le_add_right _ _)]
  rw [htail, List.append_nil]

/-- `TwelveTable.castCells` preserves the separator list `seplist`. -/
@[simp] theorem seplist_castCells (T : TwelveTable inner₁ outer₁) :
    (castCells h hle₁ hle₂ T).seplist = T.seplist := by
  have hfilt : ((List.range (max (outer₁.rowLen 0) (outer₂.rowLen 0))).filter
      fun k ↦ decide ((castCells h hle₁ hle₂ T).colType k = .mixed)) =
      (List.range (max (outer₁.rowLen 0) (outer₂.rowLen 0))).filter
        fun k ↦ decide (T.colType k = .mixed) :=
    List.filter_congr fun k _ ↦ by rw [colType_castCells]
  rw [seplist_def, seplist_def,
    ← filter_range_mixed_eq_of_le T (le_max_left (outer₁.rowLen 0) (outer₂.rowLen 0)),
    ← filter_range_mixed_eq_of_le (castCells h hle₁ hle₂ T) (le_max_right _ _), hfilt]
  exact List.map_congr_left fun k _ ↦ sep_castCells h hle₁ hle₂ T k

/-- `TwelveTable.castCells` preserves the `ceq` statistic. -/
@[simp] theorem ceq_castCells (T : TwelveTable inner₁ outer₁) :
    (castCells h hle₁ hle₂ T).ceq = T.ceq := by
  ext i; rw [ceq_apply, ceq_apply]
  refine congrArg Finset.card (congrArg (fun S : Finset (ℕ × ℕ) ↦ S.filter fun c ↦ c.1 = i) ?_)
  ext c; simp [mem_redundantCells, h]

/-- `TwelveTable.castCells` preserves the `ircont` statistic. -/
@[simp] theorem ircont_castCells (T : TwelveTable inner₁ outer₁) :
    (castCells h hle₁ hle₂ T).ircont = T.ircont := by
  ext k; rw [ircont_apply, ircont_apply]
  refine congrArg Finset.card (congrArg (fun S : Finset (ℕ × ℕ) ↦ S.filter fun p ↦ p.2 = k) ?_)
  ext p; simp [mem_colLetterPairs, h]

private lemma ell_eq_sum_range_of_le {inner outer : YoungDiagram}
    (T : TwelveTable inner outer) {N : ℕ} (hN : outer.rowLen 0 ≤ N) :
    T.ell = ∑ k ∈ Finset.range N, (k + 1) * T.sig k := by
  rw [ell_def]
  refine Finset.sum_subset (Finset.range_mono hN) fun k _ hk ↦ ?_
  rw [Finset.mem_range, not_lt] at hk
  rw [T.sig_empty (T.colType_eq_empty_of_rowLen_le hk), Nat.mul_zero]

/-- `TwelveTable.castCells` preserves the signature weight `ell`. -/
@[simp] theorem ell_castCells (T : TwelveTable inner₁ outer₁) :
    (castCells h hle₁ hle₂ T).ell = T.ell := by
  rw [ell_eq_sum_range_of_le (castCells h hle₁ hle₂ T) (le_max_right (outer₁.rowLen 0) _),
    ell_eq_sum_range_of_le T (le_max_left _ (outer₂.rowLen 0))]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [sig_def, colType_castCells]

/-- `TwelveTable.castCells` preserves descent columns. -/
@[simp] theorem isDescent_castCells (T : TwelveTable inner₁ outer₁) (k : ℕ) :
    (castCells h hle₁ hle₂ T).IsDescent k ↔ T.IsDescent k := by
  simp only [isDescent_def, ← h, castCells_apply]

/-- `TwelveTable.castCells` preserves benignity. -/
@[simp] theorem isBenign_castCells (T : TwelveTable inner₁ outer₁) :
    (castCells h hle₁ hle₂ T).IsBenign ↔ T.IsBenign := by
  simp only [isBenign_def, seplist_castCells]

/-- `TwelveTable.castCells` commutes with `TwelveTable.flip`. -/
theorem flip_castCells (T : TwelveTable inner₁ outer₁) :
    (castCells h hle₁ hle₂ T).flip = castCells h hle₁ hle₂ T.flip := by
  refine ext fun i j ↦ ?_
  rw [castCells_apply, flip_def, flip_def, ← h, colType_castCells, castCells_apply]
end TwelveTable

namespace BoundedSkewRPP
/-- Casting skew shapes commutes with `BoundedSkewRPP.toTwelveTable`. -/
theorem toTwelveTable_castCells (T : BoundedSkewRPP 2 inner₁ outer₁) :
    (castCells h hle₁ hle₂ T).toTwelveTable =
      TwelveTable.castCells h hle₁ hle₂ T.toTwelveTable := by
  refine TwelveTable.ext fun i j ↦ ?_
  rw [toTwelveTable_apply, TwelveTable.castCells_apply, castCells_apply, toTwelveTable_apply]
end BoundedSkewRPP

namespace BenignTable
/-- Equivalence of benign 12-tables between skew shapes having the same skew cell set
`outer.cells \ inner.cells`. -/
def castCells : BenignTable inner₁ outer₁ ≃ BenignTable inner₂ outer₂ where
  toFun P := ⟨TwelveTable.castCells h hle₁ hle₂ P.1,
    (TwelveTable.isBenign_castCells h hle₁ hle₂ P.1).mpr P.2⟩
  invFun P := ⟨(TwelveTable.castCells h hle₁ hle₂).symm P.1,
    (TwelveTable.isBenign_castCells h.symm hle₂ hle₁ P.1).mpr P.2⟩
  left_inv _ := ext fun _ _ ↦ rfl
  right_inv _ := ext fun _ _ ↦ rfl

@[simp, grind =] theorem castCells_apply (P : BenignTable inner₁ outer₁) (i j : ℕ) :
    (castCells h hle₁ hle₂ P).1 i j = P.1 i j := (rfl)
@[simp, grind =] theorem castCells_symm_apply (P : BenignTable inner₂ outer₂) (i j : ℕ) :
    ((castCells h hle₁ hle₂).symm P).1 i j = P.1 i j := (rfl)
theorem castCells_symm : (castCells h hle₁ hle₂).symm = castCells h.symm hle₂ hle₁ := (rfl)
theorem coe_castCells (P : BenignTable inner₁ outer₁) :
    (castCells h hle₁ hle₂ P).1 = TwelveTable.castCells h hle₁ hle₂ P.1 := by
  refine TwelveTable.ext fun i j ↦ ?_; rw [castCells_apply, TwelveTable.castCells_apply]
@[simp] theorem castCells_symm_castCells (P : BenignTable inner₁ outer₁) :
    castCells h.symm hle₂ hle₁ (castCells h hle₁ hle₂ P) = P := ext fun _ _ ↦ rfl

/-- `BenignTable.castCells` commutes with `BenignTable.flipBenign`. -/
theorem flipBenign_castCells (P : BenignTable inner₁ outer₁) :
    (castCells h hle₁ hle₂ P).flipBenign = castCells h hle₁ hle₂ P.flipBenign := by
  refine ext fun i j ↦ ?_
  rw [coe_flipBenign, coe_castCells, TwelveTable.flip_castCells,
    TwelveTable.castCells_apply, castCells_apply, coe_flipBenign]

/-- `BenignTable.castCells` commutes with `BenignTable.res`. -/
theorem res_castCells (P : BenignTable inner₁ outer₁) (k : ℕ) (hk : P.1.IsDescent k)
    (hk' : (castCells h hle₁ hle₂ P).1.IsDescent k :=
      coe_castCells h hle₁ hle₂ P ▸ (TwelveTable.isDescent_castCells h hle₁ hle₂ P.1 k).mpr hk) :
    BenignTable.res (castCells h hle₁ hle₂ P) k hk' =
      castCells h hle₁ hle₂ (BenignTable.res P k hk) := by
  refine ext fun i j ↦ ?_
  rw [castCells_apply, BenignTable.res_def, BenignTable.res_def, coe_castCells]
  simp only [← h, TwelveTable.colType_castCells, TwelveTable.sep_castCells,
    TwelveTable.castCells_apply]
end BenignTable

namespace BoundedSkewRPP
/-- Casting skew shapes commutes with `BoundedSkewRPP.toBenignTable`. -/
theorem toBenignTable_castCells (T : BoundedSkewRPP 2 inner₁ outer₁) :
    (castCells h hle₁ hle₂ T).toBenignTable =
      BenignTable.castCells h hle₁ hle₂ T.toBenignTable := by
  refine BenignTable.ext fun i j ↦ ?_
  rw [coe_toBenignTable, BenignTable.castCells_apply, coe_toBenignTable,
    toTwelveTable_apply, castCells_apply, toTwelveTable_apply]
end BoundedSkewRPP

section RelationCastCells
/-- Single-step descent resolution at column `k` commutes with `BenignTable.castCells`. -/
theorem ResStepAt.castCells {k : ℕ} {P Q : BenignTable inner₁ outer₁} (hPQ : ResStepAt k P Q) :
    ResStepAt k (BenignTable.castCells h hle₁ hle₂ P) (BenignTable.castCells h hle₁ hle₂ Q) := by
  obtain ⟨hk, rfl⟩ := hPQ
  have hk' : (BenignTable.castCells h hle₁ hle₂ P).1.IsDescent k := by
    rw [BenignTable.coe_castCells]; exact (TwelveTable.isDescent_castCells h hle₁ hle₂ P.1 k).mpr hk
  exact ⟨hk', (BenignTable.res_castCells h hle₁ hle₂ P k hk hk').symm⟩

/-- Single-step descent resolution at column `k` is invariant under `BenignTable.castCells`. -/
theorem ResStepAt.castCells_iff {k : ℕ} {P Q : BenignTable inner₁ outer₁} :
    ResStepAt k (BenignTable.castCells h hle₁ hle₂ P) (BenignTable.castCells h hle₁ hle₂ Q) ↔
      ResStepAt k P Q :=
  ⟨fun h' ↦ by
    have h'' := h'.castCells h.symm hle₂ hle₁
    rwa [BenignTable.castCells_symm_castCells, BenignTable.castCells_symm_castCells] at h'',
    fun h' ↦ h'.castCells h hle₁ hle₂⟩

/-- Single-step descent resolution commutes with `BenignTable.castCells`. -/
theorem ResStep.castCells {P Q : BenignTable inner₁ outer₁} (hPQ : ResStep P Q) :
    ResStep (BenignTable.castCells h hle₁ hle₂ P) (BenignTable.castCells h hle₁ hle₂ Q) := by
  obtain ⟨k, hk⟩ := hPQ; exact ⟨k, hk.castCells h hle₁ hle₂⟩

/-- Single-step descent resolution is invariant under `BenignTable.castCells`. -/
theorem ResStep.castCells_iff {P Q : BenignTable inner₁ outer₁} :
    ResStep (BenignTable.castCells h hle₁ hle₂ P) (BenignTable.castCells h hle₁ hle₂ Q) ↔
      ResStep P Q :=
  ⟨fun h' ↦ by
    have h'' := h'.castCells h.symm hle₂ hle₁
    rwa [BenignTable.castCells_symm_castCells, BenignTable.castCells_symm_castCells] at h'',
    fun h' ↦ h'.castCells h hle₁ hle₂⟩

/-- Multi-step descent resolution commutes with `BenignTable.castCells`. -/
theorem ResStar.castCells {P Q : BenignTable inner₁ outer₁} (hPQ : ResStar P Q) :
    ResStar (BenignTable.castCells h hle₁ hle₂ P) (BenignTable.castCells h hle₁ hle₂ Q) := by
  rw [resStar_def] at hPQ; induction hPQ with
  | refl => exact ResStar.refl _ | tail _ hs ih => exact ih.tail (hs.castCells _ _ _)

/-- Multi-step descent resolution is invariant under `BenignTable.castCells`. -/
theorem ResStar.castCells_iff {P Q : BenignTable inner₁ outer₁} :
    ResStar (BenignTable.castCells h hle₁ hle₂ P) (BenignTable.castCells h hle₁ hle₂ Q) ↔
      ResStar P Q :=
  ⟨fun h' ↦ by
    have h'' := h'.castCells h.symm hle₂ hle₁
    rwa [BenignTable.castCells_symm_castCells, BenignTable.castCells_symm_castCells] at h'',
    fun h' ↦ h'.castCells h hle₁ hle₂⟩
end RelationCastCells

namespace BenignTable
/-- `BenignTable.castCells` commutes with `BenignTable.norm`. -/
theorem norm_castCells (P : BenignTable inner₁ outer₁) :
    (castCells h hle₁ hle₂ P).norm = BoundedSkewRPP.castCells h hle₁ hle₂ P.norm := by
  refine norm_eq_of_resStar ?_
  rw [BoundedSkewRPP.toBenignTable_castCells]; exact (norm_spec P).castCells h hle₁ hle₂
end BenignTable

namespace BoundedSkewRPP
/-- `twelveBK` depends only on the skew cell set `outer.cells \ inner.cells`, commuting with
`BoundedSkewRPP.castCells`. -/
theorem twelveBK_castCells (T : BoundedSkewRPP 2 inner₁ outer₁) :
    (castCells h hle₁ hle₂ T).twelveBK = castCells h hle₁ hle₂ T.twelveBK := by
  rw [twelveBK_def, toBenignTable_castCells, BenignTable.flipBenign_castCells,
    BenignTable.norm_castCells, ← twelveBK_def]
end BoundedSkewRPP

end CastCellsShared2
end CastCells
end Papers.arxiv_1509_03803
