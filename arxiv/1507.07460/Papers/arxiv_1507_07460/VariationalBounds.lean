module

public import Papers.arxiv_1507_07460.SpectralBounds

/-!
# Variational and Diagonal-Similarity Characterizations of the Spectral Radius

Formalization of Section 3 (Theorem 3.5, Theorem 3.6, Theorem 3.7, and the nonzero-diagonal
remark following Theorem 3.7) of Lizhu Sun, Baodong Zheng, Yimin Wei, and Changjiang Bu,
*Characterizations of the spectral radius of nonnegative weakly irreducible tensors via digraph*
(`arXiv:1507.07460v1`, `CC0 1.0`, `main.tex`).

## Main declarations

- `Papers.arxiv_1507_07460.sInf_cycleGeomMeanSet_ratio_le_spectralRadius_le_sSup`:
  pointwise Collatz–Wielandt cycle geometric mean sandwich for the spectral radius of a nonnegative
  weakly irreducible order-`m` (`2 ≤ m`) real hypermatrix at any strictly positive vector
  `x ∈ posOrthant V`.
- `Papers.arxiv_1507_07460.min_max_cycleGeomMeanSet_ratio_eq_spectralRadius`:
  min-max and max-min cycle geometric mean characterizations of `A.spectralRadius` over
  `posOrthant V`, attained at `perronEigenvector hm A`.
- `Papers.arxiv_1507_07460.posDiagMatrices`,
  `Papers.arxiv_1507_07460.posDiagMatrices_def`,
  `Papers.arxiv_1507_07460.mem_posDiagMatrices`:
  the set of real `V × V` diagonal matrices with strictly positive diagonal entries.
- `Papers.arxiv_1507_07460.min_max_sortedSliceSum_diagSim_eq_spectralRadius`:
  min-max and max-min girth-truncated sorted slice-sum characterizations of `A.spectralRadius`
  over positive diagonal similarity matrices `X ∈ posDiagMatrices V`.

Unnamed examples at the end of this file verify non-vacuity and sharpness on a non-symmetric
order-`3` weakly irreducible tensor on `Fin 3` and on a connected non-regular `3`-uniform
hypergraph on `Fin 4` with strictly positive diagonal entries in its signless Laplacian tensor.

## Source correspondence

- `main.tex` (`arXiv:1507.07460v1`, `CC0 1.0`):
  - Section 3, Theorem 3.5 (`main.tex:243-249`):
    `Papers.arxiv_1507_07460.min_max_cycleGeomMeanSet_ratio_eq_spectralRadius`.
  - Section 3, Theorem 3.6 (`main.tex:271-277`):
    `Papers.arxiv_1507_07460.sInf_cycleGeomMeanSet_ratio_le_spectralRadius_le_sSup`.
  - Section 3, Theorem 3.7 (`main.tex:281-285`):
    `Papers.arxiv_1507_07460.posDiagMatrices`,
    `Papers.arxiv_1507_07460.min_max_sortedSliceSum_diagSim_eq_spectralRadius`.
  - Section 3, Remark following Theorem 3.7 (`main.tex:287`):
    both Theorems 3.5 and 3.7 hold without any zero-diagonal assumption.
-/

public section

namespace Papers.arxiv_1507_07460

section HypermatrixVariationalBounds

open Hypermatrix

private lemma eq_const_of_cycleGeomMeanSet_const {V : Type*} [Finite V] {D : Digraph V}
    {w : V → ℝ} {c : ℝ} (hc0 : 0 ≤ c) (hw : ∀ i : V, w i = c)
    (hne : (D.cycleGeomMeanSet w).Nonempty) :
    sInf (D.cycleGeomMeanSet w) = c ∧ sSup (D.cycleGeomMeanSet w) = c := by
  have hweq : w = fun _ ↦ c := funext hw
  have hmem : ∀ r ∈ D.cycleGeomMeanSet w, r = c := by
    intro r hr
    rw [Digraph.mem_cycleGeomMeanSet_iff] at hr
    obtain ⟨t, ht, γ, rfl⟩ := hr
    rw [hweq]
    exact D.cycleGeomMean_const ht γ hc0
  obtain ⟨r₀, hr₀⟩ := id hne
  have hr₀_eq : r₀ = c := hmem r₀ hr₀
  refine ⟨le_antisymm ?_ (le_csInf hne fun r hr ↦ (hmem r hr).ge),
    le_antisymm (csSup_le hne fun r hr ↦ (hmem r hr).le) ?_⟩
  · exact (csInf_le (D.bddBelow_cycleGeomMeanSet w) hr₀).trans_eq hr₀_eq
  · exact hr₀_eq.symm.trans_le (le_csSup (D.bddAbove_cycleGeomMeanSet w) hr₀)

private lemma diagSim_ne_zero {m : ℕ} {V : Type*} (hm : 1 ≤ m) {x : V → ℝ}
    (hx : ∀ i : V, x i ≠ 0) {A : Hypermatrix m V ℝ} (hA : A ≠ 0) : diagSim x A ≠ 0 := by
  intro hB0
  have hA_eq : A = diagSim (fun i ↦ (x i)⁻¹) (diagSim x A) := by
    rw [diagSim_diagSim (fun i ↦ inv_ne_zero (hx i)) hx]
    have h1 : (fun i ↦ (x i)⁻¹ * x i) = (1 : V → ℝ) := funext fun i ↦ inv_mul_cancel₀ (hx i)
    rw [h1, diagSim_one]
  apply hA
  ext ι
  rw [hA_eq, hB0, diagSim_apply_of_pos (by omega : 0 < m)]
  simp

section CycleRatioVariational

/-- **Pointwise Collatz–Wielandt cycle geometric mean sandwich**: for any entrywise nonnegative
weakly irreducible order-`m` (`2 ≤ m`) real hypermatrix `A` on `[Fintype V] [Nonempty V]` with
`Nontrivial V ∨ A ≠ 0` and any strictly positive vector `x ∈ posOrthant V`, the set of cycle
geometric means of the Collatz–Wielandt ratios `contract A x i / x i ^ (m - 1)` on `A.digraph`
is nonempty and sandwiches `A.spectralRadius`. -/
theorem sInf_cycleGeomMeanSet_ratio_le_spectralRadius_le_sSup {m : ℕ} {V : Type*}
    [Fintype V] [Nonempty V] (hm : 2 ≤ m) {A : Hypermatrix m V ℝ} (hA : A.IsNonneg)
    (hIrr : A.IsWeaklyIrreducible) (hne : Nontrivial V ∨ A ≠ 0) {x : V → ℝ}
    (hx : x ∈ posOrthant V) :
    let w : V → ℝ := fun i ↦ contract A x i / x i ^ (m - 1)
    (A.digraph.cycleGeomMeanSet w).Nonempty ∧
      sInf (A.digraph.cycleGeomMeanSet w) ≤ A.spectralRadius ∧
      A.spectralRadius ≤ sSup (A.digraph.cycleGeomMeanSet w) := by
  intro w
  have hm1 : 1 ≤ m := by omega
  have hx_pos : ∀ i : V, 0 < x i := mem_posOrthant.mp hx
  have hx_ne : ∀ i : V, x i ≠ 0 := fun i ↦ (hx_pos i).ne'
  let B : Hypermatrix m V ℝ := diagSim x A
  have hB_nonneg : B.IsNonneg := isNonneg_diagSim hA fun i ↦ (hx_pos i).le
  have hB_irr : B.IsWeaklyIrreducible := (isWeaklyIrreducible_diagSim_iff hm hx_pos hA).mpr hIrr
  have hB_ne : Nontrivial V ∨ B ≠ 0 :=
    hne.elim Or.inl fun hA0 ↦ Or.inr (diagSim_ne_zero hm1 hx_ne hA0)
  have hB_bounds :=
    sInf_cycleGeomMeanSet_sliceSum_le_spectralRadius_le_sSup hm hB_nonneg hB_irr hB_ne
  have hB_digraph : B.digraph = A.digraph := digraph_diagSim hx_ne A
  have hB_slice : B.sliceSum = w := funext fun i ↦ sliceSum_diagSim hm1 hx_ne A i
  have hB_ρ : B.spectralRadius = A.spectralRadius := spectralRadius_diagSim hm1 hx_ne A
  rw [hB_digraph, hB_slice, hB_ρ] at hB_bounds
  exact hB_bounds

/-- **Min-max and max-min cycle geometric mean characterizations of the spectral radius**: for any
entrywise nonnegative weakly irreducible order-`m` (`2 ≤ m`) real hypermatrix `A` on
`[Fintype V] [Nonempty V]` with `Nontrivial V ∨ A ≠ 0`, the minimum over `x ∈ posOrthant V` of the
maximum cycle geometric mean of `contract A x i / x i ^ (m - 1)` on `A.digraph` and the maximum
over `x ∈ posOrthant V` of the corresponding minimum cycle geometric mean both equal
`A.spectralRadius` (attained at `perronEigenvector hm A`). -/
theorem min_max_cycleGeomMeanSet_ratio_eq_spectralRadius {m : ℕ} {V : Type*}
    [Fintype V] [Nonempty V] (hm : 2 ≤ m) {A : Hypermatrix m V ℝ} (hA : A.IsNonneg)
    (hIrr : A.IsWeaklyIrreducible) (hne : Nontrivial V ∨ A ≠ 0) :
    let upperSet : Set ℝ :=
      (fun x : V → ℝ ↦
        sSup (A.digraph.cycleGeomMeanSet (fun i ↦ contract A x i / x i ^ (m - 1)))) ''
        posOrthant V
    let lowerSet : Set ℝ :=
      (fun x : V → ℝ ↦
        sInf (A.digraph.cycleGeomMeanSet (fun i ↦ contract A x i / x i ^ (m - 1)))) ''
        posOrthant V
    IsLeast upperSet A.spectralRadius ∧
      IsGreatest lowerSet A.spectralRadius ∧
      sInf upperSet = A.spectralRadius ∧
      A.spectralRadius = sSup lowerSet := by
  intro upperSet lowerSet
  let x₀ : V → ℝ := perronEigenvector hm A
  have hx₀ : x₀ ∈ posOrthant V := perronEigenvector_mem_posOrthant hm A
  have hx₀_pos : ∀ i : V, 0 < x₀ i := mem_posOrthant.mp hx₀
  have hx₀_eig := (isEigenvector_iff A A.spectralRadius x₀).mp
    (isEigenvector_perronEigenvector hm hA hIrr)
  let w₀ : V → ℝ := fun i ↦ contract A x₀ i / x₀ i ^ (m - 1)
  have hw₀_eq : ∀ i : V, w₀ i = A.spectralRadius := fun i ↦ by
    have hi := congrFun hx₀_eig.2 i
    simp only [Pi.smul_apply, smul_eq_mul, powVec_apply] at hi
    have hpow_ne : x₀ i ^ (m - 1) ≠ 0 := pow_ne_zero (m - 1) (hx₀_pos i).ne'
    dsimp only [w₀]
    rw [hi, mul_div_cancel_right₀ _ hpow_ne]
  have hne₀ : (A.digraph.cycleGeomMeanSet w₀).Nonempty :=
    (sInf_cycleGeomMeanSet_ratio_le_spectralRadius_le_sSup hm hA hIrr hne hx₀).1
  obtain ⟨hsInf₀, hsSup₀⟩ :=
    eq_const_of_cycleGeomMeanSet_const (spectralRadius_nonneg A) hw₀_eq hne₀
  have hLeast : IsLeast upperSet A.spectralRadius := by
    refine ⟨⟨x₀, hx₀, hsSup₀⟩, ?_⟩
    rintro r ⟨x, hx, rfl⟩
    exact (sInf_cycleGeomMeanSet_ratio_le_spectralRadius_le_sSup hm hA hIrr hne hx).2.2
  have hGreatest : IsGreatest lowerSet A.spectralRadius := by
    refine ⟨⟨x₀, hx₀, hsInf₀⟩, ?_⟩
    rintro r ⟨x, hx, rfl⟩
    exact (sInf_cycleGeomMeanSet_ratio_le_spectralRadius_le_sSup hm hA hIrr hne hx).2.1
  exact ⟨hLeast, hGreatest, hLeast.csInf_eq, hGreatest.csSup_eq.symm⟩

end CycleRatioVariational

section PosDiagMatrices

/-- The set of `V × V` real diagonal matrices with strictly positive diagonal entries. -/
@[expose] def posDiagMatrices (V : Type*) : Set (Matrix V V ℝ) :=
  { X | X.IsDiag ∧ ∀ i : V, 0 < X i i }

/-- Definitional unfolding of `Papers.arxiv_1507_07460.posDiagMatrices`. -/
theorem posDiagMatrices_def (V : Type*) :
    posDiagMatrices V = { X | X.IsDiag ∧ ∀ i : V, 0 < X i i } := rfl

/-- Membership characterization for `Papers.arxiv_1507_07460.posDiagMatrices`. -/
theorem mem_posDiagMatrices {V : Type*} {X : Matrix V V ℝ} :
    X ∈ posDiagMatrices V ↔ X.IsDiag ∧ ∀ i : V, 0 < X i i := Iff.rfl

end PosDiagMatrices

section GirthDiagSimVariational

/-- **Min-max and max-min girth-truncated diagonal-similarity characterizations of the spectral
radius**: for any entrywise nonnegative weakly irreducible order-`m` (`2 ≤ m`) real hypermatrix `A`
on `[Fintype V] [Nonempty V]` with finite extended digirth `A.digraph.egirth = g`, the minimum over
`X ∈ posDiagMatrices V` of the geometric mean of the `g` largest sorted slice sums of
`diagSim X.diag A` and the maximum over `X ∈ posDiagMatrices V` of the geometric mean of the `g`
smallest sorted slice sums of `diagSim X.diag A` both equal `A.spectralRadius` (attained at the
diagonal matrix of `perronEigenvector hm A`). -/
theorem min_max_sortedSliceSum_diagSim_eq_spectralRadius {m : ℕ} {V : Type*}
    [Fintype V] [Nonempty V] (hm : 2 ≤ m) {A : Hypermatrix m V ℝ} (hA : A.IsNonneg)
    (hIrr : A.IsWeaklyIrreducible) {g : ℕ} (hg : A.digraph.egirth = (g : ℕ∞)) :
    let upperSet : Set ℝ :=
      (fun X : Matrix V V ℝ ↦
        (∏ i : Fin g, sortedSliceSum (diagSim X.diag A) ⟨Fintype.card V - g + i.val, by
          have hle : g ≤ Fintype.card V := Nat.cast_le.mp
            (hg.symm.trans_le (Digraph.egirth_le_card_of_ne_top (hg ▸ ENat.natCast_ne_top g)))
          omega⟩) ^ ((1 : ℝ) / (g : ℝ))) '' posDiagMatrices V
    let lowerSet : Set ℝ :=
      (fun X : Matrix V V ℝ ↦
        (∏ i : Fin g, sortedSliceSum (diagSim X.diag A) ⟨i.val,
          lt_of_lt_of_le i.isLt (Nat.cast_le.mp
            (hg.symm.trans_le (Digraph.egirth_le_card_of_ne_top
              (hg ▸ ENat.natCast_ne_top g))))⟩) ^ ((1 : ℝ) / (g : ℝ))) ''
        posDiagMatrices V
    IsLeast upperSet A.spectralRadius ∧
      IsGreatest lowerSet A.spectralRadius ∧
      sInf upperSet = A.spectralRadius ∧
      A.spectralRadius = sSup lowerSet := by
  classical
  intro upperSet lowerSet
  have hm1 : 1 ≤ m := by omega
  have hg1 : 1 ≤ g := Nat.cast_le.mp ((Digraph.one_le_egirth A.digraph).trans_eq hg)
  have hg_ne : (g : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let x₀ : V → ℝ := perronEigenvector hm A
  have hx₀ : x₀ ∈ posOrthant V := perronEigenvector_mem_posOrthant hm A
  have hx₀_pos : ∀ i : V, 0 < x₀ i := mem_posOrthant.mp hx₀
  have hx₀_ne : ∀ i : V, x₀ i ≠ 0 := fun i ↦ (hx₀_pos i).ne'
  have hx₀_eig := (isEigenvector_iff A A.spectralRadius x₀).mp
    (isEigenvector_perronEigenvector hm hA hIrr)
  let X₀ : Matrix V V ℝ := Matrix.diagonal x₀
  have hX₀_mem : X₀ ∈ posDiagMatrices V := mem_posDiagMatrices.mpr ⟨Matrix.isDiag_diagonal x₀,
    fun i ↦ by dsimp only [X₀]; rw [Matrix.diagonal_apply_eq]; exact hx₀_pos i⟩
  have hX₀_diag : X₀.diag = x₀ := Matrix.diag_diagonal x₀
  have hslice₀ : ∀ i : V, (diagSim X₀.diag A).sliceSum i = A.spectralRadius := fun i ↦ by
    rw [hX₀_diag, sliceSum_diagSim hm1 hx₀_ne A i]
    have hi := congrFun hx₀_eig.2 i
    simp only [Pi.smul_apply, smul_eq_mul, powVec_apply] at hi
    rw [hi, mul_div_cancel_right₀ _ (pow_ne_zero (m - 1) (hx₀_ne i))]
  have hrpow_ρ : (∏ _i : Fin g, A.spectralRadius) ^ ((1 : ℝ) / (g : ℝ)) = A.spectralRadius := by
    rw [Finset.prod_const, Finset.card_fin, ← Real.rpow_natCast,
      ← Real.rpow_mul (spectralRadius_nonneg A), mul_one_div_cancel hg_ne, Real.rpow_one]
  have hval_hi :
      (∏ i : Fin g, sortedSliceSum (diagSim X₀.diag A) ⟨Fintype.card V - g + i.val, by
        have hle : g ≤ Fintype.card V := Nat.cast_le.mp
          (hg.symm.trans_le (Digraph.egirth_le_card_of_ne_top (hg ▸ ENat.natCast_ne_top g)))
        omega⟩) ^ ((1 : ℝ) / (g : ℝ)) = A.spectralRadius := by
    have hprod :
        (∏ i : Fin g, sortedSliceSum (diagSim X₀.diag A) ⟨Fintype.card V - g + i.val, by
          have hle : g ≤ Fintype.card V := Nat.cast_le.mp
            (hg.symm.trans_le (Digraph.egirth_le_card_of_ne_top (hg ▸ ENat.natCast_ne_top g)))
          omega⟩) = ∏ _i : Fin g, A.spectralRadius :=
      Finset.prod_congr rfl fun i _ ↦ sortedSliceSum_apply_of_forall_eq hslice₀ _
    rw [hprod, hrpow_ρ]
  have hval_lo :
      (∏ i : Fin g, sortedSliceSum (diagSim X₀.diag A) ⟨i.val,
        lt_of_lt_of_le i.isLt (Nat.cast_le.mp
          (hg.symm.trans_le (Digraph.egirth_le_card_of_ne_top
            (hg ▸ ENat.natCast_ne_top g))))⟩) ^ ((1 : ℝ) / (g : ℝ)) = A.spectralRadius := by
    have hprod :
        (∏ i : Fin g, sortedSliceSum (diagSim X₀.diag A) ⟨i.val,
          lt_of_lt_of_le i.isLt (Nat.cast_le.mp
            (hg.symm.trans_le (Digraph.egirth_le_card_of_ne_top
              (hg ▸ ENat.natCast_ne_top g))))⟩) = ∏ _i : Fin g, A.spectralRadius :=
      Finset.prod_congr rfl fun i _ ↦ sortedSliceSum_apply_of_forall_eq hslice₀ _
    rw [hprod, hrpow_ρ]
  have hbounds : ∀ X ∈ posDiagMatrices V,
      (∏ i : Fin g, sortedSliceSum (diagSim X.diag A) ⟨i.val,
        lt_of_lt_of_le i.isLt (Nat.cast_le.mp
          (hg.symm.trans_le (Digraph.egirth_le_card_of_ne_top
            (hg ▸ ENat.natCast_ne_top g))))⟩) ^ ((1 : ℝ) / (g : ℝ)) ≤ A.spectralRadius ∧
      A.spectralRadius ≤
        (∏ i : Fin g, sortedSliceSum (diagSim X.diag A) ⟨Fintype.card V - g + i.val, by
          have hle : g ≤ Fintype.card V := Nat.cast_le.mp
            (hg.symm.trans_le (Digraph.egirth_le_card_of_ne_top (hg ▸ ENat.natCast_ne_top g)))
          omega⟩) ^ ((1 : ℝ) / (g : ℝ)) := by
    intro X hX
    have hXpos : ∀ i : V, 0 < X.diag i := fun i ↦ by
      simpa only [Matrix.diag_apply] using (mem_posDiagMatrices.mp hX).2 i
    have hXne : ∀ i : V, X.diag i ≠ 0 := fun i ↦ (hXpos i).ne'
    have hB_nonneg : (diagSim X.diag A).IsNonneg :=
      isNonneg_diagSim hA fun i ↦ (hXpos i).le
    have hB_irr : (diagSim X.diag A).IsWeaklyIrreducible :=
      (isWeaklyIrreducible_diagSim_iff hm hXpos hA).mpr hIrr
    have hB_eg : (diagSim X.diag A).digraph.egirth = (g : ℕ∞) := by
      rw [digraph_diagSim hXne A, hg]
    have hB_ρ : (diagSim X.diag A).spectralRadius = A.spectralRadius :=
      spectralRadius_diagSim hm1 hXne A
    have hpg := prod_prefix_sortedSliceSum_le_spectralRadius_le_prod_suffix
      hm hB_nonneg hB_irr hB_eg
    rw [hB_ρ] at hpg
    exact hpg
  have hLeast : IsLeast upperSet A.spectralRadius :=
    ⟨⟨X₀, hX₀_mem, hval_hi⟩, by rintro r ⟨X, hX, rfl⟩; exact (hbounds X hX).2⟩
  have hGreatest : IsGreatest lowerSet A.spectralRadius :=
    ⟨⟨X₀, hX₀_mem, hval_lo⟩, by rintro r ⟨X, hX, rfl⟩; exact (hbounds X hX).1⟩
  exact ⟨hLeast, hGreatest, hLeast.csInf_eq, hGreatest.csSup_eq.symm⟩

end GirthDiagSimVariational

section FinThreeAsymExample

private def asymCyclicFinThree : Hypermatrix 3 (Fin 3) ℝ :=
  fun m ↦ if m 1 = m 0 + 1 ∧ m 2 = m 0 + 1 then (![(1 : ℝ), 4, 16]) (m 0) else 0

private lemma asymCyclicFinThree_apply (m : Fin 3 → Fin 3) :
    asymCyclicFinThree m =
      if m 1 = m 0 + 1 ∧ m 2 = m 0 + 1 then (![(1 : ℝ), 4, 16]) (m 0) else 0 := rfl

private lemma contract_asymCyclicFinThree (x : Fin 3 → ℝ) (i : Fin 3) :
    contract asymCyclicFinThree x i = (![(1 : ℝ), 4, 16] i) * x (i + 1) ^ 2 := by
  rw [contract_apply_succ, Finset.sum_eq_single ![i + 1, i + 1]]
  · simp [asymCyclicFinThree_apply, Fin.prod_univ_two, sq]
  · intro m _ hm
    have hnot : ¬ (m 0 = i + 1 ∧ m 1 = i + 1) := fun ⟨h0, h1⟩ ↦ hm (funext fun t ↦ by
      fin_cases t <;> simp [h0, h1])
    change (if m 0 = i + 1 ∧ m 1 = i + 1 then (![(1 : ℝ), 4, 16] i) else 0) * _ = 0
    simp [hnot]
  · intro hi
    exact absurd (Finset.mem_univ _) hi

example :
    let X₀ : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1, 2, 2]
    let x₁ : Fin 3 → ℝ := ![1, 1, 2]
    asymCyclicFinThree.IsNonneg ∧
      ¬ asymCyclicFinThree.IsSymmetric ∧
      asymCyclicFinThree.IsWeaklyIrreducible ∧
      asymCyclicFinThree.digraph.egirth = 3 ∧
      asymCyclicFinThree.sliceSum 0 = 1 ∧
      asymCyclicFinThree.sliceSum 1 = 4 ∧
      asymCyclicFinThree.sliceSum 2 = 16 ∧
      asymCyclicFinThree.IsEigenvector 4 ![1, 2, 2] ∧
      asymCyclicFinThree.spectralRadius = 4 ∧
      X₀ ∈ posDiagMatrices (Fin 3) ∧
      (∀ i : Fin 3, (diagSim X₀.diag asymCyclicFinThree).sliceSum i = 4) ∧
      x₁ ∈ posOrthant (Fin 3) ∧
      contract asymCyclicFinThree x₁ 0 / x₁ 0 ^ 2 = 1 ∧
      contract asymCyclicFinThree x₁ 1 / x₁ 1 ^ 2 = 16 ∧
      contract asymCyclicFinThree x₁ 2 / x₁ 2 ^ 2 = 4 := by
  intro X₀ x₁
  have hNonneg : asymCyclicFinThree.IsNonneg := fun m ↦ by
    rw [asymCyclicFinThree_apply]
    split_ifs
    · generalize m 0 = k; fin_cases k <;> norm_num
    · exact le_rfl
  have hNotSym : ¬ asymCyclicFinThree.IsSymmetric := by
    intro hsym
    have h01 := hsym (Equiv.swap 0 1) ![0, 1, 1]
    norm_num [asymCyclicFinThree_apply] at h01
  have hdig : asymCyclicFinThree.digraph = cyclicFinThree.digraph := by
    ext u v
    simp only [digraph_adj, asymCyclicFinThree_apply, cyclicFinThree_apply]
    constructor
    · rintro ⟨m, hm, h0, k, hk, hmk⟩
      have hne0 : m 1 = m 0 + 1 ∧ m 2 = m 0 + 1 := by
        by_contra hnot
        simp [hnot] at hm
      exact ⟨m, by simp [hne0], h0, k, hk, hmk⟩
    · rintro ⟨m, hm, h0, k, hk, hmk⟩
      have hne0 : m 1 = m 0 + 1 ∧ m 2 = m 0 + 1 := by
        by_contra hnot
        simp [hnot] at hm
      refine ⟨m, ?_, h0, k, hk, hmk⟩
      rw [ite_eq_left hne0]
      have hpos : (0 : ℝ) < (![(1 : ℝ), 4, 16]) (m 0) := by
        generalize m 0 = k; fin_cases k <;> norm_num
      exact hpos.ne'
  have hIrr : asymCyclicFinThree.IsWeaklyIrreducible := by
    rw [← isStronglyConnected_digraph_iff_isWeaklyIrreducible (by decide) hNonneg, hdig,
      isStronglyConnected_digraph_iff_isWeaklyIrreducible (by decide) isNonneg_cyclicFinThree]
    exact isWeaklyIrreducible_cyclicFinThree
  have heg : asymCyclicFinThree.digraph.egirth = 3 := by
    rw [hdig]
    exact egirth_digraph_cyclicFinThree.2
  have hs0 : asymCyclicFinThree.sliceSum 0 = 1 := by
    rw [sliceSum_apply, contract_asymCyclicFinThree]; norm_num
  have hs1 : asymCyclicFinThree.sliceSum 1 = 4 := by
    rw [sliceSum_apply, contract_asymCyclicFinThree]; norm_num
  have hs2 : asymCyclicFinThree.sliceSum 2 = 16 := by
    rw [sliceSum_apply, contract_asymCyclicFinThree]; norm_num
  have hx₀_pos : ![(1 : ℝ), 2, 2] ∈ posOrthant (Fin 3) :=
    mem_posOrthant.mpr fun i ↦ by fin_cases i <;> norm_num
  have heig : asymCyclicFinThree.IsEigenvector 4 ![1, 2, 2] := by
    refine (isEigenvector_iff _ _ _).mpr ⟨fun h0 ↦ by simpa using congrFun h0 0, funext fun i ↦ ?_⟩
    rw [contract_asymCyclicFinThree]
    simp only [Nat.reduceSub, Pi.smul_apply, smul_eq_mul, powVec_apply]
    fin_cases i <;> norm_num
  have hρ : asymCyclicFinThree.spectralRadius = 4 :=
    (eq_spectralRadius_of_isNonneg_of_isEigenvector_of_mem_posOrthant (by decide) hNonneg
      hx₀_pos heig).symm
  have hX₀ : X₀ ∈ posDiagMatrices (Fin 3) := mem_posDiagMatrices.mpr
    ⟨Matrix.isDiag_diagonal _, fun i ↦ by
      dsimp only [X₀]
      rw [Matrix.diagonal_apply_eq]
      exact mem_posOrthant.mp hx₀_pos i⟩
  have hX₀_slice : ∀ i : Fin 3, (diagSim X₀.diag asymCyclicFinThree).sliceSum i = 4 := fun i ↦ by
    have hdiag : X₀.diag = ![(1 : ℝ), 2, 2] := Matrix.diag_diagonal _
    have hne : ∀ j : Fin 3, ![(1 : ℝ), 2, 2] j ≠ 0 := fun j ↦ (mem_posOrthant.mp hx₀_pos j).ne'
    rw [hdiag, sliceSum_diagSim (by decide) hne, contract_asymCyclicFinThree]
    fin_cases i <;> norm_num
  have hx₁_pos : x₁ ∈ posOrthant (Fin 3) :=
    mem_posOrthant.mpr fun i ↦ by fin_cases i <;> norm_num [x₁]
  have hr0 : contract asymCyclicFinThree x₁ 0 / x₁ 0 ^ 2 = 1 := by
    rw [contract_asymCyclicFinThree]; norm_num [x₁]
  have hr1 : contract asymCyclicFinThree x₁ 1 / x₁ 1 ^ 2 = 16 := by
    rw [contract_asymCyclicFinThree]; norm_num [x₁]
  have hr2 : contract asymCyclicFinThree x₁ 2 / x₁ 2 ^ 2 = 4 := by
    rw [contract_asymCyclicFinThree]; norm_num [x₁]
  exact ⟨hNonneg, hNotSym, hIrr, heg, hs0, hs1, hs2, heig, hρ, hX₀, hX₀_slice,
    hx₁_pos, hr0, hr1, hr2⟩

end FinThreeAsymExample

end HypermatrixVariationalBounds

section HypergraphNonregularExample

open Hypergraph

private lemma degree_le_two_of_isUniform_three_of_degree_zero_eq_one {H : Hypergraph (Fin 4)}
    (hU : H.IsUniform 3) (hd0 : H.degree 0 = 1) (v : Fin 4) : H.degree v ≤ 2 := by
  classical
  have hsub : H.edgeFinset ⊆ insert (Finset.univ.erase (0 : Fin 4)) (H.incEdgeFinset 0) := by
    intro s hs
    rw [Finset.mem_insert]
    by_cases h0s : (0 : Fin 4) ∈ s
    · exact Or.inr (mem_incEdgeFinset.mpr ⟨mem_edgeFinset.mp hs, h0s⟩)
    · refine Or.inl (Finset.eq_of_subset_of_card_le
        (Finset.subset_erase.mpr ⟨Finset.subset_univ s, h0s⟩) ?_)
      have hcs : s.card = 3 := hU.card_eq_of_mem_edgeFinset hs
      have hce : (Finset.univ.erase (0 : Fin 4)).card = 3 := by decide
      omega
  have hcardE : H.edgeFinset.card ≤ 2 := by
    calc H.edgeFinset.card ≤ (insert (Finset.univ.erase (0 : Fin 4)) (H.incEdgeFinset 0)).card :=
          Finset.card_le_card hsub
      _ ≤ (H.incEdgeFinset 0).card + 1 := Finset.card_insert_le _ _
      _ = H.degree 0 + 1 := by rw [H.card_incEdgeFinset 0]
      _ = 2 := by omega
  calc H.degree v = (H.incEdgeFinset v).card := (H.card_incEdgeFinset v).symm
    _ ≤ H.edgeFinset.card :=
        Finset.card_le_card fun s hs ↦ mem_edgeFinset.mpr (mem_incEdgeFinset.mp hs).1
    _ ≤ 2 := hcardE

private lemma cycleGeomMean_bounds_of_bounds {V : Type*} {D : Digraph V} {w : V → ℝ}
    {a b ρ : ℝ} (ha : 0 ≤ a) (hw : ∀ v : V, a ≤ w v ∧ w v ≤ b)
    (hb : (D.cycleGeomMeanSet w).Nonempty ∧
      sInf (D.cycleGeomMeanSet w) ≤ ρ ∧ ρ ≤ sSup (D.cycleGeomMeanSet w)) :
    a ≤ ρ ∧ ρ ≤ b := by
  have hle : ∀ r ∈ D.cycleGeomMeanSet w, a ≤ r ∧ r ≤ b := by
    intro r hr
    rw [Digraph.mem_cycleGeomMeanSet_iff] at hr
    obtain ⟨t, ht, γ, rfl⟩ := hr
    have hprod_lo : a ^ t ≤ ∏ i : Fin t, w (γ.vertex i) := by
      calc a ^ t = ∏ _i : Fin t, a := by rw [Finset.prod_const, Finset.card_fin]
        _ ≤ ∏ i : Fin t, w (γ.vertex i) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ ha) fun i _ ↦ (hw (γ.vertex i)).1
    have hprod_hi : ∏ i : Fin t, w (γ.vertex i) ≤ b ^ t := by
      calc ∏ i : Fin t, w (γ.vertex i) ≤ ∏ _i : Fin t, b :=
          Finset.prod_le_prod₀
            (fun i _ ↦ ha.trans (hw (γ.vertex i)).1) fun i _ ↦ (hw (γ.vertex i)).2
        _ = b ^ t := by rw [Finset.prod_const, Finset.card_fin]
    have htpos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
    have hexp : 0 ≤ (1 : ℝ) / (t : ℝ) := by positivity
    have hba : 0 ≤ b := ha.trans ((hw (γ.vertex ⟨0, ht⟩)).1.trans (hw (γ.vertex ⟨0, ht⟩)).2)
    rw [Digraph.cycleGeomMean_apply]
    refine ⟨?_, ?_⟩
    · have h1 := Real.rpow_le_rpow (pow_nonneg ha t) hprod_lo hexp
      rwa [← Real.rpow_natCast a t, ← Real.rpow_mul ha, mul_one_div_cancel htpos.ne',
        Real.rpow_one] at h1
    · have h2 := Real.rpow_le_rpow
        (Finset.prod_nonneg fun i _ ↦ ha.trans (hw (γ.vertex i)).1) hprod_hi hexp
      rwa [← Real.rpow_natCast b t, ← Real.rpow_mul hba, mul_one_div_cancel htpos.ne',
        Real.rpow_one] at h2
  exact ⟨(le_csInf hb.1 fun r hr ↦ (hle r hr).1).trans hb.2.1,
    hb.2.2.trans (csSup_le hb.1 fun r hr ↦ (hle r hr).2)⟩

example :
    ∃ H : Hypergraph (Fin 4),
      V(H) = Set.univ ∧
      H.IsUniform 3 ∧
      H.IsConnected ∧
      ¬ H.IsRegular ∧
      (H.adjTensor 3).IsWeaklyIrreducible ∧
      (H.signlessLapTensor 3).IsWeaklyIrreducible ∧
      H.degree 0 = 1 ∧
      H.degree 1 = 2 ∧
      (H.adjTensor 3).digraph.egirth = 2 ∧
      (H.signlessLapTensor 3).digraph.egirth = 1 ∧
      0 < (H.signlessLapTensor 3) (fun _ ↦ 0) ∧
      0 < (H.signlessLapTensor 3) (fun _ ↦ 1) ∧
      1 ≤ H.spectralRadius 3 ∧
      H.spectralRadius 3 ≤ 2 ∧
      2 ≤ H.signlessLapSpectralRadius 3 ∧
      H.signlessLapSpectralRadius 3 ≤ 4 := by
  obtain ⟨H, hV, hU, hConn, hAdjIrr, hQIrr, -, -, -, hegAdj, hegQ, hsAdj0, hsAdj1, -, -, -, -⟩ :=
    exists_fin_four_threeUniform_spectralDigraph_witness
  have hd0 : H.degree 0 = 1 := by
    have h0 := H.sliceSum_adjTensor (by decide : 1 ≤ 3) hU 0
    rw [hsAdj0] at h0
    exact_mod_cast h0.symm
  have hd1 : H.degree 1 = 2 := by
    have h1 := H.sliceSum_adjTensor (by decide : 1 ≤ 3) hU 1
    rw [hsAdj1] at h1
    exact_mod_cast h1.symm
  have hNotReg : ¬ H.IsRegular := by
    intro hreg
    have heq := (H.isRegular_iff_forall_degree_eq hV).mp hreg 0 1
    omega
  have hdiag0 : 0 < (H.signlessLapTensor 3) (fun _ ↦ 0) := by
    rw [signlessLapTensor_apply, H.degTensor_apply_of_pos (by decide : 0 < 3),
      ite_eq_left (fun _ ↦ rfl)]
    exact add_pos_of_pos_of_nonneg (by rw [hd0]; norm_num) (H.isNonneg_adjTensor 3 _)
  have hdiag1 : 0 < (H.signlessLapTensor 3) (fun _ ↦ 1) := by
    rw [signlessLapTensor_apply, H.degTensor_apply_of_pos (by decide : 0 < 3),
      ite_eq_left (fun _ ↦ rfl)]
    exact add_pos_of_pos_of_nonneg (by rw [hd1]; norm_num) (H.isNonneg_adjTensor 3 _)
  have hdeg_bounds : ∀ v : Fin 4, (1 : ℝ) ≤ (H.degree v : ℝ) ∧ (H.degree v : ℝ) ≤ 2 := fun v ↦
    ⟨by exact_mod_cast H.degree_pos_of_isConnected hV hConn v,
      by exact_mod_cast degree_le_two_of_isUniform_three_of_degree_zero_eq_one hU hd0 v⟩
  obtain ⟨hbAdj, hbQ⟩ :=
    degree_cycleGeomMean_bounds_spectralRadius (by decide : 2 ≤ 3) hV hU hConn
  obtain ⟨hAdjLo, hAdjHi⟩ :=
    cycleGeomMean_bounds_of_bounds (a := 1) (b := 2) zero_le_one hdeg_bounds hbAdj
  obtain ⟨hQLo, hQHi⟩ := cycleGeomMean_bounds_of_bounds (a := 2) (b := 4) (by norm_num)
    (fun v ↦ ⟨by linarith [(hdeg_bounds v).1], by linarith [(hdeg_bounds v).2]⟩) hbQ
  exact ⟨H, hV, hU, hConn, hNotReg, hAdjIrr, hQIrr, hd0, hd1, hegAdj, hegQ, hdiag0, hdiag1,
    hAdjLo, hAdjHi, hQLo, hQHi⟩

end HypergraphNonregularExample

end Papers.arxiv_1507_07460
