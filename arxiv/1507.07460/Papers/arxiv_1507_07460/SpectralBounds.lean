module

public import Mathlib.Data.Fin.Tuple.Sort
public import Papers.arxiv_1507_07460.Preliminary

/-!
# Digraph Cycle Geometric Mean and Girth-Truncated Bounds on the Spectral Radius

Formalization of Section 3 (Theorem 3.1, the constant-`K_i` remark following Theorem 3.1,
Theorem 3.2, Theorem 3.3, the girth `2`/`1` remarks, and Corollary 3.4) of Lizhu Sun, Baodong
Zheng, Yimin Wei, and Changjiang Bu, *Characterizations of the spectral radius of nonnegative
weakly irreducible tensors via digraph* (`arXiv:1507.07460v1`, `CC0 1.0`, `main.tex`).

## Main declarations

- `Papers.arxiv_1507_07460.sInf_cycleGeomMeanSet_sliceSum_le_spectralRadius_le_sSup`:
  cycle geometric mean sandwich for the spectral radius of a nonnegative weakly irreducible
  order-`m` (`2 ≤ m`) real hypermatrix in terms of slice sums on `A.digraph`.
- `Papers.arxiv_1507_07460.sInf_eq_spectralRadius_eq_sSup_of_forall_sliceSum_eq`:
  equality collapse of the cycle geometric mean sandwich when all slice sums equal a constant `c`.
- `Papers.arxiv_1507_07460.sortedSliceSum`,
  `Papers.arxiv_1507_07460.sortedSliceSum_def`,
  `Papers.arxiv_1507_07460.monotone_sortedSliceSum`,
  `Papers.arxiv_1507_07460.sortedSliceSum_nonneg`,
  `Papers.arxiv_1507_07460.sortedSliceSum_apply_of_forall_eq`,
  `Papers.arxiv_1507_07460.sortedSliceSum_fin_eq`:
  nondecreasing rearrangement of the slice sums `A.sliceSum` on `Fin (Fintype.card V)`.
- `Papers.arxiv_1507_07460.prod_prefix_sortedSliceSum_le_spectralRadius_le_prod_suffix`,
  `Papers.arxiv_1507_07460.prod_prefix_sliceSum_le_spectralRadius_le_prod_suffix`:
  girth-truncated prefix and suffix geometric mean bounds for `A.spectralRadius`.
- `Papers.arxiv_1507_07460.degree_cycleGeomMean_bounds_spectralRadius`:
  cycle geometric mean bounds for `H.spectralRadius k` and `H.signlessLapSpectralRadius k` of a
  connected `k`-uniform (`2 ≤ k`) hypergraph on a nontrivial finite vertex type.
- `Papers.arxiv_1507_07460.egirth_digraph_adj_and_signlessLap`,
  `Papers.arxiv_1507_07460.sortedDegree`,
  `Papers.arxiv_1507_07460.sortedDegree_def`,
  `Papers.arxiv_1507_07460.monotone_sortedDegree`,
  `Papers.arxiv_1507_07460.sortedDegree_apply_of_forall_eq`,
  `Papers.arxiv_1507_07460.cast_sortedDegree_eq_sortedSliceSum_adjTensor`,
  `Papers.arxiv_1507_07460.two_mul_cast_sortedDegree_eq_sortedSliceSum_signlessLapTensor`,
  `Papers.arxiv_1507_07460.sortedDegree_girth_bounds_spectralRadius`:
  exact digirths `2` and `1` for `H.adjTensor k` and `H.signlessLapTensor k`, sorted degree API,
  and the resulting girth-`2` / girth-`1` sorted-degree spectral radius bounds.
- `Papers.arxiv_1507_07460.regular_adj_and_signlessLap_spectralRadius_eq`:
  exact adjacency and signless Laplacian spectral radii `d` and `2 * d` of a connected
  `d`-regular `k`-uniform (`2 ≤ k`) hypergraph.

## Source correspondence

- `main.tex` (`arXiv:1507.07460v1`, `CC0 1.0`):
  - Section 3, Theorem 3.1 (`main.tex:145-150`):
    `Papers.arxiv_1507_07460.sInf_cycleGeomMeanSet_sliceSum_le_spectralRadius_le_sSup`.
  - Section 3, Remark following Theorem 3.1 (`main.tex:184`):
    `Papers.arxiv_1507_07460.sInf_eq_spectralRadius_eq_sSup_of_forall_sliceSum_eq`.
  - Section 3, Theorem 3.2 (`main.tex:189-198`):
    `Papers.arxiv_1507_07460.degree_cycleGeomMean_bounds_spectralRadius`.
  - Section 3, Theorem 3.3 (`main.tex:205-210`):
    `Papers.arxiv_1507_07460.prod_prefix_sortedSliceSum_le_spectralRadius_le_prod_suffix`,
    `Papers.arxiv_1507_07460.prod_prefix_sliceSum_le_spectralRadius_le_prod_suffix`.
  - Section 3, girth `2`/`1` remarks (`main.tex:228-231`):
    `Papers.arxiv_1507_07460.egirth_digraph_adj_and_signlessLap`,
    `Papers.arxiv_1507_07460.sortedDegree_girth_bounds_spectralRadius`.
  - Section 3, Corollary 3.4 (`main.tex:234-236`):
    `Papers.arxiv_1507_07460.regular_adj_and_signlessLap_spectralRadius_eq`.
-/

public section

namespace Papers.arxiv_1507_07460

section HypermatrixSpectralBounds

open Hypermatrix

private lemma prod_finSuccMod_eq {k : ℕ} {α : Type*} [CommMonoid α] (f : Fin k → α) :
    ∏ j : Fin k, f ⟨(j.val + 1) % k, Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)⟩ =
      ∏ j : Fin k, f j := by
  refine Finset.prod_bij (fun j _ ↦ ⟨(j.val + 1) % k, Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)⟩)
    (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ (fun _ _ ↦ rfl)
  · intro i _ j _ hij
    have hval : (i.val + 1) % k = (j.val + 1) % k := congrArg Fin.val hij
    have hi := i.isLt
    have hj := j.isLt
    ext
    by_cases hil : i.val + 1 < k <;> by_cases hjl : j.val + 1 < k
    · rw [Nat.mod_eq_of_lt hil, Nat.mod_eq_of_lt hjl] at hval; omega
    · rw [Nat.mod_eq_of_lt hil, show j.val + 1 = k by omega, Nat.mod_self] at hval; omega
    · rw [show i.val + 1 = k by omega, Nat.mod_self, Nat.mod_eq_of_lt hjl] at hval; omega
    · omega
  · intro a _
    refine ⟨⟨(a.val + (k - 1)) % k, Nat.mod_lt _ (Nat.zero_lt_of_lt a.isLt)⟩,
      Finset.mem_univ _, ?_⟩
    ext
    change ((a.val + (k - 1)) % k + 1) % k = a.val
    have ha := a.isLt
    rw [Nat.mod_add_mod, show a.val + (k - 1) + 1 = a.val + k by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt ha]

private lemma rpow_one_div_of_pow_le {a b : ℝ} {k : ℕ} (ha : 0 ≤ a) (hk : 1 ≤ k)
    (h : a ^ k ≤ b) : a ≤ b ^ ((1 : ℝ) / (k : ℝ)) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hr := Real.rpow_le_rpow (pow_nonneg ha k) h (by positivity : 0 ≤ (1 : ℝ) / (k : ℝ))
  rwa [← Real.rpow_natCast a k, ← Real.rpow_mul ha, mul_one_div_cancel hkpos.ne',
    Real.rpow_one] at hr

private lemma pow_rpow_one_div_le {a b : ℝ} {k : ℕ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hk : 1 ≤ k)
    (h : a ≤ b ^ k) : a ^ ((1 : ℝ) / (k : ℝ)) ≤ b := by
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hr := Real.rpow_le_rpow ha h (by positivity : 0 ≤ (1 : ℝ) / (k : ℝ))
  rwa [← Real.rpow_natCast b k, ← Real.rpow_mul hb, mul_one_div_cancel hkpos.ne',
    Real.rpow_one] at hr

private lemma eq_const_of_cycleGeomMeanSet_const {V : Type*} [Finite V] {D : Digraph V}
    {w : V → ℝ} {c : ℝ} (hc0 : 0 ≤ c) (hw : ∀ i : V, w i = c)
    (hne : (D.cycleGeomMeanSet w).Nonempty) :
    sInf (D.cycleGeomMeanSet w) = c ∧ sSup (D.cycleGeomMeanSet w) = c := by
  have hweq : w = fun _ ↦ c := funext hw
  have hmem : ∀ r ∈ D.cycleGeomMeanSet w, r = c := by
    rintro r ⟨t, ht, γ, rfl⟩
    rw [hweq]
    exact D.cycleGeomMean_const ht γ hc0
  obtain ⟨r₀, hr₀⟩ := id hne
  have hr₀_eq : r₀ = c := hmem r₀ hr₀
  refine ⟨le_antisymm ?_ (le_csInf hne fun r hr ↦ (hmem r hr).ge),
    le_antisymm (csSup_le hne fun r hr ↦ (hmem r hr).le) ?_⟩
  · exact (csInf_le (D.bddBelow_cycleGeomMeanSet w) hr₀).trans_eq hr₀_eq
  · exact hr₀_eq.symm.trans_le (le_csSup (D.bddAbove_cycleGeomMeanSet w) hr₀)

section CycleGeomMeanBounds

/-- **Cycle geometric mean bounds on the spectral radius**: for any entrywise nonnegative weakly
irreducible order-`m` (`2 ≤ m`) real hypermatrix `A` on a finite nonempty index type `V` with
`Nontrivial V ∨ A ≠ 0`, the set of cycle geometric means of `A.sliceSum` on `A.digraph` is
nonempty and sandwiches `A.spectralRadius`. -/
theorem sInf_cycleGeomMeanSet_sliceSum_le_spectralRadius_le_sSup {m : ℕ} {V : Type*}
    [Fintype V] [Nonempty V] (hm : 2 ≤ m) {A : Hypermatrix m V ℝ} (hA : A.IsNonneg)
    (hIrr : A.IsWeaklyIrreducible) (hne : Nontrivial V ∨ A ≠ 0) :
    (A.digraph.cycleGeomMeanSet A.sliceSum).Nonempty ∧
      sInf (A.digraph.cycleGeomMeanSet A.sliceSum) ≤ A.spectralRadius ∧
      A.spectralRadius ≤ sSup (A.digraph.cycleGeomMeanSet A.sliceSum) := by
  have hm1 : 1 ≤ m := by omega
  have hOut := forall_outNeighborSet_digraph_nonempty_of_isWeaklyIrreducible hm hA hIrr hne
  let x : V → ℝ := perronEigenvector hm A
  have hx_pos : ∀ v : V, 0 < x v := mem_posOrthant.mp (perronEigenvector_mem_posOrthant hm A)
  have hx_nn : ∀ v : V, 0 ≤ x v := fun v ↦ (hx_pos v).le
  have hx_eig := (isEigenvector_iff A A.spectralRadius x).mp
    (isEigenvector_perronEigenvector hm hA hIrr)
  have hx_contract : ∀ v : V, contract A x v = A.spectralRadius * x v ^ (m - 1) := fun v ↦ by
    have hv := congrFun hx_eig.2 v
    simpa only [Pi.smul_apply, smul_eq_mul, powVec_apply] using hv
  obtain ⟨⟨k, hk1, γMax, hmax⟩, ⟨s, hs1, γMin, hmin⟩⟩ :=
    exists_extremal_outNeighbor_circuits_digraph hOut x
  have hneSet : (A.digraph.cycleGeomMeanSet A.sliceSum).Nonempty :=
    ⟨A.digraph.cycleGeomMean γMax A.sliceSum, k, hk1, γMax, rfl⟩
  have hρ_le : A.spectralRadius ≤ sSup (A.digraph.cycleGeomMeanSet A.sliceSum) := by
    have hstep : ∀ j : Fin k, A.spectralRadius * x (γMax.vertex j) ^ (m - 1) ≤
        A.sliceSum (γMax.vertex j) *
          x (γMax.vertex ⟨(j.val + 1) % k, Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)⟩) ^
            (m - 1) := fun j ↦ by
      rw [← hx_contract]
      exact contract_le_sliceSum_mul_pow hm1 hA hx_nn fun w hw ↦ hmax j hw
    have hprod_le :
        (∏ j : Fin k, A.spectralRadius * x (γMax.vertex j) ^ (m - 1)) ≤
          ∏ j : Fin k, A.sliceSum (γMax.vertex j) *
            x (γMax.vertex ⟨(j.val + 1) % k, Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)⟩) ^
              (m - 1) :=
      Finset.prod_le_prod₀
        (fun j _ ↦ mul_nonneg (spectralRadius_nonneg A) (pow_nonneg (hx_nn _) _))
        fun j _ ↦ hstep j
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin,
      Finset.prod_mul_distrib, prod_finSuccMod_eq fun j ↦ x (γMax.vertex j) ^ (m - 1)]
      at hprod_le
    have hxp_pos : 0 < ∏ j : Fin k, x (γMax.vertex j) ^ (m - 1) :=
      Finset.prod_pos fun j _ ↦ pow_pos (hx_pos _) _
    have hpow_le : A.spectralRadius ^ k ≤ ∏ j : Fin k, A.sliceSum (γMax.vertex j) :=
      le_of_mul_le_mul_right hprod_le hxp_pos
    have hgm_le : A.spectralRadius ≤ A.digraph.cycleGeomMean γMax A.sliceSum := by
      rw [Digraph.cycleGeomMean_apply]
      exact rpow_one_div_of_pow_le (spectralRadius_nonneg A) hk1 hpow_le
    exact hgm_le.trans (Digraph.cycleGeomMean_le_sSup hk1 γMax)
  have hle_ρ : sInf (A.digraph.cycleGeomMeanSet A.sliceSum) ≤ A.spectralRadius := by
    have hstep : ∀ l : Fin s, A.sliceSum (γMin.vertex l) *
        x (γMin.vertex ⟨(l.val + 1) % s, Nat.mod_lt _ (Nat.zero_lt_of_lt l.isLt)⟩) ^ (m - 1) ≤
        A.spectralRadius * x (γMin.vertex l) ^ (m - 1) := fun l ↦ by
      rw [← hx_contract]
      exact sliceSum_mul_pow_le_contract hm1 hA (hx_nn _) fun w hw ↦ hmin l hw
    have hprod_le :
        (∏ l : Fin s, A.sliceSum (γMin.vertex l) *
          x (γMin.vertex ⟨(l.val + 1) % s, Nat.mod_lt _ (Nat.zero_lt_of_lt l.isLt)⟩) ^ (m - 1)) ≤
          ∏ l : Fin s, A.spectralRadius * x (γMin.vertex l) ^ (m - 1) :=
      Finset.prod_le_prod₀
        (fun l _ ↦ mul_nonneg (sliceSum_nonneg hA _) (pow_nonneg (hx_nn _) _))
        fun l _ ↦ hstep l
    rw [Finset.prod_mul_distrib, prod_finSuccMod_eq fun l ↦ x (γMin.vertex l) ^ (m - 1),
      Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin] at hprod_le
    have hxp_pos : 0 < ∏ l : Fin s, x (γMin.vertex l) ^ (m - 1) :=
      Finset.prod_pos fun l _ ↦ pow_pos (hx_pos _) _
    have hpow_le : (∏ l : Fin s, A.sliceSum (γMin.vertex l)) ≤ A.spectralRadius ^ s :=
      le_of_mul_le_mul_right hprod_le hxp_pos
    have hgm_le : A.digraph.cycleGeomMean γMin A.sliceSum ≤ A.spectralRadius := by
      rw [Digraph.cycleGeomMean_apply]
      exact pow_rpow_one_div_le (Finset.prod_nonneg fun l _ ↦ sliceSum_nonneg hA _)
        (spectralRadius_nonneg A) hs1 hpow_le
    exact (Digraph.sInf_le_cycleGeomMean hs1 γMin).trans hgm_le
  exact ⟨hneSet, hle_ρ, hρ_le⟩

/-- **Constant slice-sum collapse**: if every slice sum `A.sliceSum i` of a nonnegative weakly
irreducible order-`m` (`2 ≤ m`) real hypermatrix `A` equals `c` (with `Nontrivial V ∨ A ≠ 0`), then
both the infimum and supremum of `A.digraph.cycleGeomMeanSet A.sliceSum` collapse to
`A.spectralRadius = c`. -/
theorem sInf_eq_spectralRadius_eq_sSup_of_forall_sliceSum_eq {m : ℕ} {V : Type*}
    [Fintype V] [Nonempty V] (hm : 2 ≤ m) {A : Hypermatrix m V ℝ} (hA : A.IsNonneg)
    (hIrr : A.IsWeaklyIrreducible) (hne : Nontrivial V ∨ A ≠ 0) {c : ℝ}
    (hc : ∀ i : V, A.sliceSum i = c) :
    sInf (A.digraph.cycleGeomMeanSet A.sliceSum) = A.spectralRadius ∧
      A.spectralRadius = sSup (A.digraph.cycleGeomMeanSet A.sliceSum) ∧
      A.spectralRadius = c := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have hc0 : 0 ≤ c := hc v₀ ▸ sliceSum_nonneg hA v₀
  obtain ⟨hneSet, hle, hge⟩ :=
    sInf_cycleGeomMeanSet_sliceSum_le_spectralRadius_le_sSup hm hA hIrr hne
  obtain ⟨hsInf, hsSup⟩ := eq_const_of_cycleGeomMeanSet_const hc0 hc hneSet
  rw [hsInf] at hle
  rw [hsSup] at hge
  have hρc : A.spectralRadius = c := le_antisymm hge hle
  exact ⟨hsInf.trans hρc.symm, hρc.trans hsSup.symm, hρc⟩

end CycleGeomMeanBounds

section SortedSliceSum

/-- Nondecreasing rearrangement of the slice sums `A.sliceSum` indexed by
`Fin (Fintype.card V)`. -/
@[expose] noncomputable def sortedSliceSum {m : ℕ} {V : Type*} [Fintype V] (A : Hypermatrix m V ℝ) :
    Fin (Fintype.card V) → ℝ :=
  (A.sliceSum ∘ (Fintype.equivFin V).symm) ∘
    Tuple.sort (A.sliceSum ∘ (Fintype.equivFin V).symm)

/-- Definitional unfolding of `Papers.arxiv_1507_07460.sortedSliceSum`. -/
theorem sortedSliceSum_def {m : ℕ} {V : Type*} [Fintype V] (A : Hypermatrix m V ℝ) :
    sortedSliceSum A = (A.sliceSum ∘ (Fintype.equivFin V).symm) ∘
      Tuple.sort (A.sliceSum ∘ (Fintype.equivFin V).symm) := rfl

/-- The sorted slice-sum tuple `sortedSliceSum A` is monotone nondecreasing. -/
theorem monotone_sortedSliceSum {m : ℕ} {V : Type*} [Fintype V] (A : Hypermatrix m V ℝ) :
    Monotone (sortedSliceSum A) :=
  Tuple.monotone_sort _

/-- Every entry of `sortedSliceSum A` is nonnegative whenever `A` is entrywise nonnegative. -/
theorem sortedSliceSum_nonneg {m : ℕ} {V : Type*} [Fintype V] {A : Hypermatrix m V ℝ}
    (hA : A.IsNonneg) (j : Fin (Fintype.card V)) : 0 ≤ sortedSliceSum A j :=
  sliceSum_nonneg hA _

/-- When all slice sums of `A` equal `c`, every entry of `sortedSliceSum A` equals `c`. -/
theorem sortedSliceSum_apply_of_forall_eq {m : ℕ} {V : Type*} [Fintype V]
    {A : Hypermatrix m V ℝ} {c : ℝ} (hc : ∀ i : V, A.sliceSum i = c)
    (j : Fin (Fintype.card V)) : sortedSliceSum A j = c :=
  hc _

/-- When `V = Fin n` and `A.sliceSum` is already monotone nondecreasing, `sortedSliceSum A`
agrees with `A.sliceSum` up to the canonical index cast `Fin (Fintype.card (Fin n)) → Fin n`. -/
theorem sortedSliceSum_fin_eq {m n : ℕ} {A : Hypermatrix m (Fin n) ℝ}
    (hmono : Monotone A.sliceSum) (j : Fin (Fintype.card (Fin n))) :
    sortedSliceSum A j = A.sliceSum ⟨j.val, j.isLt.trans_eq (Fintype.card_fin n)⟩ := by
  let eFin : Fin (Fintype.card (Fin n)) ≃ Fin n := finCongr (Fintype.card_fin n)
  let g : Fin (Fintype.card (Fin n)) → ℝ := A.sliceSum ∘ eFin
  let σ : Equiv.Perm (Fin (Fintype.card (Fin n))) :=
    (Fintype.equivFin (Fin n)).symm.trans eFin.symm
  have hf_eq : A.sliceSum ∘ (Fintype.equivFin (Fin n)).symm = g ∘ σ := by
    ext i
    simp [g, σ]
  have hg_mono : Monotone g := fun a b hab ↦ hmono (Fin.mk_le_mk.mpr hab)
  have hsort : (A.sliceSum ∘ (Fintype.equivFin (Fin n)).symm) ∘
      Tuple.sort (A.sliceSum ∘ (Fintype.equivFin (Fin n)).symm) = g := by
    rw [hf_eq, Tuple.comp_perm_comp_sort_eq_comp_sort,
      Tuple.sort_eq_refl_iff_monotone.mpr hg_mono, Equiv.coe_refl, Function.comp_id]
  have heFin : eFin j = ⟨j.val, j.isLt.trans_eq (Fintype.card_fin n)⟩ := Fin.ext rfl
  have hj := congrFun hsort j
  simpa only [sortedSliceSum_def, g, Function.comp_apply, heFin] using hj

end SortedSliceSum

section GirthBounds

/-- **General girth-truncated spectral radius bounds**: for a nonnegative weakly irreducible
order-`m` (`2 ≤ m`) real hypermatrix `A` on `[Fintype V] [Nonempty V]` whose associated digraph
has finite extended digirth `A.digraph.egirth = g`, the spectral radius `A.spectralRadius` is
sandwiched between the geometric mean of the `g` smallest sorted slice sums and that of the `g`
largest sorted slice sums. -/
theorem prod_prefix_sortedSliceSum_le_spectralRadius_le_prod_suffix {m : ℕ} {V : Type*}
    [Fintype V] [Nonempty V] (hm : 2 ≤ m) {A : Hypermatrix m V ℝ} (hA : A.IsNonneg)
    (hIrr : A.IsWeaklyIrreducible) {g : ℕ} (hg : A.digraph.egirth = (g : ℕ∞)) :
    (∏ i : Fin g, sortedSliceSum A ⟨i.val, lt_of_lt_of_le i.isLt (Nat.cast_le.mp
        (hg.symm.trans_le (Digraph.egirth_le_card_of_ne_top
          (hg ▸ ENat.natCast_ne_top g))))⟩) ^ ((1 : ℝ) / (g : ℝ)) ≤ A.spectralRadius ∧
      A.spectralRadius ≤
        (∏ i : Fin g, sortedSliceSum A ⟨Fintype.card V - g + i.val, by
          have hle : g ≤ Fintype.card V := Nat.cast_le.mp
            (hg.symm.trans_le (Digraph.egirth_le_card_of_ne_top (hg ▸ ENat.natCast_ne_top g)))
          omega⟩) ^ ((1 : ℝ) / (g : ℝ)) := by
  have hfin : A.digraph.egirth ≠ ⊤ := hg ▸ ENat.natCast_ne_top g
  have hAne : A ≠ 0 := ne_zero_of_egirth_digraph_ne_top hfin
  let e : Fin (Fintype.card V) ≃ V :=
    (Tuple.sort (A.sliceSum ∘ (Fintype.equivFin V).symm)).trans (Fintype.equivFin V).symm
  let D' : Digraph (Fin (Fintype.card V)) := A.digraph.mapEquiv e.symm
  let φ : A.digraph.Iso D' := A.digraph.isoMapEquiv e.symm
  have heg' : D'.egirth = (g : ℕ∞) := (Digraph.Iso.egirth_eq φ).trans hg
  have hfin' : D'.egirth ≠ ⊤ := heg' ▸ ENat.natCast_ne_top g
  have hg1 : 1 ≤ g := Nat.cast_le.mp ((Digraph.one_le_egirth D').trans_eq heg')
  have hge' : (g : ℕ∞) ≤ D'.egirth := heg'.ge
  have hset_eq : D'.cycleGeomMeanSet (sortedSliceSum A) =
      A.digraph.cycleGeomMeanSet A.sliceSum := by
    ext r
    simp only [Digraph.mem_cycleGeomMeanSet_iff]
    constructor
    · rintro ⟨t, ht, γ', rfl⟩
      let γ : A.digraph.IndexedCycle t := (φ.indexedCycleEquiv t).symm γ'
      refine ⟨t, ht, γ, ?_⟩
      simp only [Digraph.cycleGeomMean_apply, sortedSliceSum_def]
      refine congrArg (· ^ ((1 : ℝ) / (t : ℝ))) (Finset.prod_congr rfl fun i _ ↦ ?_)
      change A.sliceSum (e (γ'.vertex i)) = A.sliceSum (φ.symm (γ'.vertex i))
      rfl
    · rintro ⟨t, ht, γ, rfl⟩
      let γ' : D'.IndexedCycle t := φ.indexedCycleEquiv t γ
      refine ⟨t, ht, γ', ?_⟩
      simp only [Digraph.cycleGeomMean_apply, sortedSliceSum_def]
      refine congrArg (· ^ ((1 : ℝ) / (t : ℝ))) (Finset.prod_congr rfl fun i _ ↦ ?_)
      change A.sliceSum (γ.vertex i) = A.sliceSum (e (e.symm (γ.vertex i)))
      simp
  have hpref := Digraph.prefix_le_sInf_cycleGeomMeanSet_of_monotone (D := D') hg1 hge' hfin'
    (monotone_sortedSliceSum A) (sortedSliceSum_nonneg hA)
  have hsuff := Digraph.sSup_cycleGeomMeanSet_le_suffix_of_monotone (D := D') hg1 hge' hfin'
    (monotone_sortedSliceSum A) (sortedSliceSum_nonneg hA)
  rw [hset_eq] at hpref hsuff
  obtain ⟨-, hInf, hSup⟩ :=
    sInf_cycleGeomMeanSet_sliceSum_le_spectralRadius_le_sSup hm hA hIrr (.inr hAne)
  exact ⟨hpref.trans hInf, hSup.trans hsuff⟩

/-- **Girth-truncated spectral radius bounds for monotone slice sums**: for a nonnegative weakly
irreducible order-`m` (`2 ≤ m`) real hypermatrix `A` on `Fin n` (`NeZero n`) with monotone
nondecreasing slice sums `A.sliceSum` and finite extended digirth `A.digraph.egirth = g`,
`A.spectralRadius` is bounded below by `(∏_{i < g} A.sliceSum i) ^ (1 / g)` and above by
`(∏_{i < g} A.sliceSum (n - g + i)) ^ (1 / g)`. -/
theorem prod_prefix_sliceSum_le_spectralRadius_le_prod_suffix {m n g : ℕ} [NeZero n]
    (hm : 2 ≤ m) {A : Hypermatrix m (Fin n) ℝ} (hA : A.IsNonneg)
    (hIrr : A.IsWeaklyIrreducible) (hmono : Monotone A.sliceSum)
    (hg : A.digraph.egirth = (g : ℕ∞)) :
    (∏ i : Fin g, A.sliceSum ⟨i.val, by
        have hle := Digraph.egirth_le_card_of_ne_top (hg ▸ ENat.natCast_ne_top g)
        rw [hg, Fintype.card_fin] at hle
        exact lt_of_lt_of_le i.isLt (Nat.cast_le.mp hle)⟩) ^ ((1 : ℝ) / (g : ℝ)) ≤
      A.spectralRadius ∧
    A.spectralRadius ≤
      (∏ i : Fin g, A.sliceSum ⟨n - g + i.val, by
        have hle := Digraph.egirth_le_card_of_ne_top (hg ▸ ENat.natCast_ne_top g)
        rw [hg, Fintype.card_fin] at hle
        have hgn : g ≤ n := Nat.cast_le.mp hle
        omega⟩) ^ ((1 : ℝ) / (g : ℝ)) := by
  obtain ⟨hlo, hhi⟩ :=
    prod_prefix_sortedSliceSum_le_spectralRadius_le_prod_suffix hm hA hIrr hg
  have hpref_eq :
      (∏ i : Fin g, sortedSliceSum A ⟨i.val, lt_of_lt_of_le i.isLt (Nat.cast_le.mp
        (hg.symm.trans_le (Digraph.egirth_le_card_of_ne_top (hg ▸ ENat.natCast_ne_top g))))⟩) =
      (∏ i : Fin g, A.sliceSum ⟨i.val, by
        have hle := Digraph.egirth_le_card_of_ne_top (hg ▸ ENat.natCast_ne_top g)
        rw [hg, Fintype.card_fin] at hle
        exact lt_of_lt_of_le i.isLt (Nat.cast_le.mp hle)⟩) :=
    Finset.prod_congr rfl fun i _ ↦ sortedSliceSum_fin_eq hmono _
  have hsuff_eq :
      (∏ i : Fin g, sortedSliceSum A ⟨Fintype.card (Fin n) - g + i.val, by
        have hle : g ≤ Fintype.card (Fin n) := Nat.cast_le.mp
          (hg.symm.trans_le (Digraph.egirth_le_card_of_ne_top (hg ▸ ENat.natCast_ne_top g)))
        omega⟩) =
      (∏ i : Fin g, A.sliceSum ⟨n - g + i.val, by
        have hle := Digraph.egirth_le_card_of_ne_top (hg ▸ ENat.natCast_ne_top g)
        rw [hg, Fintype.card_fin] at hle
        have hgn : g ≤ n := Nat.cast_le.mp hle
        omega⟩) := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [sortedSliceSum_fin_eq hmono]
    congr 1
    exact Fin.ext (by simp [Fintype.card_fin])
  rw [hpref_eq] at hlo
  rw [hsuff_eq] at hhi
  exact ⟨hlo, hhi⟩

end GirthBounds

end HypermatrixSpectralBounds

section HypergraphSpectralBounds

open Hypergraph

private lemma eq_const_of_cycleGeomMeanSet_bounds {V : Type*} {D : Digraph V}
    {w : V → ℝ} {c ρ : ℝ} (hc0 : 0 ≤ c) (hw : ∀ i : V, w i = c)
    (hb : (D.cycleGeomMeanSet w).Nonempty ∧
      sInf (D.cycleGeomMeanSet w) ≤ ρ ∧ ρ ≤ sSup (D.cycleGeomMeanSet w)) : ρ = c := by
  have hweq : w = fun _ ↦ c := funext hw
  have hmem : ∀ r ∈ D.cycleGeomMeanSet w, r = c := by
    rintro r ⟨t, ht, γ, rfl⟩
    rw [hweq]
    exact D.cycleGeomMean_const ht γ hc0
  have hle_c : ρ ≤ c := hb.2.2.trans (csSup_le hb.1 fun r hr ↦ (hmem r hr).le)
  have hc_le : c ≤ ρ := (le_csInf hb.1 fun r hr ↦ (hmem r hr).ge).trans hb.2.1
  exact le_antisymm hle_c hc_le

section CycleGeomMeanSpectralBounds

/-- **Cycle geometric mean bounds for hypergraph spectral radii**: for a connected `k`-uniform
(`2 ≤ k`) hypergraph `H` on a finite nontrivial vertex type `V` with `V(H) = Set.univ`, the
adjacency spectral radius `H.spectralRadius k` lies between the infimum and supremum of the cycle
geometric means of vertex degrees on `(H.adjTensor k).digraph`, and `H.signlessLapSpectralRadius k`
lies between the infimum and supremum of the cycle geometric means of `2 * degree` on
`(H.signlessLapTensor k).digraph` (both cycle geometric mean sets being nonempty). -/
theorem degree_cycleGeomMean_bounds_spectralRadius {V : Type*} [Fintype V] [Nontrivial V]
    {k : ℕ} (hk : 2 ≤ k) {H : Hypergraph V} (hV : V(H) = Set.univ) (hU : H.IsUniform k)
    (hConn : H.IsConnected) :
    (let d : V → ℝ := fun i ↦ (H.degree i : ℝ);
      ((H.adjTensor k).digraph.cycleGeomMeanSet d).Nonempty ∧
      sInf ((H.adjTensor k).digraph.cycleGeomMeanSet d) ≤ H.spectralRadius k ∧
      H.spectralRadius k ≤ sSup ((H.adjTensor k).digraph.cycleGeomMeanSet d)) ∧
    (let d2 : V → ℝ := fun i ↦ 2 * (H.degree i : ℝ);
      ((H.signlessLapTensor k).digraph.cycleGeomMeanSet d2).Nonempty ∧
      sInf ((H.signlessLapTensor k).digraph.cycleGeomMeanSet d2) ≤
        H.signlessLapSpectralRadius k ∧
      H.signlessLapSpectralRadius k ≤
        sSup ((H.signlessLapTensor k).digraph.cycleGeomMeanSet d2)) := by
  have hk1 : 1 ≤ k := by omega
  obtain ⟨⟨hAdjNonneg, hAdjIrrIff⟩, ⟨hQNonneg, hQIrrIff⟩⟩ :=
    isWeaklyIrreducible_adj_and_signlessLap_iff hk hV hU
  have hAdjIrr := hAdjIrrIff.mpr hConn
  have hQIrr := hQIrrIff.mpr hConn
  have hAdjSlice : (H.adjTensor k).sliceSum = fun i : V ↦ (H.degree i : ℝ) :=
    funext fun i ↦ H.sliceSum_adjTensor hk1 hU i
  have hQSlice : (H.signlessLapTensor k).sliceSum = fun i : V ↦ 2 * (H.degree i : ℝ) :=
    funext fun i ↦ H.sliceSum_signlessLapTensor hk1 hU i
  refine ⟨?_, ?_⟩
  · dsimp only
    rw [H.spectralRadius_def k, ← hAdjSlice]
    exact sInf_cycleGeomMeanSet_sliceSum_le_spectralRadius_le_sSup
      hk hAdjNonneg hAdjIrr (.inl ‹Nontrivial V›)
  · dsimp only
    rw [H.signlessLapSpectralRadius_def k, ← hQSlice]
    exact sInf_cycleGeomMeanSet_sliceSum_le_spectralRadius_le_sSup
      hk hQNonneg hQIrr (.inl ‹Nontrivial V›)

end CycleGeomMeanSpectralBounds

section DigirthAndSortedDegreeBounds

/-- For a connected `k`-uniform (`2 ≤ k`) hypergraph `H` on a finite nontrivial vertex type `V`
with `V(H) = Set.univ`, the associated digraph `(H.adjTensor k).digraph` has extended digirth `2`
and `(H.signlessLapTensor k).digraph` has extended digirth `1`. -/
theorem egirth_digraph_adj_and_signlessLap {V : Type*} [Finite V] [Nontrivial V] {k : ℕ}
    (hk : 2 ≤ k) {H : Hypergraph V} (hV : V(H) = Set.univ) (hU : H.IsUniform k)
    (hConn : H.IsConnected) :
    (H.adjTensor k).digraph.egirth = 2 ∧ (H.signlessLapTensor k).digraph.egirth = 1 :=
  ⟨H.egirth_digraph_adjTensor hk hV hU hConn, H.egirth_digraph_signlessLapTensor hk hV hConn⟩

/-- Nondecreasing rearrangement of the vertex degrees `H.degree` indexed by
`Fin (Fintype.card V)`. -/
@[expose] noncomputable def sortedDegree {V : Type*} [Fintype V] (H : Hypergraph V) :
    Fin (Fintype.card V) → ℕ :=
  (H.degree ∘ (Fintype.equivFin V).symm) ∘ Tuple.sort (H.degree ∘ (Fintype.equivFin V).symm)

/-- Definitional unfolding of `Papers.arxiv_1507_07460.sortedDegree`. -/
theorem sortedDegree_def {V : Type*} [Fintype V] (H : Hypergraph V) :
    sortedDegree H = (H.degree ∘ (Fintype.equivFin V).symm) ∘
      Tuple.sort (H.degree ∘ (Fintype.equivFin V).symm) := rfl

/-- The sorted vertex degree tuple `sortedDegree H` is monotone nondecreasing. -/
theorem monotone_sortedDegree {V : Type*} [Fintype V] (H : Hypergraph V) :
    Monotone (sortedDegree H) :=
  Tuple.monotone_sort _

/-- When every vertex of `H` has degree `d`, every entry of `sortedDegree H` equals `d`. -/
theorem sortedDegree_apply_of_forall_eq {V : Type*} [Fintype V] {H : Hypergraph V}
    {d : ℕ} (hd : ∀ v : V, H.degree v = d) (j : Fin (Fintype.card V)) :
    sortedDegree H j = d :=
  hd _

/-- Casting `sortedDegree H` to `ℝ` agrees with `sortedSliceSum (H.adjTensor k)`
when `1 ≤ k` and `H` is `k`-uniform. -/
theorem cast_sortedDegree_eq_sortedSliceSum_adjTensor {V : Type*} [Fintype V] {k : ℕ}
    (hk : 1 ≤ k) {H : Hypergraph V} (hU : H.IsUniform k) (j : Fin (Fintype.card V)) :
    (sortedDegree H j : ℝ) = sortedSliceSum (H.adjTensor k) j := by
  let f : Fin (Fintype.card V) → ℝ := fun i ↦ (H.degree ((Fintype.equivFin V).symm i) : ℝ)
  have hf_adj : (H.adjTensor k).sliceSum ∘ (Fintype.equivFin V).symm = f :=
    funext fun i ↦ H.sliceSum_adjTensor hk hU _
  have h1 : Monotone (f ∘ Tuple.sort (H.degree ∘ (Fintype.equivFin V).symm)) := fun a b hab ↦
    Nat.cast_le.mpr (monotone_sortedDegree H hab)
  have h2 : Monotone (f ∘ Tuple.sort f) := Tuple.monotone_sort f
  have heq := congrFun (Tuple.unique_monotone h1 h2) j
  simpa only [sortedDegree_def, sortedSliceSum_def, hf_adj, Function.comp_apply] using heq

/-- Doubling the real cast of `sortedDegree H` agrees with
`sortedSliceSum (H.signlessLapTensor k)` when `1 ≤ k` and `H` is `k`-uniform. -/
theorem two_mul_cast_sortedDegree_eq_sortedSliceSum_signlessLapTensor {V : Type*} [Fintype V]
    {k : ℕ} (hk : 1 ≤ k) {H : Hypergraph V} (hU : H.IsUniform k) (j : Fin (Fintype.card V)) :
    2 * (sortedDegree H j : ℝ) = sortedSliceSum (H.signlessLapTensor k) j := by
  let g : Fin (Fintype.card V) → ℝ := fun i ↦ 2 * (H.degree ((Fintype.equivFin V).symm i) : ℝ)
  have hg_q : (H.signlessLapTensor k).sliceSum ∘ (Fintype.equivFin V).symm = g :=
    funext fun i ↦ H.sliceSum_signlessLapTensor hk hU _
  have h1 : Monotone (g ∘ Tuple.sort (H.degree ∘ (Fintype.equivFin V).symm)) := fun a b hab ↦
    mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (monotone_sortedDegree H hab)) (by norm_num)
  have h2 : Monotone (g ∘ Tuple.sort g) := Tuple.monotone_sort g
  have heq := congrFun (Tuple.unique_monotone h1 h2) j
  simpa only [sortedDegree_def, sortedSliceSum_def, hg_q, Function.comp_apply] using heq

/-- **Girth-`2` and girth-`1` sorted-degree spectral radius bounds**: for a connected `k`-uniform
(`2 ≤ k`) hypergraph `H` on a finite nontrivial vertex type `V` with `V(H) = Set.univ`, letting
`d₀ ≤ d₁ ≤ ⋯ ≤ d_{n-1}` be the sorted vertex degrees of `H`,
`(d₀ * d₁) ^ (1 / 2) ≤ H.spectralRadius k ≤ (d_{n-2} * d_{n-1}) ^ (1 / 2)` and
`2 * d₀ ≤ H.signlessLapSpectralRadius k ≤ 2 * d_{n-1}`. -/
theorem sortedDegree_girth_bounds_spectralRadius {V : Type*} [Fintype V] [Nontrivial V]
    {k : ℕ} (hk : 2 ≤ k) {H : Hypergraph V} (hV : V(H) = Set.univ) (hU : H.IsUniform k)
    (hConn : H.IsConnected) :
    ((sortedDegree H ⟨0, Fintype.card_pos⟩ : ℝ) *
        (sortedDegree H ⟨1, Fintype.one_lt_card⟩ : ℝ)) ^ ((1 : ℝ) / 2) ≤ H.spectralRadius k ∧
      H.spectralRadius k ≤
        ((sortedDegree H ⟨Fintype.card V - 2, by
            have hcard := Fintype.one_lt_card (α := V)
            omega⟩ : ℝ) *
          (sortedDegree H ⟨Fintype.card V - 1, by
            have hcard := Fintype.card_pos (α := V)
            omega⟩ : ℝ)) ^ ((1 : ℝ) / 2) ∧
      2 * (sortedDegree H ⟨0, Fintype.card_pos⟩ : ℝ) ≤ H.signlessLapSpectralRadius k ∧
      H.signlessLapSpectralRadius k ≤
        2 * (sortedDegree H ⟨Fintype.card V - 1, by
          have hcard := Fintype.card_pos (α := V)
          omega⟩ : ℝ) := by
  have hk1 : 1 ≤ k := by omega
  have h2 : 2 ≤ Fintype.card V := Fintype.one_lt_card
  obtain ⟨⟨hAdjNonneg, hAdjIrrIff⟩, ⟨hQNonneg, hQIrrIff⟩⟩ :=
    isWeaklyIrreducible_adj_and_signlessLap_iff hk hV hU
  obtain ⟨hEgAdj, hEgQ⟩ := egirth_digraph_adj_and_signlessLap hk hV hU hConn
  obtain ⟨hAdjLo, hAdjHi⟩ :=
    prod_prefix_sortedSliceSum_le_spectralRadius_le_prod_suffix
      hk hAdjNonneg (hAdjIrrIff.mpr hConn) (g := 2) (by simpa using hEgAdj)
  obtain ⟨hQLo, hQHi⟩ :=
    prod_prefix_sortedSliceSum_le_spectralRadius_le_prod_suffix
      hk hQNonneg (hQIrrIff.mpr hConn) (g := 1) (by simpa using hEgQ)
  rw [Fin.prod_univ_two, show ((1 : ℝ) / ((2 : ℕ) : ℝ)) = (1 : ℝ) / 2 from by norm_num]
    at hAdjLo hAdjHi
  simp only [← cast_sortedDegree_eq_sortedSliceSum_adjTensor hk1 hU, ← H.spectralRadius_def k]
    at hAdjLo hAdjHi
  have hAdjHi' : H.spectralRadius k ≤
      ((sortedDegree H ⟨Fintype.card V - 2, by omega⟩ : ℝ) *
        (sortedDegree H ⟨Fintype.card V - 1, by omega⟩ : ℝ)) ^ ((1 : ℝ) / 2) := by
    have hidx0 : (⟨Fintype.card V - 2 + (0 : Fin 2).val, by omega⟩ : Fin (Fintype.card V)) =
        ⟨Fintype.card V - 2, by omega⟩ := Fin.ext (by simp)
    have hidx1 : (⟨Fintype.card V - 2 + (1 : Fin 2).val, by omega⟩ : Fin (Fintype.card V)) =
        ⟨Fintype.card V - 1, by omega⟩ := Fin.ext (by simp; omega)
    simpa only [hidx0, hidx1] using hAdjHi
  rw [Fin.prod_univ_one, show ((1 : ℝ) / ((1 : ℕ) : ℝ)) = 1 from by norm_num,
    Real.rpow_one] at hQLo hQHi
  simp only [← two_mul_cast_sortedDegree_eq_sortedSliceSum_signlessLapTensor hk1 hU,
    ← H.signlessLapSpectralRadius_def k] at hQLo hQHi
  have hQHi' : H.signlessLapSpectralRadius k ≤
      2 * (sortedDegree H ⟨Fintype.card V - 1, by omega⟩ : ℝ) := by
    have hidx : (⟨Fintype.card V - 1 + (0 : Fin 1).val, by omega⟩ : Fin (Fintype.card V)) =
        ⟨Fintype.card V - 1, by omega⟩ := Fin.ext (by simp)
    simpa only [hidx] using hQHi
  exact ⟨hAdjLo, hAdjHi', hQLo, hQHi'⟩

end DigirthAndSortedDegreeBounds

section RegularHypergraphs

/-- **Spectral radii of connected regular uniform hypergraphs**: for a connected `d`-regular
`k`-uniform (`2 ≤ k`) hypergraph `H` on a finite nonempty vertex type `V` with `V(H) = Set.univ`,
`H.spectralRadius k = d` and `H.signlessLapSpectralRadius k = 2 * d`. -/
theorem regular_adj_and_signlessLap_spectralRadius_eq {V : Type*} [Fintype V] [Nonempty V]
    {k d : ℕ} (hk : 2 ≤ k) {H : Hypergraph V} (hV : V(H) = Set.univ) (hU : H.IsUniform k)
    (hConn : H.IsConnected) (hd : H.IsRegularOfDegree d) :
    H.spectralRadius k = (d : ℝ) ∧ H.signlessLapSpectralRadius k = 2 * (d : ℝ) := by
  by_cases hnt : Nontrivial V
  · have hdeg : ∀ i : V, H.degree i = d := (H.isRegularOfDegree_iff_of_vertexSet_eq_univ hV d).mp hd
    obtain ⟨hbA, hbQ⟩ :=
      @degree_cycleGeomMean_bounds_spectralRadius V _ hnt k hk H hV hU hConn
    exact ⟨eq_const_of_cycleGeomMeanSet_bounds (Nat.cast_nonneg d) (fun i ↦ by simp [hdeg i]) hbA,
      eq_const_of_cycleGeomMeanSet_bounds (by positivity) (fun i ↦ by simp [hdeg i]) hbQ⟩
  · exact ⟨hd.spectralRadius_eq (by omega) hV hU, hd.signlessLapSpectralRadius_eq (by omega) hV hU⟩

end RegularHypergraphs

end HypergraphSpectralBounds

end Papers.arxiv_1507_07460
