module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kevin Buchin, Tim Ophelders, Bettina
   Speckmann, "Computing the Similarity Between Moving Curves", arXiv:1507.03819v1,
   https://arxiv.org/abs/1507.03819v1. Original paper copyright (c) 2015 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1507_03819.SyncConstDecision
import Mathlib.Topology.Order.IntermediateValue

/-!
# Exactness and Attainment for the Synchronous Constant Decision Algorithm

This module proves the exact mathematical correctness of the `O(P Q T)` / `O(P^2 T)` Alt–Godau
decision algorithm `syncConstDecideTimeM` from `SyncConstDecision` (Section 3, `main.tex:333`):

* `Reachable2D`: existence of a continuous bimonotone path from `(0, 0)` to `(x, y)` in `F^{2D}_ε`.
* `syncConstReach_iff_reachable2D`: exact equivalence between the DP intervals
  `syncConstReachH`/`syncConstReachV` and `Reachable2D`, proved via Lemma `thm:isctConvexCell`.
* `syncConstReach_eq_iInter_epsSeq`: Cantor right-continuity of the DP table as `ε_k ↓ ε`.
* `syncConstFrechetDist_le_iff_exists_bimonotone`: exact attainment of the bimonotone infimum.
* `syncConstDecide_iff`: `(syncConstDecideTimeM hP hQ A B ε).ret = true ↔
  syncConstFrechetDist A B ≤ ε`.

## Main definitions

* `Reachable2D`: reachability from `(0, 0)` to `(x, y)` via a continuous bimonotone path in
  `freeSpace2D A B ε`.

## Main results

* `syncConstReach_iff_reachable2D`: DP table equals `Reachable2D` on all grid cell boundaries.
* `syncConstFrechetDist_le_iff_exists_bimonotone`: `syncConstFrechetDist A B ≤ ε` iff a bimonotone
  path of cost `≤ ε` exists.
* `syncConstDecide_iff`: exactness of `syncConstDecideTimeM`.

## References

* K. Buchin, T. Ophelders, B. Speckmann, *Computing the Similarity Between Moving Curves*,
  arXiv:1507.03819, Section 3 (`sec:constant`).
-/

public section

namespace Papers.arxiv_1507_03819

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- `paramZero N` is the minimum element of `ParamIcc N`. -/
private theorem paramZero_le {N : ℕ} (s : ParamIcc N) : paramZero N ≤ s := by
  change (paramZero N).1 ≤ s.1
  simpa using s.2.1

/-- `paramEnd N` is the maximum element of `ParamIcc N`. -/
private theorem le_paramEnd {N : ℕ} (s : ParamIcc N) : s ≤ paramEnd N := by
  change s.1 ≤ (paramEnd N).1
  simpa using s.2.2

/-! ### Reachability in the 2D Free Space -/

/-- Existence of a continuous bimonotone path from `(0, 0)` to `(x, y)` inside `F^{2D}_ε`. -/
def Reachable2D {P Q T : ℕ} (A : QuadMesh P T E) (B : QuadMesh Q T E) (ε x y : ℝ) : Prop :=
  ∃ γ : ParamIcc 1 → ℝ × ℝ,
    Continuous γ ∧
    Monotone (fun s => (γ s).1) ∧
    Monotone (fun s => (γ s).2) ∧
    γ (paramZero 1) = (0, 0) ∧
    γ (paramEnd 1) = (x, y) ∧
    ∀ s : ParamIcc 1, γ s ∈ freeSpace2D A B ε

/-- `(0, 0)` is reachable iff `(0, 0) ∈ F^{2D}_ε`. -/
theorem reachable2D_zero_iff {P Q T : ℕ} (A : QuadMesh P T E) (B : QuadMesh Q T E) (ε : ℝ) :
    Reachable2D A B ε 0 0 ↔ (0, 0) ∈ freeSpace2D A B ε := by
  constructor
  · rintro ⟨γ, _, _, _, h0, _, hmem⟩
    exact h0 ▸ hmem (paramZero 1)
  · intro h0
    exact ⟨fun _ => (0, 0), continuous_const, fun _ _ _ => le_rfl, fun _ _ _ => le_rfl,
      rfl, rfl, fun _ => h0⟩

/-- Every reachable point `(x, y)` lies in `F^{2D}_ε`. -/
theorem Reachable2D.end_mem {P Q T : ℕ} {A : QuadMesh P T E} {B : QuadMesh Q T E}
    {ε x y : ℝ} (h : Reachable2D A B ε x y) : (x, y) ∈ freeSpace2D A B ε := by
  rcases h with ⟨γ, _, _, _, _, h1, hmem⟩
  exact h1 ▸ hmem (paramEnd 1)

/-- Appending a monotone straight line segment inside `F^{2D}_ε` preserves `Reachable2D`. -/
theorem Reachable2D.trans_segment {P Q T : ℕ} {A : QuadMesh P T E} {B : QuadMesh Q T E}
    {ε x₁ y₁ x₂ y₂ : ℝ} (hreach : Reachable2D A B ε x₁ y₁) (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂)
    (hseg : ∀ u ∈ Set.Icc (0 : ℝ) 1,
      ((1 - u) * x₁ + u * x₂, (1 - u) * y₁ + u * y₂) ∈ freeSpace2D A B ε) :
    Reachable2D A B ε x₂ y₂ := by
  rcases hreach with ⟨γ, hcont, hm1, hm2, h0, h1, hmem⟩
  let f : ParamIcc 1 → ℝ × ℝ := fun s =>
    γ ⟨min 1 (2 * s.1), le_min (by norm_num) (by linarith [s.2.1]), by simp⟩
  let g : ParamIcc 1 → ℝ × ℝ := fun s =>
    let u := max 0 (2 * s.1 - 1)
    ((1 - u) * x₁ + u * x₂, (1 - u) * y₁ + u * y₂)
  let γ₂ : ParamIcc 1 → ℝ × ℝ := fun s => if s.1 ≤ 1 / 2 then f s else g s
  have hf_cont : Continuous f :=
    hcont.comp (Continuous.subtype_mk (continuous_const.min (continuous_const.mul
      continuous_subtype_val)) _)
  have hg_cont : Continuous g := by
    have hu : Continuous (fun s : ParamIcc 1 => max (0 : ℝ) (2 * s.1 - 1)) :=
      continuous_const.max ((continuous_const.mul continuous_subtype_val).sub continuous_const)
    exact (((continuous_const.sub hu).mul continuous_const).add
      (hu.mul continuous_const)).prodMk
      (((continuous_const.sub hu).mul continuous_const).add (hu.mul continuous_const))
  have hmatch : ∀ s : ParamIcc 1, s.1 = 1 / 2 → f s = g s := by
    intro s hs
    have hmin : (⟨min 1 (2 * s.1), le_min (by norm_num) (by linarith [s.2.1]), by simp⟩ :
        ParamIcc 1) = paramEnd 1 := by
      apply Subtype.ext; simp [hs]
    change γ _ = _
    rw [hmin, h1]
    simp [g, hs]
  have hf_le : ∀ s : ParamIcc 1, (f s).1 ≤ x₁ ∧ (f s).2 ≤ y₁ := fun s => by
    have hle : (⟨min 1 (2 * s.1), le_min (by norm_num) (by linarith [s.2.1]), by simp⟩ :
        ParamIcc 1) ≤ paramEnd 1 := le_paramEnd _
    have h1a : (γ (paramEnd 1)).1 = x₁ := congrArg Prod.fst h1
    have h1b : (γ (paramEnd 1)).2 = y₁ := congrArg Prod.snd h1
    exact ⟨h1a ▸ hm1 hle, h1b ▸ hm2 hle⟩
  have hg_ge : ∀ s : ParamIcc 1, x₁ ≤ (g s).1 ∧ y₁ ≤ (g s).2 := fun s => by
    have hu0 : 0 ≤ max (0 : ℝ) (2 * s.1 - 1) := le_max_left _ _
    exact ⟨by dsimp [g]; nlinarith, by dsimp [g]; nlinarith⟩
  refine ⟨γ₂, hf_cont.if_le hg_cont continuous_subtype_val continuous_const hmatch, ?_, ?_,
    ?_, ?_, ?_⟩
  · intro s₁ s₂ hs
    have hs' : s₁.1 ≤ s₂.1 := hs
    dsimp only [γ₂]
    split_ifs with h₁ h₂ h₂
    · exact hm1 (min_le_min le_rfl (by linarith))
    · exact (hf_le s₁).1.trans (hg_ge s₂).1
    · linarith
    · have hu : max (0 : ℝ) (2 * s₁.1 - 1) ≤ max (0 : ℝ) (2 * s₂.1 - 1) :=
        max_le_max le_rfl (by linarith)
      dsimp [g]; nlinarith
  · intro s₁ s₂ hs
    have hs' : s₁.1 ≤ s₂.1 := hs
    dsimp only [γ₂]
    split_ifs with h₁ h₂ h₂
    · exact hm2 (min_le_min le_rfl (by linarith))
    · exact (hf_le s₁).2.trans (hg_ge s₂).2
    · linarith
    · have hu : max (0 : ℝ) (2 * s₁.1 - 1) ≤ max (0 : ℝ) (2 * s₂.1 - 1) :=
        max_le_max le_rfl (by linarith)
      dsimp [g]; nlinarith
  · have hle : (paramZero 1).1 ≤ 1 / 2 := by simp
    simp only [γ₂, hle, ↓reduceIte, f]
    have harg : (⟨min 1 (2 * (paramZero 1).1),
        le_min (by norm_num) (by linarith [(paramZero 1).2.1]), by simp⟩ : ParamIcc 1) =
        paramZero 1 := by
      apply Subtype.ext; simp
    rw [harg, h0]
  · simp only [γ₂, g, paramEnd_val, Nat.cast_one]
    split_ifs <;> [linarith; ext <;> norm_num]
  · intro s
    dsimp only [γ₂]
    split_ifs with h
    · exact hmem _
    · have hs1 : s.1 ≤ 1 := by simpa using s.2.2
      have hu : max (0 : ℝ) (2 * s.1 - 1) ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨le_max_left _ _, max_le (by norm_num) (by linarith)⟩
      exact hseg _ hu

/-- Convexity of a 2D cell implies `Reachable2D` propagates from `(x₁, y₁)` to `(x₂, y₂)` inside
cell `(i, j)`. -/
theorem Reachable2D.trans_cell {P Q T i j : ℕ} (hi : i < P) (hj : j < Q)
    {A : QuadMesh P T E} {B : QuadMesh Q T E} {ε x₁ y₁ x₂ y₂ : ℝ}
    (hreach : Reachable2D A B ε x₁ y₁) (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂)
    (hp₁ : (x₁, y₁) ∈ freeSpaceCell2D A B ε i j)
    (hp₂ : (x₂, y₂) ∈ freeSpaceCell2D A B ε i j) :
    Reachable2D A B ε x₂ y₂ := by
  refine hreach.trans_segment hx hy fun u hu => ?_
  have hc := freeSpaceCell2D_convex hi hj A B ε hp₁ hp₂ (a := 1 - u) (b := u)
    (by linarith [hu.2]) hu.1 (by ring)
  rw [mem_freeSpaceCell2D_iff] at hc
  simpa [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul] using hc.2.2

/-- Restricting a `Reachable2D` path to `[0, s₀]` yields `Reachable2D` to `γ s₀`. -/
private theorem reachable2D_prefix {P Q T : ℕ} {A : QuadMesh P T E} {B : QuadMesh Q T E}
    {ε : ℝ} {γ : ParamIcc 1 → ℝ × ℝ}
    (hcont : Continuous γ) (hm1 : Monotone (fun s => (γ s).1))
    (hm2 : Monotone (fun s => (γ s).2)) (h0 : γ (paramZero 1) = (0, 0))
    (hmem : ∀ s, γ s ∈ freeSpace2D A B ε) (s₀ : ParamIcc 1) :
    Reachable2D A B ε (γ s₀).1 (γ s₀).2 := by
  let scale : ParamIcc 1 → ParamIcc 1 := fun s =>
    ⟨s₀.1 * s.1, mul_nonneg s₀.2.1 s.2.1,
      by
        have h1 : s₀.1 ≤ 1 := by simpa using s₀.2.2
        have h2 : s.1 ≤ 1 := by simpa using s.2.2
        have hmul : s₀.1 * s.1 ≤ 1 := by nlinarith [s₀.2.1, s.2.1]
        simpa using hmul⟩
  have hsc_cont : Continuous scale :=
    Continuous.subtype_mk (continuous_const.mul continuous_subtype_val) _
  have hsc_mono : Monotone scale := fun _ _ h => mul_le_mul_of_nonneg_left h s₀.2.1
  refine ⟨fun s => γ (scale s), hcont.comp hsc_cont, hm1.comp hsc_mono, hm2.comp hsc_mono,
    ?_, ?_, fun s => hmem (scale s)⟩
  · have harg : scale (paramZero 1) = paramZero 1 := by apply Subtype.ext; simp [scale]
    dsimp only; rw [harg, h0]
  · have harg : scale (paramEnd 1) = s₀ := by apply Subtype.ext; simp [scale]
    dsimp only; rw [harg]

/-- First entry time of a continuous bimonotone path into `[i, ∞) × [j, ∞)` lands on either the
left edge `{i} × [j, y]` or bottom edge `[i, x] × {j}` of the cell. -/
private theorem exists_cell_entry {P Q T : ℕ} {A : QuadMesh P T E} {B : QuadMesh Q T E}
    {ε x y : ℝ} {i j : ℕ} (hi : (i : ℝ) ≤ x) (hj : (j : ℝ) ≤ y)
    (hreach : Reachable2D A B ε x y) :
    (∃ y₀ ∈ Set.Icc (j : ℝ) y, Reachable2D A B ε (i : ℝ) y₀) ∨
    (∃ x₀ ∈ Set.Icc (i : ℝ) x, Reachable2D A B ε x₀ (j : ℝ)) := by
  rcases hreach with ⟨γ, hcont, hm1, hm2, h0, h1, hmem⟩
  let Ssub : Set (ParamIcc 1) := {s | (i : ℝ) ≤ (γ s).1 ∧ (j : ℝ) ≤ (γ s).2}
  have hSsub_closed : IsClosed Ssub :=
    (isClosed_le continuous_const (continuous_fst.comp hcont)).inter
      (isClosed_le continuous_const (continuous_snd.comp hcont))
  let S : Set ℝ := Subtype.val '' Ssub
  have hS_closed : IsClosed S :=
    (hSsub_closed.isCompact.image continuous_subtype_val).isClosed
  have hS_ne : S.Nonempty := ⟨1, paramEnd 1, by simpa [Ssub, h1] using And.intro hi hj, by simp⟩
  have hS_bdd : BddBelow S := ⟨0, by rintro _ ⟨s, _, rfl⟩; exact s.2.1⟩
  have hinf_mem : sInf S ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
  rcases hinf_mem with ⟨s₀, ⟨hi0, hj0⟩, hs₀_eq⟩
  have hx_le : (γ s₀).1 ≤ x := by
    have := hm1 (le_paramEnd s₀)
    simpa [h1] using this
  have hy_le : (γ s₀).2 ≤ y := by
    have := hm2 (le_paramEnd s₀)
    simpa [h1] using this
  have hbd : (γ s₀).1 = (i : ℝ) ∨ (γ s₀).2 = (j : ℝ) := by
    by_contra hnot
    push Not at hnot
    have hilt : (i : ℝ) < (γ s₀).1 := lt_of_le_of_ne hi0 (Ne.symm hnot.1)
    have hjlt : (j : ℝ) < (γ s₀).2 := lt_of_le_of_ne hj0 (Ne.symm hnot.2)
    have hs₀_pos : 0 < s₀.1 := by
      rcases eq_or_lt_of_le s₀.2.1 with hzero | hpos
      · have hs0 : s₀ = paramZero 1 := Subtype.ext (by simp [← hzero])
        rw [hs0, h0] at hilt
        linarith [Nat.cast_nonneg (α := ℝ) i]
      · exact hpos
    set η := min ((γ s₀).1 - (i : ℝ)) ((γ s₀).2 - (j : ℝ))
    have hη : 0 < η := lt_min (sub_pos.mpr hilt) (sub_pos.mpr hjlt)
    have hc1 := Metric.continuousAt_iff.mp ((continuous_fst.comp hcont).continuousAt (x := s₀)) η hη
    have hc2 := Metric.continuousAt_iff.mp ((continuous_snd.comp hcont).continuousAt (x := s₀)) η hη
    obtain ⟨δ₁, hδ₁, h1'⟩ := hc1
    obtain ⟨δ₂, hδ₂, h2'⟩ := hc2
    set δ := min δ₁ δ₂
    have hδ : 0 < δ := lt_min hδ₁ hδ₂
    set r' := max 0 (s₀.1 - δ / 2)
    have hr'_lt : r' < s₀.1 := max_lt hs₀_pos (by linarith)
    have hr'_mem : r' ∈ Set.Icc (0 : ℝ) (1 : ℕ) :=
      ⟨le_max_left _ _, le_trans hr'_lt.le s₀.2.2⟩
    let s' : ParamIcc 1 := ⟨r', hr'_mem⟩
    have hdist : dist s' s₀ < δ := by
      change |r' - s₀.1| < δ
      rw [abs_of_neg (sub_neg.mpr hr'_lt)]
      have : s₀.1 - δ / 2 ≤ r' := le_max_right _ _
      linarith
    have hd1 : |(γ s').1 - (γ s₀).1| < η := by
      simpa [Real.dist_eq] using h1' (lt_of_lt_of_le hdist (min_le_left _ _))
    have hd2 : |(γ s').2 - (γ s₀).2| < η := by
      simpa [Real.dist_eq] using h2' (lt_of_lt_of_le hdist (min_le_right _ _))
    have hi' : (i : ℝ) ≤ (γ s').1 := by
      have := (abs_lt.mp hd1).1
      linarith [min_le_left ((γ s₀).1 - (i : ℝ)) ((γ s₀).2 - (j : ℝ))]
    have hj' : (j : ℝ) ≤ (γ s').2 := by
      have := (abs_lt.mp hd2).1
      linarith [min_le_right ((γ s₀).1 - (i : ℝ)) ((γ s₀).2 - (j : ℝ))]
    have hr'_in : r' ∈ S := ⟨s', ⟨hi', hj'⟩, rfl⟩
    have hle : sInf S ≤ r' := csInf_le hS_bdd hr'_in
    linarith [hs₀_eq]
  have hpref := reachable2D_prefix hcont hm1 hm2 h0 hmem s₀
  rcases hbd with hxeq | hyeq
  · exact Or.inl ⟨(γ s₀).2, ⟨hj0, hy_le⟩, hxeq ▸ hpref⟩
  · exact Or.inr ⟨(γ s₀).1, ⟨hi0, hx_le⟩, hyeq ▸ hpref⟩

/-- `syncConstReachH` always lies inside `[i, i + 1]`. -/
theorem syncConstReachH_subset_Icc {P Q T : ℕ} (A : QuadMesh P T E) (B : QuadMesh Q T E) (ε : ℝ)
    {i j : ℕ} (hi : i < P) (hj : j ≤ Q) :
    (syncConstReachH A B ε i j).toSet ⊆ Set.Icc (i : ℝ) ((i : ℝ) + 1) := by
  intro x hx
  cases j with
  | zero =>
    cases i with
    | zero =>
      rw [syncConstReachH_zero_zero A B ε hi] at hx
      split_ifs at hx
      · rw [toSet_horizFree2D A B ε hi (Nat.zero_le Q)] at hx; exact hx.1
      · simp at hx
    | succ i' =>
      rw [syncConstReachH_succ_zero A B ε hi] at hx
      split_ifs at hx
      · rw [toSet_horizFree2D A B ε hi (Nat.zero_le Q)] at hx; exact hx.1
      · simp at hx
  | succ j' =>
    rw [syncConstReachH_succ_right A B ε hi j', ClosedIccOpt.mem_toSet_propagateEdge,
      toSet_horizFree2D A B ε hi hj] at hx
    exact hx.1.1

/-- `syncConstReachV` always lies inside `[j, j + 1]`. -/
theorem syncConstReachV_subset_Icc {P Q T : ℕ} (A : QuadMesh P T E) (B : QuadMesh Q T E) (ε : ℝ)
    {i j : ℕ} (hi : i ≤ P) (hj : j < Q) :
    (syncConstReachV A B ε i j).toSet ⊆ Set.Icc (j : ℝ) ((j : ℝ) + 1) := by
  intro y hy
  cases i with
  | zero =>
    cases j with
    | zero =>
      rw [syncConstReachV_zero_zero A B ε hj] at hy
      split_ifs at hy
      · rw [toSet_vertFree2D A B ε (Nat.zero_le P) hj] at hy; exact hy.1
      · simp at hy
    | succ j' =>
      rw [syncConstReachV_zero_succ A B ε hj] at hy
      split_ifs at hy
      · rw [toSet_vertFree2D A B ε (Nat.zero_le P) hj] at hy; exact hy.1
      · simp at hy
  | succ i' =>
    rw [syncConstReachV_succ_left A B ε i' hj, ClosedIccOpt.mem_toSet_propagateEdge,
      toSet_vertFree2D A B ε hi hj] at hy
    exact hy.1.1

/-- Convex combination of two elements of a `ClosedIccOpt` stays in that `ClosedIccOpt`. -/
private theorem mem_toSet_convex {I : ClosedIccOpt} {a b u : ℝ}
    (ha : a ∈ I.toSet) (hb : b ∈ I.toSet) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    (1 - u) * a + u * b ∈ I.toSet := by
  cases I with
  | empty => simp at ha
  | interval lo hi hle =>
    simp only [ClosedIccOpt.toSet_interval, Set.mem_Icc] at ha hb ⊢
    exact ⟨by nlinarith [hu.1, hu.2], by nlinarith [hu.1, hu.2]⟩

/-- Simultaneous exactness of `syncConstReachH` and `syncConstReachV` with `Reachable2D`, proved
by induction on `i + j`. -/
theorem syncConstReach_iff_reachable2D {P Q T : ℕ} (A : QuadMesh P T E) (B : QuadMesh Q T E)
    (ε : ℝ) :
    ∀ n : ℕ, ∀ i j : ℕ, i + j = n →
      (i < P → j ≤ Q → ∀ x : ℝ, x ∈ Set.Icc (i : ℝ) ((i : ℝ) + 1) →
        (x ∈ (syncConstReachH A B ε i j).toSet ↔ Reachable2D A B ε x (j : ℝ))) ∧
      (i ≤ P → j < Q → ∀ y : ℝ, y ∈ Set.Icc (j : ℝ) ((j : ℝ) + 1) →
        (y ∈ (syncConstReachV A B ε i j).toSet ↔ Reachable2D A B ε (i : ℝ) y)) := by
  intro n
  induction n with
  | zero =>
    intro i j hij
    have hi0 : i = 0 := by omega
    have hj0 : j = 0 := by omega
    subst hi0; subst hj0
    constructor
    · intro hP _ x hx
      rw [syncConstReachH_zero_zero A B ε hP]
      split_ifs with h0
      · rw [toSet_horizFree2D A B ε hP (Nat.zero_le Q)]
        simp only [Set.mem_ofPred_eq, Nat.cast_zero]
        constructor
        · rintro ⟨_, hxmem⟩
          refine ((reachable2D_zero_iff A B ε).mpr h0).trans_segment (by simpa using hx.1)
            le_rfl fun u hu => ?_
          have hmem0 : (0 : ℝ) ∈ (horizFree2D A B ε 0 0 hP).toSet := by
            rw [toSet_horizFree2D A B ε hP (Nat.zero_le Q)]
            exact ⟨⟨by simp, by norm_num⟩, by simpa using h0⟩
          have hmemx : x ∈ (horizFree2D A B ε 0 0 hP).toSet := by
            rw [toSet_horizFree2D A B ε hP (Nat.zero_le Q)]
            exact ⟨by simpa using hx, by simpa using hxmem⟩
          have hu_in := mem_toSet_convex hmem0 hmemx hu
          rw [toSet_horizFree2D A B ε hP (Nat.zero_le Q)] at hu_in
          simpa using hu_in.2
        · rintro ⟨γ, _, _, _, _, h1, hmem⟩
          exact ⟨by simpa using hx, by simpa [h1] using hmem (paramEnd 1)⟩
      · simp only [ClosedIccOpt.toSet_empty, Set.mem_empty_iff_false, false_iff]
        rintro ⟨γ, _, _, _, hzero, _, hmem⟩
        exact h0 (hzero ▸ hmem (paramZero 1))
    · intro _ hQ y hy
      rw [syncConstReachV_zero_zero A B ε hQ]
      split_ifs with h0
      · rw [toSet_vertFree2D A B ε (Nat.zero_le P) hQ]
        simp only [Set.mem_ofPred_eq, Nat.cast_zero]
        constructor
        · rintro ⟨_, hymem⟩
          refine ((reachable2D_zero_iff A B ε).mpr h0).trans_segment le_rfl (by simpa using hy.1)
            fun u hu => ?_
          have hmem0 : (0 : ℝ) ∈ (vertFree2D A B ε 0 0 hQ).toSet := by
            rw [toSet_vertFree2D A B ε (Nat.zero_le P) hQ]
            exact ⟨⟨by simp, by norm_num⟩, by simpa using h0⟩
          have hmemy : y ∈ (vertFree2D A B ε 0 0 hQ).toSet := by
            rw [toSet_vertFree2D A B ε (Nat.zero_le P) hQ]
            exact ⟨by simpa using hy, by simpa using hymem⟩
          have hu_in := mem_toSet_convex hmem0 hmemy hu
          rw [toSet_vertFree2D A B ε (Nat.zero_le P) hQ] at hu_in
          simpa using hu_in.2
        · rintro ⟨γ, _, _, _, _, h1, hmem⟩
          exact ⟨by simpa using hy, by simpa [h1] using hmem (paramEnd 1)⟩
      · simp only [ClosedIccOpt.toSet_empty, Set.mem_empty_iff_false, false_iff]
        rintro ⟨γ, _, _, _, hzero, _, hmem⟩
        exact h0 (hzero ▸ hmem (paramZero 1))
  | succ n ih =>
    intro i j hij
    constructor
    · intro hi hj x hx
      cases j with
      | zero =>
        cases i with
        | zero => omega
        | succ i' =>
          have ih_prev := (ih i' 0 (by omega)).1 (Nat.lt_of_succ_lt hi) (Nat.zero_le Q)
          rw [syncConstReachH_succ_zero A B ε hi]
          split_ifs with hprev
          · rw [toSet_horizFree2D A B ε hi (Nat.zero_le Q)]
            simp only [Set.mem_ofPred_eq, Nat.cast_zero]
            constructor
            · rintro ⟨_, hxmem⟩
              have hreach_i : Reachable2D A B ε ((i' + 1 : ℕ) : ℝ) 0 := by
                have := (ih_prev ((i' + 1 : ℕ) : ℝ)
                  ⟨by push_cast; linarith, by push_cast; linarith⟩).mp hprev
                simpa using this
              refine hreach_i.trans_segment hx.1 le_rfl fun u hu => ?_
              have hmem0 : ((i' + 1 : ℕ) : ℝ) ∈ (horizFree2D A B ε (i' + 1) 0 hi).toSet := by
                rw [toSet_horizFree2D A B ε hi (Nat.zero_le Q)]
                rcases hreach_i with ⟨γ, _, _, _, _, h1, hmem⟩
                exact ⟨⟨le_rfl, by linarith⟩, by simpa [h1] using hmem (paramEnd 1)⟩
              have hmemx : x ∈ (horizFree2D A B ε (i' + 1) 0 hi).toSet := by
                rw [toSet_horizFree2D A B ε hi (Nat.zero_le Q)]
                exact ⟨hx, by simpa using hxmem⟩
              have hu_in := mem_toSet_convex hmem0 hmemx hu
              rw [toSet_horizFree2D A B ε hi (Nat.zero_le Q)] at hu_in
              simpa using hu_in.2
            · rintro ⟨γ, _, _, _, _, h1, hmem⟩
              exact ⟨hx, by simpa [h1] using hmem (paramEnd 1)⟩
          · simp only [ClosedIccOpt.toSet_empty, Set.mem_empty_iff_false, false_iff]
            intro hreach
            rcases hreach with ⟨γ, hcont, hm1, hm2, h0, h1, hmem⟩
            have hIVT : ((i' + 1 : ℕ) : ℝ) ∈ Set.Icc (γ (paramZero 1)).1 (γ (paramEnd 1)).1 := by
              rw [h0, h1]; exact ⟨Nat.cast_nonneg _, hx.1⟩
            have hcont' : ContinuousOn (fun s : ℝ =>
                (γ ⟨max 0 (min 1 s), le_max_left _ _, by simp⟩).1) (Set.Icc (0 : ℝ) 1) :=
              (continuous_fst.comp (hcont.comp (Continuous.subtype_mk
                (continuous_const.max (continuous_const.min continuous_id)) _))).continuousOn
            have h0eq : (γ ⟨max 0 (min 1 0), le_max_left _ _, by simp⟩).1 =
                (γ (paramZero 1)).1 := by
              congr 2; apply Subtype.ext; simp
            have h1eq : (γ ⟨max 0 (min 1 1), le_max_left _ _, by simp⟩).1 =
                (γ (paramEnd 1)).1 := by
              congr 2; apply Subtype.ext; simp
            obtain ⟨r, hr, hreq⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1) hcont'
              (by rwa [h0eq, h1eq])
            let sr : ParamIcc 1 := ⟨r, hr.1, by simpa using hr.2⟩
            have hsreq : (γ sr).1 = ((i' + 1 : ℕ) : ℝ) := by
              have hclamp : (⟨max 0 (min 1 r), le_max_left _ _, by simp⟩ : ParamIcc 1) = sr := by
                apply Subtype.ext; simp [sr, min_eq_right hr.2, max_eq_right hr.1]
              simpa [hclamp] using hreq
            have hy0 : (γ sr).2 = 0 := by
              have hlo : (0 : ℝ) ≤ (γ sr).2 := by
                have := hm2 (paramZero_le sr); simpa [h0] using this
              have hhi : (γ sr).2 ≤ 0 := by
                have := hm2 (le_paramEnd sr); simpa [h1] using this
              exact le_antisymm hhi hlo
            have hreach_i : Reachable2D A B ε ((i' + 1 : ℕ) : ℝ) 0 := by
              simpa [hsreq, hy0] using reachable2D_prefix hcont hm1 hm2 h0 hmem sr
            exact hprev ((ih_prev ((i' + 1 : ℕ) : ℝ)
              ⟨by push_cast; linarith, by push_cast; linarith⟩).mpr (by simpa using hreach_i))
      | succ j' =>
        have hj' : j' < Q := by omega
        have ihH := (ih i j' (by omega)).1 hi (le_of_lt hj')
        have ihV := (ih i j' (by omega)).2 (le_of_lt hi) hj'
        rw [syncConstReachH_succ_right A B ε hi j', ClosedIccOpt.mem_toSet_propagateEdge,
          toSet_horizFree2D A B ε hi hj]
        simp only [Set.mem_ofPred_eq]
        constructor
        · rintro ⟨⟨_, hxmem⟩, hV | ⟨x₀, hx₀, hx₀x⟩⟩
          · obtain ⟨y₀, hy₀⟩ := hV
            have hy₀_in := syncConstReachV_subset_Icc A B ε (le_of_lt hi) hj' hy₀
            have hreachV := (ihV y₀ hy₀_in).mp hy₀
            have hp₁ : ((i : ℝ), y₀) ∈ freeSpaceCell2D A B ε i j' := by
              rw [mem_freeSpaceCell2D_iff]
              rcases hreachV with ⟨γ, _, _, _, _, h1, hmem⟩
              exact ⟨⟨le_rfl, by linarith⟩, hy₀_in, by simpa [h1] using hmem (paramEnd 1)⟩
            have hp₂ : (x, ((j' + 1 : ℕ) : ℝ)) ∈ freeSpaceCell2D A B ε i j' := by
              rw [mem_freeSpaceCell2D_iff]
              exact ⟨hx, ⟨by push_cast; linarith, by push_cast; linarith⟩, hxmem⟩
            exact hreachV.trans_cell hi hj' hx.1 (by push_cast; exact hy₀_in.2) hp₁ hp₂
          · have hx₀_in := syncConstReachH_subset_Icc A B ε hi (le_of_lt hj') hx₀
            have hreachH := (ihH x₀ hx₀_in).mp hx₀
            have hp₁ : (x₀, (j' : ℝ)) ∈ freeSpaceCell2D A B ε i j' := by
              rw [mem_freeSpaceCell2D_iff]
              rcases hreachH with ⟨γ, _, _, _, _, h1, hmem⟩
              exact ⟨hx₀_in, ⟨le_rfl, by linarith⟩, by simpa [h1] using hmem (paramEnd 1)⟩
            have hp₂ : (x, ((j' + 1 : ℕ) : ℝ)) ∈ freeSpaceCell2D A B ε i j' := by
              rw [mem_freeSpaceCell2D_iff]
              exact ⟨hx, ⟨by push_cast; linarith, by push_cast; linarith⟩, hxmem⟩
            exact hreachH.trans_cell hi hj' hx₀x (by push_cast; linarith) hp₁ hp₂
        · intro hreach
          have hxmem : (x, ((j' + 1 : ℕ) : ℝ)) ∈ freeSpace2D A B ε := by
            rcases hreach with ⟨γ, _, _, _, _, h1, hmem⟩
            exact h1 ▸ hmem (paramEnd 1)
          refine ⟨⟨hx, hxmem⟩, ?_⟩
          rcases exists_cell_entry hx.1 (by push_cast; linarith : (j' : ℝ) ≤ ((j' + 1 : ℕ) : ℝ))
              hreach with ⟨y₀, hy₀, hreachV⟩ | ⟨x₀, hx₀, hreachH⟩
          · exact Or.inl ⟨y₀, (ihV y₀ ⟨hy₀.1, by push_cast at hy₀; exact hy₀.2⟩).mpr hreachV⟩
          · exact Or.inr ⟨x₀, (ihH x₀ ⟨hx₀.1, hx₀.2.trans hx.2⟩).mpr hreachH, hx₀.2⟩
    · intro hi hj y hy
      cases i with
      | zero =>
        cases j with
        | zero => omega
        | succ j' =>
          have ih_prev := (ih 0 j' (by omega)).2 (Nat.zero_le P) (Nat.lt_of_succ_lt hj)
          rw [syncConstReachV_zero_succ A B ε hj]
          split_ifs with hprev
          · rw [toSet_vertFree2D A B ε (Nat.zero_le P) hj]
            simp only [Set.mem_ofPred_eq, Nat.cast_zero]
            constructor
            · rintro ⟨_, hymem⟩
              have hreach_j : Reachable2D A B ε 0 ((j' + 1 : ℕ) : ℝ) := by
                have := (ih_prev ((j' + 1 : ℕ) : ℝ)
                  ⟨by push_cast; linarith, by push_cast; linarith⟩).mp hprev
                simpa using this
              refine hreach_j.trans_segment le_rfl hy.1 fun u hu => ?_
              have hmem0 : ((j' + 1 : ℕ) : ℝ) ∈ (vertFree2D A B ε 0 (j' + 1) hj).toSet := by
                rw [toSet_vertFree2D A B ε (Nat.zero_le P) hj]
                rcases hreach_j with ⟨γ, _, _, _, _, h1, hmem⟩
                exact ⟨⟨le_rfl, by linarith⟩, by simpa [h1] using hmem (paramEnd 1)⟩
              have hmemy : y ∈ (vertFree2D A B ε 0 (j' + 1) hj).toSet := by
                rw [toSet_vertFree2D A B ε (Nat.zero_le P) hj]
                exact ⟨hy, by simpa using hymem⟩
              have hu_in := mem_toSet_convex hmem0 hmemy hu
              rw [toSet_vertFree2D A B ε (Nat.zero_le P) hj] at hu_in
              simpa using hu_in.2
            · rintro ⟨γ, _, _, _, _, h1, hmem⟩
              exact ⟨hy, by simpa [h1] using hmem (paramEnd 1)⟩
          · simp only [ClosedIccOpt.toSet_empty, Set.mem_empty_iff_false, false_iff]
            intro hreach
            rcases hreach with ⟨γ, hcont, hm1, hm2, h0, h1, hmem⟩
            have hIVT : ((j' + 1 : ℕ) : ℝ) ∈ Set.Icc (γ (paramZero 1)).2 (γ (paramEnd 1)).2 := by
              rw [h0, h1]; exact ⟨Nat.cast_nonneg _, hy.1⟩
            have hcont' : ContinuousOn (fun s : ℝ =>
                (γ ⟨max 0 (min 1 s), le_max_left _ _, by simp⟩).2) (Set.Icc (0 : ℝ) 1) :=
              (continuous_snd.comp (hcont.comp (Continuous.subtype_mk
                (continuous_const.max (continuous_const.min continuous_id)) _))).continuousOn
            have h0eq : (γ ⟨max 0 (min 1 0), le_max_left _ _, by simp⟩).2 =
                (γ (paramZero 1)).2 := by
              congr 2; apply Subtype.ext; simp
            have h1eq : (γ ⟨max 0 (min 1 1), le_max_left _ _, by simp⟩).2 =
                (γ (paramEnd 1)).2 := by
              congr 2; apply Subtype.ext; simp
            obtain ⟨r, hr, hreq⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1) hcont'
              (by rwa [h0eq, h1eq])
            let sr : ParamIcc 1 := ⟨r, hr.1, by simpa using hr.2⟩
            have hsreq : (γ sr).2 = ((j' + 1 : ℕ) : ℝ) := by
              have hclamp : (⟨max 0 (min 1 r), le_max_left _ _, by simp⟩ : ParamIcc 1) = sr := by
                apply Subtype.ext; simp [sr, min_eq_right hr.2, max_eq_right hr.1]
              simpa [hclamp] using hreq
            have hx0 : (γ sr).1 = 0 := by
              have hlo : (0 : ℝ) ≤ (γ sr).1 := by
                have := hm1 (paramZero_le sr); simpa [h0] using this
              have hhi : (γ sr).1 ≤ 0 := by
                have := hm1 (le_paramEnd sr); simpa [h1] using this
              exact le_antisymm hhi hlo
            have hreach_j : Reachable2D A B ε 0 ((j' + 1 : ℕ) : ℝ) := by
              simpa [hsreq, hx0] using reachable2D_prefix hcont hm1 hm2 h0 hmem sr
            exact hprev ((ih_prev ((j' + 1 : ℕ) : ℝ)
              ⟨by push_cast; linarith, by push_cast; linarith⟩).mpr (by simpa using hreach_j))
      | succ i' =>
        have hi' : i' < P := by omega
        have ihH := (ih i' j (by omega)).1 hi' (le_of_lt hj)
        have ihV := (ih i' j (by omega)).2 (le_of_lt hi') hj
        rw [syncConstReachV_succ_left A B ε i' hj, ClosedIccOpt.mem_toSet_propagateEdge,
          toSet_vertFree2D A B ε hi hj]
        simp only [Set.mem_ofPred_eq]
        constructor
        · rintro ⟨⟨_, hymem⟩, hH | ⟨y₀, hy₀, hy₀y⟩⟩
          · obtain ⟨x₀, hx₀⟩ := hH
            have hx₀_in := syncConstReachH_subset_Icc A B ε hi' (le_of_lt hj) hx₀
            have hreachH := (ihH x₀ hx₀_in).mp hx₀
            have hp₁ : (x₀, (j : ℝ)) ∈ freeSpaceCell2D A B ε i' j := by
              rw [mem_freeSpaceCell2D_iff]
              rcases hreachH with ⟨γ, _, _, _, _, h1, hmem⟩
              exact ⟨hx₀_in, ⟨le_rfl, by linarith⟩, by simpa [h1] using hmem (paramEnd 1)⟩
            have hp₂ : (((i' + 1 : ℕ) : ℝ), y) ∈ freeSpaceCell2D A B ε i' j := by
              rw [mem_freeSpaceCell2D_iff]
              exact ⟨⟨by push_cast; linarith, by push_cast; linarith⟩, hy, hymem⟩
            exact hreachH.trans_cell hi' hj (by push_cast; exact hx₀_in.2) hy.1 hp₁ hp₂
          · have hy₀_in := syncConstReachV_subset_Icc A B ε (le_of_lt hi') hj hy₀
            have hreachV := (ihV y₀ hy₀_in).mp hy₀
            have hp₁ : ((i' : ℝ), y₀) ∈ freeSpaceCell2D A B ε i' j := by
              rw [mem_freeSpaceCell2D_iff]
              rcases hreachV with ⟨γ, _, _, _, _, h1, hmem⟩
              exact ⟨⟨le_rfl, by linarith⟩, hy₀_in, by simpa [h1] using hmem (paramEnd 1)⟩
            have hp₂ : (((i' + 1 : ℕ) : ℝ), y) ∈ freeSpaceCell2D A B ε i' j := by
              rw [mem_freeSpaceCell2D_iff]
              exact ⟨⟨by push_cast; linarith, by push_cast; linarith⟩, hy, hymem⟩
            exact hreachV.trans_cell hi' hj (by push_cast; linarith) hy₀y hp₁ hp₂
        · intro hreach
          have hymem : (((i' + 1 : ℕ) : ℝ), y) ∈ freeSpace2D A B ε := by
            rcases hreach with ⟨γ, _, _, _, _, h1, hmem⟩
            exact h1 ▸ hmem (paramEnd 1)
          refine ⟨⟨hy, hymem⟩, ?_⟩
          rcases exists_cell_entry (by push_cast; linarith : (i' : ℝ) ≤ ((i' + 1 : ℕ) : ℝ)) hy.1
              hreach with ⟨y₀, hy₀, hreachV⟩ | ⟨x₀, hx₀, hreachH⟩
          · exact Or.inr ⟨y₀, (ihV y₀ ⟨hy₀.1, hy₀.2.trans hy.2⟩).mpr hreachV, hy₀.2⟩
          · exact Or.inl ⟨x₀, (ihH x₀ ⟨hx₀.1, by push_cast at hx₀; exact hx₀.2⟩).mpr hreachH⟩

/-- `Reachable2D A B ε P Q` is equivalent to the existence of a `BimonotonePath P Q` of cost
at most `ε`. -/
theorem reachable2D_end_iff_bimonotone {P Q T : ℕ} (A : QuadMesh P T E) (B : QuadMesh Q T E)
    (ε : ℝ) :
    Reachable2D A B ε P Q ↔ ∃ γ : BimonotonePath P Q, bimonotoneSyncConstCost A B γ ≤ ε := by
  constructor
  · rintro ⟨γ, hcont, hm1, hm2, h0, h1, hmem⟩
    refine ⟨⟨fun s => (γ s).1, fun s => (γ s).2, continuous_fst.comp hcont,
      continuous_snd.comp hcont, hm1, hm2, by simp [h0], by simp [h0],
      by simp [h1], by simp [h1]⟩, ?_⟩
    rw [bimonotoneSyncConstCost_le_iff]
    intro s t
    have hs := hmem s
    rw [mem_freeSpace2D_iff] at hs
    exact hs.2.2 t.1 t.2
  · rintro ⟨γ, hcost⟩
    refine ⟨fun s => (γ.fst s, γ.snd s), γ.fst_continuous.prodMk γ.snd_continuous,
      γ.mono_fst, γ.mono_snd, Prod.ext γ.fst_zero γ.snd_zero, Prod.ext γ.fst_one γ.snd_one,
      fun s => ?_⟩
    rw [mem_freeSpace2D_iff]
    exact ⟨γ.fst_mem s, γ.snd_mem s, fun t ht =>
      (bimonotoneSyncConstCost_le_iff A B γ).mp hcost s ⟨t, ht⟩⟩

/-! ### Monotonicity and Cantor Right-Continuity of the DP -/

/-- Monotonicity of `syncConstReachH` and `syncConstReachV` in `ε`. -/
theorem syncConstReach_mono {P Q T : ℕ} (A : QuadMesh P T E) (B : QuadMesh Q T E)
    {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) :
    ∀ n i j : ℕ, i + j = n →
      (i < P → j ≤ Q →
        (syncConstReachH A B ε₁ i j).toSet ⊆ (syncConstReachH A B ε₂ i j).toSet) ∧
      (i ≤ P → j < Q →
        (syncConstReachV A B ε₁ i j).toSet ⊆ (syncConstReachV A B ε₂ i j).toSet) := by
  intro n i j hij
  constructor
  · intro hi hj x hx
    have hsub := syncConstReachH_subset_Icc A B ε₁ hi hj hx
    have h1 := (syncConstReach_iff_reachable2D A B ε₁ n i j hij).1 hi hj x hsub
    have h2 := (syncConstReach_iff_reachable2D A B ε₂ n i j hij).1 hi hj x hsub
    rcases h1.mp hx with ⟨γ, hc, hm1, hm2, h0, hend, hmem⟩
    exact h2.mpr ⟨γ, hc, hm1, hm2, h0, hend, fun s => freeSpace2D_mono A B hε (hmem s)⟩
  · intro hi hj y hy
    have hsub := syncConstReachV_subset_Icc A B ε₁ hi hj hy
    have h1 := (syncConstReach_iff_reachable2D A B ε₁ n i j hij).2 hi hj y hsub
    have h2 := (syncConstReach_iff_reachable2D A B ε₂ n i j hij).2 hi hj y hsub
    rcases h1.mp hy with ⟨γ, hc, hm1, hm2, h0, hend, hmem⟩
    exact h2.mpr ⟨γ, hc, hm1, hm2, h0, hend, fun s => freeSpace2D_mono A B hε (hmem s)⟩

/-- Decreasing threshold sequence `ε + 1 / (k + 1)` converging down to `ε`. -/
noncomputable def epsSeq (ε : ℝ) (k : ℕ) : ℝ := ε + 1 / ((k : ℝ) + 1)

/-- Formula for `epsSeq`. -/
theorem epsSeq_eq (ε : ℝ) (k : ℕ) : epsSeq ε k = ε + 1 / ((k : ℝ) + 1) := by
  rw [epsSeq]

/-- `epsSeq ε k` is strictly greater than `ε`. -/
theorem lt_epsSeq (ε : ℝ) (k : ℕ) : ε < epsSeq ε k := by
  rw [epsSeq_eq]; linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity]

/-- `epsSeq ε` is antitone. -/
theorem epsSeq_antitone (ε : ℝ) : Antitone (epsSeq ε) := by
  intro m n hmn
  unfold epsSeq
  have h1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have h2 : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hmn 1
  linarith [one_div_le_one_div_of_le h1 h2]

/-- `a ≤ ε` iff `a ≤ epsSeq ε k` for every `k : ℕ`. -/
theorem le_iff_forall_epsSeq {a ε : ℝ} : a ≤ ε ↔ ∀ k : ℕ, a ≤ epsSeq ε k := by
  constructor
  · intro h k
    have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    unfold epsSeq; linarith
  · intro h
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hδ
    have := h k
    unfold epsSeq at this
    linarith

/-- Right-continuity of `freeSpace2D` along `epsSeq ε`. -/
theorem freeSpace2D_eq_iInter_epsSeq {P Q T : ℕ} (A : QuadMesh P T E) (B : QuadMesh Q T E)
    (ε : ℝ) : freeSpace2D A B ε = ⋂ k : ℕ, freeSpace2D A B (epsSeq ε k) := by
  ext ⟨x, y⟩
  simp only [Set.mem_iInter, mem_freeSpace2D_iff]
  constructor
  · rintro ⟨hx, hy, h⟩ k
    exact ⟨hx, hy, fun t ht => (le_iff_forall_epsSeq.mp (h t ht)) k⟩
  · intro h
    exact ⟨(h 0).1, (h 0).2.1, fun t ht => le_iff_forall_epsSeq.mpr fun k => (h k).2.2 t ht⟩

private theorem horizFree2D_eq_iInter_epsSeq {P Q T : ℕ} (A : QuadMesh P T E) (B : QuadMesh Q T E)
    (ε : ℝ) {i j : ℕ} (hi : i < P) (hj : j ≤ Q) :
    (horizFree2D A B ε i j hi).toSet = ⋂ k : ℕ, (horizFree2D A B (epsSeq ε k) i j hi).toSet := by
  ext x
  simp only [Set.mem_iInter, toSet_horizFree2D A B _ hi hj, Set.mem_ofPred_eq]
  rw [freeSpace2D_eq_iInter_epsSeq]
  simp only [Set.mem_iInter]
  exact ⟨fun ⟨hx, hm⟩ k => ⟨hx, hm k⟩, fun h => ⟨(h 0).1, fun k => (h k).2⟩⟩

private theorem vertFree2D_eq_iInter_epsSeq {P Q T : ℕ} (A : QuadMesh P T E) (B : QuadMesh Q T E)
    (ε : ℝ) {i j : ℕ} (hi : i ≤ P) (hj : j < Q) :
    (vertFree2D A B ε i j hj).toSet = ⋂ k : ℕ, (vertFree2D A B (epsSeq ε k) i j hj).toSet := by
  ext y
  simp only [Set.mem_iInter, toSet_vertFree2D A B _ hi hj, Set.mem_ofPred_eq]
  rw [freeSpace2D_eq_iInter_epsSeq]
  simp only [Set.mem_iInter]
  exact ⟨fun ⟨hy, hm⟩ k => ⟨hy, hm k⟩, fun h => ⟨(h 0).1, fun k => (h k).2⟩⟩

/-- Cantor right-continuity of `syncConstReachH` and `syncConstReachV` along `epsSeq ε`. -/
theorem syncConstReach_eq_iInter_epsSeq {P Q T : ℕ} (A : QuadMesh P T E) (B : QuadMesh Q T E)
    (ε : ℝ) :
    ∀ n i j : ℕ, i + j = n →
      (i < P → j ≤ Q →
        (syncConstReachH A B ε i j).toSet =
          ⋂ k : ℕ, (syncConstReachH A B (epsSeq ε k) i j).toSet) ∧
      (i ≤ P → j < Q →
        (syncConstReachV A B ε i j).toSet =
          ⋂ k : ℕ, (syncConstReachV A B (epsSeq ε k) i j).toSet) := by
  intro n
  induction n with
  | zero =>
    intro i j hij
    have hi0 : i = 0 := by omega
    have hj0 : j = 0 := by omega
    subst hi0; subst hj0
    have h0_iff : (0, 0) ∈ freeSpace2D A B ε ↔
        ∀ k : ℕ, (0, 0) ∈ freeSpace2D A B (epsSeq ε k) := by
      rw [freeSpace2D_eq_iInter_epsSeq, Set.mem_iInter]
    constructor
    · intro hP _
      rw [syncConstReachH_zero_zero A B ε hP]
      simp_rw [syncConstReachH_zero_zero A B _ hP]
      by_cases h0 : (0, 0) ∈ freeSpace2D A B ε
      · have hall : ∀ k, (0, 0) ∈ freeSpace2D A B (epsSeq ε k) := h0_iff.mp h0
        simp only [h0, hall, ↓reduceIte]
        exact horizFree2D_eq_iInter_epsSeq A B ε hP (Nat.zero_le Q)
      · have hex : ∃ k, (0, 0) ∉ freeSpace2D A B (epsSeq ε k) := by
          by_contra hall; push Not at hall; exact h0 (h0_iff.mpr hall)
        obtain ⟨k, hk⟩ := hex
        ext x
        simp only [h0, ↓reduceIte, ClosedIccOpt.toSet_empty, Set.mem_empty_iff_false,
          Set.mem_iInter, false_iff]
        intro hmem
        have := hmem k
        simp [hk] at this
    · intro _ hQ
      rw [syncConstReachV_zero_zero A B ε hQ]
      simp_rw [syncConstReachV_zero_zero A B _ hQ]
      by_cases h0 : (0, 0) ∈ freeSpace2D A B ε
      · have hall : ∀ k, (0, 0) ∈ freeSpace2D A B (epsSeq ε k) := h0_iff.mp h0
        simp only [h0, hall, ↓reduceIte]
        exact vertFree2D_eq_iInter_epsSeq A B ε (Nat.zero_le P) hQ
      · have hex : ∃ k, (0, 0) ∉ freeSpace2D A B (epsSeq ε k) := by
          by_contra hall; push Not at hall; exact h0 (h0_iff.mpr hall)
        obtain ⟨k, hk⟩ := hex
        ext y
        simp only [h0, ↓reduceIte, ClosedIccOpt.toSet_empty, Set.mem_empty_iff_false,
          Set.mem_iInter, false_iff]
        intro hmem
        have := hmem k
        simp [hk] at this
  | succ n ih =>
    intro i j hij
    constructor
    · intro hi hj
      cases j with
      | zero =>
        cases i with
        | zero => omega
        | succ i' =>
          have hprev := (ih i' 0 (by omega)).1 (Nat.lt_of_succ_lt hi) (Nat.zero_le Q)
          have hmem_iff : ((i' + 1 : ℕ) : ℝ) ∈ (syncConstReachH A B ε i' 0).toSet ↔
              ∀ k, ((i' + 1 : ℕ) : ℝ) ∈ (syncConstReachH A B (epsSeq ε k) i' 0).toSet := by
            rw [hprev, Set.mem_iInter]
          rw [syncConstReachH_succ_zero A B ε hi]
          simp_rw [syncConstReachH_succ_zero A B _ hi]
          by_cases hp : ((i' + 1 : ℕ) : ℝ) ∈ (syncConstReachH A B ε i' 0).toSet
          · have hall := hmem_iff.mp hp
            simp only [hp, hall, ↓reduceIte]
            exact horizFree2D_eq_iInter_epsSeq A B ε hi (Nat.zero_le Q)
          · have hex : ∃ k, ((i' + 1 : ℕ) : ℝ) ∉
                (syncConstReachH A B (epsSeq ε k) i' 0).toSet := by
              by_contra hall; push Not at hall; exact hp (hmem_iff.mpr hall)
            obtain ⟨k, hk⟩ := hex
            ext x
            simp only [hp, ↓reduceIte, ClosedIccOpt.toSet_empty, Set.mem_empty_iff_false,
              Set.mem_iInter, false_iff]
            intro hmem
            have hmk := hmem k
            simp only [hk, ↓reduceIte, ClosedIccOpt.toSet_empty, Set.mem_empty_iff_false] at hmk
      | succ j' =>
        have hj' : j' < Q := by omega
        rw [syncConstReachH_succ_right A B ε hi j']
        simp_rw [syncConstReachH_succ_right A B _ hi j']
        refine ClosedIccOpt.iInter_propagateEdge
          (fun a b hab => by
            simp only [toSet_horizFree2D A B _ hi hj]
            exact fun x ⟨hx, hm⟩ => ⟨hx, freeSpace2D_mono A B (epsSeq_antitone ε hab) hm⟩)
          (fun a b hab => (syncConstReach_mono A B (epsSeq_antitone ε hab) n i j'
            (by omega)).2 (le_of_lt hi) hj')
          (fun a b hab => (syncConstReach_mono A B (epsSeq_antitone ε hab) n i j'
            (by omega)).1 hi (le_of_lt hj'))
          (horizFree2D_eq_iInter_epsSeq A B ε hi hj)
          ((ih i j' (by omega)).2 (le_of_lt hi) hj')
          ((ih i j' (by omega)).1 hi (le_of_lt hj'))
    · intro hi hj
      cases i with
      | zero =>
        cases j with
        | zero => omega
        | succ j' =>
          have hprev := (ih 0 j' (by omega)).2 (Nat.zero_le P) (Nat.lt_of_succ_lt hj)
          have hmem_iff : ((j' + 1 : ℕ) : ℝ) ∈ (syncConstReachV A B ε 0 j').toSet ↔
              ∀ k, ((j' + 1 : ℕ) : ℝ) ∈ (syncConstReachV A B (epsSeq ε k) 0 j').toSet := by
            rw [hprev, Set.mem_iInter]
          rw [syncConstReachV_zero_succ A B ε hj]
          simp_rw [syncConstReachV_zero_succ A B _ hj]
          by_cases hp : ((j' + 1 : ℕ) : ℝ) ∈ (syncConstReachV A B ε 0 j').toSet
          · have hall := hmem_iff.mp hp
            simp only [hp, hall, ↓reduceIte]
            exact vertFree2D_eq_iInter_epsSeq A B ε (Nat.zero_le P) hj
          · have hex : ∃ k, ((j' + 1 : ℕ) : ℝ) ∉
                (syncConstReachV A B (epsSeq ε k) 0 j').toSet := by
              by_contra hall; push Not at hall; exact hp (hmem_iff.mpr hall)
            obtain ⟨k, hk⟩ := hex
            ext y
            simp only [hp, ↓reduceIte, ClosedIccOpt.toSet_empty, Set.mem_empty_iff_false,
              Set.mem_iInter, false_iff]
            intro hmem
            have hmk := hmem k
            simp only [hk, ↓reduceIte, ClosedIccOpt.toSet_empty, Set.mem_empty_iff_false] at hmk
      | succ i' =>
        have hi' : i' < P := by omega
        rw [syncConstReachV_succ_left A B ε i' hj]
        simp_rw [syncConstReachV_succ_left A B _ i' hj]
        refine ClosedIccOpt.iInter_propagateEdge
          (fun a b hab => by
            simp only [toSet_vertFree2D A B _ hi hj]
            exact fun y ⟨hy, hm⟩ => ⟨hy, freeSpace2D_mono A B (epsSeq_antitone ε hab) hm⟩)
          (fun a b hab => (syncConstReach_mono A B (epsSeq_antitone ε hab) n i' j
            (by omega)).1 hi' (le_of_lt hj))
          (fun a b hab => (syncConstReach_mono A B (epsSeq_antitone ε hab) n i' j
            (by omega)).2 (le_of_lt hi') hj)
          (vertFree2D_eq_iInter_epsSeq A B ε hi hj)
          ((ih i' j (by omega)).1 hi' (le_of_lt hj))
          ((ih i' j (by omega)).2 (le_of_lt hi') hj)

/-- **Exact attainment of the bimonotone infimum** for synchronous constant Fréchet distance. -/
theorem syncConstFrechetDist_le_iff_exists_bimonotone {P Q T : ℕ} (hP : 0 < P) (hQ : 0 < Q)
    (A : QuadMesh P T E) (B : QuadMesh Q T E) (ε : ℝ) :
    syncConstFrechetDist A B ≤ ε ↔
      ∃ γ : BimonotonePath P Q, bimonotoneSyncConstCost A B γ ≤ ε := by
  rw [← reachable2D_end_iff_bimonotone]
  have hP1 : P - 1 < P := Nat.sub_lt hP Nat.zero_lt_one
  have hPin : (P : ℝ) ∈ Set.Icc ((P - 1 : ℕ) : ℝ) (((P - 1 : ℕ) : ℝ) + 1) := by
    have hcast : ((P - 1 : ℕ) : ℝ) + 1 = (P : ℝ) := by
      rw [← Nat.cast_add_one, Nat.sub_add_cancel hP]
    exact ⟨by linarith, by linarith⟩
  have hdp : ∀ ε', (P : ℝ) ∈ (syncConstReachH A B ε' (P - 1) Q).toSet ↔
      Reachable2D A B ε' P Q := fun ε' =>
    (syncConstReach_iff_reachable2D A B ε' ((P - 1) + Q) (P - 1) Q rfl).1 hP1 le_rfl (P : ℝ) hPin
  rw [← hdp ε]
  constructor
  · intro hle
    rw [(syncConstReach_eq_iInter_epsSeq A B ε ((P - 1) + Q) (P - 1) Q rfl).1 hP1 le_rfl,
      Set.mem_iInter]
    intro k
    rw [hdp (epsSeq ε k), reachable2D_end_iff_bimonotone]
    have hlt : syncConstFrechetDist A B < epsSeq ε k := by
      unfold epsSeq; linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity]
    rw [syncConstFrechetDist_eq_bimonotone hP hQ] at hlt
    have hbdd : BddBelow (Set.range fun γ : BimonotonePath P Q => bimonotoneSyncConstCost A B γ) :=
      ⟨0, fun _ ⟨γ, hγ⟩ => hγ ▸ le_trans (norm_nonneg _)
        ((bimonotoneSyncConstCost_le_iff A B γ).mp le_rfl (paramZero 1) (paramZero T))⟩
    have hne : (Set.range fun γ : BimonotonePath P Q => bimonotoneSyncConstCost A B γ).Nonempty :=
      ⟨_, ⟨BimonotonePath.ofMonoHomeomorph (MonoHomeomorph.linear hP hQ), rfl⟩⟩
    obtain ⟨_, ⟨γ, rfl⟩, hγlt⟩ := (csInf_lt_iff hbdd hne).mp hlt
    exact ⟨γ, hγlt.le⟩
  · intro hmem
    obtain ⟨γ, hγ⟩ := (reachable2D_end_iff_bimonotone A B ε).mp ((hdp ε).mp hmem)
    rw [syncConstFrechetDist_eq_bimonotone hP hQ]
    have hbdd : BddBelow (Set.range fun γ : BimonotonePath P Q => bimonotoneSyncConstCost A B γ) :=
      ⟨0, fun _ ⟨γ', hγ'⟩ => hγ' ▸ le_trans (norm_nonneg _)
        ((bimonotoneSyncConstCost_le_iff A B γ').mp le_rfl (paramZero 1) (paramZero T))⟩
    exact le_trans (csInf_le hbdd ⟨γ, rfl⟩) hγ

/-- **Section 3 (`main.tex:333`)**: Exact correctness of `syncConstDecideTimeM`. -/
theorem syncConstDecide_iff {P Q T : ℕ} (hP : 0 < P) (hQ : 0 < Q)
    (A : QuadMesh P T E) (B : QuadMesh Q T E) (ε : ℝ) :
    (syncConstDecideTimeM hP hQ A B ε).ret = true ↔ syncConstFrechetDist A B ≤ ε := by
  rw [syncConstDecideTimeM_ret_iff, syncConstFrechetDist_le_iff_exists_bimonotone hP hQ,
    ← reachable2D_end_iff_bimonotone]
  have hP1 : P - 1 < P := Nat.sub_lt hP Nat.zero_lt_one
  have hPin : (P : ℝ) ∈ Set.Icc ((P - 1 : ℕ) : ℝ) (((P - 1 : ℕ) : ℝ) + 1) := by
    have hcast : ((P - 1 : ℕ) : ℝ) + 1 = (P : ℝ) := by
      rw [← Nat.cast_add_one, Nat.sub_add_cancel hP]
    exact ⟨by linarith, by linarith⟩
  exact (syncConstReach_iff_reachable2D A B ε ((P - 1) + Q) (P - 1) Q rfl).1 hP1 le_rfl (P : ℝ) hPin

end Papers.arxiv_1507_03819
