module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akshar Varma, "Existence of k-ary Trees:
   Subtree Sizes, Heights and Depths", arXiv:1510.00958, https://arxiv.org/abs/1510.00958.
   Original paper copyright (c) 2015 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1510_00958.Defs
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.List.Range
import Mathlib.Tactic.Linarith

/-!
# Parent-Array Representation of Rooted Trees (`arXiv:1510.00958`)

This module encodes finite rooted trees as topologically ordered parent arrays `p : List ℕ`
(`p[0] = 0`, `p[i] < i` for `1 ≤ i < p.length`), computes subtree sizes, heights, depths, and
child counts directly from `p`, and proves exact correspondence with `RootedTree`.
-/

public section

namespace Papers.arxiv_1510_00958

/-! ### Parent-array definitions -/

/-- A list `p : List ℕ` is a valid topologically ordered parent array of a rooted tree iff it is
nonempty, `p[0] = 0`, and `p[i] < i` for every `1 ≤ i < p.length`. -/
@[expose] def IsValidParentArray (p : List ℕ) : Prop :=
  0 < p.length ∧ p.getD 0 0 = 0 ∧ ∀ i, 1 ≤ i → i < p.length → p.getD i 0 < i

/-- Boolean checker for `IsValidParentArray`. -/
@[expose] def checkValidParentArray (p : List ℕ) : Bool :=
  decide (0 < p.length) && (p.getD 0 0 == 0) &&
    (List.range p.length).all fun i => decide (i = 0 ∨ p.getD i 0 < i)

/-- Explicit boolean formula for `checkValidParentArray`. -/
theorem checkValidParentArray_eq_bool (p : List ℕ) :
    checkValidParentArray p =
      (decide (0 < p.length) && (p.getD 0 0 == 0) &&
        (List.range p.length).all fun i => decide (i = 0 ∨ p.getD i 0 < i)) := rfl

/-- `checkValidParentArray` decides `IsValidParentArray`. -/
theorem checkValidParentArray_eq_true_iff (p : List ℕ) :
    checkValidParentArray p = true ↔ IsValidParentArray p := by
  simp only [checkValidParentArray, IsValidParentArray, Bool.and_eq_true, decide_eq_true_eq,
    beq_iff_eq, List.all_eq_true, List.mem_range]
  constructor
  · rintro ⟨⟨h0, hp0⟩, hall⟩
    exact ⟨h0, hp0, fun i hi1 hil => by
      rcases hall i hil with hiz | hlt
      · omega
      · exact hlt⟩
  · rintro ⟨h0, hp0, hall⟩
    refine ⟨⟨h0, hp0⟩, fun i hil => ?_⟩
    by_cases hiz : i = 0
    · exact Or.inl hiz
    · exact Or.inr (hall i (by omega) hil)

/-- Subtree rooted at vertex `u` in parent array `p`. -/
@[expose] def treeOfParentsAux (p : List ℕ) (u : ℕ) : RootedTree :=
  if u < p.length then
    .node <| (List.range p.length).filterMap fun v =>
      if u < v ∧ v < p.length ∧ p.getD v 0 = u then some (treeOfParentsAux p v) else none
  else .node []
termination_by p.length - u
decreasing_by omega

/-- Unfolding equation for `treeOfParentsAux` when `u < p.length`. -/
theorem treeOfParentsAux_eq {p : List ℕ} {u : ℕ} (hu : u < p.length) :
    treeOfParentsAux p u =
      .node ((List.range p.length).filterMap fun v =>
        if u < v ∧ v < p.length ∧ p.getD v 0 = u then some (treeOfParentsAux p v) else none) := by
  rw [treeOfParentsAux]
  simp only [hu, ↓reduceIte]

/-- The rooted tree decoded from parent array `p`. -/
@[expose] def treeOfParents (p : List ℕ) : RootedTree :=
  treeOfParentsAux p 0

/-- `treeOfParents` starts decoding at root index `0`. -/
theorem treeOfParents_eq_aux (p : List ℕ) : treeOfParents p = treeOfParentsAux p 0 := rfl

/-- Preorder vertex indices in the subtree of `u` in parent array `p`. -/
@[expose] def parentIndices (p : List ℕ) (u : ℕ) : List ℕ :=
  if u < p.length then
    u :: (List.range p.length).flatMap fun v =>
      if u < v ∧ v < p.length ∧ p.getD v 0 = u then parentIndices p v else []
  else []
termination_by p.length - u
decreasing_by omega

/-- Unfolding equation for `parentIndices` when `u < p.length`. -/
theorem parentIndices_eq {p : List ℕ} {u : ℕ} (hu : u < p.length) :
    parentIndices p u =
      u :: (List.range p.length).flatMap fun v =>
        if u < v ∧ v < p.length ∧ p.getD v 0 = u then parentIndices p v else [] := by
  rw [parentIndices]
  simp only [hu, ↓reduceIte]

/-- Capped parent-pointer step (bounded by `p.length` for polynomial-time iteration). -/
@[expose] def parentStepCapped (p : List ℕ) (v : ℕ) : ℕ :=
  min (p.getD v 0) p.length

/-- Unconditional minimum formula for `parentStepCapped`. -/
theorem parentStepCapped_eq_min (p : List ℕ) (v : ℕ) :
    parentStepCapped p v = min (p.getD v 0) p.length := rfl

/-- Iterate `parentStepCapped p` `s` times starting from `v`. -/
@[expose] def parentAnc (p : List ℕ) (s v : ℕ) : ℕ :=
  (parentStepCapped p)^[s] v

/-- Zero steps of `parentAnc`. -/
@[simp]
theorem parentAnc_zero_steps (p : List ℕ) (v : ℕ) : parentAnc p 0 v = v := rfl

/-- Step equation on the outer step of `parentAnc`. -/
theorem parentAnc_succ_outer (p : List ℕ) (s v : ℕ) :
    parentAnc p (s + 1) v = parentStepCapped p (parentAnc p s v) :=
  Function.iterate_succ_apply' (parentStepCapped p) s v

/-- Step equation on the inner step of `parentAnc`. -/
theorem parentAnc_succ_inner (p : List ℕ) (s v : ℕ) :
    parentAnc p (s + 1) v = parentAnc p s (parentStepCapped p v) :=
  Function.iterate_succ_apply (parentStepCapped p) s v

/-- Boolean test: vertex `v` is in the subtree of vertex `u`. -/
@[expose] def parentIsDesc (p : List ℕ) (u v : ℕ) : Bool :=
  (List.range p.length).any fun s => parentAnc p s v == u

/-- Explicit existential-range formula for `parentIsDesc`. -/
theorem parentIsDesc_eq_any (p : List ℕ) (u v : ℕ) :
    parentIsDesc p u v = ((List.range p.length).any fun s => parentAnc p s v == u) := rfl

/-- Subtree size of vertex `u` computed from parent array `p`. -/
@[expose] def parentSubtreeSize (p : List ℕ) (u : ℕ) : ℕ :=
  (List.range p.length).countP fun v => parentIsDesc p u v

/-- Explicit count formula for `parentSubtreeSize`. -/
theorem parentSubtreeSize_eq_countP (p : List ℕ) (u : ℕ) :
    parentSubtreeSize p u = ((List.range p.length).countP fun v => parentIsDesc p u v) := rfl

/-- Depth of vertex `v` computed from parent array `p`. -/
@[expose] def parentDepth (p : List ℕ) (v : ℕ) : ℕ :=
  (List.range p.length).countP fun s => parentAnc p s v != 0

/-- Explicit count formula for `parentDepth`. -/
theorem parentDepth_eq_countP (p : List ℕ) (v : ℕ) :
    parentDepth p v = ((List.range p.length).countP fun s => parentAnc p s v != 0) := rfl

/-- Height of vertex `u` computed from parent array `p`. -/
@[expose] def parentHeight (p : List ℕ) (u : ℕ) : ℕ :=
  listMax (((List.range p.length).filter fun v => parentIsDesc p u v).map fun v =>
    parentDepth p v - parentDepth p u)

/-- Explicit maximum-depth-difference formula for `parentHeight`. -/
theorem parentHeight_eq_listMax (p : List ℕ) (u : ℕ) :
    parentHeight p u =
      listMax (((List.range p.length).filter fun v => parentIsDesc p u v).map fun v =>
        parentDepth p v - parentDepth p u) := rfl

/-- Number of direct children of vertex `u` in parent array `p`. -/
@[expose] def parentChildCount (p : List ℕ) (u : ℕ) : ℕ :=
  (List.range p.length).countP fun v => decide (u < v ∧ p.getD v 0 = u)

/-- Explicit count formula for `parentChildCount`. -/
theorem parentChildCount_eq_countP (p : List ℕ) (u : ℕ) :
    parentChildCount p u =
      ((List.range p.length).countP fun v => decide (u < v ∧ p.getD v 0 = u)) := rfl

/-! ### Correctness of parent-array attribute computation -/

/-- On a valid parent array, `parentStepCapped p v = p.getD v 0` for `v < p.length`. -/
private theorem parentStepCapped_eq {p : List ℕ} (hp : IsValidParentArray p) {v : ℕ}
    (hv : v < p.length) : parentStepCapped p v = p.getD v 0 := by
  simp only [parentStepCapped]
  by_cases hv0 : v = 0
  · subst hv0; rw [hp.2.1]; exact Nat.min_eq_left (Nat.zero_le _)
  · exact Nat.min_eq_left ((hp.2.2 v (by omega) hv).le.trans hv.le)

/-- `parentAnc p s 0 = 0` on a valid parent array. -/
private theorem parentAnc_zero {p : List ℕ} (hp : IsValidParentArray p) (s : ℕ) :
    parentAnc p s 0 = 0 := by
  induction s with
  | zero => rfl
  | succ s ih =>
    rw [parentAnc_succ_outer, ih, parentStepCapped_eq hp hp.1, hp.2.1]

/-- For `v < p.length` on a valid parent array, `parentAnc p s v < p.length` and decreases
strictly while positive. -/
private theorem parentAnc_lt_and_step {p : List ℕ} (hp : IsValidParentArray p) {v : ℕ}
    (hv : v < p.length) (s : ℕ) :
    parentAnc p s v < p.length ∧
      (parentAnc p s v = 0 → parentAnc p (s + 1) v = 0) ∧
      (0 < parentAnc p s v → parentAnc p (s + 1) v < parentAnc p s v) := by
  induction s with
  | zero =>
    refine ⟨hv, fun h0 => ?_, fun hpos => ?_⟩
    · rw [parentAnc_zero_steps] at h0
      rw [parentAnc_succ_outer, parentAnc_zero_steps, h0, parentStepCapped_eq hp hp.1, hp.2.1]
    · rw [parentAnc_zero_steps] at hpos
      rw [parentAnc_succ_outer, parentAnc_zero_steps, parentStepCapped_eq hp hv]
      exact hp.2.2 v (by omega) hv
  | succ s ih =>
    have hlt : parentAnc p (s + 1) v < p.length := by
      by_cases hz : parentAnc p s v = 0
      · rw [ih.2.1 hz]; exact hp.1
      · exact lt_trans (ih.2.2 (Nat.pos_of_ne_zero hz)) ih.1
    refine ⟨hlt, fun h0 => ?_, fun hpos => ?_⟩
    · rw [parentAnc_succ_outer, h0, parentStepCapped_eq hp hp.1, hp.2.1]
    · rw [parentAnc_succ_outer, parentStepCapped_eq hp hlt]
      exact hp.2.2 _ (by omega) hlt

/-- `parentAnc p s v ≤ v - s` on a valid parent array. -/
private theorem parentAnc_le_sub {p : List ℕ} (hp : IsValidParentArray p) {v : ℕ}
    (hv : v < p.length) (s : ℕ) : parentAnc p s v ≤ v - s := by
  induction s with
  | zero => simp
  | succ s ih =>
    have hstep := parentAnc_lt_and_step hp hv s
    by_cases hz : parentAnc p s v = 0
    · rw [hstep.2.1 hz]; omega
    · have hlt := hstep.2.2 (Nat.pos_of_ne_zero hz)
      omega

/-- Exact behavior of `parentAnc` relative to `parentDepth p v`. -/
private theorem parentAnc_pos_iff_lt_depth {p : List ℕ} (hp : IsValidParentArray p) {v : ℕ}
    (hv : v < p.length) :
    parentDepth p v ≤ v ∧
      (∀ s, s < parentDepth p v → 0 < parentAnc p s v) ∧
      (∀ s, parentDepth p v ≤ s → parentAnc p s v = 0) := by
  have hex : ∃ d, parentAnc p d v = 0 := ⟨v, by have := parentAnc_le_sub hp hv v; omega⟩
  classical
  let d := Nat.find hex
  have hd0 : parentAnc p d v = 0 := Nat.find_spec hex
  have hdle : d ≤ v := Nat.find_min' hex (by have := parentAnc_le_sub hp hv v; omega)
  have hge0 : ∀ s, d ≤ s → parentAnc p s v = 0 := by
    intro s hs
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hs
    induction t with
    | zero => simpa using hd0
    | succ t iht =>
      have h0 : parentAnc p (d + t) v = 0 := iht (Nat.le_add_right d t)
      have := (parentAnc_lt_and_step hp hv (d + t)).2.1 h0
      simpa [Nat.add_assoc] using this
  have hltpos : ∀ s, s < d → 0 < parentAnc p s v := fun s hs =>
    Nat.pos_of_ne_zero (Nat.find_min hex hs)
  have hdepth_eq : parentDepth p v = d := by
    simp only [parentDepth]
    have hsplit : p.length = d + (p.length - d) := by omega
    rw [hsplit, List.range_add, List.countP_append]
    have h1 : (List.range d).countP (fun s => parentAnc p s v != 0) = d := by
      rw [List.countP_eq_length.mpr, List.length_range]
      intro s hs
      have hpos := hltpos s (List.mem_range.mp hs)
      simp only [bne_iff_ne, ne_eq]; omega
    have h2 : ((List.range (p.length - d)).map (d + ·)).countP
        (fun s => parentAnc p s v != 0) = 0 := by
      rw [List.countP_eq_zero]
      intro s hs
      obtain ⟨t, _, rfl⟩ := List.mem_map.mp hs
      have hz := hge0 (d + t) (Nat.le_add_right d t)
      simp [hz]
    omega
  rw [hdepth_eq]
  exact ⟨hdle, hltpos, hge0⟩

/-- `parentDepth p 0 = 0` on a valid parent array. -/
theorem parentDepth_zero {p : List ℕ} (hp : IsValidParentArray p) :
    parentDepth p 0 = 0 := by
  have := (parentAnc_pos_iff_lt_depth hp hp.1).1
  omega

/-- On a valid parent array, if `u < v < p.length` and `p.getD v 0 = u`, then
`parentDepth p v = parentDepth p u + 1`. -/
theorem parentDepth_child {p : List ℕ} (hp : IsValidParentArray p) {u v : ℕ}
    (hv : v < p.length) (huv : u < v) (hpar : p.getD v 0 = u) :
    parentDepth p v = parentDepth p u + 1 := by
  have hu : u < p.length := lt_trans huv hv
  have hv_spec := parentAnc_pos_iff_lt_depth hp hv
  have hu_spec := parentAnc_pos_iff_lt_depth hp hu
  have hshift : ∀ s, parentAnc p (s + 1) v = parentAnc p s u := by
    intro s
    rw [parentAnc_succ_inner, parentStepCapped_eq hp hv, hpar]
  apply le_antisymm
  · by_contra hgt
    push Not at hgt
    have hpos := hv_spec.2.1 (parentDepth p u + 1) hgt
    rw [hshift, hu_spec.2.2 _ le_rfl] at hpos
    omega
  · by_contra hlt
    push Not at hlt
    have hv0 : parentAnc p (parentDepth p u) v = 0 := by
      rcases Nat.eq_zero_or_pos (parentDepth p v) with hdv0 | hdvpos
      · have := hv_spec.2.2 0 (by omega)
        rw [parentAnc_zero_steps] at this
        omega
      · exact hv_spec.2.2 (parentDepth p u) (by omega)
    cases hdu : parentDepth p u with
    | zero =>
      have : parentAnc p 0 v = 0 := by simpa [hdu] using hv0
      rw [parentAnc_zero_steps] at this
      omega
    | succ d' =>
      rw [hdu, hshift] at hv0
      have hpos := hu_spec.2.1 d' (by omega)
      omega

/-- For any non-root vertex `0 < v < p.length` in a valid parent array,
`parentDepth p v = parentDepth p (p.getD v 0) + 1`. -/
theorem parentDepth_pos {p : List ℕ} (hp : IsValidParentArray p) {v : ℕ}
    (hv0 : 0 < v) (hv : v < p.length) :
    parentDepth p v = parentDepth p (p.getD v 0) + 1 :=
  parentDepth_child hp hv (hp.2.2 v hv0 hv) rfl

/-- `parentAnc p s v ≤ v`. -/
private theorem parentAnc_le {p : List ℕ} (hp : IsValidParentArray p) {v : ℕ}
    (hv : v < p.length) (s : ℕ) : parentAnc p s v ≤ v :=
  (parentAnc_le_sub hp hv s).trans (Nat.sub_le v s)

/-- `parentIsDesc p u v = true` iff `∃ s, parentAnc p s v = u` (for `v < p.length`). -/
private theorem parentIsDesc_iff_exists {p : List ℕ} (hp : IsValidParentArray p) {u v : ℕ}
    (hv : v < p.length) :
    parentIsDesc p u v = true ↔ ∃ s, parentAnc p s v = u := by
  simp only [parentIsDesc, List.any_eq_true, List.mem_range, beq_iff_eq]
  constructor
  · rintro ⟨s, _, hs⟩; exact ⟨s, hs⟩
  · rintro ⟨s, hs⟩
    by_cases hslt : s < p.length
    · exact ⟨s, hslt, hs⟩
    · have hspec := parentAnc_pos_iff_lt_depth hp hv
      have hdv : parentDepth p v < p.length := lt_of_le_of_lt hspec.1 hv
      have hu0 : u = 0 := by rw [← hs, hspec.2.2 s (by omega)]
      exact ⟨parentDepth p v, hdv, by rw [hspec.2.2 _ le_rfl, hu0]⟩

/-- Every vertex in `parentIndices p u` is `< p.length` and is a descendant of `u`. -/
theorem mem_parentIndices_iff {p : List ℕ} (hp : IsValidParentArray p) :
    ∀ {u v : ℕ} (_ : u < p.length),
      v ∈ parentIndices p u ↔ v < p.length ∧ parentIsDesc p u v = true := by
  have h : ∀ m u, p.length - u = m → u < p.length →
      ∀ v, v ∈ parentIndices p u ↔ v < p.length ∧ parentIsDesc p u v = true := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro u hm hu v
      rw [parentIndices_eq hu]
      simp only [List.mem_cons, List.mem_flatMap, List.mem_range]
      constructor
      · rintro (rfl | ⟨w, hw, hmem⟩)
        · exact ⟨hu, (parentIsDesc_iff_exists hp hu).mpr ⟨0, rfl⟩⟩
        · split_ifs at hmem with hcond
          · obtain ⟨hvn, hdesc⟩ := (ih (p.length - w) (by omega) w rfl hw v).mp hmem
            obtain ⟨s, hs⟩ := (parentIsDesc_iff_exists hp hvn).mp hdesc
            refine ⟨hvn, (parentIsDesc_iff_exists hp hvn).mpr ⟨s + 1, ?_⟩⟩
            rw [parentAnc_succ_outer, hs, parentStepCapped_eq hp hw, hcond.2.2]
          · simp at hmem
      · rintro ⟨hvn, hdesc⟩
        obtain ⟨s, hs⟩ := (parentIsDesc_iff_exists hp hvn).mp hdesc
        clear hdesc
        induction s generalizing v with
        | zero =>
          rw [parentAnc_zero_steps] at hs
          exact Or.inl hs
        | succ s ihs =>
          by_cases hvu : v = u
          · exact Or.inl hvu
          · have hvpos : 0 < v := by
              by_contra hv0
              have hvz : v = 0 := by omega
              subst hvz
              rw [parentAnc_zero hp] at hs
              exact hvu hs
            have hpar_lt : p.getD v 0 < v := hp.2.2 v (by omega) hvn
            have hs' : parentAnc p s (p.getD v 0) = u := by
              rwa [parentAnc_succ_inner, parentStepCapped_eq hp hvn] at hs
            by_cases hpu : p.getD v 0 = u
            · right
              refine ⟨v, hvn, ?_⟩
              have hcond : u < v ∧ v < p.length ∧ p.getD v 0 = u := ⟨by omega, hvn, hpu⟩
              simp only [hcond, and_self, ↓reduceIte]
              rw [parentIndices_eq hvn]
              exact List.mem_cons_self
            · have hrec := ihs (p.getD v 0) (lt_trans hpar_lt hvn) hs'
              rcases hrec with hEq | ⟨w, hw, hmem⟩
              · exact absurd hEq hpu
              · right
                refine ⟨w, hw, ?_⟩
                split_ifs at hmem with hcond
                · simp only [hcond, and_self, ↓reduceIte]
                  have ihw := ih (p.length - w) (by omega) w rfl hw
                  obtain ⟨_, hwd⟩ := (ihw (p.getD v 0)).mp hmem
                  obtain ⟨t, ht⟩ := (parentIsDesc_iff_exists hp (lt_trans hpar_lt hvn)).mp hwd
                  refine (ihw v).mpr ⟨hvn, (parentIsDesc_iff_exists hp hvn).mpr ⟨t + 1, ?_⟩⟩
                  rw [parentAnc_succ_inner, parentStepCapped_eq hp hvn]
                  exact ht
                · simp at hmem
  intro u v hu
  exact h (p.length - u) u rfl hu v

/-- `parentIndices p u` has no duplicates. -/
theorem nodup_parentIndices {p : List ℕ} (hp : IsValidParentArray p) :
    ∀ {u : ℕ} (_ : u < p.length), (parentIndices p u).Nodup := by
  have h : ∀ m u, p.length - u = m → u < p.length → (parentIndices p u).Nodup := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro u hm hu
      rw [parentIndices_eq hu, List.nodup_cons]
      have hle_of_mem : ∀ {a b : ℕ}, a < p.length → b ∈ parentIndices p a → a ≤ b := by
        intro a b ha hb
        obtain ⟨hbn, hdesc⟩ := (mem_parentIndices_iff hp ha).mp hb
        obtain ⟨s, hs⟩ := (parentIsDesc_iff_exists hp hbn).mp hdesc
        rw [← hs]
        exact parentAnc_le hp hbn s
      constructor
      · intro hmem
        obtain ⟨w, hw, hwm⟩ := List.mem_flatMap.mp hmem
        split_ifs at hwm with hcond
        · have := hle_of_mem (List.mem_range.mp hw) hwm
          omega
        · simp at hwm
      · rw [List.nodup_flatMap]
        constructor
        · intro w hw
          split_ifs with hcond
          · exact ih (p.length - w) (by omega) w rfl (List.mem_range.mp hw)
          · exact List.nodup_nil
        · rw [List.pairwise_iff_getElem]
          intro a b ha hb hab
          simp only [List.length_range] at ha hb
          simp only [List.getElem_range]
          dsimp only [Function.onFun]
          rw [List.disjoint_iff_ne]
          intro x hx y hy hxy
          subst hxy
          split_ifs at hx with h1
          · split_ifs at hy with h2
            · have hcontra : ∀ z, z ∈ parentIndices p a → z ∈ parentIndices p b → False := by
                intro z
                induction z using Nat.strongRecOn with
                | ind z ihz =>
                  intro hza hzb
                  obtain ⟨hzn, hda⟩ := (mem_parentIndices_iff hp ha).mp hza
                  obtain ⟨_, hdb⟩ := (mem_parentIndices_iff hp hb).mp hzb
                  obtain ⟨s1, hs1⟩ := (parentIsDesc_iff_exists hp hzn).mp hda
                  obtain ⟨s2, hs2⟩ := (parentIsDesc_iff_exists hp hzn).mp hdb
                  cases s1 with
                  | zero =>
                    rw [parentAnc_zero_steps] at hs1
                    subst hs1
                    have := hle_of_mem hb hzb
                    omega
                  | succ s1 =>
                    cases s2 with
                    | zero =>
                      rw [parentAnc_zero_steps] at hs2
                      subst hs2
                      rw [parentAnc_succ_inner, parentStepCapped_eq hp hzn, h2.2.2] at hs1
                      have := parentAnc_le hp hu s1
                      omega
                    | succ s2 =>
                      have hzpos : 0 < z := by
                        have hza' := hle_of_mem ha hza
                        omega
                      have hplt := hp.2.2 z (by omega) hzn
                      have hs1' : parentAnc p s1 (p.getD z 0) = a := by
                        rwa [parentAnc_succ_inner, parentStepCapped_eq hp hzn] at hs1
                      have hs2' : parentAnc p s2 (p.getD z 0) = b := by
                        rwa [parentAnc_succ_inner, parentStepCapped_eq hp hzn] at hs2
                      exact ihz (p.getD z 0) hplt
                        ((mem_parentIndices_iff hp ha).mpr
                          ⟨lt_trans hplt hzn,
                            (parentIsDesc_iff_exists hp (lt_trans hplt hzn)).mpr ⟨s1, hs1'⟩⟩)
                        ((mem_parentIndices_iff hp hb).mpr
                          ⟨lt_trans hplt hzn,
                            (parentIsDesc_iff_exists hp (lt_trans hplt hzn)).mpr ⟨s2, hs2'⟩⟩)
              exact hcontra x hx hy
            · simp at hy
          · simp at hx
  intro u hu
  exact h (p.length - u) u rfl hu

/-- `parentIndices p u` is a permutation of `(List.range p.length).filter (parentIsDesc p u)`. -/
theorem parentIndices_perm_filter {p : List ℕ} (hp : IsValidParentArray p) {u : ℕ}
    (hu : u < p.length) :
    (parentIndices p u).Perm ((List.range p.length).filter fun v => parentIsDesc p u v) := by
  refine (List.perm_ext_iff_of_nodup (nodup_parentIndices hp hu)
    (List.nodup_range.filter _)).mpr ?_
  intro v
  rw [mem_parentIndices_iff hp hu, List.mem_filter, List.mem_range]

/-- `parentIndices p 0` is a permutation of `List.range p.length`. -/
theorem parentIndices_zero_perm_range {p : List ℕ} (hp : IsValidParentArray p) :
    (parentIndices p 0).Perm (List.range p.length) := by
  refine (List.perm_ext_iff_of_nodup (nodup_parentIndices hp hp.1) List.nodup_range).mpr ?_
  intro v
  rw [mem_parentIndices_iff hp hp.1, List.mem_range]
  refine ⟨fun h => h.1, fun hv => ⟨hv, (parentIsDesc_iff_exists hp hv).mpr ?_⟩⟩
  exact ⟨parentDepth p v, (parentAnc_pos_iff_lt_depth hp hv).2.2 _ le_rfl⟩

/-- Master correspondence theorem: for any valid parent array `p` and `u < p.length`,
`treeOfParentsAux p u` has exact `numNodes`, `height`, and `sizeHeightDepthsFrom` given by
`parentSubtreeSize`, `parentHeight`, and `parentDepth`. -/
theorem treeOfParentsAux_spec {p : List ℕ} (hp : IsValidParentArray p) :
    ∀ {u : ℕ} (_ : u < p.length),
      (treeOfParentsAux p u).numNodes = parentSubtreeSize p u ∧
      (treeOfParentsAux p u).height = parentHeight p u ∧
      (treeOfParentsAux p u).sizeHeightDepthsFrom (parentDepth p u) =
        (parentIndices p u).map fun w =>
          (parentSubtreeSize p w, (parentHeight p w, parentDepth p w)) := by
  have h : ∀ m u, p.length - u = m → u < p.length →
      (treeOfParentsAux p u).numNodes = parentSubtreeSize p u ∧
      (treeOfParentsAux p u).height = parentHeight p u ∧
      (treeOfParentsAux p u).sizeHeightDepthsFrom (parentDepth p u) =
        (parentIndices p u).map fun w =>
          (parentSubtreeSize p w, (parentHeight p w, parentDepth p w)) := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro u hm hu
      have hnum : (treeOfParentsAux p u).numNodes = parentSubtreeSize p u := by
        have hlen_eq : parentSubtreeSize p u = (parentIndices p u).length := by
          rw [parentSubtreeSize, List.countP_eq_length_filter,
            (parentIndices_perm_filter hp hu).length_eq]
        rw [treeOfParentsAux_eq hu, RootedTree.numNodes_node, hlen_eq,
          parentIndices_eq hu, List.length_cons, List.length_flatMap]
        have hsum : ∀ rs : List ℕ, (∀ w ∈ rs, w < p.length) →
            ((rs.filterMap fun v => if u < v ∧ v < p.length ∧ p.getD v 0 = u then
                some (treeOfParentsAux p v) else none).map RootedTree.numNodes).sum =
            (rs.map fun v => (if u < v ∧ v < p.length ∧ p.getD v 0 = u then
                parentIndices p v else []).length).sum := by
          intro rs hrs
          induction rs with
          | nil => rfl
          | cons v rs' ihr =>
            have hv : v < p.length := hrs v List.mem_cons_self
            simp only [List.filterMap_cons, List.map_cons, List.sum_cons]
            split_ifs with hcond
            · simp only [List.map_cons, List.sum_cons]
              have hih := (ih (p.length - v) (by omega) v rfl hv).1
              have hlen : (parentIndices p v).length = parentSubtreeSize p v := by
                rw [parentSubtreeSize, List.countP_eq_length_filter,
                  (parentIndices_perm_filter hp hv).length_eq]
              rw [hih, ← hlen, ihr fun x hx => hrs x (List.mem_cons_of_mem v hx)]
            · simp only [List.length_nil, Nat.zero_add]
              exact ihr fun x hx => hrs x (List.mem_cons_of_mem v hx)
        rw [hsum (List.range p.length) fun _ hw => List.mem_range.mp hw]
        omega
      have hdeps : (treeOfParentsAux p u).depthsFrom (parentDepth p u) =
          (parentIndices p u).map (parentDepth p) := by
        rw [treeOfParentsAux_eq hu, RootedTree.depthsFrom_node, parentIndices_eq hu,
          List.map_cons, List.map_flatMap]
        congr 1
        have hfm : ∀ rs : List ℕ, (∀ w ∈ rs, w < p.length) →
            ((rs.filterMap fun v => if u < v ∧ v < p.length ∧ p.getD v 0 = u then
                some (treeOfParentsAux p v) else none).flatMap
              (RootedTree.depthsFrom (parentDepth p u + 1))) =
            rs.flatMap fun v =>
              (if u < v ∧ v < p.length ∧ p.getD v 0 = u then
                parentIndices p v else []).map (parentDepth p) := by
          intro rs hrs
          induction rs with
          | nil => rfl
          | cons v rs' ihr =>
            have hv : v < p.length := hrs v List.mem_cons_self
            simp only [List.filterMap_cons, List.flatMap_cons]
            split_ifs with hcond
            · simp only [List.flatMap_cons]
              have hdchild : parentDepth p v = parentDepth p u + 1 :=
                parentDepth_child hp hv hcond.1 hcond.2.2
              have hih := (ih (p.length - v) (by omega) v rfl hv).2.2
              have hdep_v : (treeOfParentsAux p v).depthsFrom (parentDepth p v) =
                  (parentIndices p v).map (parentDepth p) := by
                have h2 := congrArg (List.map fun x : ℕ × (ℕ × ℕ) => x.2.2) hih
                have h3 : ((treeOfParentsAux p v).sizeHeightDepthsFrom (parentDepth p v)).map
                    (fun x => x.2.2) = (treeOfParentsAux p v).depthsFrom (parentDepth p v) := by
                  have h4 := congrArg (List.map Prod.snd)
                    (RootedTree.map_snd_sizeHeightDepthsFrom (parentDepth p v)
                      (treeOfParentsAux p v))
                  simpa only [List.map_map, Function.comp_def,
                    RootedTree.map_snd_heightDepthsFrom] using h4
                rw [h3, List.map_map] at h2
                exact h2
              rw [ihr fun x hx => hrs x (List.mem_cons_of_mem v hx), ← hdchild, hdep_v]
            · simp only [List.map_nil, List.nil_append]
              exact ihr fun x hx => hrs x (List.mem_cons_of_mem v hx)
        exact hfm (List.range p.length) fun _ hw => List.mem_range.mp hw
      have hht : (treeOfParentsAux p u).height = parentHeight p u := by
        rw [← RootedTree.listMax_depths, parentHeight]
        have hperm :=
          (parentIndices_perm_filter hp hu).map (fun v => parentDepth p v - parentDepth p u)
        rw [← perm_listMax_eq hperm]
        have hsub : (treeOfParentsAux p u).depths =
            ((treeOfParentsAux p u).depthsFrom (parentDepth p u)).map (· - parentDepth p u) := by
          rw [RootedTree.depthsFrom_eq_map, List.map_map]
          conv_lhs => rw [← List.map_id (treeOfParentsAux p u).depths]
          apply List.map_congr_left
          intro x _
          simp
        rw [hsub, hdeps, List.map_map]
        rfl
      refine ⟨hnum, hht, ?_⟩
      rw [treeOfParentsAux_eq hu, RootedTree.sizeHeightDepthsFrom_node, parentIndices_eq hu,
        List.map_cons, List.map_flatMap]
      have hroot_num : (RootedTree.node ((List.range p.length).filterMap fun v =>
          if u < v ∧ v < p.length ∧ p.getD v 0 = u then
            some (treeOfParentsAux p v) else none)).numNodes =
          parentSubtreeSize p u := by
        rw [← treeOfParentsAux_eq hu]; exact hnum
      have hroot_ht : (RootedTree.node ((List.range p.length).filterMap fun v =>
          if u < v ∧ v < p.length ∧ p.getD v 0 = u then
            some (treeOfParentsAux p v) else none)).height =
          parentHeight p u := by
        rw [← treeOfParentsAux_eq hu]; exact hht
      rw [hroot_num, hroot_ht]
      congr 1
      have hfm : ∀ rs : List ℕ, (∀ w ∈ rs, w < p.length) →
          ((rs.filterMap fun v => if u < v ∧ v < p.length ∧ p.getD v 0 = u then
              some (treeOfParentsAux p v) else none).flatMap
            (RootedTree.sizeHeightDepthsFrom (parentDepth p u + 1))) =
          rs.flatMap fun v =>
            (if u < v ∧ v < p.length ∧ p.getD v 0 = u then
              parentIndices p v else []).map fun w =>
              (parentSubtreeSize p w, (parentHeight p w, parentDepth p w)) := by
        intro rs hrs
        induction rs with
        | nil => rfl
        | cons v rs' ihr =>
          have hv : v < p.length := hrs v List.mem_cons_self
          simp only [List.filterMap_cons, List.flatMap_cons]
          split_ifs with hcond
          · simp only [List.flatMap_cons]
            have hdchild : parentDepth p v = parentDepth p u + 1 :=
              parentDepth_child hp hv hcond.1 hcond.2.2
            rw [ihr fun x hx => hrs x (List.mem_cons_of_mem v hx), ← hdchild,
              (ih (p.length - v) (by omega) v rfl hv).2.2]
          · simp only [List.map_nil, List.nil_append]
            exact ihr fun x hx => hrs x (List.mem_cons_of_mem v hx)
      exact hfm (List.range p.length) fun _ hw => List.mem_range.mp hw
  intro u hu
  exact h (p.length - u) u rfl hu

/-- Master permutation theorem at the root `u = 0`. -/
theorem treeOfParents_sizeHeightDepths_perm {p : List ℕ} (hp : IsValidParentArray p) :
    (treeOfParents p).sizeHeightDepths.Perm
      ((List.range p.length).map fun w =>
        (parentSubtreeSize p w, (parentHeight p w, parentDepth p w))) := by
  have hspec := (treeOfParentsAux_spec hp hp.1).2.2
  rw [parentDepth_zero hp] at hspec
  change (treeOfParents p).sizeHeightDepths = _ at hspec
  rw [hspec]
  exact (parentIndices_zero_perm_range hp).map _

/-- Auxiliary count identity for direct children in `List.range p.length`. -/
private theorem length_filterMap_children_eq (p : List ℕ) (u : ℕ) :
    ((List.range p.length).filterMap fun v =>
      if u < v ∧ v < p.length ∧ p.getD v 0 = u then some (treeOfParentsAux p v) else none).length =
    parentChildCount p u := by
  rw [parentChildCount, List.countP_eq_length_filter]
  have haux : ∀ rs : List ℕ, (∀ v ∈ rs, v < p.length) →
      (rs.filterMap fun v =>
        if u < v ∧ v < p.length ∧ p.getD v 0 = u then
          some (treeOfParentsAux p v) else none).length =
      (rs.filter fun v => decide (u < v ∧ p.getD v 0 = u)).length := by
    intro rs hrs
    induction rs with
    | nil => rfl
    | cons v rs' ihv =>
      have hv : v < p.length := hrs v List.mem_cons_self
      have hrs' : ∀ x ∈ rs', x < p.length := fun x hx => hrs x (List.mem_cons_of_mem v hx)
      simp only [List.filterMap_cons, List.filter_cons]
      by_cases hc : u < v ∧ p.getD v 0 = u
      · have hc' : u < v ∧ v < p.length ∧ p.getD v 0 = u := ⟨hc.1, hv, hc.2⟩
        simp only [hc', and_self, ↓reduceIte, decide_true, List.length_cons, ihv hrs']
      · have hc' : ¬ (u < v ∧ v < p.length ∧ p.getD v 0 = u) := fun h => hc ⟨h.1, h.2.2⟩
        simp only [hc', ↓reduceIte, decide_eq_false hc, Bool.false_eq_true, ihv hrs']
  exact haux (List.range p.length) fun _ hv => List.mem_range.mp hv

/-- `treeOfParents p` is `k`-ary iff every `u < p.length` has `parentChildCount p u ≤ k`. -/
theorem treeOfParents_isKary_iff {p : List ℕ} (hp : IsValidParentArray p) (k : ℕ) :
    (treeOfParents p).IsKary k ↔ ∀ u < p.length, parentChildCount p u ≤ k := by
  have haux : ∀ m u, p.length - u = m → u < p.length →
      ((treeOfParentsAux p u).IsKary k ↔
        ∀ w ∈ parentIndices p u, parentChildCount p w ≤ k) := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro u hm hu
      rw [treeOfParentsAux_eq hu, RootedTree.isKary_node, parentIndices_eq hu,
        length_filterMap_children_eq]
      constructor
      · rintro ⟨hu_le, hcs⟩ w hw
        rcases List.mem_cons.mp hw with rfl | hmem
        · exact hu_le
        · obtain ⟨v, hv, hwv⟩ := List.mem_flatMap.mp hmem
          split_ifs at hwv with hcond
          · have hmemc : treeOfParentsAux p v ∈ (List.range p.length).filterMap fun v =>
                if u < v ∧ v < p.length ∧ p.getD v 0 = u then
                  some (treeOfParentsAux p v) else none :=
              List.mem_filterMap.mpr ⟨v, hv, by simp only [hcond, and_self, ↓reduceIte]⟩
            exact (ih (p.length - v) (by omega) v rfl (List.mem_range.mp hv)).mp
              (hcs _ hmemc) w hwv
          · simp at hwv
      · intro hall
        refine ⟨hall u List.mem_cons_self, fun c hc => ?_⟩
        obtain ⟨v, hv, hsome⟩ := List.mem_filterMap.mp hc
        split_ifs at hsome with hcond
        injection hsome with hce
        subst hce
        exact (ih (p.length - v) (by omega) v rfl (List.mem_range.mp hv)).mpr fun w hw =>
          hall w (List.mem_cons_of_mem u (List.mem_flatMap.mpr
            ⟨v, hv, by simp only [hcond, and_self, ↓reduceIte]; exact hw⟩))
  rw [treeOfParents, haux (p.length - 0) 0 rfl hp.1]
  constructor
  · intro hall u hu
    exact hall u ((parentIndices_zero_perm_range hp).mem_iff.mpr (List.mem_range.mpr hu))
  · intro hall u hu
    exact hall u (List.mem_range.mp ((parentIndices_zero_perm_range hp).mem_iff.mp hu))

/-- `treeOfParents p` is full `k`-ary iff every vertex has `0` or `k` children. -/
theorem treeOfParents_isFullKary_iff {p : List ℕ} (hp : IsValidParentArray p) (k : ℕ) :
    (treeOfParents p).IsFullKary k ↔
      ∀ u < p.length, parentChildCount p u = 0 ∨ parentChildCount p u = k := by
  have haux : ∀ m u, p.length - u = m → u < p.length →
      ((treeOfParentsAux p u).IsFullKary k ↔
        ∀ w ∈ parentIndices p u, parentChildCount p w = 0 ∨ parentChildCount p w = k) := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro u hm hu
      rw [treeOfParentsAux_eq hu, RootedTree.isFullKary_node, parentIndices_eq hu,
        length_filterMap_children_eq]
      constructor
      · rintro ⟨hu_deg, hcs⟩ w hw
        rcases List.mem_cons.mp hw with rfl | hmem
        · exact hu_deg
        · obtain ⟨v, hv, hwv⟩ := List.mem_flatMap.mp hmem
          split_ifs at hwv with hcond
          · have hmemc : treeOfParentsAux p v ∈ (List.range p.length).filterMap fun v =>
                if u < v ∧ v < p.length ∧ p.getD v 0 = u then
                  some (treeOfParentsAux p v) else none :=
              List.mem_filterMap.mpr ⟨v, hv, by simp only [hcond, and_self, ↓reduceIte]⟩
            exact (ih (p.length - v) (by omega) v rfl (List.mem_range.mp hv)).mp
              (hcs _ hmemc) w hwv
          · simp at hwv
      · intro hall
        refine ⟨hall u List.mem_cons_self, fun c hc => ?_⟩
        obtain ⟨v, hv, hsome⟩ := List.mem_filterMap.mp hc
        split_ifs at hsome with hcond
        injection hsome with hce
        subst hce
        exact (ih (p.length - v) (by omega) v rfl (List.mem_range.mp hv)).mpr fun w hw =>
          hall w (List.mem_cons_of_mem u (List.mem_flatMap.mpr
            ⟨v, hv, by simp only [hcond, and_self, ↓reduceIte]; exact hw⟩))
  rw [treeOfParents, haux (p.length - 0) 0 rfl hp.1]
  constructor
  · intro hall u hu
    exact hall u ((parentIndices_zero_perm_range hp).mem_iff.mpr (List.mem_range.mpr hu))
  · intro hall u hu
    exact hall u (List.mem_range.mp ((parentIndices_zero_perm_range hp).mem_iff.mp hu))

/-! ### Encoding any `RootedTree` as a valid parent array -/

/-- Auxiliary preorder parent-array encoder for `t` rooted at `myId` with parent `parId`. -/
@[expose] def parentsOfTreeAux (myId parId : ℕ) : RootedTree → List ℕ
  | .node cs => parId :: go (myId + 1) cs
where
  /-- Encode a list of sibling subtrees starting at `nextId`. -/
  go (nextId : ℕ) : List RootedTree → List ℕ
    | [] => []
    | c :: cs => parentsOfTreeAux nextId myId c ++ go (nextId + c.numNodes) cs

/-- Preorder parent-array encoding of a rooted tree `t`. -/
@[expose] def parentsOfTree (t : RootedTree) : List ℕ :=
  parentsOfTreeAux 0 0 t

/-- Length of `parentsOfTreeAux myId parId t` equals `t.numNodes`. -/
theorem length_parentsOfTreeAux (myId parId : ℕ) (t : RootedTree) :
    (parentsOfTreeAux myId parId t).length = t.numNodes := by
  induction t using RootedTree.ind generalizing myId parId with
  | h cs ih =>
    rw [parentsOfTreeAux, List.length_cons, RootedTree.numNodes_node]
    have hgo : ∀ (nxt : ℕ) (ls : List RootedTree), (∀ c ∈ ls, c ∈ cs) →
        (parentsOfTreeAux.go myId nxt ls).length = (ls.map RootedTree.numNodes).sum := by
      intro nxt ls hls
      induction ls generalizing nxt with
      | nil => rfl
      | cons c ls' ihl =>
        rw [parentsOfTreeAux.go, List.length_append, List.map_cons, List.sum_cons,
          ih c (hls c List.mem_cons_self), ihl _ fun x hx => hls x (List.mem_cons_of_mem c hx)]
    rw [hgo (myId + 1) cs fun _ hc => hc]
    omega

/-- Entry-bound invariant for `parentsOfTreeAux`. -/
theorem parentsOfTreeAux_bounds (t : RootedTree) :
    ∀ (myId parId : ℕ),
      (parentsOfTreeAux myId parId t).getD 0 0 = parId ∧
      ∀ k, 1 ≤ k → k < t.numNodes →
        myId ≤ (parentsOfTreeAux myId parId t).getD k 0 ∧
        (parentsOfTreeAux myId parId t).getD k 0 < myId + k := by
  induction t using RootedTree.ind with
  | h cs ih =>
    intro myId parId
    refine ⟨by rw [parentsOfTreeAux]; rfl, ?_⟩
    have hgo : ∀ (ls : List RootedTree) (nxt : ℕ), (∀ c ∈ ls, c ∈ cs) → myId < nxt →
        ∀ k < (ls.map RootedTree.numNodes).sum,
          myId ≤ (parentsOfTreeAux.go myId nxt ls).getD k 0 ∧
          (parentsOfTreeAux.go myId nxt ls).getD k 0 < nxt + k := by
      intro ls
      induction ls with
      | nil => intro _ _ _ k hk; simp at hk
      | cons c ls' ihl =>
        intro nxt hls hmn k hk
        have hc : c ∈ cs := hls c List.mem_cons_self
        have hlen : (parentsOfTreeAux nxt myId c).length = c.numNodes :=
          length_parentsOfTreeAux nxt myId c
        rw [parentsOfTreeAux.go]
        by_cases hkc : k < c.numNodes
        · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega),
            ← List.getD_eq_getElem?_getD]
          by_cases hk0 : k = 0
          · subst hk0
            rw [(ih c hc nxt myId).1]
            exact ⟨le_rfl, by omega⟩
          · obtain ⟨h1, h2⟩ := (ih c hc nxt myId).2 k (by omega) hkc
            exact ⟨by omega, h2⟩
        · rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega),
            hlen, ← List.getD_eq_getElem?_getD]
          have hrem : k - c.numNodes < (ls'.map RootedTree.numNodes).sum := by
            simp only [List.map_cons, List.sum_cons] at hk; omega
          obtain ⟨h1, h2⟩ :=
            ihl (nxt + c.numNodes) (fun x hx => hls x (List.mem_cons_of_mem c hx)) (by omega)
              (k - c.numNodes) hrem
          exact ⟨h1, by omega⟩
    intro k hk1 hkt
    rw [parentsOfTreeAux]
    cases k with
    | zero => omega
    | succ k' =>
      simp only [List.getD_cons_succ]
      rw [RootedTree.numNodes_node] at hkt
      obtain ⟨h1, h2⟩ := hgo cs (myId + 1) (fun _ hc => hc) (by omega) k' (by omega)
      exact ⟨h1, by omega⟩

/-- Every entry in `parentsOfTreeAux.go myId nxt ls` is either `= myId` or `≥ nxt`. -/
private theorem parentsOfTreeAux_go_ge_or_eq (myId : ℕ) :
    ∀ (ls : List RootedTree) (nxt k : ℕ), k < (ls.map RootedTree.numNodes).sum →
      (parentsOfTreeAux.go myId nxt ls).getD k 0 = myId ∨
        nxt ≤ (parentsOfTreeAux.go myId nxt ls).getD k 0 := by
  intro ls
  induction ls with
  | nil => intro _ k hk; simp at hk
  | cons c ls' ihl =>
    intro nxt k hk
    have hlen : (parentsOfTreeAux nxt myId c).length = c.numNodes :=
      length_parentsOfTreeAux nxt myId c
    rw [parentsOfTreeAux.go]
    by_cases hkc : k < c.numNodes
    · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega),
        ← List.getD_eq_getElem?_getD]
      by_cases hk0 : k = 0
      · subst hk0; left; exact (parentsOfTreeAux_bounds c nxt myId).1
      · right; exact ((parentsOfTreeAux_bounds c nxt myId).2 k (by omega) hkc).1
    · rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega),
        hlen, ← List.getD_eq_getElem?_getD]
      have hrem : k - c.numNodes < (ls'.map RootedTree.numNodes).sum := by
        simp only [List.map_cons, List.sum_cons] at hk; omega
      rcases ihl (nxt + c.numNodes) (k - c.numNodes) hrem with h1 | h2
      · exact Or.inl h1
      · exact Or.inr (by omega)

/-- `parentsOfTree t` is always a valid parent array of length `t.numNodes`. -/
theorem isValidParentArray_parentsOfTree (t : RootedTree) :
    IsValidParentArray (parentsOfTree t) := by
  have hlen : (parentsOfTree t).length = t.numNodes := length_parentsOfTreeAux 0 0 t
  have hb := parentsOfTreeAux_bounds t 0 0
  refine ⟨by rw [hlen]; exact t.numNodes_pos, hb.1, fun i hi1 hil => ?_⟩
  have h2 := (hb.2 i hi1 (by omega)).2
  change (parentsOfTreeAux 0 0 t).getD i 0 < i
  omega

/-- Decoding `parentsOfTreeAux` embedded inside `p` recovers `t`. -/
theorem treeOfParentsAux_parentsOfTreeAux (t : RootedTree) :
    ∀ (myId parId : ℕ) (p : List ℕ),
      myId + t.numNodes ≤ p.length →
      (∀ k < t.numNodes, p.getD (myId + k) 0 = (parentsOfTreeAux myId parId t).getD k 0) →
      (∀ v, myId + t.numNodes ≤ v → v < p.length →
        p.getD v 0 < myId ∨ myId + t.numNodes ≤ p.getD v 0) →
      treeOfParentsAux p myId = t := by
  induction t using RootedTree.ind with
  | h cs ih =>
    intro myId parId p hlen hslice hisol
    have hmy : myId < p.length := by have := (RootedTree.node cs).numNodes_pos; omega
    rw [treeOfParentsAux_eq hmy]
    congr 1
    have hsplit1 : p.length = (myId + (RootedTree.node cs).numNodes) +
        (p.length - (myId + (RootedTree.node cs).numNodes)) := by omega
    have hsplit2 : myId + (RootedTree.node cs).numNodes =
        (myId + 1) + (cs.map RootedTree.numNodes).sum := by
      rw [RootedTree.numNodes_node]; omega
    have hrange1 : List.range p.length = List.range (myId + (RootedTree.node cs).numNodes) ++
        (List.range (p.length - (myId + (RootedTree.node cs).numNodes))).map
          (myId + (RootedTree.node cs).numNodes + ·) := by
      rw [← List.range_add, ← hsplit1]
    rw [hrange1, List.filterMap_append]
    have htail_nil : ((List.range (p.length - (myId + (RootedTree.node cs).numNodes))).map
        (myId + (RootedTree.node cs).numNodes + ·)).filterMap
        (fun v => if myId < v ∧ v < p.length ∧ p.getD v 0 = myId then
          some (treeOfParentsAux p v) else none) = [] := by
      rw [List.filterMap_eq_nil_iff]
      intro v hv
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hv
      have hrlt : myId + (RootedTree.node cs).numNodes + r < p.length := by
        have := List.mem_range.mp hr; omega
      have hdisj := hisol (myId + (RootedTree.node cs).numNodes + r) (by omega) hrlt
      have hne : ¬ (myId < myId + (RootedTree.node cs).numNodes + r ∧
          myId + (RootedTree.node cs).numNodes + r < p.length ∧
          p.getD (myId + (RootedTree.node cs).numNodes + r) 0 = myId) := by
        have := (RootedTree.node cs).numNodes_pos
        intro hc; omega
      exact ite_eq_right hne
    rw [htail_nil, List.append_nil, hsplit2, List.range_add, List.filterMap_append]
    have hhead_nil : (List.range (myId + 1)).filterMap
        (fun v => if myId < v ∧ v < p.length ∧ p.getD v 0 = myId then
          some (treeOfParentsAux p v) else none) = [] := by
      rw [List.filterMap_eq_nil_iff]
      intro v hv
      have := List.mem_range.mp hv
      exact ite_eq_right (fun hc => by omega)
    rw [hhead_nil, List.nil_append]
    have hgo : ∀ (ls : List RootedTree) (nxt : ℕ),
        (∀ c ∈ ls, c ∈ cs) →
        myId < nxt →
        nxt + (ls.map RootedTree.numNodes).sum ≤ p.length →
        (∀ k < (ls.map RootedTree.numNodes).sum,
          p.getD (nxt + k) 0 = (parentsOfTreeAux.go myId nxt ls).getD k 0) →
        (∀ v, nxt + (ls.map RootedTree.numNodes).sum ≤ v → v < p.length →
          p.getD v 0 < nxt ∨ nxt + (ls.map RootedTree.numNodes).sum ≤ p.getD v 0) →
        ((List.range (ls.map RootedTree.numNodes).sum).map (nxt + ·)).filterMap
          (fun v => if myId < v ∧ v < p.length ∧ p.getD v 0 = myId then
            some (treeOfParentsAux p v) else none) = ls := by
      intro ls
      induction ls with
      | nil => intro _ _ _ _ _ _; simp
      | cons c ls' ihl =>
        intro nxt hls hmn hle hgs hgis
        have hc : c ∈ cs := hls c List.mem_cons_self
        have hls' : ∀ x ∈ ls', x ∈ cs := fun x hx => hls x (List.mem_cons_of_mem c hx)
        have hc_len : (parentsOfTreeAux nxt myId c).length = c.numNodes :=
          length_parentsOfTreeAux nxt myId c
        have hgo_eq : parentsOfTreeAux.go myId nxt (c :: ls') =
            parentsOfTreeAux nxt myId c ++ parentsOfTreeAux.go myId (nxt + c.numNodes) ls' := rfl
        have hc_slice : ∀ k < c.numNodes,
            p.getD (nxt + k) 0 = (parentsOfTreeAux nxt myId c).getD k 0 := by
          intro k hk
          have h1 := hgs k (by simp only [List.map_cons, List.sum_cons]; omega)
          rw [h1, hgo_eq, List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega),
            ← List.getD_eq_getElem?_getD]
        have hls'_slice : ∀ k < (ls'.map RootedTree.numNodes).sum,
            p.getD ((nxt + c.numNodes) + k) 0 =
              (parentsOfTreeAux.go myId (nxt + c.numNodes) ls').getD k 0 := by
          intro k hk
          have h1 := hgs (c.numNodes + k) (by simp only [List.map_cons, List.sum_cons]; omega)
          rw [show nxt + (c.numNodes + k) = (nxt + c.numNodes) + k by omega] at h1
          rw [h1, hgo_eq, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega),
            hc_len, Nat.add_sub_cancel_left, ← List.getD_eq_getElem?_getD]
        have hc_isol : ∀ v, nxt + c.numNodes ≤ v → v < p.length →
            p.getD v 0 < nxt ∨ nxt + c.numNodes ≤ p.getD v 0 := by
          intro v hv1 hv2
          by_cases hvs : v < nxt + c.numNodes + (ls'.map RootedTree.numNodes).sum
          · have h1 := hls'_slice (v - (nxt + c.numNodes)) (by omega)
            rw [show (nxt + c.numNodes) + (v - (nxt + c.numNodes)) = v by omega] at h1
            rw [h1]
            rcases parentsOfTreeAux_go_ge_or_eq myId ls' (nxt + c.numNodes)
                (v - (nxt + c.numNodes)) (by omega) with hEq | hge
            · exact Or.inl (by omega)
            · exact Or.inr hge
          · rcases hgis v (by simp only [List.map_cons, List.sum_cons]; omega) hv2 with h1 | h2
            · exact Or.inl h1
            · simp only [List.map_cons, List.sum_cons] at h2
              exact Or.inr (by omega)
        have htree_c : treeOfParentsAux p nxt = c :=
          ih c hc nxt myId p (by simp only [List.map_cons, List.sum_cons] at hle; omega)
            hc_slice hc_isol
        have hsum_eq : ((c :: ls').map RootedTree.numNodes).sum =
            c.numNodes + (ls'.map RootedTree.numNodes).sum := by simp
        rw [hsum_eq, List.range_add, List.map_append, List.filterMap_append]
        have hleft : ((List.range c.numNodes).map (nxt + ·)).filterMap
            (fun v => if myId < v ∧ v < p.length ∧ p.getD v 0 = myId then
              some (treeOfParentsAux p v) else none) = [c] := by
          have hcpos : c.numNodes = 1 + (c.numNodes - 1) := by have := c.numNodes_pos; omega
          rw [hcpos, List.range_add, List.map_append, List.filterMap_append]
          have h0 : ((List.range 1).map (nxt + ·)).filterMap
              (fun v => if myId < v ∧ v < p.length ∧ p.getD v 0 = myId then
                some (treeOfParentsAux p v) else none) = [c] := by
            have hp0 : p.getD nxt 0 = myId := by
              have := hc_slice 0 c.numNodes_pos
              rw [Nat.add_zero] at this
              rw [this, (parentsOfTreeAux_bounds c nxt myId).1]
            have hnxtlt : nxt < p.length := by
              have := c.numNodes_pos
              simp only [List.map_cons, List.sum_cons] at hle
              omega
            have hcond0 : myId < nxt ∧ nxt < p.length ∧ p.getD nxt 0 = myId := ⟨hmn, hnxtlt, hp0⟩
            simp only [List.range_one, List.map_singleton, Nat.add_zero, List.filterMap_cons,
              List.filterMap_nil, hcond0, and_self, ↓reduceIte, htree_c]
          have hrest : (((List.range (c.numNodes - 1)).map (1 + ·)).map (nxt + ·)).filterMap
              (fun v => if myId < v ∧ v < p.length ∧ p.getD v 0 = myId then
                some (treeOfParentsAux p v) else none) = [] := by
            rw [List.filterMap_eq_nil_iff]
            intro v hv
            obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
            obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hu
            have hrlt : 1 + r < c.numNodes := by have := List.mem_range.mp hr; omega
            have hpr : p.getD (nxt + (1 + r)) 0 = (parentsOfTreeAux nxt myId c).getD (1 + r) 0 :=
              hc_slice (1 + r) hrlt
            have hge := ((parentsOfTreeAux_bounds c nxt myId).2 (1 + r) (by omega) hrlt).1
            exact ite_eq_right (fun hc => by omega)
          rw [h0, hrest, List.append_nil]
        have hright : (((List.range (ls'.map RootedTree.numNodes).sum).map
              (c.numNodes + ·)).map (nxt + ·)).filterMap
            (fun v => if myId < v ∧ v < p.length ∧ p.getD v 0 = myId then
              some (treeOfParentsAux p v) else none) = ls' := by
          have hmap_eq : ((List.range (ls'.map RootedTree.numNodes).sum).map
              (c.numNodes + ·)).map (nxt + ·) =
              (List.range (ls'.map RootedTree.numNodes).sum).map ((nxt + c.numNodes) + ·) := by
            rw [List.map_map]
            apply List.map_congr_left
            intro r _
            simp only [Function.comp_apply]; omega
          rw [hmap_eq]
          exact ihl (nxt + c.numNodes) hls' (by omega)
            (by simp only [List.map_cons, List.sum_cons] at hle; omega) hls'_slice
            (fun v hv1 hv2 => by
              rcases hgis v (by simp only [List.map_cons, List.sum_cons]; omega) hv2 with h1 | h2
              · exact Or.inl (by omega)
              · simp only [List.map_cons, List.sum_cons] at h2
                exact Or.inr (by omega))
        rw [hleft, hright, List.singleton_append]
    exact hgo cs (myId + 1) (fun _ hc => hc) (by omega) (by omega)
      (fun k hk => by
        have h1 := hslice (k + 1) (by rw [RootedTree.numNodes_node]; omega)
        rw [show myId + (k + 1) = (myId + 1) + k by omega] at h1
        rw [h1, parentsOfTreeAux]
        rfl)
      (fun v hv1 hv2 => by
        rcases hisol v (by rw [RootedTree.numNodes_node]; omega) hv2 with h1 | h2
        · exact Or.inl (by omega)
        · rw [RootedTree.numNodes_node] at h2
          exact Or.inr (by omega))

/-- Decoding `parentsOfTree t` recovers `t` exactly. -/
theorem treeOfParents_parentsOfTree (t : RootedTree) :
    treeOfParents (parentsOfTree t) = t := by
  refine treeOfParentsAux_parentsOfTreeAux t 0 0 (parentsOfTree t)
    (by rw [parentsOfTree, length_parentsOfTreeAux]; omega)
    (fun k _ => by simp [parentsOfTree])
    (fun v hv1 hv2 => by rw [parentsOfTree, length_parentsOfTreeAux] at hv2; omega)

end Papers.arxiv_1510_00958
