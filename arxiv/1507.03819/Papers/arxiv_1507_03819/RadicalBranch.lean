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

public import Papers.arxiv_1507_03819.ColeDrain
public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Euclidean Radical Endpoint Branches and `≤ 2`-Root Crossing Oracle

This module provides the Euclidean algebraic geometry primitive shared by both parametric searches
in Buchin–Ophelders–Speckmann (`arXiv:1507.03819`, Sections 3.1 and 4.3):

* `RadicalBranch`: represents an endpoint branch `ε ↦ alpha + beta * √(ε² - hSq)`.
* `branchRootsAt`: closed-form `O(1)` computation of at most 2 candidate positive crossing roots
  between any two radical branches (`branchRootsAt_length_le`, `branchRootsAt_orderConstantOn`).
* `segMin`, `segLeftBranch`, `segRightBranch`: closed-form Euclidean segment sublevel minima and
  left/right endpoint branches in any real inner product space `E`.

## Main definitions

* `RadicalBranch`, `clampSq`, `RadicalBranch.evalAt`, `branchRootsAt`.
* `segMinSq`, `segMin`, `segLeftBranch`, `segRightBranch`.

## Main results

* `branchRootsAt_length_le`: `(branchRootsAt lo a b).length ≤ 2`.
* `branchRootsAt_orderConstantOn`: any root-free open subinterval of `(lo, ∞)` has constant
  relative order between two radical branches.
* `RadicalBranch.left_ne_right_of_orderConstantOn`: a nonincreasing left branch and nondecreasing
  right branch with distinct constant values cannot coincide on an `OrderConstantOn` open interval.
* `segMin_eq_sInf`, `segLeftBranch_eval_eq`, `segRightBranch_eval_eq`.

## References

* K. Buchin, T. Ophelders, B. Speckmann, *Computing the Similarity Between Moving Curves*,
  arXiv:1507.03819, Sections 3.1 (`sec:paramConst`) and 4.3 (`sec:paramDyn`).
-/

public section

namespace Papers.arxiv_1507_03819

/-! ## Radical branches `ε ↦ α + β * √(ε² - h²)` and `≤ 2`-root crossing oracle -/

/-- A Euclidean sublevel endpoint branch `ε ↦ alpha + beta * √(ε² - hSq)`. -/
@[ext]
structure RadicalBranch where
  /-- Constant affine offset `α`. -/
  alpha : ℝ
  /-- Signed radical coefficient `β`. -/
  beta : ℝ
  /-- Squared perpendicular distance parameter `h²`. -/
  hSq : ℝ

/-- Clamp `hSq` into `[0, lo²]` so `ε² - clampSq lo hSq > 0` for all `ε > lo ≥ 0`. -/
noncomputable def clampSq (lo hSq : ℝ) : ℝ :=
  min (max hSq 0) (lo ^ 2)

theorem clampSq_nonneg (lo hSq : ℝ) : 0 ≤ clampSq lo hSq :=
  le_min (le_max_right _ _) (sq_nonneg lo)

theorem clampSq_le_sq (lo hSq : ℝ) : clampSq lo hSq ≤ lo ^ 2 :=
  min_le_right _ _

theorem clampSq_eq_of_bounds {lo hSq : ℝ} (h0 : 0 ≤ hSq) (hle : hSq ≤ lo ^ 2) :
    clampSq lo hSq = hSq := by
  unfold clampSq; rw [max_eq_left h0, min_eq_left hle]

/-- Evaluate a `RadicalBranch` with `hSq` clamped to `[0, lo²]`. -/
noncomputable def RadicalBranch.evalAt (lo : ℝ) (b : RadicalBranch) (ε : ℝ) : ℝ :=
  b.alpha + b.beta * Real.sqrt (ε ^ 2 - clampSq lo b.hSq)

theorem RadicalBranch.evalAt_eq (lo : ℝ) (b : RadicalBranch) (ε : ℝ) :
    b.evalAt lo ε = b.alpha + b.beta * Real.sqrt (ε ^ 2 - clampSq lo b.hSq) := by
  rw [evalAt]

@[fun_prop]
theorem RadicalBranch.continuous_evalAt (lo : ℝ) (b : RadicalBranch) :
    Continuous (b.evalAt lo) := by
  unfold evalAt
  exact continuous_const.add
    (continuous_const.mul (Real.continuous_sqrt.comp ((continuous_pow 2).sub continuous_const)))

/-- Closed-form list of at most 2 candidate positive crossing roots of
`a.evalAt lo ε = b.evalAt lo ε`. -/
noncomputable def branchRootsAt (lo : ℝ) (a b : RadicalBranch) : List ℝ :=
  let p₁ := clampSq lo a.hSq
  let p₂ := clampSq lo b.hSq
  let d := b.alpha - a.alpha
  let c₁ := a.beta ^ 2 + b.beta ^ 2
  let c₀ := a.beta ^ 2 * p₁ + b.beta ^ 2 * p₂ + d ^ 2
  let k := 4 * a.beta ^ 2 * b.beta ^ 2
  let A := c₁ ^ 2 - k
  let B := k * (p₁ + p₂) - 2 * c₁ * c₀
  let C := c₀ ^ 2 - k * p₁ * p₂
  if A ≠ 0 then
    let disc := B ^ 2 - 4 * A * C
    if 0 ≤ disc then
      [Real.sqrt ((-B - Real.sqrt disc) / (2 * A)), Real.sqrt ((-B + Real.sqrt disc) / (2 * A))]
    else []
  else if B ≠ 0 then
    [Real.sqrt (-C / B)]
  else []

theorem branchRootsAt_length_le (lo : ℝ) (a b : RadicalBranch) :
    (branchRootsAt lo a b).length ≤ 2 := by
  unfold branchRootsAt; dsimp only
  split_ifs <;> simp

/-- If `a.evalAt lo` and `b.evalAt lo` avoid all points of `branchRootsAt lo a b` on `(l, r)`
with `0 ≤ lo ≤ l < r`, then their relative order is constant on `(l, r)`. -/
theorem branchRootsAt_orderConstantOn {lo : ℝ} (hlo : 0 ≤ lo) (a b : RadicalBranch)
    {l r : ℝ} (hl : lo ≤ l) (hlr : l < r)
    (hno : ∀ x ∈ branchRootsAt lo a b, ¬(l < x ∧ x < r)) :
    OrderConstantOn (RadicalBranch.evalAt lo) a b l r := by
  rw [orderConstantOn_iff]
  by_cases hex : ∃ ε, l < ε ∧ ε < r ∧ a.evalAt lo ε = b.evalAt lo ε
  · obtain ⟨ε, hε1, hε2, heq⟩ := hex
    right; right
    let p₁ := clampSq lo a.hSq
    let p₂ := clampSq lo b.hSq
    have hε_pos : 0 < ε := by linarith
    have hlo_lt_ε : lo < ε := lt_of_le_of_lt hl hε1
    have hp1_lt : p₁ < ε ^ 2 := lt_of_le_of_lt (clampSq_le_sq lo a.hSq) (by nlinarith)
    have hp2_lt : p₂ < ε ^ 2 := lt_of_le_of_lt (clampSq_le_sq lo b.hSq) (by nlinarith)
    let u := ε ^ 2
    let s₁ := Real.sqrt (u - p₁)
    let s₂ := Real.sqrt (u - p₂)
    have hs1_pos : 0 < s₁ := Real.sqrt_pos.mpr (by linarith)
    have hs2_pos : 0 < s₂ := Real.sqrt_pos.mpr (by linarith)
    have hs1_sq : s₁ ^ 2 = u - p₁ := Real.sq_sqrt (by linarith)
    have hs2_sq : s₂ ^ 2 = u - p₂ := Real.sq_sqrt (by linarith)
    have heq' : a.alpha + a.beta * s₁ = b.alpha + b.beta * s₂ := heq
    let d := b.alpha - a.alpha
    let c₁ := a.beta ^ 2 + b.beta ^ 2
    let c₀ := a.beta ^ 2 * p₁ + b.beta ^ 2 * p₂ + d ^ 2
    let k := 4 * a.beta ^ 2 * b.beta ^ 2
    let A := c₁ ^ 2 - k
    let B := k * (p₁ + p₂) - 2 * c₁ * c₀
    let C := c₀ ^ 2 - k * p₁ * p₂
    have hstep1 : a.beta * s₁ - b.beta * s₂ = d := by dsimp only [d]; linarith
    have hstep2 : c₁ * u - c₀ = 2 * a.beta * b.beta * (s₁ * s₂) := by
      have hsq : (a.beta * s₁ - b.beta * s₂) ^ 2 = d ^ 2 := by rw [hstep1]
      dsimp only [c₁, c₀]
      linear_combination hsq - a.beta ^ 2 * hs1_sq - b.beta ^ 2 * hs2_sq
    have hquad : A * u ^ 2 + B * u + C = 0 := by
      have hsq2 : (c₁ * u - c₀) ^ 2 = (2 * a.beta * b.beta * (s₁ * s₂)) ^ 2 := by rw [hstep2]
      dsimp only [A, B, C, k]
      linear_combination hsq2 + 4 * a.beta ^ 2 * b.beta ^ 2 * (s₂ ^ 2 * hs1_sq + (u - p₁) * hs2_sq)
    by_cases hA : A ≠ 0
    · exfalso
      have hdisc_eq : B ^ 2 - 4 * A * C = (2 * A * u + B) ^ 2 := by
        linear_combination -4 * A * hquad
      have hdisc_nn : 0 ≤ B ^ 2 - 4 * A * C := by rw [hdisc_eq]; exact sq_nonneg _
      have hroot_mem : ε ∈ branchRootsAt lo a b := by
        unfold branchRootsAt; dsimp only
        change ε ∈ (if A ≠ 0 then
          if 0 ≤ B ^ 2 - 4 * A * C then
            [Real.sqrt ((-B - Real.sqrt (B ^ 2 - 4 * A * C)) / (2 * A)),
             Real.sqrt ((-B + Real.sqrt (B ^ 2 - 4 * A * C)) / (2 * A))]
          else [] else if B ≠ 0 then [Real.sqrt (-C / B)] else [])
        rw [ite_eq_left hA, ite_eq_left hdisc_nn]
        have hsq_eq : (2 * A * u + B) ^ 2 = (Real.sqrt (B ^ 2 - 4 * A * C)) ^ 2 := by
          rw [Real.sq_sqrt hdisc_nn, hdisc_eq]
        have hpm := sq_eq_sq_iff_eq_or_eq_neg.mp hsq_eq
        have h2A : 2 * A ≠ 0 := mul_ne_zero two_ne_zero hA
        rcases hpm with hpos | hneg
        · have hu_eq : u = (-B + Real.sqrt (B ^ 2 - 4 * A * C)) / (2 * A) := by
            rw [eq_div_iff h2A]; linarith
          have hε_eq : ε = Real.sqrt ((-B + Real.sqrt (B ^ 2 - 4 * A * C)) / (2 * A)) := by
            rw [← hu_eq]; exact (Real.sqrt_sq hε_pos.le).symm
          simp [hε_eq]
        · have hu_eq : u = (-B - Real.sqrt (B ^ 2 - 4 * A * C)) / (2 * A) := by
            rw [eq_div_iff h2A]; linarith
          have hε_eq : ε = Real.sqrt ((-B - Real.sqrt (B ^ 2 - 4 * A * C)) / (2 * A)) := by
            rw [← hu_eq]; exact (Real.sqrt_sq hε_pos.le).symm
          simp [hε_eq]
      exact hno ε hroot_mem ⟨hε1, hε2⟩
    · push Not at hA
      by_cases hB : B ≠ 0
      · exfalso
        have hu_eq : u = -C / B := by
          have hlin : B * u + C = 0 := by rw [hA] at hquad; linarith
          rw [eq_div_iff hB]; linarith
        have hroot_mem : ε ∈ branchRootsAt lo a b := by
          unfold branchRootsAt; dsimp only
          change ε ∈ (if A ≠ 0 then
            if 0 ≤ B ^ 2 - 4 * A * C then
              [Real.sqrt ((-B - Real.sqrt (B ^ 2 - 4 * A * C)) / (2 * A)),
               Real.sqrt ((-B + Real.sqrt (B ^ 2 - 4 * A * C)) / (2 * A))]
            else [] else if B ≠ 0 then [Real.sqrt (-C / B)] else [])
          rw [ite_eq_right (not_not.mpr hA), ite_eq_left hB]
          have hε_eq : ε = Real.sqrt (-C / B) := by
            rw [← hu_eq]; exact (Real.sqrt_sq hε_pos.le).symm
          simp [hε_eq]
        exact hno ε hroot_mem ⟨hε1, hε2⟩
      · push Not at hB
        have hA_fac : (a.beta ^ 2 - b.beta ^ 2) ^ 2 = 0 := by
          dsimp only [A, c₁, k] at hA; linear_combination hA
        have hb_sq : a.beta ^ 2 = b.beta ^ 2 := by
          have := sq_eq_zero_iff.mp hA_fac; linarith
        have hB_fac : -4 * a.beta ^ 2 * d ^ 2 = 0 := by
          dsimp only [B, c₁, c₀, k] at hB
          rw [← hb_sq] at hB
          linarith
        have hmul0 : a.beta = 0 ∨ d = 0 := by
          have : a.beta ^ 2 * d ^ 2 = 0 := by linarith
          rcases mul_eq_zero.mp this with h1 | h2
          · exact Or.inl (sq_eq_zero_iff.mp h1)
          · exact Or.inr (sq_eq_zero_iff.mp h2)
        rcases hmul0 with hab0 | hd0
        · have hbb0 : b.beta = 0 := sq_eq_zero_iff.mp (by rw [← hb_sq, hab0]; norm_num)
          have hα : a.alpha = b.alpha := by rw [hab0, hbb0] at heq'; linarith
          intro ε' _ _; simp [RadicalBranch.evalAt, hab0, hbb0, hα]
        · have hα : a.alpha = b.alpha := by dsimp only [d] at hd0; linarith
          have hpm := sq_eq_sq_iff_eq_or_eq_neg.mp hb_sq
          have hβ : a.beta = b.beta := by
            rcases hpm with h | h
            · exact h
            · by_cases hbb0 : b.beta = 0
              · linarith
              · exfalso
                have : b.beta * (s₁ + s₂) = 0 := by
                  rw [hα, h] at heq'; linarith
                rcases mul_eq_zero.mp this with h1 | h2
                · exact hbb0 h1
                · linarith
          by_cases hab0 : a.beta = 0
          · have hbb0 : b.beta = 0 := by linarith
            intro ε' _ _; simp [RadicalBranch.evalAt, hab0, hbb0, hα]
          · have hs_eq : s₁ = s₂ := by
              have : a.beta * s₁ = a.beta * s₂ := by rw [hα, ← hβ] at heq'; linarith
              exact mul_left_cancel₀ hab0 this
            have hp_eq : p₁ = p₂ := by
              have : s₁ ^ 2 = s₂ ^ 2 := by rw [hs_eq]
              linarith [hs1_sq, hs2_sq]
            intro ε' _ _
            simp only [RadicalBranch.evalAt, hα, hβ]
            have hcl : clampSq lo a.hSq = clampSq lo b.hSq := hp_eq
            rw [hcl]
  · push Not at hex
    let f : ℝ → ℝ := fun ε => a.evalAt lo ε - b.evalAt lo ε
    have hf_cont : Continuous f := (a.continuous_evalAt lo).sub (b.continuous_evalAt lo)
    have hf_ne : ∀ ε, l < ε → ε < r → f ε ≠ 0 := fun ε h1 h2 h0 =>
      hex ε h1 h2 (sub_eq_zero.mp h0)
    let mid := (l + r) / 2
    have hmid1 : l < mid := by dsimp only [mid]; linarith
    have hmid2 : mid < r := by dsimp only [mid]; linarith
    rcases lt_or_gt_of_ne (hf_ne mid hmid1 hmid2) with hneg | hpos
    · left
      intro ε h1 h2
      by_contra hge; push Not at hge
      have hpos' : 0 < f ε := lt_of_le_of_ne (sub_nonneg.mpr hge) (hf_ne ε h1 h2).symm
      rcases le_total mid ε with hme | hem
      · have h0_in : (0 : ℝ) ∈ Set.Icc (f mid) (f ε) := ⟨hneg.le, hpos'.le⟩
        obtain ⟨c, hc, hfc⟩ := intermediate_value_Icc hme hf_cont.continuousOn h0_in
        exact hf_ne c (lt_of_lt_of_le hmid1 hc.1) (lt_of_le_of_lt hc.2 h2) hfc
      · have h0_in : (0 : ℝ) ∈ Set.Icc (f mid) (f ε) := ⟨hneg.le, hpos'.le⟩
        obtain ⟨c, hc, hfc⟩ := intermediate_value_Icc' hem hf_cont.continuousOn h0_in
        exact hf_ne c (lt_of_lt_of_le h1 hc.1) (lt_of_le_of_lt hc.2 hmid2) hfc
    · right; left
      intro ε h1 h2
      by_contra hge; push Not at hge
      have hneg' : f ε < 0 := lt_of_le_of_ne (sub_nonpos.mpr hge) (hf_ne ε h1 h2)
      rcases le_total mid ε with hme | hem
      · have h0_in : (0 : ℝ) ∈ Set.Icc (f ε) (f mid) := ⟨hneg'.le, hpos.le⟩
        obtain ⟨c, hc, hfc⟩ := intermediate_value_Icc' hme hf_cont.continuousOn h0_in
        exact hf_ne c (lt_of_lt_of_le hmid1 hc.1) (lt_of_le_of_lt hc.2 h2) hfc
      · have h0_in : (0 : ℝ) ∈ Set.Icc (f ε) (f mid) := ⟨hneg'.le, hpos.le⟩
        obtain ⟨c, hc, hfc⟩ := intermediate_value_Icc hem hf_cont.continuousOn h0_in
        exact hf_ne c (lt_of_lt_of_le h1 hc.1) (lt_of_le_of_lt hc.2 hmid2) hfc

/-- A nonincreasing left branch (`a.beta ≤ 0`) and a nondecreasing right branch (`0 ≤ b.beta`)
with distinct constant values cannot coincide on a nonempty open interval `(l, r)` where
`OrderConstantOn` holds. -/
theorem RadicalBranch.left_ne_right_of_orderConstantOn {lo l r : ℝ} (hlo : 0 ≤ lo)
    (hl : lo ≤ l) (hlr : l < r) {a b : RadicalBranch}
    (ha : a.beta ≤ 0) (hb : 0 ≤ b.beta)
    (hconst_ne : a.beta = 0 → b.beta = 0 → a.alpha ≠ b.alpha)
    (hord : OrderConstantOn (RadicalBranch.evalAt lo) a b l r) :
    ∀ ε, l < ε → ε < r → a.evalAt lo ε ≠ b.evalAt lo ε := by
  rcases orderConstantOn_iff.mp hord with h1 | h2 | h3
  · exact fun ε hε1 hε2 => (h1 ε hε1 hε2).ne
  · exact fun ε hε1 hε2 => (h2 ε hε1 hε2).ne'
  · exfalso
    let e₁ := (2 * l + r) / 3
    let e₂ := (l + 2 * r) / 3
    have he1_1 : l < e₁ := by dsimp only [e₁]; linarith
    have he1_2 : e₁ < r := by dsimp only [e₁]; linarith
    have he2_1 : l < e₂ := by dsimp only [e₂]; linarith
    have he2_2 : e₂ < r := by dsimp only [e₂]; linarith
    have he12 : e₁ < e₂ := by dsimp only [e₁, e₂]; linarith
    have heq1 := h3 e₁ he1_1 he1_2
    have heq2 := h3 e₂ he2_1 he2_2
    by_cases h0 : a.beta = 0 ∧ b.beta = 0
    · simp only [RadicalBranch.evalAt, h0.1, h0.2, zero_mul, add_zero] at heq1
      exact hconst_ne h0.1 h0.2 heq1
    · have hs_lt : ∀ p, p ≤ lo ^ 2 → Real.sqrt (e₁ ^ 2 - p) < Real.sqrt (e₂ ^ 2 - p) := by
        intro p hp
        refine Real.sqrt_lt_sqrt (by nlinarith) (by nlinarith)
      have hs1 := hs_lt (clampSq lo a.hSq) (clampSq_le_sq lo a.hSq)
      have hs2 := hs_lt (clampSq lo b.hSq) (clampSq_le_sq lo b.hSq)
      simp only [RadicalBranch.evalAt] at heq1 heq2
      rcases lt_or_eq_of_le ha with ha_lt | ha_eq
      · have hle_b : b.beta * Real.sqrt (e₁ ^ 2 - clampSq lo b.hSq) ≤
            b.beta * Real.sqrt (e₂ ^ 2 - clampSq lo b.hSq) :=
          mul_le_mul_of_nonneg_left hs2.le hb
        have hlt_a : a.beta * Real.sqrt (e₂ ^ 2 - clampSq lo a.hSq) <
            a.beta * Real.sqrt (e₁ ^ 2 - clampSq lo a.hSq) :=
          mul_lt_mul_of_neg_left hs1 ha_lt
        linarith
      · have hb_lt : 0 < b.beta := lt_of_le_of_ne hb fun hb0 => h0 ⟨ha_eq, hb0.symm⟩
        have hlt_b : b.beta * Real.sqrt (e₁ ^ 2 - clampSq lo b.hSq) <
            b.beta * Real.sqrt (e₂ ^ 2 - clampSq lo b.hSq) :=
          mul_lt_mul_of_pos_left hs2 hb_lt
        rw [ha_eq] at heq1 heq2
        linarith

/-! ## Euclidean segment sublevel closed forms -/

section EuclideanSegment

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Minimum squared distance from `q` to the segment `u ↦ p₀ + u • v` (`u ∈ [0, 1]`). -/
noncomputable def segMinSq (p₀ v q : E) : ℝ :=
  let _ := Classical.propDecidable
  if v = 0 then ‖p₀ - q‖ ^ 2
  else
    let uStar := -inner ℝ (p₀ - q) v / ‖v‖ ^ 2
    let uC := min 1 (max 0 uStar)
    ‖(p₀ - q) + uC • v‖ ^ 2

/-- Minimum Euclidean distance from `q` to the segment `u ↦ p₀ + u • v` (`u ∈ [0, 1]`). -/
noncomputable def segMin (p₀ v q : E) : ℝ :=
  Real.sqrt (segMinSq p₀ v q)

theorem segMinSq_nonneg (p₀ v q : E) : 0 ≤ segMinSq p₀ v q := by
  unfold segMinSq; split_ifs <;> positivity

theorem segMin_nonneg (p₀ v q : E) : 0 ≤ segMin p₀ v q :=
  Real.sqrt_nonneg _

/-- Orthogonal decomposition of `‖(p₀ - q) + u • v‖²` around the unconstrained minimizer `uStar`. -/
private theorem seg_norm_sq_decomp (p₀ v q : E) (hv : v ≠ 0) (u : ℝ) :
    let uStar := -inner ℝ (p₀ - q) v / ‖v‖ ^ 2
    ‖(p₀ - q) + u • v‖ ^ 2 = ‖(p₀ - q) + uStar • v‖ ^ 2 + ‖v‖ ^ 2 * (u - uStar) ^ 2 := by
  intro uStar
  have hv_sq : ‖v‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hv)
  have horth : inner ℝ ((p₀ - q) + uStar • v) v = 0 := by
    rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    dsimp only [uStar]; field_simp [hv_sq]; ring
  have hsplit : (p₀ - q) + u • v = ((p₀ - q) + uStar • v) + (u - uStar) • v := by
    rw [sub_smul]; abel
  rw [hsplit, norm_add_sq_real, real_inner_smul_right, horth, mul_zero, mul_zero, add_zero,
    norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

/-- `segMin p₀ v q` equals the infimum of `‖p₀ + (x - a) • v - q‖` on `[a, a + 1]`. -/
theorem segMin_eq_sInf (a : ℝ) (p₀ v q : E) :
    sInf ((fun x => ‖p₀ + (x - a) • v - q‖) '' Set.Icc a (a + 1)) = segMin p₀ v q := by
  have hrewrite : ∀ x, p₀ + (x - a) • v - q = (p₀ - q) + (x - a) • v := fun x => by abel
  by_cases hv : v = 0
  · subst hv
    have hval : ∀ x, ‖p₀ + (x - a) • (0 : E) - q‖ = ‖p₀ - q‖ := fun x => by simp
    have hseg : segMin p₀ (0 : E) q = ‖p₀ - q‖ := by
      unfold segMin segMinSq; rw [ite_eq_left rfl, Real.sqrt_sq (norm_nonneg _)]
    rw [hseg]
    simp_rw [hval]
    apply le_antisymm
    · exact csInf_le ⟨0, by rintro _ ⟨x, _, rfl⟩; exact norm_nonneg _⟩
        ⟨a, ⟨le_rfl, by linarith⟩, rfl⟩
    · exact le_csInf ⟨‖p₀ - q‖, a, ⟨le_rfl, by linarith⟩, rfl⟩
        (by rintro _ ⟨_, _, rfl⟩; exact le_rfl)
  · let uStar := -inner ℝ (p₀ - q) v / ‖v‖ ^ 2
    let uC := min 1 (max 0 uStar)
    have huC0 : 0 ≤ uC := le_min zero_le_one (le_max_left _ _)
    have huC1 : uC ≤ 1 := min_le_left _ _
    have hseg : segMin p₀ v q = ‖(p₀ - q) + uC • v‖ := by
      unfold segMin segMinSq; rw [ite_eq_right hv]; exact Real.sqrt_sq (norm_nonneg _)
    rw [hseg]
    apply le_antisymm
    · refine csInf_le ⟨0, by rintro _ ⟨x, _, rfl⟩; exact norm_nonneg _⟩
        ⟨a + uC, ⟨by linarith, by linarith⟩, ?_⟩
      dsimp only; rw [hrewrite, add_sub_cancel_left]
    · refine le_csInf ⟨‖(p₀ - q) + uC • v‖, a + uC, ⟨by linarith, by linarith⟩, by
          dsimp only; rw [hrewrite, add_sub_cancel_left]⟩ ?_
      rintro _ ⟨x, ⟨hx0, hx1⟩, rfl⟩
      dsimp only; rw [hrewrite]
      have hsq : ‖(p₀ - q) + uC • v‖ ^ 2 ≤ ‖(p₀ - q) + (x - a) • v‖ ^ 2 := by
        rw [seg_norm_sq_decomp p₀ v q hv uC, seg_norm_sq_decomp p₀ v q hv (x - a)]
        have hu_le : (uC - uStar) ^ 2 ≤ ((x - a) - uStar) ^ 2 := by
          by_cases h0 : uStar < 0
          · have : uC = 0 := by dsimp only [uC]; rw [max_eq_left h0.le]; norm_num
            rw [this]; nlinarith
          · push Not at h0
            by_cases h1 : 1 < uStar
            · have : uC = 1 := by dsimp only [uC]; rw [max_eq_right h0, min_eq_left h1.le]
              rw [this]; nlinarith
            · push Not at h1
              have : uC = uStar := by dsimp only [uC]; rw [max_eq_right h0, min_eq_right h1]
              rw [this]; nlinarith
        nlinarith [sq_nonneg ‖v‖]
      nlinarith [norm_nonneg ((p₀ - q) + uC • v), norm_nonneg ((p₀ - q) + (x - a) • v)]

/-- Left endpoint branch of `{x ∈ [a, a + 1] | ‖p₀ + (x - a) • v - q‖ ≤ ε}` on `(lo, hi)`
free of vertex distances and `segMin`. -/
noncomputable def segLeftBranch (a : ℝ) (p₀ v q : E) (lo : ℝ) : RadicalBranch :=
  let _ := Classical.propDecidable
  if v = 0 ∨ ‖p₀ - q‖ ≤ lo then
    ⟨a, 0, 0⟩
  else
    let uStar := -inner ℝ (p₀ - q) v / ‖v‖ ^ 2
    ⟨a + uStar, -(1 / ‖v‖), ‖(p₀ - q) + uStar • v‖ ^ 2⟩

/-- Right endpoint branch of `{x ∈ [a, a + 1] | ‖p₀ + (x - a) • v - q‖ ≤ ε}` on `(lo, hi)`
free of vertex distances and `segMin`. -/
noncomputable def segRightBranch (a : ℝ) (p₀ v q : E) (lo : ℝ) : RadicalBranch :=
  let _ := Classical.propDecidable
  if v = 0 ∨ ‖p₀ + v - q‖ ≤ lo then
    ⟨a + 1, 0, 0⟩
  else
    let uStar := -inner ℝ (p₀ - q) v / ‖v‖ ^ 2
    ⟨a + uStar, 1 / ‖v‖, ‖(p₀ - q) + uStar • v‖ ^ 2⟩

theorem segLeftBranch_beta_nonpos (a : ℝ) (p₀ v q : E) (lo : ℝ) :
    (segLeftBranch a p₀ v q lo).beta ≤ 0 := by
  unfold segLeftBranch; split_ifs
  · exact le_rfl
  · dsimp only; exact neg_nonpos.mpr (by positivity)

theorem segRightBranch_beta_nonneg (a : ℝ) (p₀ v q : E) (lo : ℝ) :
    0 ≤ (segRightBranch a p₀ v q lo).beta := by
  unfold segRightBranch; split_ifs
  · exact le_rfl
  · dsimp only; have := norm_nonneg v; positivity

theorem segLeftBranch_ne_right_const (a : ℝ) (p₁ v₁ q₁ p₂ v₂ q₂ : E) (lo : ℝ)
    (h1 : (segLeftBranch a p₁ v₁ q₁ lo).beta = 0)
    (h2 : (segRightBranch a p₂ v₂ q₂ lo).beta = 0) :
    (segLeftBranch a p₁ v₁ q₁ lo).alpha ≠ (segRightBranch a p₂ v₂ q₂ lo).alpha := by
  unfold segLeftBranch at h1 ⊢
  unfold segRightBranch at h2 ⊢
  split_ifs at h1 h2 ⊢ with hc1 hc2
  · linarith
  · push Not at hc2; dsimp only at h2
    have hpos : 0 < 1 / ‖v₂‖ := one_div_pos.mpr (norm_pos_iff.mpr hc2.1)
    linarith
  · push Not at hc1; dsimp only at h1
    have hpos : 0 < 1 / ‖v₁‖ := one_div_pos.mpr (norm_pos_iff.mpr hc1.1)
    linarith
  · push Not at hc1; dsimp only at h1
    have hpos : 0 < 1 / ‖v₁‖ := one_div_pos.mpr (norm_pos_iff.mpr hc1.1)
    linarith

private theorem seg_hSq_le_minSq (p₀ v q : E) (hv : v ≠ 0) :
    let uStar := -inner ℝ (p₀ - q) v / ‖v‖ ^ 2
    ‖(p₀ - q) + uStar • v‖ ^ 2 ≤ segMin p₀ v q ^ 2 := by
  intro uStar
  unfold segMin segMinSq
  rw [ite_eq_right hv, Real.sq_sqrt (sq_nonneg _),
    seg_norm_sq_decomp p₀ v q hv (min 1 (max 0 uStar))]
  dsimp only [uStar]
  nlinarith [sq_nonneg ‖v‖,
    sq_nonneg (min 1 (max 0 (-inner ℝ (p₀ - q) v / ‖v‖ ^ 2)) - (-inner ℝ (p₀ - q) v / ‖v‖ ^ 2))]

/-- Exact left endpoint formula on `(lo, hi)` when `segMin ≤ lo < ε` and `‖p₀ - q‖ ∉ (lo, ε]`. -/
theorem segLeftBranch_eval_eq (a : ℝ) (p₀ v q : E) {lo ε : ℝ}
    (hlo : 0 ≤ lo) (hmin : segMin p₀ v q ≤ lo) (hε : lo < ε)
    (hvtx : ¬(lo < ‖p₀ - q‖ ∧ ‖p₀ - q‖ ≤ ε)) :
    sInf {x : ℝ | x ∈ Set.Icc a (a + 1) ∧ ‖p₀ + (x - a) • v - q‖ ≤ ε} =
      (segLeftBranch a p₀ v q lo).evalAt lo ε := by
  set S := {x : ℝ | x ∈ Set.Icc a (a + 1) ∧ ‖p₀ + (x - a) • v - q‖ ≤ ε}
  have hrewrite : ∀ x, p₀ + (x - a) • v - q = (p₀ - q) + (x - a) • v := fun x => by abel
  have hbdd : BddBelow S := ⟨a, fun _ hx => hx.1.1⟩
  have hne : S.Nonempty := by
    have hm : sInf ((fun x => ‖p₀ + (x - a) • v - q‖) '' Set.Icc a (a + 1)) ≤ ε := by
      rw [segMin_eq_sInf]; linarith
    have hcont : Continuous (fun x => ‖p₀ + (x - a) • v - q‖) :=
      ((continuous_const.add ((continuous_id.sub continuous_const).smul continuous_const)).sub
        continuous_const).norm
    obtain ⟨x₀, hx₀, hminx⟩ := isCompact_Icc.exists_isMinOn
      (Set.nonempty_Icc.mpr (by linarith : a ≤ a + 1)) hcont.continuousOn
    refine ⟨x₀, hx₀, ?_⟩
    have hle : ‖p₀ + (x₀ - a) • v - q‖ ≤
        sInf ((fun x => ‖p₀ + (x - a) • v - q‖) '' Set.Icc a (a + 1)) :=
      le_csInf ⟨_, a, ⟨le_rfl, by linarith⟩, rfl⟩ (by rintro _ ⟨x, hx, rfl⟩; exact hminx hx)
    exact hle.trans hm
  unfold segLeftBranch
  by_cases h0 : v = 0 ∨ ‖p₀ - q‖ ≤ lo
  · rw [ite_eq_left h0]
    simp only [RadicalBranch.evalAt, zero_mul, add_zero]
    have ha_in : a ∈ S := by
      refine ⟨⟨le_rfl, by linarith⟩, ?_⟩
      rcases h0 with rfl | hle
      · have hmin0 : segMin p₀ 0 q = ‖p₀ - q‖ := by
          unfold segMin segMinSq; rw [ite_eq_left rfl, Real.sqrt_sq (norm_nonneg _)]
        simp only [sub_self, zero_smul, add_zero]; linarith
      · simp only [sub_self, zero_smul, add_zero]; linarith
    exact le_antisymm (csInf_le hbdd ha_in) (le_csInf hne fun _ hx => hx.1.1)
  · rw [ite_eq_right h0]
    push Not at h0
    obtain ⟨hv, hvtx_gt_lo⟩ := h0
    have hvtx_gt_ε : ε < ‖p₀ - q‖ := by
      by_contra hle; push Not at hle; exact hvtx ⟨hvtx_gt_lo, hle⟩
    let uStar := -inner ℝ (p₀ - q) v / ‖v‖ ^ 2
    let hSq := ‖(p₀ - q) + uStar • v‖ ^ 2
    have hhSq_le : hSq ≤ lo ^ 2 :=
      (seg_hSq_le_minSq p₀ v q hv).trans (by nlinarith [segMin_nonneg p₀ v q])
    have hclamp : clampSq lo hSq = hSq := clampSq_eq_of_bounds (sq_nonneg _) hhSq_le
    change sInf S = (a + uStar) + -(1 / ‖v‖) * Real.sqrt (ε ^ 2 - clampSq lo hSq)
    rw [hclamp]
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    let r := Real.sqrt (ε ^ 2 - hSq) / ‖v‖
    have hr_nn : 0 ≤ r := by positivity
    have hrad_nn : 0 ≤ ε ^ 2 - hSq := by nlinarith
    have hr_sq : (‖v‖ * r) ^ 2 = ε ^ 2 - hSq := by
      dsimp only [r]; field_simp [hv_pos.ne']; exact Real.sq_sqrt hrad_nn
    have hmem_iff : ∀ x, x ∈ S ↔ a ≤ x ∧ x ≤ a + 1 ∧ |x - (a + uStar)| ≤ r := by
      intro x; simp only [S, Set.mem_ofPred_eq, Set.mem_Icc, and_assoc]
      refine and_congr_right fun _ => and_congr_right fun _ => ?_
      have hsq_iff : ‖p₀ + (x - a) • v - q‖ ≤ ε ↔
          ‖p₀ + (x - a) • v - q‖ ^ 2 ≤ ε ^ 2 :=
        ⟨fun h => by nlinarith [norm_nonneg (p₀ + (x - a) • v - q)],
          fun h => by nlinarith [norm_nonneg (p₀ + (x - a) • v - q)]⟩
      rw [hsq_iff, hrewrite, seg_norm_sq_decomp p₀ v q hv (x - a)]
      have heq_sub : x - a - uStar = x - (a + uStar) := by ring
      rw [heq_sub]
      constructor
      · intro h
        have h1 : (‖v‖ * |x - (a + uStar)|) ^ 2 ≤ (‖v‖ * r) ^ 2 := by
          rw [hr_sq, mul_pow, sq_abs]; linarith
        have h2 : ‖v‖ * |x - (a + uStar)| ≤ ‖v‖ * r := by
          nlinarith [mul_nonneg hv_pos.le (abs_nonneg (x - (a + uStar))),
            mul_nonneg hv_pos.le hr_nn]
        exact le_of_mul_le_mul_left h2 hv_pos
      · intro h
        have h1 : (‖v‖ * |x - (a + uStar)|) ^ 2 ≤ (‖v‖ * r) ^ 2 := by
          have h2 : ‖v‖ * |x - (a + uStar)| ≤ ‖v‖ * r := mul_le_mul_of_nonneg_left h hv_pos.le
          nlinarith [mul_nonneg hv_pos.le (abs_nonneg (x - (a + uStar))),
            mul_nonneg hv_pos.le hr_nn]
        rw [hr_sq, mul_pow, sq_abs] at h1; linarith
    obtain ⟨x₀, hx₀⟩ := hne
    obtain ⟨hx0a, hx0b, hx0r⟩ := (hmem_iff x₀).mp hx₀
    have ha_out : r < |a - (a + uStar)| := by
      by_contra hle; push Not at hle
      have ha_in : a ∈ S := (hmem_iff a).mpr ⟨le_rfl, by linarith, hle⟩
      have : ‖p₀ - q‖ ≤ ε := by simpa using ha_in.2
      linarith
    have huStar_gt_r : r < uStar := by
      have habs := abs_le.mp hx0r
      have ha_abs : r < |uStar| := by simpa using ha_out
      by_cases hu : 0 ≤ uStar
      · rwa [abs_of_nonneg hu] at ha_abs
      · push Not at hu; rw [abs_of_neg hu] at ha_abs; linarith
    have hpt_in : a + uStar - r ∈ S := by
      rw [hmem_iff]
      refine ⟨by linarith, by linarith [(abs_le.mp hx0r).1], ?_⟩
      have : a + uStar - r - (a + uStar) = -r := by ring
      rw [this, abs_neg, abs_of_nonneg hr_nn]
    have hpt_le : ∀ x ∈ S, a + uStar - r ≤ x := fun x hx => by
      have := (abs_le.mp ((hmem_iff x).mp hx).2.2).1; linarith
    have hEq_inf : sInf S = a + uStar - r :=
      le_antisymm (csInf_le hbdd hpt_in) (le_csInf ⟨x₀, hx₀⟩ hpt_le)
    rw [hEq_inf]; dsimp only [r]; ring

/-- Exact right endpoint formula on `(lo, hi)` when `segMin ≤ lo < ε` and
`‖p₀ + v - q‖ ∉ (lo, ε]`. -/
theorem segRightBranch_eval_eq (a : ℝ) (p₀ v q : E) {lo ε : ℝ}
    (hlo : 0 ≤ lo) (hmin : segMin p₀ v q ≤ lo) (hε : lo < ε)
    (hvtx : ¬(lo < ‖p₀ + v - q‖ ∧ ‖p₀ + v - q‖ ≤ ε)) :
    sSup {x : ℝ | x ∈ Set.Icc a (a + 1) ∧ ‖p₀ + (x - a) • v - q‖ ≤ ε} =
      (segRightBranch a p₀ v q lo).evalAt lo ε := by
  set S := {x : ℝ | x ∈ Set.Icc a (a + 1) ∧ ‖p₀ + (x - a) • v - q‖ ≤ ε}
  have hrewrite : ∀ x, p₀ + (x - a) • v - q = (p₀ - q) + (x - a) • v := fun x => by abel
  have hbdd : BddAbove S := ⟨a + 1, fun _ hx => hx.1.2⟩
  have hne : S.Nonempty := by
    have hm : sInf ((fun x => ‖p₀ + (x - a) • v - q‖) '' Set.Icc a (a + 1)) ≤ ε := by
      rw [segMin_eq_sInf]; linarith
    have hcont : Continuous (fun x => ‖p₀ + (x - a) • v - q‖) :=
      ((continuous_const.add ((continuous_id.sub continuous_const).smul continuous_const)).sub
        continuous_const).norm
    obtain ⟨x₀, hx₀, hminx⟩ := isCompact_Icc.exists_isMinOn
      (Set.nonempty_Icc.mpr (by linarith : a ≤ a + 1)) hcont.continuousOn
    refine ⟨x₀, hx₀, ?_⟩
    have hle : ‖p₀ + (x₀ - a) • v - q‖ ≤
        sInf ((fun x => ‖p₀ + (x - a) • v - q‖) '' Set.Icc a (a + 1)) :=
      le_csInf ⟨_, a, ⟨le_rfl, by linarith⟩, rfl⟩ (by rintro _ ⟨x, hx, rfl⟩; exact hminx hx)
    exact hle.trans hm
  unfold segRightBranch
  by_cases h0 : v = 0 ∨ ‖p₀ + v - q‖ ≤ lo
  · rw [ite_eq_left h0]
    simp only [RadicalBranch.evalAt, zero_mul, add_zero]
    have ha1_in : a + 1 ∈ S := by
      refine ⟨⟨by linarith, le_rfl⟩, ?_⟩
      rcases h0 with rfl | hle
      · have hmin0 : segMin p₀ 0 q = ‖p₀ - q‖ := by
          unfold segMin segMinSq; rw [ite_eq_left rfl, Real.sqrt_sq (norm_nonneg _)]
        simp only [add_sub_cancel_left, one_smul, add_zero]; linarith
      · simp only [add_sub_cancel_left, one_smul]; linarith
    exact le_antisymm (csSup_le hne fun _ hx => hx.1.2) (le_csSup hbdd ha1_in)
  · rw [ite_eq_right h0]
    push Not at h0
    obtain ⟨hv, hvtx_gt_lo⟩ := h0
    have hvtx_gt_ε : ε < ‖p₀ + v - q‖ := by
      by_contra hle; push Not at hle; exact hvtx ⟨hvtx_gt_lo, hle⟩
    let uStar := -inner ℝ (p₀ - q) v / ‖v‖ ^ 2
    let hSq := ‖(p₀ - q) + uStar • v‖ ^ 2
    have hhSq_le : hSq ≤ lo ^ 2 :=
      (seg_hSq_le_minSq p₀ v q hv).trans (by nlinarith [segMin_nonneg p₀ v q])
    have hclamp : clampSq lo hSq = hSq := clampSq_eq_of_bounds (sq_nonneg _) hhSq_le
    change sSup S = (a + uStar) + (1 / ‖v‖) * Real.sqrt (ε ^ 2 - clampSq lo hSq)
    rw [hclamp]
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    let r := Real.sqrt (ε ^ 2 - hSq) / ‖v‖
    have hr_nn : 0 ≤ r := by positivity
    have hrad_nn : 0 ≤ ε ^ 2 - hSq := by nlinarith
    have hr_sq : (‖v‖ * r) ^ 2 = ε ^ 2 - hSq := by
      dsimp only [r]; field_simp [hv_pos.ne']; exact Real.sq_sqrt hrad_nn
    have hmem_iff : ∀ x, x ∈ S ↔ a ≤ x ∧ x ≤ a + 1 ∧ |x - (a + uStar)| ≤ r := by
      intro x; simp only [S, Set.mem_ofPred_eq, Set.mem_Icc, and_assoc]
      refine and_congr_right fun _ => and_congr_right fun _ => ?_
      have hsq_iff : ‖p₀ + (x - a) • v - q‖ ≤ ε ↔
          ‖p₀ + (x - a) • v - q‖ ^ 2 ≤ ε ^ 2 :=
        ⟨fun h => by nlinarith [norm_nonneg (p₀ + (x - a) • v - q)],
          fun h => by nlinarith [norm_nonneg (p₀ + (x - a) • v - q)]⟩
      rw [hsq_iff, hrewrite, seg_norm_sq_decomp p₀ v q hv (x - a)]
      have heq_sub : x - a - uStar = x - (a + uStar) := by ring
      rw [heq_sub]
      constructor
      · intro h
        have h1 : (‖v‖ * |x - (a + uStar)|) ^ 2 ≤ (‖v‖ * r) ^ 2 := by
          rw [hr_sq, mul_pow, sq_abs]; linarith
        have h2 : ‖v‖ * |x - (a + uStar)| ≤ ‖v‖ * r := by
          nlinarith [mul_nonneg hv_pos.le (abs_nonneg (x - (a + uStar))),
            mul_nonneg hv_pos.le hr_nn]
        exact le_of_mul_le_mul_left h2 hv_pos
      · intro h
        have h1 : (‖v‖ * |x - (a + uStar)|) ^ 2 ≤ (‖v‖ * r) ^ 2 := by
          have h2 : ‖v‖ * |x - (a + uStar)| ≤ ‖v‖ * r := mul_le_mul_of_nonneg_left h hv_pos.le
          nlinarith [mul_nonneg hv_pos.le (abs_nonneg (x - (a + uStar))),
            mul_nonneg hv_pos.le hr_nn]
        rw [hr_sq, mul_pow, sq_abs] at h1; linarith
    obtain ⟨x₀, hx₀⟩ := hne
    obtain ⟨hx0a, hx0b, hx0r⟩ := (hmem_iff x₀).mp hx₀
    have ha1_out : r < |(a + 1) - (a + uStar)| := by
      by_contra hle; push Not at hle
      have ha1_in : a + 1 ∈ S := (hmem_iff (a + 1)).mpr ⟨by linarith, le_rfl, hle⟩
      have : ‖p₀ + v - q‖ ≤ ε := by simpa using ha1_in.2
      linarith
    have huStar_add_lt : uStar + r < 1 := by
      have habs := abs_le.mp hx0r
      have ha_abs : r < |1 - uStar| := by
        have : a + 1 - (a + uStar) = 1 - uStar := by ring
        rwa [this] at ha1_out
      by_cases hu : uStar ≤ 1
      · rw [abs_of_nonneg (by linarith)] at ha_abs; linarith
      · push Not at hu; rw [abs_of_neg (by linarith)] at ha_abs; linarith
    have hpt_in : a + uStar + r ∈ S := by
      rw [hmem_iff]
      refine ⟨by linarith [(abs_le.mp hx0r).2], by linarith, ?_⟩
      have : a + uStar + r - (a + uStar) = r := by ring
      rw [this, abs_of_nonneg hr_nn]
    have hpt_ge : ∀ x ∈ S, x ≤ a + uStar + r := fun x hx => by
      have := (abs_le.mp ((hmem_iff x).mp hx).2.2).2; linarith
    have hEq_sup : sSup S = a + uStar + r :=
      le_antisymm (csSup_le ⟨x₀, hx₀⟩ hpt_ge) (le_csSup hbdd hpt_in)
    rw [hEq_sup]; dsimp only [r]; ring

end EuclideanSegment

end Papers.arxiv_1507_03819
