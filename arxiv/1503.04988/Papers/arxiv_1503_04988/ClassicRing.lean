module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew Sackman, "Perfect Consistent
   Hashing", arXiv:1503.04988, https://arxiv.org/abs/1503.04988. Original paper copyright (c)
   2015 the author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_1503_04988.Defs

import CslibFrontier.Probability.PMF.Map
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Section 2: The Classic Consistent Hashing Ring Algorithm

This module formalizes Section 2 ("Classic Algorithm", `main.tex:179-416`) of Matthew Sackman,
*"Perfect Consistent Hashing"* (`arXiv:1503.04988`).

## Main definitions

* `Papers.arxiv_1503_04988.ringDist`: cyclic clockwise distance around a discrete circle `Fin R`.
* `Papers.arxiv_1503_04988.nextRingPoint`: the next occupied hash-code point around the circle
  starting from a key `k : Fin R` (`fig:circle-simple`, `main.tex:181-185`).
* `Papers.arxiv_1503_04988.ringHash`: the classic ring consistent hash function assigning each
  key to the label of `nextRingPoint`.

## Main results

* `Papers.arxiv_1503_04988.ringHash_add_preserves_existing`: adding one or more fresh ring points
  for a new hash code `τ` satisfies `PreservesExistingOnAdd` (`fig:circle-simple-add`,
  `fig:circle-multi-point`, `main.tex:246-252`).
* `Papers.arxiv_1503_04988.ringHash_remove_preserves_surviving`: removing all points of a hash
  code `τ` preserves every surviving key assignment (`main.tex:252-256`).
* `Papers.arxiv_1503_04988.ring_collision_drop_violates_remapping` and
  `Papers.arxiv_1503_04988.ring_collision_first_wins_noncommutative`: formalization of the
  collision-resolution dilemma (`main.tex:223-234`).
* `Papers.arxiv_1503_04988.two_points_opposite_prob`: two uniformly random points on an even
  circle of perimeter `R = 2m` are diametrically opposite (`180°` apart) with probability `1 / R`
  (`main.tex:310-314`).
* `Papers.arxiv_1503_04988.exponential_median_eq` and
  `Papers.arxiv_1503_04988.exponential_ten_points_median`: exact exponential median `(log 2) / λ`
  and the 10-point circle bound `24.9 < 36 * log 2 < 25.0` (`main.tex:314-323`).
* `Papers.arxiv_1503_04988.fullBinaryTree_nodes` and
  `Papers.arxiv_1503_04988.classic_32bit_occupancy`: tree node count `2^(d + 1) - 1` and the
  20,000-code / 200,000-replica 32-bit occupancy bounds (`main.tex:388-390, 410-416`).
-/

public section

namespace Papers.arxiv_1503_04988

open Cslib.Probability.PMF
open scoped ENNReal

/-! ### Cyclic distance and next-point search on a discrete circle `Fin R` -/

/-- Forward cyclic distance from key `k` to point `p` on a discrete circle of perimeter `R`. -/
@[expose]
def ringDist {R : ℕ} (k p : Fin R) : ℕ :=
  (p.val + R - k.val) % R

/-- The cyclic distance `ringDist k p` is strictly less than `R`. -/
theorem ringDist_lt {R : ℕ} (k p : Fin R) : ringDist k p < R :=
  Nat.mod_lt _ k.pos

/-- The cyclic distance from a point to itself is `0`. -/
@[simp]
theorem ringDist_self {R : ℕ} (k : Fin R) : ringDist k k = 0 := by
  have hk : k.val < R := k.isLt
  have hsub : k.val + R - k.val = R := by omega
  simp only [ringDist, hsub, Nat.mod_self]

/-- Advancing `k` by `ringDist k p` modulo `R` lands on `p`. -/
theorem add_ringDist_mod {R : ℕ} (k p : Fin R) : (k.val + ringDist k p) % R = p.val := by
  have hk : k.val < R := k.isLt
  have hp : p.val < R := p.isLt
  have hsum : k.val + (p.val + R - k.val) = p.val + R := by omega
  calc
    (k.val + (p.val + R - k.val) % R) % R
        = (k.val + (p.val + R - k.val)) % R := Nat.add_mod_mod _ _ _
    _ = (p.val + R) % R := by rw [hsum]
    _ = p.val % R := Nat.add_mod_right _ _
    _ = p.val := Nat.mod_eq_of_lt hp

/-- Advancing `k` by `d < R` modulo `R` gives a point at cyclic distance `d` from `k`. -/
theorem ringDist_add_mod {R : ℕ} (k : Fin R) {d : ℕ} (hd : d < R) :
    ringDist k ⟨(k.val + d) % R, Nat.mod_lt _ k.pos⟩ = d := by
  have hk : k.val < R := k.isLt
  simp only [ringDist]
  by_cases hlt : k.val + d < R
  · rw [Nat.mod_eq_of_lt hlt]
    have hsub : k.val + d + R - k.val = d + R := by omega
    rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt hd]
  · have hmod : (k.val + d) % R = k.val + d - R := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hmod]
    have hsub : k.val + d - R + R - k.val = d := by omega
    rw [hsub, Nat.mod_eq_of_lt hd]

/-- Cyclic distance from a fixed starting key `k` is injective on `Fin R`. -/
theorem ringDist_injective {R : ℕ} (k : Fin R) : Function.Injective (ringDist k) := by
  intro p q hpq
  apply Fin.ext
  rw [← add_ringDist_mod k p, ← add_ringDist_mod k q, hpq]

private theorem exists_ring_hit {R : ℕ} {pts : Finset (Fin R)} (hpts : pts.Nonempty) (k : Fin R) :
    ∃ d : ℕ, (⟨(k.val + d) % R, Nat.mod_lt _ k.pos⟩ : Fin R) ∈ pts := by
  rcases hpts with ⟨p, hp⟩
  refine ⟨ringDist k p, ?_⟩
  have heq : (⟨(k.val + ringDist k p) % R, Nat.mod_lt _ k.pos⟩ : Fin R) = p :=
    Fin.ext (add_ringDist_mod k p)
  rw [heq]
  exact hp

/-- The cyclic distance from `k` to the nearest occupied hash-code point in `pts`. -/
def nextRingDist {R : ℕ} (pts : Finset (Fin R)) (hpts : pts.Nonempty) (k : Fin R) : ℕ :=
  Nat.find (exists_ring_hit hpts k)

/-- The *next* occupied hash-code point around the circle starting at `k` (`fig:circle-simple`,
`main.tex:181-185`). -/
def nextRingPoint {R : ℕ} (pts : Finset (Fin R)) (hpts : pts.Nonempty) (k : Fin R) : Fin R :=
  ⟨(k.val + nextRingDist pts hpts k) % R, Nat.mod_lt _ k.pos⟩

/-- `nextRingPoint` always lies in `pts`. -/
theorem nextRingPoint_mem {R : ℕ} (pts : Finset (Fin R)) (hpts : pts.Nonempty) (k : Fin R) :
    nextRingPoint pts hpts k ∈ pts :=
  Nat.find_spec (exists_ring_hit hpts k)

/-- `nextRingDist` is minimal among cyclic distances to points in `pts`. -/
theorem nextRingDist_le {R : ℕ} {pts : Finset (Fin R)} (hpts : pts.Nonempty) (k : Fin R)
    {p : Fin R} (hp : p ∈ pts) :
    nextRingDist pts hpts k ≤ ringDist k p := by
  apply Nat.find_min'
  have heq : (⟨(k.val + ringDist k p) % R, Nat.mod_lt _ k.pos⟩ : Fin R) = p :=
    Fin.ext (add_ringDist_mod k p)
  rw [heq]
  exact hp

/-- `nextRingDist` is strictly less than `R`. -/
theorem nextRingDist_lt {R : ℕ} {pts : Finset (Fin R)} (hpts : pts.Nonempty) (k : Fin R) :
    nextRingDist pts hpts k < R := by
  have ⟨p, hp⟩ := hpts
  exact lt_of_le_of_lt (nextRingDist_le hpts k hp) (ringDist_lt k p)

/-- The cyclic distance from `k` to `nextRingPoint pts hpts k` equals `nextRingDist pts hpts k`. -/
theorem ringDist_nextRingPoint {R : ℕ} (pts : Finset (Fin R)) (hpts : pts.Nonempty) (k : Fin R) :
    ringDist k (nextRingPoint pts hpts k) = nextRingDist pts hpts k :=
  ringDist_add_mod k (nextRingDist_lt hpts k)

/-- Explicit formula for `nextRingPoint` in terms of `nextRingDist`. -/
theorem nextRingPoint_eq_mod {R : ℕ} (pts : Finset (Fin R)) (hpts : pts.Nonempty) (k : Fin R) :
    nextRingPoint pts hpts k = ⟨(k.val + nextRingDist pts hpts k) % R, Nat.mod_lt _ k.pos⟩ := by
  rfl

/-- `nextRingPoint` is uniquely characterized as the point in `pts` minimizing `ringDist k`. -/
theorem nextRingPoint_eq_iff {R : ℕ} {pts : Finset (Fin R)} (hpts : pts.Nonempty) (k p : Fin R) :
    nextRingPoint pts hpts k = p ↔ p ∈ pts ∧ ∀ q ∈ pts, ringDist k p ≤ ringDist k q := by
  constructor
  · rintro rfl
    refine ⟨nextRingPoint_mem pts hpts k, fun q hq ↦ ?_⟩
    rw [ringDist_nextRingPoint]
    exact nextRingDist_le hpts k hq
  · rintro ⟨hp, hmin⟩
    apply ringDist_injective k
    apply le_antisymm
    · rw [ringDist_nextRingPoint]
      exact nextRingDist_le hpts k hp
    · exact hmin _ (nextRingPoint_mem pts hpts k)

/-- If `k` itself is an occupied point in `pts`, then `nextRingPoint pts hpts k = k`. -/
theorem nextRingPoint_self {R : ℕ} {pts : Finset (Fin R)} (hpts : pts.Nonempty) {k : Fin R}
    (hk : k ∈ pts) : nextRingPoint pts hpts k = k := by
  rw [nextRingPoint_eq_iff]
  exact ⟨hk, fun q _ ↦ by rw [ringDist_self]; exact Nat.zero_le _⟩

/-- The classic ring consistent hash function (`main.tex:181-191`): each key `k : Fin R` maps to
the hash code labeling the next occupied point around the circle. -/
def ringHash {R : ℕ} {α : Type*} (pts : Finset (Fin R)) (hpts : pts.Nonempty)
    (label : Fin R → α) (k : Fin R) : α :=
  label (nextRingPoint pts hpts k)

/-- Evaluation formula for `ringHash`. -/
theorem ringHash_apply {R : ℕ} {α : Type*} (pts : Finset (Fin R)) (hpts : pts.Nonempty)
    (label : Fin R → α) (k : Fin R) :
    ringHash pts hpts label k = label (nextRingPoint pts hpts k) := by
  rfl

/-! ### Section 2: Minimal remapping on addition and removal (`main.tex:246-258`) -/

/-- Adding one or more unoccupied points `newPts` all labeled by a new hash code `τ` achieves
minimal remapping (`PreservesExistingOnAdd`): no key is transferred between existing hash codes
(`fig:circle-simple-add`, `fig:circle-multi-point`, `main.tex:246-252`). -/
theorem ringHash_add_preserves_existing {R : ℕ} {α : Type*}
    {pts newPts : Finset (Fin R)} (hpts : pts.Nonempty)
    {label label' : Fin R → α} {τ : α}
    (hagree : ∀ p ∈ pts, label' p = label p)
    (hnew : ∀ p ∈ newPts, label' p = τ) :
    PreservesExistingOnAdd
      (ringHash pts hpts label)
      (ringHash (pts ∪ newPts) (hpts.mono Finset.subset_union_left) label') τ := by
  rw [preservesExistingOnAdd_iff]
  intro k
  set p := nextRingPoint (pts ∪ newPts) (hpts.mono Finset.subset_union_left) k
  have hp_mem : p ∈ pts ∪ newPts := nextRingPoint_mem _ _ k
  rcases Finset.mem_union.mp hp_mem with hp_old | hp_new
  · left
    have hmin : ∀ q ∈ pts, ringDist k p ≤ ringDist k q := by
      intro q hq
      have hp_char := (nextRingPoint_eq_iff (hpts.mono Finset.subset_union_left) k p).mp rfl
      exact hp_char.2 q (Finset.mem_union_left newPts hq)
    have hp_eq : nextRingPoint pts hpts k = p :=
      (nextRingPoint_eq_iff hpts k p).mpr ⟨hp_old, hmin⟩
    simp only [ringHash, p, hp_eq, hagree p hp_old]
  · right
    simp only [ringHash, p, hnew p hp_new]

/-- Removing all points belonging to a departed hash code `τ` preserves every key previously mapped
to a surviving hash code (`fig:circle-simple-add`, `main.tex:252-256`). -/
theorem ringHash_remove_preserves_surviving {R : ℕ} {α : Type*} [DecidableEq α]
    {pts : Finset (Fin R)} (hpts : pts.Nonempty) (label : Fin R → α) (τ : α)
    (hsurv : (pts.filter fun p ↦ label p ≠ τ).Nonempty)
    {C : Finset α} (hτ : τ ∉ C) :
    PreservesSurvivingOnRemove C
      (ringHash pts hpts label)
      (ringHash (pts.filter fun p ↦ label p ≠ τ) hsurv label) := by
  rw [preservesSurvivingOnRemove_iff]
  intro k hkC
  set p := nextRingPoint pts hpts k
  have hp_mem : p ∈ pts := nextRingPoint_mem pts hpts k
  have hp_ne : label p ≠ τ := fun heq ↦ hτ (heq ▸ hkC)
  have hp_filt : p ∈ pts.filter fun q ↦ label q ≠ τ :=
    Finset.mem_filter.mpr ⟨hp_mem, hp_ne⟩
  have hmin : ∀ q ∈ pts.filter fun q ↦ label q ≠ τ, ringDist k p ≤ ringDist k q := by
    intro q hq
    have hp_char := (nextRingPoint_eq_iff hpts k p).mp rfl
    exact hp_char.2 q (Finset.mem_filter.mp hq).1
  have hp_eq : nextRingPoint (pts.filter fun q ↦ label q ≠ τ) hsurv k = p :=
    (nextRingPoint_eq_iff hsurv k p).mpr ⟨hp_filt, hmin⟩
  simp only [ringHash, hp_eq, p]

/-! ### Section 2: Collision-resolution dilemma (`main.tex:223-234`) -/

/-- If two hash codes `a` and `b` collide on a ring point `p` (already won by `a`) while another
hash code `c` occupies `q`, a commutative rule in which neither `a` nor `b` keeps `p` transfers
key `p` from `a` to `c`, violating `PreservesExistingOnAdd` (`main.tex:231-234`). -/
theorem ring_collision_drop_violates_remapping {R : ℕ} {α : Type*}
    {p q : Fin R} {a b c : α} (hac : a ≠ c) (hbc : b ≠ c)
    (label : Fin R → α) (hlp : label p = a) (hlq : label q = c) :
    ¬ PreservesExistingOnAdd
      (ringHash {p, q} (Finset.insert_nonempty p {q}) label)
      (ringHash {q} (Finset.singleton_nonempty q) label) b := by
  intro hrem
  have hbefore : ringHash {p, q} (Finset.insert_nonempty p {q}) label p = a := by
    simp only [ringHash, nextRingPoint_self _ (Finset.mem_insert_self p {q}), hlp]
  have hafter : ringHash {q} (Finset.singleton_nonempty q) label p = c := by
    have hnq : nextRingPoint {q} (Finset.singleton_nonempty q) p = q :=
      Finset.mem_singleton.mp (nextRingPoint_mem {q} (Finset.singleton_nonempty q) p)
    simp only [ringHash, hnq, hlq]
  rcases (preservesExistingOnAdd_iff.mp hrem) p with hsame | hnew
  · rw [hafter, hbefore] at hsame
    exact hac hsame.symm
  · rw [hafter] at hnew
    exact hbc hnew.symm

/-- If the first-added hash code wins a contested point `p`, then adding `a` then `b` assigns `p`
to `a` whereas adding `b` then `a` assigns `p` to `b`, so addition is non-commutative
(`main.tex:223-231`). -/
theorem ring_collision_first_wins_noncommutative {R : ℕ} {α : Type*}
    (p : Fin R) {a b : α} (hab : a ≠ b) :
    ringHash {p} (Finset.singleton_nonempty p) (fun _ ↦ a) p ≠
      ringHash {p} (Finset.singleton_nonempty p) (fun _ ↦ b) p := by
  simp only [ringHash, hab, ne_eq, not_false_eq_true]

/-! ### Section 2: Non-uniformity, exponential median, and tree bounds (`main.tex:310-416`) -/

/-- With two uniformly random points on an even discrete circle of perimeter `R = 2 * (m + 1)`,
the probability that the two points are diametrically opposite (`180°` apart, yielding equal
segment lengths) is exactly `1 / R` (`main.tex:310-314`). -/
theorem two_points_opposite_prob (m : ℕ) :
    ((uniformOfFintype (Fin (2 * (m + 1)) × Fin (2 * (m + 1)))).map
      (fun pair : Fin (2 * (m + 1)) × Fin (2 * (m + 1)) ↦
        decide (ringDist pair.1 pair.2 = m + 1))) true =
      ((2 * (m + 1) : ℕ) : ℝ≥0∞)⁻¹ := by
  have h2m : 0 < 2 * (m + 1) := by omega
  rw [uniformOfFintype_map_apply, Fintype.card_prod, Fintype.card_fin]
  have hcard : Nat.card {pair : Fin (2 * (m + 1)) × Fin (2 * (m + 1)) //
      decide (ringDist pair.1 pair.2 = m + 1) = true} = 2 * (m + 1) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hbij :
        (Finset.univ : Finset (Fin (2 * (m + 1)))).card =
          (Finset.univ.filter fun pair : Fin (2 * (m + 1)) × Fin (2 * (m + 1)) ↦
            decide (ringDist pair.1 pair.2 = m + 1) = true).card := by
      refine Finset.card_bij
        (fun (p : Fin (2 * (m + 1))) _ ↦
          (p, ⟨(p.val + (m + 1)) % (2 * (m + 1)), Nat.mod_lt _ h2m⟩)) ?_ ?_ ?_
      · intro p _
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
        exact ringDist_add_mod p (by omega)
      · intro p₁ _ p₂ _ heq
        exact congrArg Prod.fst heq
      · intro pair hpair
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at hpair
        refine ⟨pair.1, Finset.mem_univ _, Prod.ext rfl (Fin.ext ?_)⟩
        dsimp only
        have hadd := add_ringDist_mod pair.1 pair.2
        rw [hpair] at hadd
        exact hadd
    rw [← hbij, Finset.card_univ, Fintype.card_fin]
  have hcast : ((2 * (m + 1) * (2 * (m + 1)) : ℕ) : ℝ≥0∞) =
      ((2 * (m + 1) : ℕ) : ℝ≥0∞) * ((2 * (m + 1) : ℕ) : ℝ≥0∞) := Nat.cast_mul _ _
  rw [hcard, hcast, div_eq_mul_inv,
    ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr h2m.ne'))
      (Or.inr (Nat.cast_ne_zero.mpr h2m.ne')),
    ← mul_assoc, ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr h2m.ne')
      (ENNReal.natCast_ne_top _), one_mul]

/-- The survival function `exp (-λ x)` of an exponential distribution with rate `λ > 0` equals
`1 / 2` precisely at its median `x = (log 2) / λ` (`main.tex:314-323`). -/
theorem exponential_median_eq {lam x : ℝ} (hlam : 0 < lam) :
    Real.exp (-(lam * x)) = 1 / 2 ↔ x = Real.log 2 / lam := by
  constructor
  · intro h
    have h1 : -(lam * x) = Real.log (1 / 2) := by
      rw [← h, Real.log_exp]
    have h2 : Real.log (1 / 2 : ℝ) = -Real.log 2 := by
      rw [one_div, Real.log_inv]
    rw [h2] at h1
    have h3 : lam * x = Real.log 2 := by linarith
    rw [eq_div_iff hlam.ne']
    linarith
  · intro h
    rw [h, mul_div_cancel₀ _ hlam.ne', Real.exp_neg, Real.exp_log (by norm_num), one_div]

/-- For 10 hash-code points around a `360°` circle (mean arc length `36°`, rate `λ = 10 / 360`),
the exponential median arc length `36 * log 2` lies strictly between `24.9°` and `25.0°`
(`main.tex:321-323`). -/
theorem exponential_ten_points_median :
    (360 / 10 : ℝ) = 36 ∧ 24.9 < 36 * Real.log 2 ∧ 36 * Real.log 2 < 25.0 := by
  have hlo : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hhi : Real.log 2 < (0.6931471808 : ℝ) := Real.log_two_lt_d9
  refine ⟨by norm_num, by linarith, by linarith⟩

/-- A full binary tree of depth `d` has `∑_{i=0}^d 2^i = 2^(d + 1) - 1` nodes
(`main.tex:412-413`). -/
theorem fullBinaryTree_nodes (d : ℕ) :
    ∑ i ∈ Finset.range (d + 1), 2 ^ i = 2 ^ (d + 1) - 1 := by
  induction d with
  | zero => norm_num
  | succ d ih =>
    rw [Finset.sum_range_succ, ih]
    have hge : 1 ≤ 2 ^ (d + 1) := Nat.one_le_pow _ _ (by omega)
    have hpow : 2 ^ (d + 1 + 1) = 2 ^ (d + 1) + 2 ^ (d + 1) := by
      rw [pow_succ, Nat.mul_two]
    omega

/-- Numerical bounds from Section 2 (`main.tex:388-390, 410-416`): 20,000 hash codes with
200,000 points each occupy over `93%` of the 32-bit integer space (`2^32`), and a full binary tree
of depth `32` has `8,589,934,591` nodes. -/
theorem classic_32bit_occupancy :
    93 * 2 ^ 32 < 100 * (20000 * 200000) ∧
    20000 * 200000 < 2 ^ 32 ∧
    2 ^ (32 + 1) - 1 = 8589934591 := by
  norm_num

end Papers.arxiv_1503_04988
