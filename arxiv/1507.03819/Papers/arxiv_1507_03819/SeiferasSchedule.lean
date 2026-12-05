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

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Seiferas (2009) Bag-Tree Deterministic Schedule and Capacity Invariants

This module defines the deterministic bag-size and root-split schedule for the Seiferas (2009)
`O(\log N)`-depth sorting network on `2 ^ h` wires (`h ≥ 6`), with explicit rational parameters:
`A = 32`, `ν = 3 / 4`, `λ = 1 / 512`, `μ = 1 / 2048`, `δ = 1 / 640`, `C_split = 64`.
-/

public section

namespace Papers.arxiv_1507_03819

open Finset

/-! ## Capacity and deterministic schedule -/

/-- Rational capacity `cap(t, d) = 2 ^ h * (3 / 4) ^ t * 32 ^ d` (decidable `< 64` test). -/
def seifCapQ (h t d : ℕ) : ℚ :=
  (2 ^ h : ℚ) * (3 / 4 : ℚ) ^ t * (32 : ℚ) ^ d

/-- Real-valued capacity `cap(t, d) = 2 ^ h * (3 / 4) ^ t * 32 ^ d`. -/
noncomputable def seifCap (h t d : ℕ) : ℝ :=
  (2 ^ h : ℝ) * (3 / 4 : ℝ) ^ t * (32 : ℝ) ^ d

private theorem rat_cast_pow (q : ℚ) : ∀ n : ℕ, ((q ^ n : ℚ) : ℝ) = (q : ℝ) ^ n
  | 0 => by simp
  | n + 1 => by rw [pow_succ, pow_succ, Rat.cast_mul, rat_cast_pow q n]

theorem seifCapQ_cast (h t d : ℕ) : (seifCapQ h t d : ℝ) = seifCap h t d := by
  unfold seifCapQ seifCap
  rw [Rat.cast_mul, Rat.cast_mul, rat_cast_pow, rat_cast_pow, rat_cast_pow]
  simp only [Rat.cast_div, Rat.cast_ofNat]

theorem seifCap_pos (h t d : ℕ) : 0 < seifCap h t d := by
  unfold seifCap; positivity

theorem seifCap_succ_t (h t d : ℕ) : seifCap h (t + 1) d = (3 / 4 : ℝ) * seifCap h t d := by
  unfold seifCap; rw [pow_succ]; ring

theorem seifCap_succ_d (h t d : ℕ) : seifCap h t (d + 1) = 32 * seifCap h t d := by
  unfold seifCap; rw [pow_succ]; ring

theorem seifCap_succ_t_succ_d (h t d : ℕ) :
    seifCap h (t + 1) (d + 1) = 24 * seifCap h t d := by
  rw [seifCap_succ_t, seifCap_succ_d]; ring

theorem seifCap_add_d (h t d m : ℕ) :
    seifCap h t (d + m) = (32 : ℝ) ^ m * seifCap h t d := by
  unfold seifCap; rw [pow_add]; ring

theorem seifCap_mono_d (h t : ℕ) {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) :
    seifCap h t d₁ ≤ seifCap h t d₂ := by
  unfold seifCap
  have hpow : (32 : ℝ) ^ d₁ ≤ (32 : ℝ) ^ d₂ := pow_le_pow_right₀ (by norm_num) hd
  have hnn : (0 : ℝ) ≤ (2 ^ h : ℝ) * (3 / 4 : ℝ) ^ t := by positivity
  exact mul_le_mul_of_nonneg_left hpow hnn

/-- Root-split predicate at step `t` with current root level `dR`. -/
def seifIsSplit (h t dR : ℕ) : Bool :=
  decide (dR < h - 4 ∧ t % 2 = dR % 2 ∧ seifCapQ h t dR < 64)

/-- Number of items sent up from EACH end of a bag of size `s` at level `d` (`2 * fringe` total). -/
def seifFringeOf (h t dR d s : ℕ) : ℕ :=
  if d ≤ dR then 0
  else
    let r := s / 2
    let k := Nat.floor ((1 / 512 : ℚ) * seifCapQ h t d)
    if r < 2 * k then r
    else if (r - k) % 2 = 0 then k
    else k - 1

/-- Number of items sent down to EACH child from a bag of size `s` at level `d`. -/
def seifDownOf (h t dR d s : ℕ) : ℕ :=
  s / 2 - seifFringeOf h t dR d s

/-- Deterministic `(dRoot, bagSize)` schedule at step `t` for height `h`. -/
def seifSchedule (h : ℕ) : ℕ → ℕ × (ℕ → ℕ)
  | 0 => (0, fun d => if d = 0 then 2 ^ h else 0)
  | t + 1 =>
    let (dR, s) := seifSchedule h t
    let isSp := seifIsSplit h t dR
    let dR' := if isSp then dR + 1 else dR
    let s' := fun d =>
      if d < h ∧ (t + 1) % 2 = d % 2 ∧ dR' ≤ d then
        (if dR < d then seifDownOf h t dR (d - 1) (s (d - 1)) else 0) +
        (if d + 1 < h then 4 * seifFringeOf h t dR (d + 1) (s (d + 1)) else 0)
      else 0
    (dR', s')

/-- Active root level at step `t`. -/
def seifDRoot (h t : ℕ) : ℕ := (seifSchedule h t).1

/-- Common size of every bag at level `d` at step `t`. -/
def seifBagSize (h t d : ℕ) : ℕ := (seifSchedule h t).2 d

/-- Fringe size sent up from each end of a bag at level `d` at step `t`. -/
def seifFringe (h t d : ℕ) : ℕ :=
  seifFringeOf h t (seifDRoot h t) d (seifBagSize h t d)

/-- Downward split size sent to each child from a bag at level `d` at step `t`. -/
def seifDown (h t d : ℕ) : ℕ :=
  seifDownOf h t (seifDRoot h t) d (seifBagSize h t d)

theorem seifDRoot_zero (h : ℕ) : seifDRoot h 0 = 0 := by
  rw [seifDRoot, seifSchedule]

theorem seifBagSize_zero (h d : ℕ) : seifBagSize h 0 d = if d = 0 then 2 ^ h else 0 := by
  rw [seifBagSize, seifSchedule]

theorem seifDRoot_succ (h t : ℕ) :
    seifDRoot h (t + 1) =
      if seifIsSplit h t (seifDRoot h t) then seifDRoot h t + 1 else seifDRoot h t := by
  rw [seifDRoot, seifDRoot, seifSchedule]

theorem seifBagSize_succ (h t d : ℕ) :
    seifBagSize h (t + 1) d =
      if d < h ∧ (t + 1) % 2 = d % 2 ∧ seifDRoot h (t + 1) ≤ d then
        (if seifDRoot h t < d then seifDown h t (d - 1) else 0) +
        (if d + 1 < h then 4 * seifFringe h t (d + 1) else 0)
      else 0 := by
  simp only [seifBagSize, seifDRoot, seifDown, seifFringe, seifSchedule]
  rfl

/-! ## Inductive schedule invariants -/

/-- Complete schedule invariant maintained for every step `t` when `6 ≤ h`. -/
structure SeifScheduleInv (h t : ℕ) : Prop where
  dRoot_le : seifDRoot h t ≤ h - 4
  active_support : ∀ d, seifBagSize h t d = 0 ∨ (seifDRoot h t ≤ d ∧ d < h ∧ t % 2 = d % 2)
  even_size : ∀ d, seifBagSize h t d % 2 = 0
  root_div4 : seifBagSize h t (seifDRoot h t) % 4 = 0
  total_items : ∑ d ∈ Finset.range h, 2 ^ d * seifBagSize h t d = 2 ^ h
  size_le_cap : ∀ d, seifDRoot h t ≤ d → (seifBagSize h t d : ℝ) ≤ seifCap h t d
  cap_root_lb :
    seifDRoot h t < h - 4 →
      (t % 2 = seifDRoot h t % 2 → (36 : ℝ) ≤ seifCap h t (seifDRoot h t)) ∧
      (t % 2 ≠ seifDRoot h t % 2 → (48 : ℝ) ≤ seifCap h t (seifDRoot h t))

theorem seifCap_root_ge_of_inv {h t : ℕ} (inv : SeifScheduleInv h t)
    (hlt : seifDRoot h t < h - 4) : (36 : ℝ) ≤ seifCap h t (seifDRoot h t) := by
  by_cases hp : t % 2 = seifDRoot h t % 2
  · exact (inv.cap_root_lb hlt).1 hp
  · linarith [(inv.cap_root_lb hlt).2 hp]

/-- Properties of `seifFringeOf` and `seifDownOf` for non-root levels `d > dR` when
`36 ≤ seifCap h t dR`. -/
theorem seifFringeOf_props {h t dR d s : ℕ} (hd : dR < d) (hcapR : (36 : ℝ) ≤ seifCap h t dR)
    (hs_le : (s : ℝ) ≤ seifCap h t d) :
    let f := seifFringeOf h t dR d s
    let down := seifDownOf h t dR d s
    f ≤ s / 2 ∧
    down % 2 = 0 ∧
    (f : ℝ) ≤ (1 / 256 : ℝ) * seifCap h t d ∧
    (0 < down →
      (1 / 2048 : ℝ) * seifCap h t d < (f : ℝ) ∧
      0 < f ∧
      2 * f ≤ s / 2 ∧
      (s / 2 + f - 1) / f ≤ 1024) := by
  have hd1 : dR + 1 ≤ d := hd
  have hcap_d : (1152 : ℝ) ≤ seifCap h t d := by
    have h1 := seifCap_mono_d h t hd1
    rw [seifCap_succ_d] at h1
    linarith
  set r := s / 2
  set qval : ℚ := (1 / 512 : ℚ) * seifCapQ h t d
  set k := Nat.floor qval
  have hqval_cast : (qval : ℝ) = (1 / 512 : ℝ) * seifCap h t d := by
    simp [qval, seifCapQ_cast]
  have hqval_ge : (9 / 4 : ℝ) ≤ (qval : ℝ) := by rw [hqval_cast]; linarith
  have hk_le_q : (k : ℝ) ≤ (qval : ℝ) := by
    have h1 : (k : ℚ) ≤ qval := Nat.floor_le (by
      have : (0 : ℝ) ≤ (qval : ℝ) := by linarith
      exact_mod_cast this)
    exact_mod_cast h1
  have hq_lt_k1 : (qval : ℝ) < (k : ℝ) + 1 := by
    have h1 : qval < (k : ℚ) + 1 := Nat.lt_floor_add_one qval
    exact_mod_cast h1
  have hk_ge2 : 2 ≤ k := by
    have : (1 : ℝ) < (k : ℝ) := by linarith
    have : 1 < k := by exact_mod_cast this
    omega
  have hr_le : (r : ℝ) ≤ seifCap h t d / 2 := by
    have h1 : 2 * r ≤ s := Nat.mul_div_le s 2
    have h2 : (2 * r : ℝ) ≤ (s : ℝ) := by exact_mod_cast h1
    linarith
  have hf_eq : seifFringeOf h t dR d s =
      if r < 2 * k then r else if (r - k) % 2 = 0 then k else k - 1 := by
    simp [seifFringeOf, not_le.mpr hd, r, k, qval]
  have hdown_eq : seifDownOf h t dR d s = r - seifFringeOf h t dR d s := rfl
  dsimp only
  rw [hdown_eq, hf_eq]
  split_ifs with hr2k hpar
  · refine ⟨le_rfl, by omega, ?_, fun hpos => by omega⟩
    have hr2k' : (r : ℝ) ≤ 2 * (k : ℝ) := by exact_mod_cast hr2k.le
    linarith
  · have hfk : (1 / 2048 : ℝ) * seifCap h t d < (k : ℝ) := by linarith
    have hk_pos : 0 < k := by omega
    have hdiv : (r + k - 1) / k ≤ 1024 := by
      have h1 : (r : ℝ) < 1024 * (k : ℝ) := by linarith
      have h2 : r < 1024 * k := by exact_mod_cast h1
      rw [Nat.div_le_iff_le_mul_add_pred hk_pos]; omega
    refine ⟨by omega, by omega, by linarith, fun _ => ⟨hfk, hk_pos, by omega, hdiv⟩⟩
  · have hk1_pos : 0 < k - 1 := by omega
    have hk1_cast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
    have hfk1 : (1 / 2048 : ℝ) * seifCap h t d < ((k - 1 : ℕ) : ℝ) := by
      rw [hk1_cast]
      by_cases hcap2 : seifCap h t d < 2048
      · have hk2' : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge2
        linarith
      · push Not at hcap2; linarith
    have hdiv : (r + (k - 1) - 1) / (k - 1) ≤ 1024 := by
      have h1 : (r : ℝ) < 1024 * ((k - 1 : ℕ) : ℝ) := by linarith
      have h2 : r < 1024 * (k - 1) := by exact_mod_cast h1
      rw [Nat.div_le_iff_le_mul_add_pred hk1_pos]; omega
    refine ⟨by omega, by omega, by rw [hk1_cast]; linarith, fun _ =>
      ⟨hfk1, hk1_pos, by omega, hdiv⟩⟩

/-- At the bottom level `d = h - 1`, whenever `dRoot < h - 4` and `6 ≤ h`, `seifDown = 0` so no
items ever leave the `h`-level tree downward. -/
theorem seifDown_bottom_zero {h t : ℕ} (hh : 6 ≤ h) (inv : SeifScheduleInv h t)
    (hlt : seifDRoot h t < h - 4) : seifDown h t (h - 1) = 0 := by
  have hcapR := seifCap_root_ge_of_inv inv hlt
  have hd : seifDRoot h t + 4 ≤ h - 1 := by omega
  have hcap_bot : (36 : ℝ) * 32 ^ 4 ≤ seifCap h t (h - 1) := by
    have h1 := seifCap_mono_d h t hd
    rw [seifCap_add_d] at h1
    nlinarith
  have hs_le : seifBagSize h t (h - 1) ≤ 2 := by
    have hterm : 2 ^ (h - 1) * seifBagSize h t (h - 1) ≤
        ∑ d ∈ Finset.range h, 2 ^ d * seifBagSize h t d :=
      Finset.single_le_sum (f := fun d => 2 ^ d * seifBagSize h t d)
        (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
    rw [inv.total_items] at hterm
    have hpow : 2 ^ h = 2 ^ (h - 1) * 2 := by
      have : h = (h - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ]
    rw [hpow] at hterm
    exact Nat.le_of_mul_le_mul_left hterm (by positivity)
  have hk_ge : 1 ≤ Nat.floor ((1 / 512 : ℚ) * seifCapQ h t (h - 1)) := by
    have hq : (1 : ℝ) ≤ ((1 / 512 : ℚ) * seifCapQ h t (h - 1) : ℝ) := by
      push_cast
      rw [seifCapQ_cast]
      linarith
    have hq' : (1 : ℚ) ≤ (1 / 512 : ℚ) * seifCapQ h t (h - 1) := by exact_mod_cast hq
    exact Nat.le_floor hq'
  unfold seifDown seifDownOf seifFringeOf
  have hnotle : ¬(h - 1 ≤ seifDRoot h t) := by omega
  simp only [hnotle, ↓reduceIte]
  have hr_lt : seifBagSize h t (h - 1) / 2 <
      2 * Nat.floor ((1 / 512 : ℚ) * seifCapQ h t (h - 1)) := by omega
  simp only [hr_lt, ↓reduceIte, Nat.sub_self]

private theorem nat_dvd_finset_sum {ι : Type*} {a : ℕ} {s : Finset ι}
    {f : ι → ℕ} (h : ∀ x ∈ s, a ∣ f x) : a ∣ ∑ x ∈ s, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.sum_insert hx]
    exact dvd_add (h x (Finset.mem_insert_self x s))
      (ih fun y hy => h y (Finset.mem_insert_of_mem hy))

/-- Conservation of items mod 4: if `∑_{d < h} 2^d * s d = 2^h`, every `s d` is even, `s d = 0`
for `d < d0`, and `d0 + 2 ≤ h`, then `4 ∣ s d0`. -/
private theorem root_div4_of_total {h d0 : ℕ} (hd0 : d0 + 2 ≤ h) {s : ℕ → ℕ}
    (hzero : ∀ d < d0, s d = 0) (heven : ∀ d, s d % 2 = 0)
    (htot : ∑ d ∈ Finset.range h, 2 ^ d * s d = 2 ^ h) : s d0 % 4 = 0 := by
  have hd0_mem : d0 ∈ Finset.range h := Finset.mem_range.mpr (by omega)
  have hsum_split : ∑ d ∈ Finset.range h, 2 ^ d * s d =
      2 ^ d0 * s d0 + ∑ d ∈ (Finset.range h).erase d0, 2 ^ d * s d :=
    (Finset.add_sum_erase (Finset.range h) (fun d => 2 ^ d * s d) hd0_mem).symm
  have hdiv_rhs : 2 ^ (d0 + 2) ∣ 2 ^ h := pow_dvd_pow 2 hd0
  have hdiv_rest : 2 ^ (d0 + 2) ∣ ∑ d ∈ (Finset.range h).erase d0, 2 ^ d * s d := by
    apply nat_dvd_finset_sum
    intro d hd
    have hne : d ≠ d0 := (Finset.mem_erase.mp hd).1
    by_cases hlt : d < d0
    · rw [hzero d hlt, mul_zero]; exact dvd_zero _
    · have hgt : d0 + 1 ≤ d := by omega
      have hpow : 2 ^ (d0 + 1) ∣ 2 ^ d := pow_dvd_pow 2 hgt
      have h2s : 2 ∣ s d := Nat.dvd_of_mod_eq_zero (heven d)
      have hmul : 2 ^ (d0 + 1) * 2 ∣ 2 ^ d * s d := mul_dvd_mul hpow h2s
      simpa [pow_succ] using hmul
  have hdiv_term : 2 ^ (d0 + 2) ∣ 2 ^ d0 * s d0 := by
    have h1 : 2 ^ (d0 + 2) ∣ 2 ^ d0 * s d0 + ∑ d ∈ (Finset.range h).erase d0, 2 ^ d * s d := by
      rw [← hsum_split, htot]; exact hdiv_rhs
    exact (Nat.dvd_add_left hdiv_rest).mp h1
  have hpow2 : 2 ^ (d0 + 2) = 2 ^ d0 * 4 := by rw [pow_add]; norm_num
  rw [hpow2] at hdiv_term
  have h4 : 4 ∣ s d0 := (Nat.mul_dvd_mul_iff_left (by positivity : 0 < 2 ^ d0)).mp hdiv_term
  exact Nat.mod_eq_zero_of_dvd h4

/-- Main inductive step: `SeifScheduleInv h t` and `seifDRoot h t < h - 4` imply
`SeifScheduleInv h (t + 1)`. -/
theorem seifSchedule_inv_step {h t : ℕ} (hh : 6 ≤ h) (inv : SeifScheduleInv h t)
    (hlt : seifDRoot h t < h - 4) : SeifScheduleInv h (t + 1) := by
  have hcapR := seifCap_root_ge_of_inv inv hlt
  have hdown_bot := seifDown_bottom_zero hh inv hlt
  have hfringe_lt : ∀ d ≤ seifDRoot h t, seifFringe h t d = 0 := fun d hd => by
    unfold seifFringe seifFringeOf
    simp only [hd, ↓reduceIte]
  have hdown_zero : ∀ d, seifBagSize h t d = 0 → seifDown h t d = 0 := fun d h0 => by
    unfold seifDown seifDownOf
    rw [h0]
    simp
  have hfringe_zero : ∀ d, seifBagSize h t d = 0 → seifFringe h t d = 0 := fun d h0 => by
    unfold seifFringe seifFringeOf
    rw [h0]
    split_ifs <;> simp
  have hs_decomp : ∀ d, seifBagSize h t d = 2 * seifDown h t d + 2 * seifFringe h t d := by
    intro d
    have hev := inv.even_size d
    by_cases hd : d ≤ seifDRoot h t
    · have hf0 : seifFringe h t d = 0 := hfringe_lt d hd
      have hdw : seifDown h t d = seifBagSize h t d / 2 := by
        unfold seifDown seifDownOf; change seifBagSize h t d / 2 - seifFringe h t d = _
        rw [hf0, Nat.sub_zero]
      omega
    · push Not at hd
      have hp := (seifFringeOf_props hd hcapR (inv.size_le_cap d hd.le)).1
      change seifFringe h t d ≤ seifBagSize h t d / 2 at hp
      have hdw : seifDown h t d = seifBagSize h t d / 2 - seifFringe h t d := rfl
      omega
  have hdown_even : ∀ d, seifDown h t d % 2 = 0 := by
    intro d
    by_cases h0 : seifBagSize h t d = 0
    · rw [hdown_zero d h0]
    · have hsupp := (inv.active_support d).resolve_left h0
      by_cases hd : d = seifDRoot h t
      · rw [hd]
        have hf0 : seifFringe h t (seifDRoot h t) = 0 := hfringe_lt _ le_rfl
        have hdw : seifDown h t (seifDRoot h t) = seifBagSize h t (seifDRoot h t) / 2 := by
          unfold seifDown seifDownOf
          change seifBagSize h t (seifDRoot h t) / 2 - seifFringe h t (seifDRoot h t) = _
          rw [hf0, Nat.sub_zero]
        have h4 := inv.root_div4
        omega
      · have hdgt : seifDRoot h t < d := by omega
        exact (seifFringeOf_props hdgt hcapR (inv.size_le_cap d hdgt.le)).2.1
  have hdR'_le : seifDRoot h (t + 1) ≤ h - 4 := by
    rw [seifDRoot_succ]; split_ifs <;> omega
  have hsupp' : ∀ d, seifBagSize h (t + 1) d = 0 ∨
      (seifDRoot h (t + 1) ≤ d ∧ d < h ∧ (t + 1) % 2 = d % 2) := by
    intro d
    rw [seifBagSize_succ]
    by_cases hc : d < h ∧ (t + 1) % 2 = d % 2 ∧ seifDRoot h (t + 1) ≤ d
    · exact Or.inr ⟨hc.2.2, hc.1, hc.2.1⟩
    · rw [ite_eq_right hc]; exact Or.inl rfl
  have heven' : ∀ d, seifBagSize h (t + 1) d % 2 = 0 := by
    intro d
    rw [seifBagSize_succ]
    by_cases hc : d < h ∧ (t + 1) % 2 = d % 2 ∧ seifDRoot h (t + 1) ≤ d
    · rw [ite_eq_left hc]
      have h1 : (if seifDRoot h t < d then seifDown h t (d - 1) else 0) % 2 = 0 := by
        split_ifs
        · exact hdown_even (d - 1)
        · rfl
      have h2 : (if d + 1 < h then 4 * seifFringe h t (d + 1) else 0) % 2 = 0 := by
        split_ifs <;> omega
      omega
    · rw [ite_eq_right hc]
  have htot' : ∑ d ∈ Finset.range h, 2 ^ d * seifBagSize h (t + 1) d = 2 ^ h := by
    have hbag_clean : ∀ d < h, seifBagSize h (t + 1) d =
        (if 0 < d then seifDown h t (d - 1) else 0) +
        (if d + 1 < h then 4 * seifFringe h t (d + 1) else 0) := by
      intro d hdh
      rw [seifBagSize_succ]
      have hdw_eq : (if seifDRoot h t < d then seifDown h t (d - 1) else 0) =
          (if 0 < d then seifDown h t (d - 1) else 0) := by
        by_cases h0 : 0 < d
        · simp only [h0, ↓reduceIte]
          by_cases hdR : seifDRoot h t < d
          · simp only [hdR, ↓reduceIte]
          · simp only [hdR, ↓reduceIte]
            have hs0 : seifBagSize h t (d - 1) = 0 := by
              rcases inv.active_support (d - 1) with hzero | ⟨hle, _, _⟩
              · exact hzero
              · omega
            exact (hdown_zero (d - 1) hs0).symm
        · have hnotR : ¬(seifDRoot h t < d) := by omega
          simp only [h0, hnotR, ↓reduceIte]
      by_cases hcond : d < h ∧ (t + 1) % 2 = d % 2 ∧ seifDRoot h (t + 1) ≤ d
      · rw [ite_eq_left hcond, hdw_eq]
      · rw [ite_eq_right hcond]
        have h1 : (if 0 < d then seifDown h t (d - 1) else 0) = 0 := by
          split_ifs with hpos
          · by_contra hne
            have hsne : seifBagSize h t (d - 1) ≠ 0 := fun h0 => hne (hdown_zero (d - 1) h0)
            have hs := (inv.active_support (d - 1)).resolve_left hsne
            have hpar : (t + 1) % 2 = d % 2 := by omega
            have hdR'_le_d : seifDRoot h (t + 1) ≤ d := by
              rw [seifDRoot_succ]; split_ifs <;> omega
            exact hcond ⟨hdh, hpar, hdR'_le_d⟩
          · rfl
        have h2 : (if d + 1 < h then 4 * seifFringe h t (d + 1) else 0) = 0 := by
          split_ifs with hlt1
          · by_contra hne
            have hfne : seifFringe h t (d + 1) ≠ 0 := by omega
            have hsne : seifBagSize h t (d + 1) ≠ 0 := fun h0 => hfne (hfringe_zero (d + 1) h0)
            have hs := (inv.active_support (d + 1)).resolve_left hsne
            have hpar : (t + 1) % 2 = d % 2 := by omega
            have hgtR : seifDRoot h t < d + 1 := by
              by_contra hle; push Not at hle; exact hfne (hfringe_lt (d + 1) hle)
            have hdR'_le_d : seifDRoot h (t + 1) ≤ d := by
              rw [seifDRoot_succ]; split_ifs with hsp
              · have hsp' : seifDRoot h t < h - 4 ∧ t % 2 = seifDRoot h t % 2 ∧
                    seifCapQ h t (seifDRoot h t) < 64 := of_decide_eq_true hsp
                omega
              · omega
            exact hcond ⟨hdh, hpar, hdR'_le_d⟩
          · rfl
        omega
    have hsum_eq : ∑ d ∈ Finset.range h, 2 ^ d * seifBagSize h (t + 1) d =
        (∑ d ∈ Finset.range h, if 0 < d then 2 ^ d * seifDown h t (d - 1) else 0) +
        (∑ d ∈ Finset.range h, if d + 1 < h then 2 ^ d * (4 * seifFringe h t (d + 1)) else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun d hd => ?_
      rw [hbag_clean d (Finset.mem_range.mp hd), mul_add]
      congr 1 <;> split_ifs <;> ring
    rw [hsum_eq]
    have hrange : Finset.range h = Finset.range ((h - 1) + 1) := by congr 1; omega
    have hsum1 : (∑ d ∈ Finset.range h, if 0 < d then 2 ^ d * seifDown h t (d - 1) else 0) =
        ∑ d ∈ Finset.range h, 2 ^ d * (2 * seifDown h t d) := by
      rw [hrange, Finset.sum_range_succ', Finset.sum_range_succ, hdown_bot]
      simp only [lt_self_iff_false, ↓reduceIte, add_zero, Nat.succ_pos, Nat.add_sub_cancel,
        mul_zero]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [pow_succ]; ring
    have hsum2 : (∑ d ∈ Finset.range h,
          if d + 1 < h then 2 ^ d * (4 * seifFringe h t (d + 1)) else 0) =
        ∑ d ∈ Finset.range h, 2 ^ d * (2 * seifFringe h t d) := by
      have hf0 : seifFringe h t 0 = 0 := hfringe_lt 0 (Nat.zero_le _)
      rw [hrange, Finset.sum_range_succ, Finset.sum_range_succ', hf0]
      simp only [show ¬(h - 1 + 1 < h) by omega, ↓reduceIte, add_zero, mul_zero]
      refine Finset.sum_congr rfl fun d hd => ?_
      have hd1 : d + 1 < h := by have := Finset.mem_range.mp hd; omega
      simp only [hd1, ↓reduceIte]
      rw [pow_succ]; ring
    rw [hsum1, hsum2, ← Finset.sum_add_distrib, ← inv.total_items]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [← mul_add, ← hs_decomp d]
  have hroot4' : seifBagSize h (t + 1) (seifDRoot h (t + 1)) % 4 = 0 := by
    apply root_div4_of_total (by omega) _ heven' htot'
    intro d hd
    rcases hsupp' d with h0 | ⟨hle, _, _⟩
    · exact h0
    · omega
  have hsize_cap' : ∀ d, seifDRoot h (t + 1) ≤ d →
      (seifBagSize h (t + 1) d : ℝ) ≤ seifCap h (t + 1) d := by
    intro d hd
    rw [seifBagSize_succ]
    by_cases hcond : d < h ∧ (t + 1) % 2 = d % 2 ∧ seifDRoot h (t + 1) ≤ d
    · rw [ite_eq_left hcond, Nat.cast_add]
      have h1 : ((if seifDRoot h t < d then seifDown h t (d - 1) else 0 : ℕ) : ℝ) ≤
          (1 / 64 : ℝ) * seifCap h t d := by
        split_ifs with hgt
        · have hprev : (seifDown h t (d - 1) : ℝ) ≤ (seifBagSize h t (d - 1) : ℝ) / 2 := by
            have hle : 2 * seifDown h t (d - 1) ≤ seifBagSize h t (d - 1) := by
              have := hs_decomp (d - 1); omega
            have : (2 * seifDown h t (d - 1) : ℝ) ≤ (seifBagSize h t (d - 1) : ℝ) := by
              exact_mod_cast hle
            linarith
          have hcap_p : (seifBagSize h t (d - 1) : ℝ) ≤ seifCap h t (d - 1) :=
            inv.size_le_cap (d - 1) (by omega)
          have hstep : seifCap h t d = 32 * seifCap h t (d - 1) := by
            have : d = (d - 1) + 1 := by omega
            conv_lhs => rw [this, seifCap_succ_d]
          linarith
        · simp only [Nat.cast_zero]; exact mul_nonneg (by norm_num) (seifCap_pos h t d).le
      have h2 : ((if d + 1 < h then 4 * seifFringe h t (d + 1) else 0 : ℕ) : ℝ) ≤
          (1 / 2 : ℝ) * seifCap h t d := by
        split_ifs with hlt1
        · have hdR_lt : seifDRoot h t < d + 1 := by
            rw [seifDRoot_succ] at hd; split_ifs at hd <;> omega
          have hf_le :=
            (seifFringeOf_props hdR_lt hcapR (inv.size_le_cap (d + 1) hdR_lt.le)).2.2.1
          change (seifFringe h t (d + 1) : ℝ) ≤ (1 / 256 : ℝ) * seifCap h t (d + 1) at hf_le
          rw [seifCap_succ_d] at hf_le
          push_cast
          linarith
        · simp only [Nat.cast_zero]; exact mul_nonneg (by norm_num) (seifCap_pos h t d).le
      rw [seifCap_succ_t]
      linarith [seifCap_pos h t d]
    · rw [ite_eq_right hcond, Nat.cast_zero]
      exact (seifCap_pos h (t + 1) d).le
  have hcap_lb' : seifDRoot h (t + 1) < h - 4 →
      ((t + 1) % 2 = seifDRoot h (t + 1) % 2 →
        (36 : ℝ) ≤ seifCap h (t + 1) (seifDRoot h (t + 1))) ∧
      ((t + 1) % 2 ≠ seifDRoot h (t + 1) % 2 →
        (48 : ℝ) ≤ seifCap h (t + 1) (seifDRoot h (t + 1))) := by
    intro _
    by_cases hsp : seifIsSplit h t (seifDRoot h t) = true
    · have hdR'_val : seifDRoot h (t + 1) = seifDRoot h t + 1 := by
        rw [seifDRoot_succ, ite_eq_left hsp]
      have hsp' : seifDRoot h t < h - 4 ∧ t % 2 = seifDRoot h t % 2 ∧
          seifCapQ h t (seifDRoot h t) < 64 := of_decide_eq_true hsp
      have hpar' : (t + 1) % 2 = seifDRoot h (t + 1) % 2 := by omega
      refine ⟨fun _ => ?_, fun hne => absurd hpar' hne⟩
      rw [hdR'_val, seifCap_succ_t_succ_d]
      linarith [(inv.cap_root_lb hlt).1 hsp'.2.1]
    · have hdR'_val : seifDRoot h (t + 1) = seifDRoot h t := by
        rw [seifDRoot_succ, ite_eq_right hsp]
      rw [hdR'_val]
      by_cases hpar : t % 2 = seifDRoot h t % 2
      · have hnot_lt : ¬(seifCapQ h t (seifDRoot h t) < 64) := fun hltQ =>
          hsp (decide_eq_true ⟨hlt, hpar, hltQ⟩)
        have hge64 : (64 : ℝ) ≤ seifCap h t (seifDRoot h t) := by
          rw [← seifCapQ_cast]
          exact_mod_cast le_of_not_gt hnot_lt
        refine ⟨fun heq => by omega, fun _ => ?_⟩
        rw [seifCap_succ_t]; linarith
      · have hge48 := (inv.cap_root_lb hlt).2 hpar
        refine ⟨fun _ => ?_, fun hne => by omega⟩
        rw [seifCap_succ_t]; linarith
  exact ⟨hdR'_le, hsupp', heven', hroot4', htot', hsize_cap', hcap_lb'⟩

/-- Base case `t = 0` of `SeifScheduleInv h 0` for `6 ≤ h`. -/
theorem seifSchedule_inv_zero {h : ℕ} (hh : 6 ≤ h) : SeifScheduleInv h 0 where
  dRoot_le := by rw [seifDRoot_zero]; exact Nat.zero_le _
  active_support d := by
    rw [seifBagSize_zero, seifDRoot_zero]
    split_ifs with h0
    · subst h0; exact Or.inr ⟨le_rfl, by omega, rfl⟩
    · exact Or.inl rfl
  even_size d := by
    rw [seifBagSize_zero]
    split_ifs with h0
    · exact Nat.mod_eq_zero_of_dvd (dvd_pow_self 2 (by omega))
    · rfl
  root_div4 := by
    rw [seifDRoot_zero, seifBagSize_zero]
    simp only [↓reduceIte]
    have h4 : 4 ∣ 2 ^ h := by
      have : 2 ^ 2 ∣ 2 ^ h := pow_dvd_pow 2 (by omega)
      simpa using this
    exact Nat.mod_eq_zero_of_dvd h4
  total_items := by
    have h0 : 0 ∈ Finset.range h := Finset.mem_range.mpr (by omega)
    rw [← Finset.add_sum_erase _ _ h0, seifBagSize_zero]
    simp only [↓reduceIte, pow_zero, one_mul]
    have hrest : ∑ d ∈ (Finset.range h).erase 0, 2 ^ d * seifBagSize h 0 d = 0 := by
      apply Finset.sum_eq_zero
      intro d hd
      have hne : d ≠ 0 := (Finset.mem_erase.mp hd).1
      rw [seifBagSize_zero]
      simp [hne]
    rw [hrest, add_zero]
  size_le_cap d _ := by
    rw [seifBagSize_zero, seifCap]
    split_ifs with h0
    · subst h0; simp
    · simp only [Nat.cast_zero]; positivity
  cap_root_lb _ := by
    rw [seifDRoot_zero]
    refine ⟨fun _ => ?_, fun hne => absurd rfl hne⟩
    rw [seifCap, pow_zero, pow_zero, mul_one, mul_one]
    have hpow : (64 : ℕ) ≤ 2 ^ h := by
      calc 64 = 2 ^ 6 := by norm_num
        _ ≤ 2 ^ h := Nat.pow_le_pow_right (by norm_num) hh
    have hcast : (64 : ℝ) ≤ (2 ^ h : ℝ) := by exact_mod_cast hpow
    linarith

/-- Schedule invariant holds at every step `t` up to and including the first step where `dRoot`
reaches `h - 4`. -/
theorem seifSchedule_inv_while {h : ℕ} (hh : 6 ≤ h) :
    ∀ t : ℕ, (∀ s < t, seifDRoot h s < h - 4) → SeifScheduleInv h t
  | 0, _ => seifSchedule_inv_zero hh
  | t + 1, hlt =>
    seifSchedule_inv_step hh (seifSchedule_inv_while hh t (fun s hs => hlt s (by omega)))
      (hlt t (Nat.lt_succ_self t))

theorem seifDRoot_mono (h : ℕ) : Monotone (seifDRoot h) := by
  apply monotone_nat_of_le_succ
  intro t
  rw [seifDRoot_succ]
  split_ifs <;> omega

/-- At `t_end = 15 * h + 2`, the active root level `seifDRoot h t` has reached `h - 4`. -/
theorem exists_seifDRoot_eq_end {h : ℕ} (hh : 6 ≤ h) :
    ∃ t ≤ 15 * h + 2, seifDRoot h t = h - 4 ∧ ∀ s < t, seifDRoot h s < h - 4 := by
  have hreach : ∃ t ≤ 15 * h + 2, h - 4 ≤ seifDRoot h t := by
    by_contra hall; push Not at hall
    have hinv := seifSchedule_inv_while hh (15 * h + 2) (fun s hs => hall s (by omega))
    have hlt := hall (15 * h + 2) le_rfl
    have hlb : (36 : ℝ) ≤ seifCap h (15 * h + 2) (seifDRoot h (15 * h + 2)) :=
      seifCap_root_ge_of_inv hinv hlt
    have hub1 : seifCap h (15 * h + 2) (seifDRoot h (15 * h + 2)) ≤
        seifCap h (15 * h + 2) (h - 4) := seifCap_mono_d h _ hlt.le
    have hub2 : seifCap h (15 * h + 2) (h - 4) < 1 := by
      unfold seifCap
      have hpow_d : (32 : ℝ) ^ (h - 4) ≤ (32 : ℝ) ^ h :=
        pow_le_pow_right₀ (by norm_num) (Nat.sub_le h 4)
      have hpow_t : (3 / 4 : ℝ) ^ (15 * h + 2) ≤ (3 / 4 : ℝ) ^ (15 * h) := by
        rw [pow_add]
        have h1 : (3 / 4 : ℝ) ^ 2 ≤ 1 := by norm_num
        have hnn : (0 : ℝ) ≤ (3 / 4 : ℝ) ^ (15 * h) := by positivity
        nlinarith
      have hbase : (2 : ℝ) * (3 / 4 : ℝ) ^ 15 * 32 < 1 := by norm_num
      have hprod : (2 ^ h : ℝ) * (3 / 4 : ℝ) ^ (15 * h) * (32 : ℝ) ^ h =
          ((2 : ℝ) * (3 / 4 : ℝ) ^ 15 * 32) ^ h := by
        rw [mul_pow, mul_pow, ← pow_mul]
      have hlt1 : ((2 : ℝ) * (3 / 4 : ℝ) ^ 15 * 32) ^ h < 1 :=
        pow_lt_one₀ (by positivity) hbase (by omega)
      have hnn1 : (0 : ℝ) ≤ (2 ^ h : ℝ) * (3 / 4 : ℝ) ^ (15 * h + 2) := by positivity
      have hnn2 : (0 : ℝ) ≤ (32 : ℝ) ^ h := by positivity
      have hstep1 : (2 ^ h : ℝ) * (3 / 4 : ℝ) ^ (15 * h + 2) * (32 : ℝ) ^ (h - 4) ≤
          (2 ^ h : ℝ) * (3 / 4 : ℝ) ^ (15 * h + 2) * (32 : ℝ) ^ h :=
        mul_le_mul_of_nonneg_left hpow_d hnn1
      have hstep2 : (2 ^ h : ℝ) * (3 / 4 : ℝ) ^ (15 * h + 2) * (32 : ℝ) ^ h ≤
          (2 ^ h : ℝ) * (3 / 4 : ℝ) ^ (15 * h) * (32 : ℝ) ^ h := by
        have : (2 ^ h : ℝ) * (3 / 4 : ℝ) ^ (15 * h + 2) ≤
            (2 ^ h : ℝ) * (3 / 4 : ℝ) ^ (15 * h) :=
          mul_le_mul_of_nonneg_left hpow_t (by positivity)
        exact mul_le_mul_of_nonneg_right this hnn2
      linarith
    linarith
  have hex : ∃ t, h - 4 ≤ seifDRoot h t := by
    obtain ⟨t, _, ht⟩ := hreach; exact ⟨t, ht⟩
  let t0 := Nat.find hex
  have ht0_ge : h - 4 ≤ seifDRoot h t0 := Nat.find_spec hex
  have ht0_min : ∀ s < t0, seifDRoot h s < h - 4 := fun s hs =>
    Nat.lt_of_not_ge (Nat.find_min hex hs)
  have ht0_le : t0 ≤ 15 * h + 2 := by
    obtain ⟨t, ht, hge⟩ := hreach
    exact (Nat.find_min' hex hge).trans ht
  have hinv := seifSchedule_inv_while hh t0 ht0_min
  exact ⟨t0, ht0_le, le_antisymm hinv.dRoot_le ht0_ge, ht0_min⟩

/-- Exact stopping time `seifEndTime h` (first step where `dRoot = h - 4`). -/
def seifEndTime (h : ℕ) : ℕ :=
  ((List.range (15 * h + 3)).find? (fun t => decide (h - 4 ≤ seifDRoot h t))).getD (15 * h + 2)

theorem seifEndTime_spec {h : ℕ} (hh : 6 ≤ h) :
    seifEndTime h ≤ 15 * h + 2 ∧
    seifDRoot h (seifEndTime h) = h - 4 ∧
    (∀ s < seifEndTime h, seifDRoot h s < h - 4) ∧
    SeifScheduleInv h (seifEndTime h) := by
  obtain ⟨t0, ht0_le, ht0_eq, ht0_min⟩ := exists_seifDRoot_eq_end hh
  have hfind : (List.range (15 * h + 3)).find? (fun t => decide (h - 4 ≤ seifDRoot h t)) =
      some t0 := by
    rw [List.find?_eq_some_iff_append]
    refine ⟨decide_eq_true ht0_eq.ge, List.range t0,
      (List.range (15 * h + 3 - t0 - 1)).map (fun a => t0 + 1 + a), ?_, ?_⟩
    · have hlen : 15 * h + 3 = t0 + 1 + (15 * h + 3 - t0 - 1) := by omega
      conv_lhs => rw [hlen, List.range_add, List.range_succ]
      simp [List.append_assoc]
    · intro s hs
      rw [List.mem_range] at hs
      simp [not_le.mpr (ht0_min s hs)]
  have heq : seifEndTime h = t0 := by
    rw [seifEndTime, hfind]; rfl
  rw [heq]
  exact ⟨ht0_le, ht0_eq, ht0_min, seifSchedule_inv_while hh t0 ht0_min⟩

theorem seifFringe_eq_zero_of_le_dRoot {h t d : ℕ} (hd : d ≤ seifDRoot h t) :
    seifFringe h t d = 0 := by
  unfold seifFringe seifFringeOf
  rw [ite_eq_left hd]

theorem seifFringe_eq_zero_of_bagSize_zero {h t d : ℕ} (h0 : seifBagSize h t d = 0) :
    seifFringe h t d = 0 := by
  unfold seifFringe seifFringeOf
  rw [h0]
  split_ifs <;> simp

theorem seifDown_eq_zero_of_bagSize_zero {h t d : ℕ} (h0 : seifBagSize h t d = 0) :
    seifDown h t d = 0 := by
  unfold seifDown seifDownOf
  rw [h0]
  simp

theorem seifFringe_props {h t d : ℕ} (inv : SeifScheduleInv h t) (hlt : seifDRoot h t < h - 4)
    (hd : seifDRoot h t < d) :
    seifFringe h t d ≤ seifBagSize h t d / 2 ∧
    seifDown h t d % 2 = 0 ∧
    (seifFringe h t d : ℝ) ≤ (1 / 256 : ℝ) * seifCap h t d ∧
    (0 < seifDown h t d →
      (1 / 2048 : ℝ) * seifCap h t d < (seifFringe h t d : ℝ) ∧
      0 < seifFringe h t d ∧
      2 * seifFringe h t d ≤ seifBagSize h t d / 2 ∧
      (seifBagSize h t d / 2 + seifFringe h t d - 1) / seifFringe h t d ≤ 1024) :=
  seifFringeOf_props hd (seifCap_root_ge_of_inv inv hlt) (inv.size_le_cap d hd.le)

theorem seifFringe_add_seifDown {h t d : ℕ} (inv : SeifScheduleInv h t)
    (hlt : seifDRoot h t < h - 4) :
    seifFringe h t d + seifDown h t d = seifBagSize h t d / 2 := by
  have hle : seifFringe h t d ≤ seifBagSize h t d / 2 := by
    by_cases hd : d ≤ seifDRoot h t
    · rw [seifFringe_eq_zero_of_le_dRoot hd]; exact Nat.zero_le _
    · exact (seifFringe_props inv hlt (Nat.lt_of_not_ge hd)).1
  have hdef : seifDown h t d = seifBagSize h t d / 2 - seifFringe h t d := rfl
  omega

theorem seifIsSplit_iff {h t dR : ℕ} :
    seifIsSplit h t dR = true ↔ dR < h - 4 ∧ t % 2 = dR % 2 ∧ seifCap h t dR < 64 := by
  unfold seifIsSplit
  rw [decide_eq_true_iff, ← seifCapQ_cast]
  have hq : (seifCapQ h t dR : ℝ) < (64 : ℝ) ↔ seifCapQ h t dR < (64 : ℚ) := by
    exact_mod_cast Iff.rfl
  exact and_congr_right fun _ => and_congr_right fun _ => hq.symm

end Papers.arxiv_1507_03819
