module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rocco A. Servedio, Li-Yang Tan, and John
   Wright, "Adaptivity Helps for Testing Juntas", lipics-ccc-2015-264, DOI:
   https://doi.org/10.4230/LIPIcs.CCC.2015.264. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import PaperLib.Combinatorics.EnhancedHypercube.Isoperimetry
public import Papers.lipics_ccc_2015_264.Defs

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Boolean Edge-Isoperimetric Inequalities and Vertex Ordering

Formalizes the Boolean hypercube edge-isoperimetric results from Sections 2.2 and 2.4.1 of
Servedio–Tan–Wright, "Adaptivity Helps for Testing Juntas":

1. **Theorem 2.2 (Harper–Bernstein–Lindsey–Hart)**:
   `harper_bernstein_lindsey_hart` and `sum_card_dirEdgeFinset_le`, derived from
   `SimpleGraph.card_internalEdgeFinset_hypercubeGraph_le` and
   `two_mul_digitSumPrefix_two_le_mul_logb`.
2. **Fact 2.5 (Down-shift operator `κᵢ` and downward closure)**:
   `downShiftSet`, `downShiftAll`, `IsDownwardClosed`, and `fact_2_5`.
3. **Proposition 2.6 (Directional `m`-saturation lower bound)**:
   `prop_2_6_nat_mul` and `prop_2_6_nat` for integer `m ≥ 1`, an explicit finite counterexample
   `prop_2_6_real_counterexample` for non-integer `m = 19/10`, the sharp real-valued repair
   `prop_2_6_real_repair`, and the unsaturated-direction corollary `unsaturated_card_ge`.
4. **Proposition 2.13 (Good vertex ordering)**:
   `prop_2_13`, constructing an ordering of `S ⊆ {0, 1}^n` in which every vertex has at most
   `⌊log₂ |S|⌋` preceding Hamming neighbors.

All results are proved under standard Lean axioms.
-/

public section
noncomputable section

open Finset
open scoped BigOperators

namespace Papers.lipics_ccc_2015_264

/-! ### 1. Theorem 2.2: Harper–Bernstein–Lindsey–Hart Edge-Isoperimetric Inequality -/

/-- The sum of directional `i`-edge counts equals the number of internal edges of `S` in
`SimpleGraph.hypercubeGraph n`. -/
theorem sum_card_dirEdgeFinset_eq_card_internalEdgeFinset {n : ℕ} (S : Finset (Fin n → Bool)) :
    ∑ i : Fin n, (dirEdgeFinset S i).card =
      #((SimpleGraph.hypercubeGraph n).internalEdgeFinset S) := by
  rw [← Finset.card_sigma]
  refine Finset.card_bij
    (fun p _ ↦ s(p.2, flipCoord p.2 p.1)) (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ hEq ↦ ?_)
    (fun e he ↦ ?_)
  · obtain ⟨hxS, _, hfxS⟩ := mem_dirEdgeFinset.mp (Finset.mem_sigma.mp hp).2
    exact (SimpleGraph.mk_mem_internalEdgeFinset _).mpr
      ⟨SimpleGraph.adj_hypercubeGraph_update p.2 p.1 (Bool.not_ne_self _), hxS, hfxS⟩
  · obtain ⟨_, hx₁f, _⟩ := mem_dirEdgeFinset.mp (Finset.mem_sigma.mp hp₁).2
    obtain ⟨_, hx₂f, _⟩ := mem_dirEdgeFinset.mp (Finset.mem_sigma.mp hp₂).2
    rcases Sym2.eq_iff.mp hEq with ⟨hx, hfx⟩ | ⟨hx, hfx⟩
    · have hi : p₁.1 = p₂.1 := by
        by_contra hne
        have hval := congrFun hfx p₁.1
        rw [hx, flipCoord_apply_same, flipCoord_apply_ne _ hne] at hval
        exact Bool.not_ne_self _ hval
      exact Sigma.ext hi (by simp [hx])
    · exfalso
      have h1 : p₁.2 p₂.1 = true := by
        have hval := congrFun hx p₂.1; rwa [flipCoord_apply_same, hx₂f] at hval
      by_cases hne : p₂.1 = p₁.1
      · rw [hne, hx₁f] at h1; exact Bool.false_ne_true h1
      · have hval := congrFun hfx p₂.1
        rw [flipCoord_apply_ne _ hne, hx₂f] at hval; rw [hval] at h1; exact Bool.false_ne_true h1
  · induction e using Sym2.ind with | _ u v =>
    obtain ⟨hadj, huS, hvS⟩ := (SimpleGraph.mk_mem_internalEdgeFinset _).mp he
    obtain ⟨i, hv⟩ := SimpleGraph.hypercubeGraph_adj_iff_exists_update_not.mp hadj
    change v = flipCoord u i at hv
    cases hui : u i
    · exact ⟨⟨i, u⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ i,
        mem_dirEdgeFinset.mpr ⟨huS, hui, hv ▸ hvS⟩⟩, by simp [hv]⟩
    · have hvi : v i = false := by rw [hv, flipCoord_apply_same, hui]; rfl
      have hfv : flipCoord v i = u := by rw [hv, flipCoord_flipCoord]
      exact ⟨⟨i, v⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ i,
        mem_dirEdgeFinset.mpr ⟨hvS, hvi, hfv ▸ huS⟩⟩, by rw [hfv, Sym2.eq_swap]⟩

private lemma odd_log_step {q : ℕ} (hq : 1 ≤ q) :
    (q : ℝ) * Real.logb 2 (q : ℝ) + ((q + 1 : ℕ) : ℝ) * Real.logb 2 ((q + 1 : ℕ) : ℝ) +
        2 * (q : ℝ) ≤
      ((2 * q + 1 : ℕ) : ℝ) * Real.logb 2 ((2 * q + 1 : ℕ) : ℝ) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
  have hq1_pos : (0 : ℝ) < (q : ℝ) + 1 := by positivity
  have h2q1_pos : (0 : ℝ) < 2 * (q : ℝ) + 1 := by positivity
  have h1 : Real.log ((2 * (q : ℝ)) / (2 * (q : ℝ) + 1)) ≤ -1 / (2 * (q : ℝ) + 1) := by
    have hle := Real.log_le_sub_one_of_pos
      (by positivity : (0 : ℝ) < (2 * (q : ℝ)) / (2 * (q : ℝ) + 1))
    have hsub : (2 * (q : ℝ)) / (2 * (q : ℝ) + 1) - 1 = -1 / (2 * (q : ℝ) + 1) := by
      field_simp; ring
    linarith
  have h2 : Real.log ((2 * ((q : ℝ) + 1)) / (2 * (q : ℝ) + 1)) ≤ 1 / (2 * (q : ℝ) + 1) := by
    have hle := Real.log_le_sub_one_of_pos
      (by positivity : (0 : ℝ) < (2 * ((q : ℝ) + 1)) / (2 * (q : ℝ) + 1))
    have hsub : (2 * ((q : ℝ) + 1)) / (2 * (q : ℝ) + 1) - 1 = 1 / (2 * (q : ℝ) + 1) := by
      field_simp; ring
    linarith
  have hinv_le : 1 / (2 * (q : ℝ) + 1) ≤ Real.log 2 := by
    have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2); linarith
    have hq_ge : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    have h13 : 1 / (2 * (q : ℝ) + 1) ≤ (1 / 3 : ℝ) := by
      rw [div_le_div_iff₀ h2q1_pos (by norm_num)]; linarith
    linarith
  have hcomb : (q : ℝ) * Real.log ((2 * (q : ℝ)) / (2 * (q : ℝ) + 1)) +
      ((q : ℝ) + 1) * Real.log ((2 * ((q : ℝ) + 1)) / (2 * (q : ℝ) + 1)) ≤ Real.log 2 := by
    have hm1 := mul_le_mul_of_nonneg_left h1 hq_pos.le
    have hm2 := mul_le_mul_of_nonneg_left h2 hq1_pos.le
    have hsum : (q : ℝ) * (-1 / (2 * (q : ℝ) + 1)) +
        ((q : ℝ) + 1) * (1 / (2 * (q : ℝ) + 1)) = 1 / (2 * (q : ℝ) + 1) := by field_simp; ring
    linarith
  rw [Real.log_div (by positivity) h2q1_pos.ne', Real.log_mul (by norm_num) hq_pos.ne',
    Real.log_div (by positivity) h2q1_pos.ne', Real.log_mul (by norm_num) hq1_pos.ne'] at hcomb
  have hdiv := div_le_div_of_nonneg_right
    (show (q : ℝ) * Real.log (q : ℝ) + ((q : ℝ) + 1) * Real.log ((q : ℝ) + 1) +
        2 * (q : ℝ) * Real.log 2 ≤ (2 * (q : ℝ) + 1) * Real.log (2 * (q : ℝ) + 1) by linarith)
    hlog2_pos.le
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, Real.logb]
  have hrew1 : ((q : ℝ) * Real.log (q : ℝ) + ((q : ℝ) + 1) * Real.log ((q : ℝ) + 1) +
      2 * (q : ℝ) * Real.log 2) / Real.log 2 = (q : ℝ) * (Real.log (q : ℝ) / Real.log 2) +
      ((q : ℝ) + 1) * (Real.log ((q : ℝ) + 1) / Real.log 2) + 2 * (q : ℝ) := by
    field_simp [hlog2_pos.ne']
  have hrew2 : ((2 * (q : ℝ) + 1) * Real.log (2 * (q : ℝ) + 1)) / Real.log 2 =
      (2 * (q : ℝ) + 1) * (Real.log (2 * (q : ℝ) + 1) / Real.log 2) := by ring
  linarith

/-- Logarithmic upper bound on the binary digit-sum prefix sum:
`2 * Nat.digitSumPrefix 2 m ≤ m * log₂ m` for every `m : ℕ`. -/
theorem two_mul_digitSumPrefix_two_le_mul_logb (m : ℕ) :
    (2 * Nat.digitSumPrefix 2 m : ℝ) ≤ (m : ℝ) * Real.logb 2 (m : ℝ) := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases m with _ | _ | m'
    · simp
    · simp
    · set n := m' + 2
      rcases Nat.even_or_odd' n with ⟨q, hq_eq | hq_eq⟩
      · have hq1 : 1 ≤ q := by omega
        have hih := ih q (by omega)
        have hrecR : (2 * Nat.digitSumPrefix 2 n : ℝ) =
            2 * (2 * Nat.digitSumPrefix 2 q : ℝ) + 2 * (q : ℝ) := by
          exact_mod_cast (by rw [hq_eq, Nat.digitSumPrefix_two_mul_two]; ring :
            2 * Nat.digitSumPrefix 2 n = 2 * (2 * Nat.digitSumPrefix 2 q) + 2 * q)
        have hn_cast : (n : ℝ) = 2 * (q : ℝ) := by exact_mod_cast hq_eq
        have hlog : Real.logb 2 (n : ℝ) = Real.logb 2 (q : ℝ) + 1 := by
          rw [hn_cast, Real.logb_mul (by norm_num) (by positivity),
            Real.logb_self_eq_one (by norm_num)]; ring
        rw [hrecR, hlog, hn_cast]; linarith
      · have hq1 : 1 ≤ q := by omega
        have hih0 := ih q (by omega)
        have hih1 := ih (q + 1) (by omega)
        have hrecR : (2 * Nat.digitSumPrefix 2 n : ℝ) = (2 * Nat.digitSumPrefix 2 q : ℝ) +
            (2 * Nat.digitSumPrefix 2 (q + 1) : ℝ) + 2 * (q : ℝ) := by
          exact_mod_cast (by
            rw [hq_eq, Nat.digitSumPrefix_two_mul_two_add_one_eq_add]; ring :
            2 * Nat.digitSumPrefix 2 n =
              2 * Nat.digitSumPrefix 2 q + 2 * Nat.digitSumPrefix 2 (q + 1) + 2 * q)
        have hstep := odd_log_step hq1
        rw [hrecR, hq_eq]; linarith

/-- Theorem 2.2 (Harper–Bernstein–Lindsey–Hart): any subset `S ⊆ {0, 1}^n` spans at most
`(1 / 2) * |S| * log₂ |S|` internal hypercube edges. -/
theorem harper_bernstein_lindsey_hart {n : ℕ} (S : Finset (Fin n → Bool)) :
    (#((SimpleGraph.hypercubeGraph n).internalEdgeFinset S) : ℝ) ≤
      (1 / 2 : ℝ) * (S.card : ℝ) * Real.logb 2 (S.card : ℝ) := by
  have h1 : (#((SimpleGraph.hypercubeGraph n).internalEdgeFinset S) : ℝ) ≤
      (Nat.digitSumPrefix 2 S.card : ℝ) := by
    exact_mod_cast SimpleGraph.card_internalEdgeFinset_hypercubeGraph_le n S
  have h2 := two_mul_digitSumPrefix_two_le_mul_logb S.card
  linarith

/-- Directional-edge formulation of Theorem 2.2:
`∑ i, |dirEdgeFinset S i| ≤ (1 / 2) * |S| * log₂ |S|`. -/
theorem sum_card_dirEdgeFinset_le {n : ℕ} (S : Finset (Fin n → Bool)) :
    (∑ i : Fin n, (dirEdgeFinset S i).card : ℝ) ≤
      (1 / 2 : ℝ) * (S.card : ℝ) * Real.logb 2 (S.card : ℝ) := by
  have hEq : (∑ i : Fin n, (dirEdgeFinset S i).card : ℝ) =
      (#((SimpleGraph.hypercubeGraph n).internalEdgeFinset S) : ℝ) := by
    exact_mod_cast sum_card_dirEdgeFinset_eq_card_internalEdgeFinset S
  rw [hEq]; exact harper_bernstein_lindsey_hart S

/-! ### 2. Fact 2.5: Down-Shift Operators and Downward Closure -/

/-- The subset of `{0, 1}^n` obtained by applying the `i`-th down-shift operator `κᵢ` to the
indicator function of `S`. -/
def downShiftSet {n : ℕ} (i : Fin n) (S : Finset (Fin n → Bool)) : Finset (Fin n → Bool) :=
  Finset.univ.filter fun x ↦ downShift i (fun y ↦ decide (y ∈ S)) x = true

/-- Applying all `n` down-shift operators `κ₁ ⋯ κₙ` to `S ⊆ {0, 1}^n`. -/
def downShiftAll {n : ℕ} (S : Finset (Fin n → Bool)) : Finset (Fin n → Bool) :=
  (List.finRange n).foldr downShiftSet S

/-- A subset `T ⊆ {0, 1}^n` is downward closed if flipping any `true` coordinates to `false`
preserves membership in `T`. -/
@[expose]
def IsDownwardClosed {n : ℕ} (T : Finset (Fin n → Bool)) : Prop :=
  ∀ u v : Fin n → Bool, (∀ i, u i = true → v i = true) → v ∈ T → u ∈ T

private lemma flipCoord_comm {n : ℕ} (x : Fin n → Bool) {i j : Fin n} (hij : i ≠ j) :
    flipCoord (flipCoord x i) j = flipCoord (flipCoord x j) i := by
  ext k; by_cases hki : k = i
  · subst hki; simp [hij]
  · by_cases hkj : k = j <;> simp [hki, hkj, Ne.symm hij]

private lemma card_split_coord {n : ℕ} (i : Fin n) (A : Finset (Fin n → Bool)) :
    A.card = #(A.filter fun y ↦ y i = false) + #(A.filter fun y ↦ y i = true) := by
  rw [← Finset.card_union_of_disjoint]
  · congr 1; ext y; simp only [Finset.mem_union, Finset.mem_filter]; cases y i <;> simp
  · exact Finset.disjoint_left.mpr fun y h0 h1 ↦ by
      have := (Finset.mem_filter.mp h0).2; have := (Finset.mem_filter.mp h1).2; simp_all

lemma mem_downShiftSet_iff {n : ℕ} {i : Fin n} {S : Finset (Fin n → Bool)} {x : Fin n → Bool} :
    x ∈ downShiftSet i S ↔
      (x i = false ∧ (x ∈ S ∨ flipCoord x i ∈ S)) ∨
      (x i = true ∧ x ∈ S ∧ flipCoord x i ∈ S) := by
  unfold downShiftSet
  simp only [downShift_apply]
  cases hxi : x i <;> by_cases hx : x ∈ S <;> by_cases hfx : flipCoord x i ∈ S <;>
    simp [hxi, hx, hfx]

lemma mem_downShiftSet_of_false {n : ℕ} {i : Fin n} {S : Finset (Fin n → Bool)}
    {x : Fin n → Bool} (hxi : x i = false) :
    x ∈ downShiftSet i S ↔ x ∈ S ∨ flipCoord x i ∈ S := by rw [mem_downShiftSet_iff, hxi]; simp

lemma mem_downShiftSet_of_true {n : ℕ} {i : Fin n} {S : Finset (Fin n → Bool)}
    {x : Fin n → Bool} (hxi : x i = true) :
    x ∈ downShiftSet i S ↔ x ∈ S ∧ flipCoord x i ∈ S := by rw [mem_downShiftSet_iff, hxi]; simp

private lemma card_eq_sum_pairs {n : ℕ} (i : Fin n) (T : Finset (Fin n → Bool)) :
    T.card = ∑ x ∈ Finset.univ.filter fun y : Fin n → Bool ↦ y i = false,
      ((if x ∈ T then 1 else 0) + (if flipCoord x i ∈ T then 1 else 0)) := by
  rw [card_split_coord i T, Finset.sum_add_distrib]; congr 1
  · simp only [Finset.sum_boole, Nat.cast_id]; congr 1; ext x; simp [and_comm]
  · simp only [Finset.sum_boole, Nat.cast_id]
    refine Finset.card_bij (fun y _ ↦ flipCoord y i)
      (fun y hy ↦ by
        obtain ⟨hyT, hyi⟩ := Finset.mem_filter.mp hy
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hyi]⟩, by simpa using hyT⟩)
      (fun _ _ _ _ h ↦ by simpa using congrArg (fun z ↦ flipCoord z i) h)
      (fun x hx ↦ by
        obtain ⟨hx0, hfxT⟩ := Finset.mem_filter.mp hx
        exact ⟨flipCoord x i, Finset.mem_filter.mpr
          ⟨hfxT, by simp [(Finset.mem_filter.mp hx0).2]⟩, by simp⟩)

private lemma card_downShiftSet {n : ℕ} (i : Fin n) (S : Finset (Fin n → Bool)) :
    (downShiftSet i S).card = S.card := by
  rw [card_eq_sum_pairs i (downShiftSet i S), card_eq_sum_pairs i S]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  have hxi : x i = false := (Finset.mem_filter.mp hx).2
  simp only [mem_downShiftSet_of_false hxi, mem_downShiftSet_of_true (by simp [hxi] :
    flipCoord x i i = true), flipCoord_flipCoord]
  by_cases h1 : x ∈ S <;> by_cases h2 : flipCoord x i ∈ S <;> simp [h1, h2]

private def IsDownwardClosedIn {n : ℕ} (j : Fin n) (T : Finset (Fin n → Bool)) : Prop :=
  ∀ x : Fin n → Bool, x j = true → x ∈ T → flipCoord x j ∈ T

private lemma isDownwardClosedIn_downShiftSet_of_ne {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    {S : Finset (Fin n → Bool)} (hS : IsDownwardClosedIn j S) :
    IsDownwardClosedIn j (downShiftSet i S) := by
  intro x hxj hx
  have hfxj_i : flipCoord x j i = x i := flipCoord_apply_ne x hij
  have hcomm := flipCoord_comm x (Ne.symm hij)
  have hfxi_j : flipCoord x i j = true := by rw [flipCoord_apply_ne x (Ne.symm hij), hxj]
  cases hxi : x i
  · rw [mem_downShiftSet_of_false (hfxj_i.trans hxi), hcomm]
    exact ((mem_downShiftSet_of_false hxi).mp hx).elim
      (fun h ↦ Or.inl (hS x hxj h)) (fun h ↦ Or.inr (hS _ hfxi_j h))
  · rw [mem_downShiftSet_of_true (hfxj_i.trans hxi), hcomm]
    obtain ⟨hxS, hfxS⟩ := (mem_downShiftSet_of_true hxi).mp hx
    exact ⟨hS x hxj hxS, hS _ hfxi_j hfxS⟩

private lemma isDownwardClosed_of_forall_in {n : ℕ} {T : Finset (Fin n → Bool)}
    (hT : ∀ j : Fin n, IsDownwardClosedIn j T) : IsDownwardClosed T := by
  intro u v huv hv
  suffices ∀ d : ℕ, ∀ v : Fin n → Bool,
      #(Finset.univ.filter fun k : Fin n ↦ u k = false ∧ v k = true) = d →
      (∀ i, u i = true → v i = true) → v ∈ T → u ∈ T from this _ v rfl huv hv
  intro d; induction d with
  | zero =>
    intro v hd huv hv
    have heq : u = v := by
      ext k; cases huk : u k
      · cases hvk : v k
        · rfl
        · have : 0 < #(Finset.univ.filter fun k : Fin n ↦ u k = false ∧ v k = true) :=
            Finset.card_pos.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huk, hvk⟩⟩
          omega
      · exact (huv k huk).symm
    exact heq ▸ hv
  | succ d ih =>
    intro v hd huv hv
    obtain ⟨j, hj⟩ := Finset.card_pos.mp (by omega :
      0 < #(Finset.univ.filter fun k : Fin n ↦ u k = false ∧ v k = true))
    obtain ⟨_, huj, hvj⟩ := Finset.mem_filter.mp hj
    have huv' : ∀ i, u i = true → flipCoord v j i = true := fun i hui ↦ by
      by_cases hij : i = j
      · subst hij; rw [huj] at hui; cases hui
      · rw [flipCoord_apply_ne v hij]; exact huv i hui
    have hfilt : (Finset.univ.filter fun k : Fin n ↦ u k = false ∧ flipCoord v j k = true) =
        (Finset.univ.filter fun k : Fin n ↦ u k = false ∧ v k = true).erase j := by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
      by_cases hkj : k = j <;> simp [hkj, hvj]
    exact ih (flipCoord v j) (by rw [hfilt, Finset.card_erase_of_mem hj, hd]; omega)
      huv' (hT j v hvj hv)

private lemma card_dirEdgeFinset_le_downShiftSet {n : ℕ} (i j : Fin n)
    (S : Finset (Fin n → Bool)) :
    (dirEdgeFinset S j).card ≤ (dirEdgeFinset (downShiftSet i S) j).card := by
  by_cases hij : i = j
  · subst hij
    have hEq : dirEdgeFinset (downShiftSet i S) i = dirEdgeFinset S i := by
      ext x; simp only [mem_dirEdgeFinset]
      refine ⟨fun ⟨_, hxi, hfx⟩ ↦ ?_, fun ⟨hxS, hxi, hfxS⟩ ↦
        ⟨(mem_downShiftSet_of_false hxi).mpr (Or.inl hxS), hxi,
          (mem_downShiftSet_of_true (by simp [hxi])).mpr ⟨hfxS, by simpa using hxS⟩⟩⟩
      obtain ⟨hfxS, hxS⟩ := (mem_downShiftSet_of_true (by simp [hxi])).mp hfx
      rw [flipCoord_flipCoord] at hxS; exact ⟨hxS, hxi, hfxS⟩
    rw [hEq]
  · rw [card_eq_sum_pairs i (dirEdgeFinset S j),
      card_eq_sum_pairs i (dirEdgeFinset (downShiftSet i S) j)]
    refine Finset.sum_le_sum fun x hx ↦ ?_
    have hxi : x i = false := (Finset.mem_filter.mp hx).2
    have hfxi_i : flipCoord x i i = true := by simp [hxi]
    cases hxj : x j
    · have hfxj_i : flipCoord x j i = false := by rw [flipCoord_apply_ne x hij, hxi]
      have hfxi_j : flipCoord x i j = false := by rw [flipCoord_apply_ne x (Ne.symm hij), hxj]
      have hfxji_i : flipCoord (flipCoord x j) i i = true := by
        rw [flipCoord_apply_same, hfxj_i]; rfl
      have hcomm := flipCoord_comm x hij
      simp only [mem_dirEdgeFinset, mem_downShiftSet_of_false hxi, mem_downShiftSet_of_false hfxj_i,
        mem_downShiftSet_of_true hfxi_i, mem_downShiftSet_of_true hfxji_i, flipCoord_flipCoord,
        hcomm, hxj, hfxi_j, true_and]
      by_cases ha : x ∈ S <;> by_cases hb : flipCoord x j ∈ S <;>
        by_cases hc : flipCoord x i ∈ S <;> by_cases hd : flipCoord (flipCoord x j) i ∈ S <;>
        simp [ha, hb, hc, hd]
    · have hfxi_j : flipCoord x i j = true := by rw [flipCoord_apply_ne x (Ne.symm hij), hxj]
      simp [mem_dirEdgeFinset, hxj, hfxi_j]

private lemma foldr_downShiftSet_props {n : ℕ} (L : List (Fin n)) (S : Finset (Fin n → Bool)) :
    (L.foldr downShiftSet S).card = S.card ∧
    (∀ j ∈ L, IsDownwardClosedIn j (L.foldr downShiftSet S)) ∧
    (∀ j : Fin n, (dirEdgeFinset S j).card ≤ (dirEdgeFinset (L.foldr downShiftSet S) j).card) := by
  induction L with
  | nil => exact ⟨rfl, fun _ h ↦ by simp at h, fun _ ↦ le_rfl⟩
  | cons i L ih =>
    obtain ⟨hcard, hdc, hedge⟩ := ih
    simp only [List.foldr_cons]
    have hself : ∀ S₀ : Finset (Fin n → Bool), IsDownwardClosedIn i (downShiftSet i S₀) :=
      fun S₀ x hxi hx ↦ (mem_downShiftSet_of_false (by simp [hxi])).mpr
        (Or.inl ((mem_downShiftSet_of_true hxi).mp hx).2)
    refine ⟨(card_downShiftSet i _).trans hcard, fun j hj ↦ ?_,
      fun j ↦ (hedge j).trans (card_dirEdgeFinset_le_downShiftSet i j _)⟩
    rcases List.mem_cons.mp hj with rfl | hjL
    · exact hself _
    · by_cases hij : i = j
      · subst hij; exact hself _
      · exact isDownwardClosedIn_downShiftSet_of_ne hij (hdc j hjL)

/-- Fact 2.5 (cardinality): applying all down-shifts preserves cardinality. -/
theorem card_downShiftAll {n : ℕ} (S : Finset (Fin n → Bool)) : (downShiftAll S).card = S.card :=
  (foldr_downShiftSet_props (List.finRange n) S).1

/-- Fact 2.5 (downward closure): `downShiftAll S` is downward closed. -/
theorem isDownwardClosed_downShiftAll {n : ℕ} (S : Finset (Fin n → Bool)) :
    IsDownwardClosed (downShiftAll S) :=
  isDownwardClosed_of_forall_in fun j ↦
    (foldr_downShiftSet_props (List.finRange n) S).2.1 j (List.mem_finRange j)

/-- Fact 2.5 (directional edges): applying all down-shifts does not decrease the number of
`i`-edges in any direction `i`. -/
theorem card_dirEdgeFinset_le_downShiftAll {n : ℕ} (S : Finset (Fin n → Bool)) (i : Fin n) :
    (dirEdgeFinset S i).card ≤ (dirEdgeFinset (downShiftAll S) i).card :=
  (foldr_downShiftSet_props (List.finRange n) S).2.2 i

/-- Fact 2.5: bundled properties of `downShiftAll S`. -/
theorem fact_2_5 {n : ℕ} (S : Finset (Fin n → Bool)) :
    (downShiftAll S).card = S.card ∧ IsDownwardClosed (downShiftAll S) ∧
    ∀ i : Fin n, (dirEdgeFinset S i).card ≤ (dirEdgeFinset (downShiftAll S) i).card :=
  ⟨card_downShiftAll S, isDownwardClosed_downShiftAll S, card_dirEdgeFinset_le_downShiftAll S⟩

/-- Down-shifting preserves integer `m`-saturation in every direction. -/
theorem natMSaturates_downShiftAll {n m : ℕ} {S : Finset (Fin n → Bool)} {i : Fin n}
    (h : NatMSaturates S m i) : NatMSaturates (downShiftAll S) m i :=
  h.trans (card_dirEdgeFinset_le_downShiftAll S i)

/-- Down-shifting preserves real `m`-saturation in every direction. -/
theorem mSaturates_downShiftAll {n : ℕ} {m : ℝ} {S : Finset (Fin n → Bool)} {i : Fin n}
    (h : MSaturates S m i) : MSaturates (downShiftAll S) m i :=
  h.trans (by exact_mod_cast card_dirEdgeFinset_le_downShiftAll S i)

/-! ### 3. Proposition 2.6: Directional `m`-Saturation Lower Bound, Counterexample & Repair -/

private def hammingWeight {n : ℕ} (x : Fin n → Bool) : ℕ :=
  #(Finset.univ.filter fun i : Fin n ↦ x i = true)

private lemma sum_card_dirEdgeFinset_eq_sum_hammingWeight {n : ℕ} {T : Finset (Fin n → Bool)}
    (hT : IsDownwardClosed T) :
    ∑ i : Fin n, (dirEdgeFinset T i).card = ∑ v ∈ T, hammingWeight v := by
  have hcoord : ∀ i : Fin n,
      (dirEdgeFinset T i).card = #(T.filter fun v ↦ v i = true) := fun i ↦
    Finset.card_bij (fun x _ ↦ flipCoord x i)
      (fun x hx ↦ by
        obtain ⟨_, hxi, hfxT⟩ := mem_dirEdgeFinset.mp hx
        exact Finset.mem_filter.mpr ⟨hfxT, by simp [hxi]⟩)
      (fun _ _ _ _ h ↦ by simpa using congrArg (fun z ↦ flipCoord z i) h)
      (fun v hv ↦ by
        obtain ⟨hvT, hvi⟩ := Finset.mem_filter.mp hv
        have hfvT : flipCoord v i ∈ T := hT _ v (fun k hk ↦ by
          by_cases hki : k = i
          · subst hki; rw [flipCoord_apply_same, hvi] at hk; cases hk
          · rwa [flipCoord_apply_ne v hki] at hk) hvT
        exact ⟨flipCoord v i, mem_dirEdgeFinset.mpr ⟨hfvT, by simp [hvi], by simpa using hvT⟩,
          by simp⟩)
  simp_rw [hcoord, hammingWeight]
  trans ∑ i : Fin n, ∑ v ∈ T, if v i = true then 1 else 0
  · exact Finset.sum_congr rfl fun i _ ↦ by simp [Finset.sum_boole]
  · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun v _ ↦ by simp [Finset.sum_boole]

private lemma card_dirEdgeFinset_ge_two_pow_of_downwardClosed {n : ℕ} {T : Finset (Fin n → Bool)}
    (hT : IsDownwardClosed T) {v : Fin n → Bool} (hv : v ∈ T) {i : Fin n} (hvi : v i = true) :
    2 ^ (hammingWeight v - 1) ≤ (dirEdgeFinset T i).card := by
  let D := (Finset.univ.filter fun j : Fin n ↦ v j = true).erase i
  have hD_card : D.card = hammingWeight v - 1 :=
    Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvi⟩)
  let f : Finset (Fin n) → (Fin n → Bool) := fun A j ↦ decide (j ∈ A)
  have hf_inj : Set.InjOn f (D.powerset : Set (Finset (Fin n))) := fun A _ B _ hAB ↦ by
    ext j; simpa [f] using congrFun hAB j
  have hf_sub : D.powerset.image f ⊆ dirEdgeFinset T i := by
    intro x hx; obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hx
    have hAD : A ⊆ D := Finset.mem_powerset.mp hA
    have hiA : i ∉ A := fun h ↦ (Finset.mem_erase.mp (hAD h)).1 rfl
    have hle1 : ∀ j, f A j = true → v j = true := fun j hj ↦
      (Finset.mem_filter.mp (Finset.mem_of_mem_erase (hAD (by simpa [f] using hj)))).2
    have hle2 : ∀ j, flipCoord (f A) i j = true → v j = true := fun j hj ↦ by
      by_cases hji : j = i
      · subst hji; exact hvi
      · rw [flipCoord_apply_ne _ hji] at hj; exact hle1 j hj
    exact mem_dirEdgeFinset.mpr ⟨hT _ v hle1 hv, by simp [f, hiA], hT _ v hle2 hv⟩
  calc 2 ^ (hammingWeight v - 1) = 2 ^ D.card := by rw [hD_card]
    _ = D.powerset.card := (Finset.card_powerset D).symm
    _ = (D.powerset.image f).card := (Finset.card_image_of_injOn hf_inj).symm
    _ ≤ (dirEdgeFinset T i).card := Finset.card_le_card hf_sub

private lemma isDownwardClosed_erase_maxWeight {n : ℕ} {T : Finset (Fin n → Bool)}
    (hT : IsDownwardClosed T) {v : Fin n → Bool}
    (hv_max : ∀ w ∈ T, hammingWeight w ≤ hammingWeight v) :
    IsDownwardClosed (T.erase v) := by
  intro u w huw hw; obtain ⟨hw_ne, hwT⟩ := Finset.mem_erase.mp hw
  refine Finset.mem_erase.mpr ⟨?_, hT u w huw hwT⟩; rintro rfl
  have hsub : (Finset.univ.filter fun j : Fin n ↦ u j = true) ⊆
      (Finset.univ.filter fun j : Fin n ↦ w j = true) := fun j hj ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, huw j (Finset.mem_filter.mp hj).2⟩
  have hfilt_eq := Finset.eq_of_subset_of_card_le hsub (hv_max w hwT)
  apply hw_ne; ext j
  have hiff : u j = true ↔ w j = true := by simpa using Finset.ext_iff.mp hfilt_eq j
  cases huj : u j <;> cases hwj : w j <;> simp_all

/-- Proposition 2.6 (exact integer product form): if `S ⊆ {0, 1}^n` `m`-saturates at least `ℓ`
directions (`1 ≤ m`), then `m * ℓ ≤ |S| * ⌊log₂ m + 1⌋`. -/
theorem prop_2_6_nat_mul {n m ℓ : ℕ} (hm : 1 ≤ m) (S : Finset (Fin n → Bool))
    (hsat : ℓ ≤ by classical exact #(Finset.univ.filter fun i : Fin n ↦ NatMSaturates S m i)) :
    m * ℓ ≤ S.card * Nat.floor (Real.logb 2 (m : ℝ) + 1) := by
  classical
  rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ_pos
  · simp
  let P : Finset (Fin n → Bool) → Prop := fun T ↦
    IsDownwardClosed T ∧ ℓ ≤ #(Finset.univ.filter fun i : Fin n ↦ NatMSaturates T m i)
  have hS_shift : P (downShiftAll S) :=
    ⟨isDownwardClosed_downShiftAll S, hsat.trans (Finset.card_le_card fun i hi ↦
      Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, natMSaturates_downShiftAll (Finset.mem_filter.mp hi).2⟩)⟩
  have hex_card : ∃ c : ℕ, ∃ T : Finset (Fin n → Bool), P T ∧ T.card = c :=
    ⟨(downShiftAll S).card, downShiftAll S, hS_shift, rfl⟩
  obtain ⟨T, ⟨hT_dc, hT_sat⟩, hT_card⟩ := Nat.find_spec hex_card
  have hT_le_S : T.card ≤ S.card := by
    rw [hT_card, ← card_downShiftAll S]
    exact Nat.find_min' hex_card ⟨downShiftAll S, hS_shift, rfl⟩
  have hsat_sum : m * ℓ ≤ ∑ i : Fin n, (dirEdgeFinset T i).card := calc
    m * ℓ ≤ m * #(Finset.univ.filter fun i : Fin n ↦ NatMSaturates T m i) :=
        Nat.mul_le_mul_left m hT_sat
    _ = ∑ _i ∈ Finset.univ.filter fun i : Fin n ↦ NatMSaturates T m i, m := by simp [Nat.mul_comm]
    _ ≤ ∑ i ∈ Finset.univ.filter fun i : Fin n ↦ NatMSaturates T m i, (dirEdgeFinset T i).card :=
        Finset.sum_le_sum fun i hi ↦ (Finset.mem_filter.mp hi).2
    _ ≤ ∑ i : Fin n, (dirEdgeFinset T i).card := Finset.sum_le_univ_sum_of_nonneg fun _ ↦ by omega
  have hT_ne : T.Nonempty := by
    by_contra hEmp; rw [Finset.not_nonempty_iff_eq_empty] at hEmp; subst hEmp
    have h0 : ∑ i : Fin n, (dirEdgeFinset ∅ i).card = 0 := by
      rw [sum_card_dirEdgeFinset_eq_sum_hammingWeight hT_dc]; simp
    have hml_pos : 0 < m * ℓ := Nat.mul_pos (by omega) hℓ_pos; omega
  obtain ⟨vstar, hvstar_mem, hvstar_max⟩ := T.exists_max_image hammingWeight hT_ne
  set h := hammingWeight vstar
  have hh_pos : 1 ≤ h := by
    by_contra hh0
    have hsum0 : ∑ i : Fin n, (dirEdgeFinset T i).card = 0 := by
      rw [sum_card_dirEdgeFinset_eq_sum_hammingWeight hT_dc]
      exact Finset.sum_eq_zero fun v hv ↦ Nat.eq_zero_of_le_zero (by have := hvstar_max v hv; omega)
    have hml_pos : 0 < m * ℓ := Nat.mul_pos (by omega) hℓ_pos; omega
  have hpow_le : 2 ^ (h - 1) ≤ m := by
    by_contra hgt; push Not at hgt
    let T' := T.erase vstar
    have hT'_sat : ℓ ≤ #(Finset.univ.filter fun i : Fin n ↦ NatMSaturates T' m i) := by
      refine hT_sat.trans (Finset.card_le_card fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        ?_⟩)
      have hiT : NatMSaturates T m i := (Finset.mem_filter.mp hi).2
      cases hvi : vstar i
      · have hEq : dirEdgeFinset T' i = dirEdgeFinset T i := by
          ext x; simp only [mem_dirEdgeFinset, T', Finset.mem_erase]
          refine ⟨fun ⟨⟨_, hxT⟩, hxi, ⟨_, hfxT⟩⟩ ↦ ⟨hxT, hxi, hfxT⟩, fun ⟨hxT, hxi, hfxT⟩ ↦
            ⟨⟨fun hxv ↦ ?_, hxT⟩, hxi, ⟨fun hfxv ↦ ?_, hfxT⟩⟩⟩
          · have hins : (Finset.univ.filter fun j : Fin n ↦ flipCoord x i j = true) =
                insert i (Finset.univ.filter fun j : Fin n ↦ x j = true) := by
              ext j; by_cases hji : j = i <;> simp [hji, hxi]
            have hnot : i ∉ Finset.univ.filter fun j : Fin n ↦ x j = true := by simp [hxi]
            have hw_gt : hammingWeight (flipCoord x i) = hammingWeight x + 1 := by
              simp only [hammingWeight, hins, Finset.card_insert_of_notMem hnot]
            have hmax := hvstar_max (flipCoord x i) hfxT; rw [hxv] at hw_gt hmax; omega
          · have hval := congrFun hfxv i; rw [flipCoord_apply_same, hxi, hvi] at hval; cases hval
        rw [natMSaturates_iff, hEq]; exact hiT
      · have hge : 2 ^ (h - 1) ≤ (dirEdgeFinset T i).card :=
          card_dirEdgeFinset_ge_two_pow_of_downwardClosed hT_dc hvstar_mem hvi
        have hsub : (dirEdgeFinset T i).erase (flipCoord vstar i) ⊆ dirEdgeFinset T' i := by
          intro x hx; obtain ⟨hx_ne, hxE⟩ := Finset.mem_erase.mp hx
          obtain ⟨hxT, hxi, hfxT⟩ := mem_dirEdgeFinset.mp hxE
          refine mem_dirEdgeFinset.mpr ⟨Finset.mem_erase.mpr ⟨fun hxv ↦ ?_, hxT⟩, hxi,
            Finset.mem_erase.mpr ⟨fun hfxv ↦ hx_ne (by rw [← hfxv, flipCoord_flipCoord]), hfxT⟩⟩
          rw [hxv, hvi] at hxi; cases hxi
        have hcard_ge := Finset.pred_card_le_card_erase.trans (Finset.card_le_card hsub)
        rw [natMSaturates_iff]; omega
    exact Nat.find_min hex_card (by rw [← hT_card]; exact Finset.card_erase_lt_of_mem hvstar_mem)
      ⟨T', ⟨isDownwardClosed_erase_maxWeight hT_dc hvstar_max, hT'_sat⟩, rfl⟩
  have hh_le_floor : h ≤ Nat.floor (Real.logb 2 (m : ℝ) + 1) := by
    refine Nat.le_floor ?_
    have h1 : Real.logb 2 ((2 : ℝ) ^ (h - 1)) ≤ Real.logb 2 (m : ℝ) :=
      Real.logb_le_logb_of_le (by norm_num) (by positivity) (by exact_mod_cast hpow_le)
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at h1
    have hcast : ((h - 1 : ℕ) : ℝ) + 1 = (h : ℝ) := by exact_mod_cast Nat.sub_add_cancel hh_pos
    linarith
  have hml_le : m * ℓ ≤ T.card * h := calc
    m * ℓ ≤ ∑ i : Fin n, (dirEdgeFinset T i).card := hsat_sum
    _ = ∑ v ∈ T, hammingWeight v := sum_card_dirEdgeFinset_eq_sum_hammingWeight hT_dc
    _ ≤ ∑ _v ∈ T, h := Finset.sum_le_sum fun v hv ↦ hvstar_max v hv
    _ = T.card * h := by simp
  exact hml_le.trans (Nat.mul_le_mul hT_le_S hh_le_floor)

/-- Proposition 2.6 (exact integer `m ≥ 1` division form):
`(m * ℓ) / ⌊log₂ m + 1⌋ ≤ |S|`. -/
theorem prop_2_6_nat {n m ℓ : ℕ} (hm : 1 ≤ m) (S : Finset (Fin n → Bool))
    (hsat : ℓ ≤ by classical exact #(Finset.univ.filter fun i : Fin n ↦ NatMSaturates S m i)) :
    (m * ℓ : ℝ) / (Nat.floor (Real.logb 2 (m : ℝ) + 1) : ℝ) ≤ (S.card : ℝ) := by
  classical
  have hlog_nn : 0 ≤ Real.logb 2 (m : ℝ) := Real.logb_nonneg (by norm_num) (by exact_mod_cast hm)
  have hfl_pos : (0 : ℝ) < (Nat.floor (Real.logb 2 (m : ℝ) + 1) : ℝ) := by
    have h1 : 1 ≤ Nat.floor (Real.logb 2 (m : ℝ) + 1) := Nat.le_floor (by push_cast; linarith)
    exact_mod_cast (by omega : 0 < Nat.floor (Real.logb 2 (m : ℝ) + 1))
  rw [div_le_iff₀ hfl_pos]; exact_mod_cast prop_2_6_nat_mul hm S (by convert hsat)

/-- Explicit finite counterexample showing that the literal formula of Proposition 2.6 fails for
non-integer real `m = 19 / 10`: at `n = 4, ℓ = 4`, the union of two 2-subcubes sharing `0000` has
cardinality `7`, `(19 / 10)`-saturates all `4` directions, yet
`7 < (19 / 10) * 4 / ⌊log₂(19 / 10) + 1⌋` (`7 < 7.6`). -/
theorem prop_2_6_real_counterexample :
    ∃ S : Finset (Fin 4 → Bool),
      S.card = 7 ∧
      4 ≤ (by classical exact #(Finset.univ.filter fun i : Fin 4 ↦ MSaturates S (19 / 10 : ℝ) i)) ∧
      (S.card : ℝ) < (19 / 10 : ℝ) * 4 / (Nat.floor (Real.logb 2 (19 / 10 : ℝ) + 1) : ℝ) := by
  classical
  let v0000 : Fin 4 → Bool := ![false, false, false, false]
  let v1000 : Fin 4 → Bool := ![true, false, false, false]
  let v0100 : Fin 4 → Bool := ![false, true, false, false]
  let v1100 : Fin 4 → Bool := ![true, true, false, false]
  let v0010 : Fin 4 → Bool := ![false, false, true, false]
  let v0001 : Fin 4 → Bool := ![false, false, false, true]
  let v0011 : Fin 4 → Bool := ![false, false, true, true]
  let S : Finset (Fin 4 → Bool) := {v0000, v1000, v0100, v1100, v0010, v0001, v0011}
  have h2_of : ∀ (i : Fin 4) (x y fx fy : Fin 4 → Bool), x ≠ y → x ∈ S → y ∈ S →
      x i = false → y i = false → flipCoord x i = fx → flipCoord y i = fy →
      fx ∈ S → fy ∈ S → 2 ≤ (dirEdgeFinset S i).card := by
    intro i x y fx fy hxy hx hy hxi hyi hfx hfy hfxS hfyS
    refine (Finset.card_pair hxy).symm.trans_le (Finset.card_le_card fun z hz ↦ ?_)
    rcases Finset.mem_insert.mp hz with rfl | hz'
    · exact mem_dirEdgeFinset.mpr ⟨hx, hxi, hfx ▸ hfxS⟩
    · rw [Finset.mem_singleton.mp hz']; exact mem_dirEdgeFinset.mpr ⟨hy, hyi, hfy ▸ hfyS⟩
  have hsat_all : ∀ i : Fin 4, MSaturates S (19 / 10 : ℝ) i := fun i ↦ by
    rw [mSaturates_iff]
    have h2 : 2 ≤ (dirEdgeFinset S i).card := by
      fin_cases i
      · exact h2_of 0 v0000 v0100 v1000 v1100 (by decide) (by decide) (by decide) rfl rfl
          (by ext j; fin_cases j <;> rfl) (by ext j; fin_cases j <;> rfl) (by decide) (by decide)
      · exact h2_of 1 v0000 v1000 v0100 v1100 (by decide) (by decide) (by decide) rfl rfl
          (by ext j; fin_cases j <;> rfl) (by ext j; fin_cases j <;> rfl) (by decide) (by decide)
      · exact h2_of 2 v0000 v0001 v0010 v0011 (by decide) (by decide) (by decide) rfl rfl
          (by ext j; fin_cases j <;> rfl) (by ext j; fin_cases j <;> rfl) (by decide) (by decide)
      · exact h2_of 3 v0000 v0010 v0001 v0011 (by decide) (by decide) (by decide) rfl rfl
          (by ext j; fin_cases j <;> rfl) (by ext j; fin_cases j <;> rfl) (by decide) (by decide)
    have h2R : (2 : ℝ) ≤ ((dirEdgeFinset S i).card : ℝ) := by exact_mod_cast h2
    linarith
  have hlog_nn : 0 ≤ Real.logb 2 (19 / 10 : ℝ) := Real.logb_nonneg (by norm_num) (by norm_num)
  have hfl : Nat.floor (Real.logb 2 (19 / 10 : ℝ) + 1) = 1 := by
    rw [Nat.floor_eq_iff (by linarith)]
    refine ⟨by norm_num; linarith, ?_⟩
    have hlt : Real.logb 2 (19 / 10 : ℝ) < 1 := by
      rw [Real.logb_lt_iff_lt_rpow (by norm_num) (by norm_num)]; norm_num
    norm_num; linarith
  refine ⟨S, by decide, ?_, by rw [show S.card = 7 by decide, hfl]; norm_num⟩
  convert (show 4 ≤ #(Finset.univ.filter fun i : Fin 4 ↦ MSaturates S (19 / 10 : ℝ) i) from by
    rw [Finset.filter_eq_self.mpr fun i _ ↦ hsat_all i]; simp)

/-- Sharp real-valued repair of Proposition 2.6: for any real `m ≥ 1`, if `S ⊆ {0, 1}^n`
`m`-saturates at least `ℓ` directions, then `m * ℓ / (log₂ m + 2) ≤ |S|`. -/
theorem prop_2_6_real_repair {n ℓ : ℕ} {m : ℝ} (hm : 1 ≤ m) (S : Finset (Fin n → Bool))
    (hsat : ℓ ≤ by classical exact #(Finset.univ.filter fun i : Fin n ↦ MSaturates S m i)) :
    m * (ℓ : ℝ) / (Real.logb 2 m + 2) ≤ (S.card : ℝ) := by
  classical
  let m' : ℕ := Nat.ceil m
  have hm'_pos : 1 ≤ m' := by
    have : (1 : ℝ) ≤ (m' : ℝ) := hm.trans (Nat.le_ceil m); exact_mod_cast this
  have hsat' : ℓ ≤ #(Finset.univ.filter fun i : Fin n ↦ NatMSaturates S m' i) :=
    (by convert hsat : ℓ ≤ #(Finset.univ.filter fun i : Fin n ↦ MSaturates S m i)).trans
      (Finset.card_le_card fun i hi ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.ceil_le.mpr (Finset.mem_filter.mp hi).2⟩)
  have hmul : (m' : ℝ) * (ℓ : ℝ) ≤ (S.card : ℝ) * (Nat.floor (Real.logb 2 (m' : ℝ) + 1) : ℝ) := by
    exact_mod_cast prop_2_6_nat_mul hm'_pos S (by convert hsat')
  have hm'_le : (m' : ℝ) ≤ 2 * m := by
    have := Nat.ceil_lt_add_one (by linarith : 0 ≤ m); linarith
  have hlog_le : Real.logb 2 (m' : ℝ) ≤ Real.logb 2 m + 1 := calc
    Real.logb 2 (m' : ℝ) ≤ Real.logb 2 (2 * m) :=
        Real.logb_le_logb_of_le (by norm_num) (by positivity) hm'_le
    _ = Real.logb 2 2 + Real.logb 2 m := Real.logb_mul (by norm_num) (by linarith)
    _ = Real.logb 2 m + 1 := by rw [Real.logb_self_eq_one (by norm_num)]; ring
  have hlog_nn : 0 ≤ Real.logb 2 m := Real.logb_nonneg (by norm_num) hm
  have hfl_le : (Nat.floor (Real.logb 2 (m' : ℝ) + 1) : ℝ) ≤ Real.logb 2 m + 2 := by
    have hlog'_nn : 0 ≤ Real.logb 2 (m' : ℝ) :=
      Real.logb_nonneg (by norm_num) (by exact_mod_cast hm'_pos)
    have h1 := Nat.floor_le (by linarith : 0 ≤ Real.logb 2 (m' : ℝ) + 1); linarith
  rw [div_le_iff₀ (by linarith : 0 < Real.logb 2 m + 2)]
  calc m * (ℓ : ℝ) ≤ (m' : ℝ) * (ℓ : ℝ) :=
        mul_le_mul_of_nonneg_right (Nat.le_ceil m) (Nat.cast_nonneg ℓ)
    _ ≤ (S.card : ℝ) * (Nat.floor (Real.logb 2 (m' : ℝ) + 1) : ℝ) := hmul
    _ ≤ (S.card : ℝ) * (Real.logb 2 m + 2) := mul_le_mul_of_nonneg_left hfl_le (Nat.cast_nonneg _)

/-- Corollary of Proposition 2.6 for unsaturated directions of a small query set
`Q ⊆ {0, 1}^{k+1}`: at most `0.05 * k` directions are `(log₂ k / ε^c)`-saturated, so at least
`0.95 * k` directions are unsaturated (and in particular the unsaturated set `U` is nonempty). -/
theorem unsaturated_card_ge {k : ℕ} (hk : 16 ≤ k) {c ε : ℝ} (hc0 : 0 ≤ c)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) (Q : Finset (Fin (k + 1) → Bool))
    (hQ : (Q.card : ℝ) ≤ (1 / 40 : ℝ) * (k : ℝ) * Real.logb 2 (k : ℝ) /
        (ε ^ c * Real.logb 2 (Real.logb 2 (k : ℝ) / ε ^ c))) :
    let m := Real.logb 2 (k : ℝ) / ε ^ c
    let U : Finset (Fin (k + 1)) :=
      by classical exact Finset.univ.filter fun i : Fin (k + 1) ↦ ¬ MSaturates Q m i
    ((k + 1 - U.card : ℕ) : ℝ) ≤ (0.05 : ℝ) * (k : ℝ) ∧
    (0.95 : ℝ) * (k : ℝ) ≤ (U.card : ℝ) ∧ U.Nonempty := by
  classical
  intro m U
  have hkR : (16 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hlogk : (4 : ℝ) ≤ Real.logb 2 (k : ℝ) := calc
    (4 : ℝ) = Real.logb 2 ((2 : ℝ) ^ (4 : ℕ)) := by
        rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; norm_num
    _ ≤ Real.logb 2 (k : ℝ) := Real.logb_le_logb_of_le (by norm_num) (by positivity) (by linarith)
  have hεc_pos : 0 < ε ^ c := Real.rpow_pos_of_pos hε0 c
  have hεc_le : ε ^ c ≤ 1 := Real.rpow_le_one hε0.le (by linarith) hc0
  have hm4 : (4 : ℝ) ≤ m := by
    change (4 : ℝ) ≤ Real.logb 2 (k : ℝ) / ε ^ c; rw [le_div_iff₀ hεc_pos]; nlinarith
  have hlogm2 : (2 : ℝ) ≤ Real.logb 2 m := calc
    (2 : ℝ) = Real.logb 2 ((2 : ℝ) ^ (2 : ℕ)) := by
        rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; norm_num
    _ ≤ Real.logb 2 m := Real.logb_le_logb_of_le (by norm_num) (by positivity) (by linarith)
  have hlogm_pos : 0 < Real.logb 2 m := by linarith
  let Ssat := Finset.univ.filter fun i : Fin (k + 1) ↦ MSaturates Q m i
  have hsum_card : Ssat.card + U.card = k + 1 := by
    simpa [Ssat, U] using Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin (k + 1)))) (p := fun i ↦ MSaturates Q m i)
  have hSsat_eq : Ssat.card = k + 1 - U.card := by omega
  have hstep1 : m * (Ssat.card : ℝ) / (2 * Real.logb 2 m) ≤ (Q.card : ℝ) :=
    (div_le_div_of_nonneg_left (by positivity) (by linarith)
      (by linarith : Real.logb 2 m + 2 ≤ 2 * Real.logb 2 m)).trans
      (prop_2_6_real_repair (by linarith) Q (le_refl Ssat.card))
  have hQ' : (Q.card : ℝ) ≤ (1 / 40 : ℝ) * (k : ℝ) * m / Real.logb 2 m := by
    have heq : (1 / 40 : ℝ) * (k : ℝ) * Real.logb 2 (k : ℝ) /
        (ε ^ c * Real.logb 2 (Real.logb 2 (k : ℝ) / ε ^ c)) =
        (1 / 40 : ℝ) * (k : ℝ) * m / Real.logb 2 m := by
      simp only [m]; field_simp [hεc_pos.ne', hlogm_pos.ne']
    rwa [heq] at hQ
  have hSsat_le : (Ssat.card : ℝ) ≤ (0.05 : ℝ) * (k : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_right (hstep1.trans hQ')
      (show 0 ≤ 2 * Real.logb 2 m / m by positivity)
    have hlhs : m * (Ssat.card : ℝ) / (2 * Real.logb 2 m) * (2 * Real.logb 2 m / m) =
        (Ssat.card : ℝ) := by field_simp [hlogm_pos.ne', (show m ≠ 0 by linarith)]
    have hrhs : (1 / 40 : ℝ) * (k : ℝ) * m / Real.logb 2 m * (2 * Real.logb 2 m / m) =
        (0.05 : ℝ) * (k : ℝ) := by field_simp [hlogm_pos.ne', (show m ≠ 0 by linarith)]; ring
    linarith
  have hU_ge : (0.95 : ℝ) * (k : ℝ) ≤ (U.card : ℝ) := by
    have hcast : ((k + 1 - U.card : ℕ) : ℝ) = (k : ℝ) + 1 - (U.card : ℝ) := by
      rw [Nat.cast_sub (by omega : U.card ≤ k + 1)]; push_cast; ring
    rw [hSsat_eq, hcast] at hSsat_le; linarith
  have hU_ne : U.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hEmp; rw [hEmp, Finset.card_empty, Nat.cast_zero] at hU_ge; linarith
  exact ⟨hSsat_eq ▸ hSsat_le, hU_ge, hU_ne⟩

/-! ### 4. Proposition 2.13: Good Vertex Ordering -/

private lemma sum_deg_eq_two_mul_dirEdge {n : ℕ} (S : Finset (Fin n → Bool)) :
    ∑ x ∈ S, #(S.filter fun y ↦ (SimpleGraph.hypercubeGraph n).Adj x y) =
      2 * ∑ i : Fin n, (dirEdgeFinset S i).card := by
  have hdeg : ∀ x ∈ S, #(S.filter fun y ↦ (SimpleGraph.hypercubeGraph n).Adj x y) =
      #(Finset.univ.filter fun i : Fin n ↦ flipCoord x i ∈ S) := fun x _ ↦
    Finset.card_bij
      (fun y hy ↦ (SimpleGraph.hypercubeGraph_adj_iff_exists_update_not.mp
        (Finset.mem_filter.mp hy).2).choose)
      (fun y hy ↦ by
        have hspec := (SimpleGraph.hypercubeGraph_adj_iff_exists_update_not.mp
          (Finset.mem_filter.mp hy).2).choose_spec
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [flipCoord_eq_update, ← hspec]; exact (Finset.mem_filter.mp hy).1)
      (fun y₁ hy₁ y₂ hy₂ hEq ↦ by
        have hs1 := (SimpleGraph.hypercubeGraph_adj_iff_exists_update_not.mp
          (Finset.mem_filter.mp hy₁).2).choose_spec
        have hs2 := (SimpleGraph.hypercubeGraph_adj_iff_exists_update_not.mp
          (Finset.mem_filter.mp hy₂).2).choose_spec
        rw [hs1, hs2, hEq])
      (fun i hi ↦ by
        have hadj : (SimpleGraph.hypercubeGraph n).Adj x (flipCoord x i) :=
          SimpleGraph.adj_hypercubeGraph_update x i (Bool.not_ne_self (x i))
        refine ⟨flipCoord x i, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).2, hadj⟩, ?_⟩
        have hspec := (SimpleGraph.hypercubeGraph_adj_iff_exists_update_not.mp hadj).choose_spec
        by_contra hji
        have hval := congrFun hspec i
        rw [flipCoord_apply_same, Function.update_of_ne (Ne.symm hji)] at hval
        exact Bool.not_ne_self _ hval)
  rw [Finset.sum_congr rfl hdeg]
  have hswap : ∑ x ∈ S, #(Finset.univ.filter fun i : Fin n ↦ flipCoord x i ∈ S) =
      ∑ i : Fin n, #(S.filter fun x ↦ flipCoord x i ∈ S) := by
    trans ∑ x ∈ S, ∑ i : Fin n, if flipCoord x i ∈ S then 1 else 0
    · exact Finset.sum_congr rfl fun x _ ↦ by simp [Finset.sum_boole]
    · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ ↦ by simp [Finset.sum_boole]
  rw [hswap, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [card_split_coord i (S.filter fun x ↦ flipCoord x i ∈ S)]
  have h0 : ((S.filter fun x ↦ flipCoord x i ∈ S).filter fun x ↦ x i = false) =
      dirEdgeFinset S i := by ext x; simp [mem_dirEdgeFinset]; tauto
  have h1 : #((S.filter fun x ↦ flipCoord x i ∈ S).filter fun x ↦ x i = true) =
      (dirEdgeFinset S i).card :=
    Finset.card_bij (fun x _ ↦ flipCoord x i)
      (fun x hx ↦ by
        obtain ⟨hxS, hxi⟩ := Finset.mem_filter.mp hx
        obtain ⟨hx1, hfx1⟩ := Finset.mem_filter.mp hxS
        exact mem_dirEdgeFinset.mpr ⟨hfx1, by simp [hxi], by simpa using hx1⟩)
      (fun _ _ _ _ h ↦ by simpa using congrArg (fun z ↦ flipCoord z i) h)
      (fun y hy ↦ by
        obtain ⟨hyS, hyi, hfyS⟩ := mem_dirEdgeFinset.mp hy
        exact ⟨flipCoord y i,
          Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hfyS, by simpa using hyS⟩, by simp [hyi]⟩,
          by simp⟩)
  rw [h0, h1, two_mul]

/-- Proposition 2.13: every subset `S ⊆ {0, 1}^n` admits an ordering `v : Fin |S| ≃ S` such that
each vertex `v j` has at most `⌊log₂ |S|⌋` preceding Hamming neighbors in `S`. -/
theorem prop_2_13 {n : ℕ} (S : Finset (Fin n → Bool)) :
    ∃ v : Fin S.card ≃ S,
      ∀ j : Fin S.card,
        #(Finset.univ.filter fun j' : Fin S.card ↦
          j' < j ∧ (SimpleGraph.hypercubeGraph n).Adj (v j').1 (v j).1) ≤
          Nat.floor (Real.logb 2 (S.card : ℝ)) := by
  suffices ∀ q : ℕ, ∀ S : Finset (Fin n → Bool), S.card = q →
      ∃ v : Fin q ≃ S, ∀ j : Fin q, #(Finset.univ.filter fun j' : Fin q ↦
        j' < j ∧ (SimpleGraph.hypercubeGraph n).Adj (v j').1 (v j).1) ≤
        Nat.floor (Real.logb 2 (q : ℝ)) from this S.card S rfl
  intro q; induction q with
  | zero =>
    intro S hS
    have : IsEmpty S := by rw [Finset.card_eq_zero.mp hS]; infer_instance
    exact ⟨Equiv.equivOfIsEmpty (Fin 0) S, fun j ↦ Fin.elim0 j⟩
  | succ q ih =>
    intro S hS
    have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
    have hsum_le : (∑ x ∈ S, #(S.filter fun y ↦ (SimpleGraph.hypercubeGraph n).Adj x y) : ℝ) ≤
        (S.card : ℝ) * Real.logb 2 (S.card : ℝ) := by
      have h1 := sum_card_dirEdgeFinset_le S
      have h2 : (∑ x ∈ S, #(S.filter fun y ↦ (SimpleGraph.hypercubeGraph n).Adj x y) : ℝ) =
          2 * (∑ i : Fin n, (dirEdgeFinset S i).card : ℝ) := by
        exact_mod_cast sum_deg_eq_two_mul_dirEdge S
      linarith
    have hex_low : ∃ vLast ∈ S, #(S.filter fun y ↦ (SimpleGraph.hypercubeGraph n).Adj vLast y) ≤
        Nat.floor (Real.logb 2 (S.card : ℝ)) := by
      by_contra hno; push Not at hno
      have hsum_lt := Finset.sum_lt_sum_of_nonempty hSne fun x hx ↦
        (show Real.logb 2 (S.card : ℝ) <
            (#(S.filter fun y ↦ (SimpleGraph.hypercubeGraph n).Adj x y) : ℝ) by
          have hfl_lt := Nat.lt_floor_add_one (Real.logb 2 (S.card : ℝ))
          have hge : (Nat.floor (Real.logb 2 (S.card : ℝ)) : ℝ) + 1 ≤
              (#(S.filter fun y ↦ (SimpleGraph.hypercubeGraph n).Adj x y) : ℝ) := by
            exact_mod_cast hno x hx
          linarith)
      simp only [Finset.sum_const, nsmul_eq_mul] at hsum_lt; linarith
    obtain ⟨vLast, hvLast_mem, hvLast_deg⟩ := hex_low
    obtain ⟨v', hv'⟩ := ih (S.erase vLast) (by rw [Finset.card_erase_of_mem hvLast_mem, hS]; omega)
    let toFun : Fin (q + 1) → S :=
      Fin.lastCases ⟨vLast, hvLast_mem⟩ fun j ↦ ⟨(v' j).1, Finset.mem_of_mem_erase (v' j).2⟩
    let invFun : S → Fin (q + 1) := fun x ↦
      if hx : x.1 = vLast then Fin.last q
      else Fin.castSucc (v'.symm ⟨x.1, Finset.mem_erase.mpr ⟨hx, x.2⟩⟩)
    let v : Fin (q + 1) ≃ S :=
      ⟨toFun, invFun,
        fun j ↦ Fin.lastCases (by simp [toFun, invFun]) (fun j₀ ↦ by
          have hne : (v' j₀).1 ≠ vLast := (Finset.mem_erase.mp (v' j₀).2).1
          simp [toFun, invFun, hne]) j,
        fun x ↦ by by_cases hx : x.1 = vLast <;> exact Subtype.ext (by simp [toFun, invFun, hx])⟩
    have hfl_mono : Nat.floor (Real.logb 2 (q : ℝ)) ≤
        Nat.floor (Real.logb 2 ((q + 1 : ℕ) : ℝ)) := by
      rcases Nat.eq_zero_or_pos q with rfl | hq_pos
      · simp
      · exact Nat.floor_mono
          (Real.logb_le_logb_of_le (by norm_num) (by positivity) (by exact_mod_cast Nat.le_succ q))
    refine ⟨v, fun j ↦ Fin.lastCases ?_ (fun j₀ ↦ ?_) j⟩
    · have hle_deg : #(Finset.univ.filter fun j' : Fin (q + 1) ↦ j' < Fin.last q ∧
            (SimpleGraph.hypercubeGraph n).Adj (v j').1 (v (Fin.last q)).1) ≤
          #(S.filter fun y ↦ (SimpleGraph.hypercubeGraph n).Adj vLast y) := by
        refine Finset.card_le_card_of_injOn (fun j' ↦ (v j').1) (fun j' hj' ↦ ?_)
          (fun _ _ _ _ h ↦ v.injective (Subtype.ext h))
        obtain ⟨_, _, hadj⟩ := Finset.mem_filter.mp hj'
        have hvlast : (v (Fin.last q)).1 = vLast := by simp [v, toFun]
        rw [hvlast] at hadj; exact Finset.mem_filter.mpr ⟨(v j').2, hadj.symm⟩
      rw [hS] at hvLast_deg; exact hle_deg.trans hvLast_deg
    · have hcard_eq :
          #(Finset.univ.filter fun j' : Fin (q + 1) ↦ j' < Fin.castSucc j₀ ∧
            (SimpleGraph.hypercubeGraph n).Adj (v j').1 (v (Fin.castSucc j₀)).1) =
          #(Finset.univ.filter fun j' : Fin q ↦ j' < j₀ ∧
            (SimpleGraph.hypercubeGraph n).Adj (v' j').1 (v' j₀).1) := by
        refine Finset.card_bij
          (fun j' hj' ↦ ⟨j'.1, by have : j'.1 < j₀.1 := (Finset.mem_filter.mp hj').2.1; omega⟩)
          (fun j' hj' ↦ ?_) (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
          (fun j' hj' ↦ ?_)
        · obtain ⟨_, hlt, hadj⟩ := Finset.mem_filter.mp hj'
          have hlt_val : j'.1 < j₀.1 := hlt
          have hlt_q : j'.1 < q := by omega
          have hcast : Fin.castSucc ⟨j'.1, hlt_q⟩ = j' := Fin.ext rfl
          have hvj' : (v j').1 = (v' ⟨j'.1, hlt_q⟩).1 := by
            conv_lhs => rw [← hcast]
            simp only [v, Equiv.coe_fn_mk, toFun, Fin.lastCases_castSucc]
          have hvj0 : (v (Fin.castSucc j₀)).1 = (v' j₀).1 := by simp [v, toFun]
          rw [hvj', hvj0] at hadj
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt_val, hadj⟩
        · obtain ⟨_, hlt, hadj⟩ := Finset.mem_filter.mp hj'
          exact ⟨Fin.castSucc j', Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, Fin.castSucc_lt_castSucc_iff.mpr hlt, by simpa [v,
              toFun] using hadj⟩,
            Fin.ext rfl⟩
      rw [hcard_eq]; exact (hv' j₀).trans hfl_mono

end Papers.lipics_ccc_2015_264
