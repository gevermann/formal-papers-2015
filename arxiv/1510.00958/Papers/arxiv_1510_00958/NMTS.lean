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

public import Papers.arxiv_1510_00958.NMTSBase
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimePrimitives
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic

/-!
# Strong NP-Completeness of Numerical Matching with Target Sums (`arXiv:1510.00958`, Theorem 3.1)

This module completes the unconditional proof of Theorem 3.1 (`theorem:nmts`) of
`arXiv:1510.00958` (Garey and Johnson, 1979): Numerical Matching with Target Sums (`NMTS`) is
Strongly NP-Complete.

## Main results

* `NMTS_stronglyNPComplete`: Theorem 3.1 (`theorem:nmts`), `StronglyNPComplete` for `NMTS`.
* `NMTS_npComplete`: `NPComplete encNMTS NMTS`.
-/

public section

namespace Papers.arxiv_1510_00958

open Cslib.Complexity Turing.MultiTapeTM

/-! ### Converse soundness of the cycle-absorber gadget -/

/-- Classify any pair `(a ∈ A, c ∈ C)` summing to a target `pack6 R 2 bt (2*r) (2*r*r) q bb`. -/
private theorem classify_nmts_pair {q : ℕ} {M : List (ℕ × (ℕ × ℕ))}
    (hlt : ∀ t ∈ M, t.1 < q ∧ t.2.1 < q ∧ t.2.2 < q)
    {r : ℕ} (hr : r < M.length) {bt bb a c : ℕ}
    (hbtbb : (bt, bb) ∈ ([(2, 2), (2, 3), (6, 2), (6, 3), (18, 4), (18, 2)] : List (ℕ × ℕ)))
    (ha : a ∈ (threeDMToNMTSCore q M).xs) (hc : c ∈ (threeDMToNMTSCore q M).ys)
    (hsum : a + c = pack6 (nmtsRadix q M.length) 2 bt (2 * r) (2 * r * r) q bb) :
    let R := nmtsRadix q M.length
    ((bt = 2 ∧ bb = 2 ∧ ((a = pack6 R 0 1 0 0 (M.getD r default).1 0 ∧
          c = pack6 R 2 1 (2 * r) (2 * r * r) (q - (M.getD r default).1) 2) ∨
        (a = pack6 R 1 2 r (r * r) q 2 ∧ c = pack6 R 1 0 r (r * r) 0 0))) ∨
     (bt = 2 ∧ bb = 3 ∧ ((a = pack6 R 0 1 0 0 (M.getD r default).1 1 ∧
          c = pack6 R 2 1 (2 * r) (2 * r * r) (q - (M.getD r default).1) 2) ∨
        (a = pack6 R 1 2 r (r * r) q 2 ∧ c = pack6 R 1 0 r (r * r) 0 1))) ∨
     (bt = 6 ∧ bb = 2 ∧ ((a = pack6 R 0 3 0 0 (M.getD r default).2.1 0 ∧
          c = pack6 R 2 3 (2 * r) (2 * r * r) (q - (M.getD r default).2.1) 2) ∨
        (a = pack6 R 1 6 r (r * r) q 1 ∧ c = pack6 R 1 0 r (r * r) 0 1))) ∨
     (bt = 6 ∧ bb = 3 ∧ ((a = pack6 R 0 3 0 0 (M.getD r default).2.1 1 ∧
          c = pack6 R 2 3 (2 * r) (2 * r * r) (q - (M.getD r default).2.1) 2) ∨
        (a = pack6 R 1 6 r (r * r) q 1 ∧ c = pack6 R 1 0 r (r * r) 0 2))) ∨
     (bt = 18 ∧ bb = 4 ∧ ((a = pack6 R 0 9 0 0 (M.getD r default).2.2 2 ∧
          c = pack6 R 2 9 (2 * r) (2 * r * r) (q - (M.getD r default).2.2) 2) ∨
        (a = pack6 R 1 18 r (r * r) q 2 ∧ c = pack6 R 1 0 r (r * r) 0 2))) ∨
     (bt = 18 ∧ bb = 2 ∧ ((a = pack6 R 0 9 0 0 (M.getD r default).2.2 0 ∧
          c = pack6 R 2 9 (2 * r) (2 * r * r) (q - (M.getD r default).2.2) 2) ∨
        (a = pack6 R 1 18 r (r * r) q 2 ∧ c = pack6 R 1 0 r (r * r) 0 0)))) := by
  let R := nmtsRadix q M.length
  have hR_def : R = 3 * M.length * M.length + 3 * M.length + 2 * q + 30 := rfl
  have hkpos : 0 < M.length := by omega
  have hkk : 0 < M.length * M.length := Nat.mul_pos hkpos hkpos
  have hrr : r * r < M.length * M.length := Nat.mul_lt_mul'' hr hr
  have h2rr_eq : 2 * r * r = 2 * (r * r) := by ring
  have h3kk_eq : 3 * M.length * M.length = 3 * (M.length * M.length) := by ring
  have hMlt : (M.getD r default).1 < q ∧ (M.getD r default).2.1 < q ∧
      (M.getD r default).2.2 < q := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr]
    exact hlt M[r] (List.getElem_mem hr)
  have ha_form : ∃ a5 a4 a3 a2 a1 a0,
      a = pack6 R a5 a4 a3 a2 a1 a0 ∧
      a5 ≤ 1 ∧ a4 ≤ 18 ∧ a3 < M.length ∧ a2 < M.length * M.length ∧ a1 ≤ q ∧ a0 ≤ 2 ∧
      ((a5 = 0 ∧ a3 = 0 ∧ a2 = 0 ∧ a1 < q ∧
          ((a4 = 1 ∧ (a0 = 1 ∨ a0 = 0)) ∨ (a4 = 3 ∧ (a0 = 1 ∨ a0 = 0)) ∨
           (a4 = 9 ∧ (a0 = 0 ∨ a0 = 2)))) ∨
       (a5 = 1 ∧ a2 = a3 * a3 ∧ a1 = q ∧
          ((a4 = 2 ∧ a0 = 2) ∨ (a4 = 6 ∧ a0 = 1) ∨ (a4 = 18 ∧ a0 = 2)))) := by
    rw [threeDMToNMTSCore_xs] at ha
    simp only [List.mem_append, List.mem_flatMap, List.mem_range, List.mem_cons,
      List.mem_map, List.not_mem_nil, or_false] at ha
    rcases ha with (((⟨w, hw, rfl | ⟨_, _, rfl⟩⟩ | ⟨x, hx, rfl | ⟨_, _, rfl⟩⟩) |
        ⟨y, hy, rfl | ⟨_, _, rfl⟩⟩) | ⟨r1, hr1, rfl | rfl | rfl⟩)
    · exact ⟨0, 1, 0, 0, w, 1, rfl, by omega, by omega, hkpos, hkk, by omega, by omega,
        Or.inl ⟨rfl, rfl, rfl, hw, Or.inl ⟨rfl, Or.inl rfl⟩⟩⟩
    · exact ⟨0, 1, 0, 0, w, 0, rfl, by omega, by omega, hkpos, hkk, by omega, by omega,
        Or.inl ⟨rfl, rfl, rfl, hw, Or.inl ⟨rfl, Or.inr rfl⟩⟩⟩
    · exact ⟨0, 3, 0, 0, x, 1, rfl, by omega, by omega, hkpos, hkk, by omega, by omega,
        Or.inl ⟨rfl, rfl, rfl, hx, Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩)⟩⟩
    · exact ⟨0, 3, 0, 0, x, 0, rfl, by omega, by omega, hkpos, hkk, by omega, by omega,
        Or.inl ⟨rfl, rfl, rfl, hx, Or.inr (Or.inl ⟨rfl, Or.inr rfl⟩)⟩⟩
    · exact ⟨0, 9, 0, 0, y, 0, rfl, by omega, by omega, hkpos, hkk, by omega, by omega,
        Or.inl ⟨rfl, rfl, rfl, hy, Or.inr (Or.inr ⟨rfl, Or.inl rfl⟩)⟩⟩
    · exact ⟨0, 9, 0, 0, y, 2, rfl, by omega, by omega, hkpos, hkk, by omega, by omega,
        Or.inl ⟨rfl, rfl, rfl, hy, Or.inr (Or.inr ⟨rfl, Or.inr rfl⟩)⟩⟩
    · exact ⟨1, 2, r1, r1 * r1, q, 2, rfl, by omega, by omega, hr1, Nat.mul_lt_mul'' hr1 hr1,
        le_rfl, by omega, Or.inr ⟨rfl, rfl, rfl, Or.inl ⟨rfl, rfl⟩⟩⟩
    · exact ⟨1, 6, r1, r1 * r1, q, 1, rfl, by omega, by omega, hr1, Nat.mul_lt_mul'' hr1 hr1,
        le_rfl, by omega, Or.inr ⟨rfl, rfl, rfl, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩⟩
    · exact ⟨1, 18, r1, r1 * r1, q, 2, rfl, by omega, by omega, hr1, Nat.mul_lt_mul'' hr1 hr1,
        le_rfl, by omega, Or.inr ⟨rfl, rfl, rfl, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩⟩
  have hc_form : ∃ c5 c4 c3 c2 c1 c0,
      c = pack6 R c5 c4 c3 c2 c1 c0 ∧
      c5 ≤ 2 ∧ c4 ≤ 9 ∧ c3 < 2 * M.length ∧ c2 < 2 * (M.length * M.length) ∧ c1 ≤ q ∧ c0 ≤ 2 ∧
      ((c5 = 2 ∧ ∃ r2 < M.length, c3 = 2 * r2 ∧ c2 = 2 * r2 * r2 ∧ c0 = 2 ∧
          ((c4 = 1 ∧ c1 = q - (M.getD r2 default).1) ∨
           (c4 = 3 ∧ c1 = q - (M.getD r2 default).2.1) ∨
           (c4 = 9 ∧ c1 = q - (M.getD r2 default).2.2))) ∨
       (c5 = 1 ∧ c4 = 0 ∧ ∃ r2 < M.length, c3 = r2 ∧ c2 = r2 * r2 ∧ c1 = 0 ∧
          (c0 = 0 ∨ c0 = 1 ∨ c0 = 2))) := by
    rw [threeDMToNMTSCore_ys] at hc
    simp only [List.mem_append, List.mem_flatMap, List.mem_range, List.mem_cons,
      List.not_mem_nil, or_false] at hc
    rcases hc with ⟨r2, hr2, rfl | rfl | rfl⟩ | ⟨r2, hr2, rfl | rfl | rfl⟩
    · have h2 : r2 * r2 < M.length * M.length := Nat.mul_lt_mul'' hr2 hr2
      have heq2 : 2 * r2 * r2 = 2 * (r2 * r2) := by ring
      exact ⟨2, 1, 2 * r2, 2 * r2 * r2, q - (M.getD r2 default).1, 2, rfl,
        by omega, by omega, by omega, by omega, by omega, by omega,
        Or.inl ⟨rfl, r2, hr2, rfl, rfl, rfl, Or.inl ⟨rfl, rfl⟩⟩⟩
    · have h2 : r2 * r2 < M.length * M.length := Nat.mul_lt_mul'' hr2 hr2
      have heq2 : 2 * r2 * r2 = 2 * (r2 * r2) := by ring
      exact ⟨2, 3, 2 * r2, 2 * r2 * r2, q - (M.getD r2 default).2.1, 2, rfl,
        by omega, by omega, by omega, by omega, by omega, by omega,
        Or.inl ⟨rfl, r2, hr2, rfl, rfl, rfl, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩⟩
    · have h2 : r2 * r2 < M.length * M.length := Nat.mul_lt_mul'' hr2 hr2
      have heq2 : 2 * r2 * r2 = 2 * (r2 * r2) := by ring
      exact ⟨2, 9, 2 * r2, 2 * r2 * r2, q - (M.getD r2 default).2.2, 2, rfl,
        by omega, by omega, by omega, by omega, by omega, by omega,
        Or.inl ⟨rfl, r2, hr2, rfl, rfl, rfl, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩⟩
    · have h2 : r2 * r2 < M.length * M.length := Nat.mul_lt_mul'' hr2 hr2
      exact ⟨1, 0, r2, r2 * r2, 0, 0, rfl, by omega, by omega, by omega, by omega,
        by omega, by omega, Or.inr ⟨rfl, rfl, r2, hr2, rfl, rfl, rfl, Or.inl rfl⟩⟩
    · have h2 : r2 * r2 < M.length * M.length := Nat.mul_lt_mul'' hr2 hr2
      exact ⟨1, 0, r2, r2 * r2, 0, 1, rfl, by omega, by omega, by omega, by omega,
        by omega, by omega, Or.inr ⟨rfl, rfl, r2, hr2, rfl, rfl, rfl, Or.inr (Or.inl rfl)⟩⟩
    · have h2 : r2 * r2 < M.length * M.length := Nat.mul_lt_mul'' hr2 hr2
      exact ⟨1, 0, r2, r2 * r2, 0, 2, rfl, by omega, by omega, by omega, by omega,
        by omega, by omega, Or.inr ⟨rfl, rfl, r2, hr2, rfl, rfl, rfl, Or.inr (Or.inr rfl)⟩⟩
  obtain ⟨a5, a4, a3, a2, a1, a0, rfl, ha5, ha4, ha3, ha2, ha1, ha0, ha_cases⟩ := ha_form
  obtain ⟨c5, c4, c3, c2, c1, c0, rfl, hc5, hc4, hc3, hc2, hc1, hc0, hc_cases⟩ := hc_form
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hbtbb
  have hbt_le : bt ≤ 18 := by omega
  have hbb_lt : bb < 5 := by omega
  obtain ⟨e5, e4, e3, e2, e1, e0⟩ := pack6_add_eq
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) hsum
  clear ha hc hsum
  rcases ha_cases with ⟨rfl, rfl, rfl, ha1_lt, ha_typ⟩ | ⟨rfl, rfl, rfl, ha_abs⟩
  · rcases hc_cases with ⟨rfl, r2, hr2, rfl, rfl, rfl, hc_typ⟩ | ⟨rfl, _⟩
    · have hr2_eq : r2 = r := by omega
      subst r2
      rcases ha_typ with ⟨rfl, ha0c⟩ | ⟨rfl, ha0c⟩ | ⟨rfl, ha0c⟩
      · rcases hc_typ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · have ha1_eq : a1 = (M.getD r default).1 := by omega
          subst ha1_eq
          rcases ha0c with rfl | rfl
          · exact Or.inr (Or.inl ⟨by omega, by omega, Or.inl ⟨rfl, rfl⟩⟩)
          · exact Or.inl ⟨by omega, by omega, Or.inl ⟨rfl, rfl⟩⟩
        · exfalso; omega
        · exfalso; omega
      · rcases hc_typ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exfalso; omega
        · have ha1_eq : a1 = (M.getD r default).2.1 := by omega
          subst ha1_eq
          rcases ha0c with rfl | rfl
          · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, Or.inl ⟨rfl, rfl⟩⟩)))
          · exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega, Or.inl ⟨rfl, rfl⟩⟩))
        · exfalso; omega
      · rcases hc_typ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exfalso; omega
        · exfalso; omega
        · have ha1_eq : a1 = (M.getD r default).2.2 := by omega
          subst ha1_eq
          rcases ha0c with rfl | rfl
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega, Or.inl ⟨rfl, rfl⟩⟩))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, Or.inl ⟨rfl, rfl⟩⟩))))
    · exfalso; omega
  · rcases hc_cases with ⟨rfl, _⟩ | ⟨rfl, rfl, r2, hr2, rfl, rfl, rfl, hc0c⟩
    · exfalso; omega
    · have ha3_eq : a3 = r := by
        have hz : ((a3 : ℤ) - (c3 : ℤ)) ^ 2 = 0 := by
          have h1 : (a3 : ℤ) + (c3 : ℤ) = 2 * (r : ℤ) := by exact_mod_cast e3
          have h2 : (a3 : ℤ) * (a3 : ℤ) + (c3 : ℤ) * (c3 : ℤ) = 2 * (r : ℤ) * (r : ℤ) := by
            exact_mod_cast e2
          nlinarith
        have hEqZ : (a3 : ℤ) = (c3 : ℤ) := sub_eq_zero.mp (sq_eq_zero_iff.mp hz)
        have hEqN : a3 = c3 := by exact_mod_cast hEqZ
        omega
      have hc3_eq : c3 = r := by omega
      subst a3; subst c3
      rcases ha_abs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rcases hc0c with rfl | rfl | rfl
        · exact Or.inl ⟨by omega, by omega, Or.inr ⟨rfl, rfl⟩⟩
        · exact Or.inr (Or.inl ⟨by omega, by omega, Or.inr ⟨rfl, rfl⟩⟩)
        · exfalso; omega
      · rcases hc0c with rfl | rfl | rfl
        · exfalso; omega
        · exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega, Or.inr ⟨rfl, rfl⟩⟩))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, Or.inr ⟨rfl, rfl⟩⟩)))
      · rcases hc0c with rfl | rfl | rfl
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega, Or.inr ⟨rfl, rfl⟩⟩))))
        · exfalso; omega
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, Or.inr ⟨rfl, rfl⟩⟩))))

/-- Exact count `= 1` of each switch `s_l(r)` in `(threeDMToNMTSCore q M).ys`. -/
private theorem count_switch_eq_one {q : ℕ} {M : List (ℕ × (ℕ × ℕ))}
    {r b : ℕ} (hr : r < M.length) (hb : b ∈ ([0, 1, 2] : List ℕ)) :
    (threeDMToNMTSCore q M).ys.count (pack6 (nmtsRadix q M.length) 1 0 r (r * r) 0 b) = 1 := by
  let R := nmtsRadix q M.length
  have hR_def : R = 3 * M.length * M.length + 3 * M.length + 2 * q + 30 := rfl
  have h3kk : 3 * M.length * M.length = 3 * (M.length * M.length) := by ring
  have hb_le : b ≤ 2 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hb; omega
  have hrr : r * r < M.length * M.length := Nat.mul_lt_mul'' hr hr
  rw [threeDMToNMTSCore_ys]
  rw [List.count_append]
  have hconn0 : ((List.range M.length).flatMap fun r' =>
      let t := M.getD r' default
      [pack6 R 2 1 (2 * r') (2 * r' * r') (q - t.1) 2,
       pack6 R 2 3 (2 * r') (2 * r' * r') (q - t.2.1) 2,
       pack6 R 2 9 (2 * r') (2 * r' * r') (q - t.2.2) 2]).count
      (pack6 R 1 0 r (r * r) 0 b) = 0 := by
    rw [List.count_eq_zero]
    intro hm
    simp only [List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hm
    obtain ⟨r', hr', heq | heq | heq⟩ := hm <;>
    · have hrr' : r' * r' < M.length * M.length := Nat.mul_lt_mul'' hr' hr'
      have h2rr' : 2 * r' * r' = 2 * (r' * r') := by ring
      have hd := pack6_inj (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) heq.symm
      omega
  rw [hconn0, Nat.zero_add, count_flatMap_eq_sum, sum_ite_eq_single (a := r) List.nodup_range]
  · simp only [List.mem_range.mpr hr, ↓reduceIte]
    have hne : ∀ b1 b2 : ℕ, b1 ≤ 2 → b2 ≤ 2 → b1 ≠ b2 →
        pack6 R 1 0 r (r * r) 0 b1 ≠ pack6 R 1 0 r (r * r) 0 b2 := fun b1 b2 h1 h2 hne h => by
      have := pack6_inj (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) h
      omega
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    change ([pack6 R 1 0 r (r * r) 0 0, pack6 R 1 0 r (r * r) 0 1,
      pack6 R 1 0 r (r * r) 0 2]).count (pack6 R 1 0 r (r * r) 0 b) = 1
    rcases hb with rfl | rfl | rfl
    · simp only [List.count_cons, List.count_nil, beq_self_eq_true, ↓reduceIte,
        beq_eq_false_iff_ne.mpr (hne 1 0 (by omega) (by omega) (by omega)),
        beq_eq_false_iff_ne.mpr (hne 2 0 (by omega) (by omega) (by omega)),
        Bool.false_eq_true, Nat.zero_add]
    · simp only [List.count_cons, List.count_nil, beq_self_eq_true, ↓reduceIte,
        beq_eq_false_iff_ne.mpr (hne 0 1 (by omega) (by omega) (by omega)),
        beq_eq_false_iff_ne.mpr (hne 2 1 (by omega) (by omega) (by omega)),
        Bool.false_eq_true, Nat.zero_add, Nat.add_zero]
    · simp only [List.count_cons, List.count_nil, beq_self_eq_true, ↓reduceIte,
        beq_eq_false_iff_ne.mpr (hne 0 2 (by omega) (by omega) (by omega)),
        beq_eq_false_iff_ne.mpr (hne 1 2 (by omega) (by omega) (by omega)),
        Bool.false_eq_true, Nat.zero_add, Nat.add_zero]
  · intro r' hr' hne
    have hr'lt : r' < M.length := List.mem_range.mp hr'
    rw [List.count_eq_zero]
    intro hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    have hrr' : r' * r' < M.length * M.length := Nat.mul_lt_mul'' hr'lt hr'lt
    rcases hm with heq | heq | heq <;>
    · have hd := pack6_inj (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) heq.symm
      exact hne hd.2.2.1

/-- Exact count `= 1` of each absorber `a_j(r)` in `(threeDMToNMTSCore q M).xs`. -/
private theorem count_absorber_eq_one {q : ℕ} {M : List (ℕ × (ℕ × ℕ))}
    {r ty bi : ℕ} (hr : r < M.length)
    (htb : (ty = 2 ∧ bi = 2) ∨ (ty = 6 ∧ bi = 1) ∨ (ty = 18 ∧ bi = 2)) :
    (threeDMToNMTSCore q M).xs.count (pack6 (nmtsRadix q M.length) 1 ty r (r * r) q bi) = 1 := by
  let R := nmtsRadix q M.length
  have hR_def : R = 3 * M.length * M.length + 3 * M.length + 2 * q + 30 := rfl
  have h3kk : 3 * M.length * M.length = 3 * (M.length * M.length) := by ring
  have hty_le : ty ≤ 18 := by omega
  have hbi_le : bi ≤ 2 := by omega
  have hrr : r * r < M.length * M.length := Nat.mul_lt_mul'' hr hr
  rw [threeDMToNMTSCore_xs]
  rw [List.count_append, List.count_append, List.count_append]
  have hpool0 : ∀ (pt pb1 pb2 : ℕ) (cf : ℕ → ℕ), pt ≤ 9 → pb1 ≤ 2 → pb2 ≤ 2 →
      ((List.range q).flatMap fun u =>
        pack6 R 0 pt 0 0 u pb1 :: (List.range (cf u - 1)).map fun _ =>
          pack6 R 0 pt 0 0 u pb2).count (pack6 R 1 ty r (r * r) q bi) = 0 := by
    intro pt pb1 pb2 cf hpt hpb1 hpb2
    rw [List.count_eq_zero]
    intro hm
    simp only [List.mem_flatMap, List.mem_range, List.mem_cons, List.mem_map] at hm
    obtain ⟨u, hu, heq | ⟨_, _, heq⟩⟩ := hm <;>
    · have := pack6_inj (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) heq.symm; omega
  rw [hpool0 1 1 0 (countW M) (by omega) (by omega) (by omega),
    hpool0 3 1 0 (countX M) (by omega) (by omega) (by omega),
    hpool0 9 0 2 (countY M) (by omega) (by omega) (by omega)]
  simp only [Nat.zero_add]
  rw [count_flatMap_eq_sum, sum_ite_eq_single (a := r) List.nodup_range]
  · simp only [List.mem_range.mpr hr, ↓reduceIte]
    have hne : ∀ t1 b1 t2 b2 : ℕ, t1 ≤ 18 → t2 ≤ 18 → b1 ≤ 2 → b2 ≤ 2 → t1 ≠ t2 →
        pack6 R 1 t1 r (r * r) q b1 ≠ pack6 R 1 t2 r (r * r) q b2 :=
      fun t1 b1 t2 b2 ht1 ht2 hb1 hb2 hne h => by
        have := pack6_inj (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega) (by omega) h
        omega
    change ([pack6 R 1 2 r (r * r) q 2, pack6 R 1 6 r (r * r) q 1,
      pack6 R 1 18 r (r * r) q 2]).count (pack6 R 1 ty r (r * r) q bi) = 1
    rcases htb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have h1 := hne 6 1 2 2 (by omega) (by omega) (by omega) (by omega) (by omega)
      have h2 := hne 18 2 2 2 (by omega) (by omega) (by omega) (by omega) (by omega)
      simp only [List.count_cons, List.count_nil, beq_self_eq_true, ↓reduceIte,
        beq_eq_false_iff_ne.mpr h1, beq_eq_false_iff_ne.mpr h2, Bool.false_eq_true, Nat.zero_add]
    · have h1 := hne 2 2 6 1 (by omega) (by omega) (by omega) (by omega) (by omega)
      have h2 := hne 18 2 6 1 (by omega) (by omega) (by omega) (by omega) (by omega)
      simp only [List.count_cons, List.count_nil, beq_self_eq_true, ↓reduceIte,
        beq_eq_false_iff_ne.mpr h1, beq_eq_false_iff_ne.mpr h2, Bool.false_eq_true, Nat.zero_add,
        Nat.add_zero]
    · have h1 := hne 2 2 18 2 (by omega) (by omega) (by omega) (by omega) (by omega)
      have h2 := hne 6 1 18 2 (by omega) (by omega) (by omega) (by omega) (by omega)
      simp only [List.count_cons, List.count_nil, beq_self_eq_true, ↓reduceIte,
        beq_eq_false_iff_ne.mpr h1, beq_eq_false_iff_ne.mpr h2, Bool.false_eq_true, Nat.zero_add,
        Nat.add_zero]
  · intro r' hr' hne
    have hr'lt : r' < M.length := List.mem_range.mp hr'
    rw [List.count_eq_zero]
    intro hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    have hrr' : r' * r' < M.length * M.length := Nat.mul_lt_mul'' hr'lt hr'lt
    rcases hm with heq | heq | heq <;>
    · have hd := pack6_inj (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) heq.symm
      exact hne hd.2.2.1

/-- Exact count `= 1` of each REAL pool element in `(threeDMToNMTSCore q M).xs`. -/
private theorem count_real_pool_eq_one {q : ℕ} {M : List (ℕ × (ℕ × ℕ))}
    {ty bi u : ℕ} (hu : u < q)
    (hspec : (ty = 1 ∧ bi = 1) ∨ (ty = 3 ∧ bi = 1) ∨ (ty = 9 ∧ bi = 0)) :
    (threeDMToNMTSCore q M).xs.count (pack6 (nmtsRadix q M.length) 0 ty 0 0 u bi) = 1 := by
  let R := nmtsRadix q M.length
  have hR_def : R = 3 * M.length * M.length + 3 * M.length + 2 * q + 30 := rfl
  have h3kk : 3 * M.length * M.length = 3 * (M.length * M.length) := by ring
  have hty_le : ty ≤ 9 := by omega
  have hbi_le : bi ≤ 1 := by omega
  rw [threeDMToNMTSCore_xs]
  rw [List.count_append, List.count_append, List.count_append]
  have h0_abs : ((List.range M.length).flatMap fun r =>
      [pack6 R 1 2 r (r * r) q 2, pack6 R 1 6 r (r * r) q 1,
       pack6 R 1 18 r (r * r) q 2]).count (pack6 R 0 ty 0 0 u bi) = 0 := by
    rw [List.count_eq_zero]
    intro hm
    simp only [List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hm
    obtain ⟨r', hr', heq | heq | heq⟩ := hm <;>
    · have hrr' : r' * r' < M.length * M.length := Nat.mul_lt_mul'' hr' hr'
      have := pack6_inj (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) heq.symm; omega
  have h0_pool : ∀ (pt pb1 pb2 : ℕ) (cf : ℕ → ℕ), pt ≠ ty → pt ≤ 9 → pb1 ≤ 2 → pb2 ≤ 2 →
      ((List.range q).flatMap fun v =>
        pack6 R 0 pt 0 0 v pb1 :: (List.range (cf v - 1)).map fun _ =>
          pack6 R 0 pt 0 0 v pb2).count (pack6 R 0 ty 0 0 u bi) = 0 := by
    intro pt pb1 pb2 cf hne hpt hpb1 hpb2
    rw [List.count_eq_zero]
    intro hm
    simp only [List.mem_flatMap, List.mem_range, List.mem_cons, List.mem_map] at hm
    obtain ⟨v, hv, heq | ⟨_, _, heq⟩⟩ := hm <;>
    · have := pack6_inj (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) heq.symm; omega
  have h1_pool : ∀ (pb2 : ℕ) (cf : ℕ → ℕ), pb2 ≠ bi → pb2 ≤ 2 →
      ((List.range q).flatMap fun v =>
        pack6 R 0 ty 0 0 v bi :: (List.range (cf v - 1)).map fun _ =>
          pack6 R 0 ty 0 0 v pb2).count (pack6 R 0 ty 0 0 u bi) = 1 := by
    intro pb2 cf hne hpb2
    rw [count_flatMap_eq_sum, sum_ite_eq_single (a := u) List.nodup_range]
    · simp only [List.mem_range.mpr hu, ↓reduceIte, List.count_cons_self]
      have h0 : ((List.range (cf u - 1)).map fun _ =>
          pack6 R 0 ty 0 0 u pb2).count (pack6 R 0 ty 0 0 u bi) = 0 := by
        rw [List.count_eq_zero]
        intro hm
        obtain ⟨_, _, heq⟩ := List.mem_map.mp hm
        have := pack6_inj (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega) (by omega) heq; omega
      omega
    · intro v hv hnev
      have hvlt : v < q := List.mem_range.mp hv
      rw [List.count_eq_zero]
      intro hm
      rcases List.mem_cons.mp hm with heq | hmap
      · have := pack6_inj (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega) (by omega) heq.symm
        exact hnev this.2.2.2.2.1
      · obtain ⟨_, _, heq⟩ := List.mem_map.mp hmap
        have := pack6_inj (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega) (by omega) heq; omega
  rcases hspec with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [h0_abs, h1_pool 0 (countW M) (by omega) (by omega),
      h0_pool 3 1 0 (countX M) (by omega) (by omega) (by omega) (by omega),
      h0_pool 9 0 2 (countY M) (by omega) (by omega) (by omega) (by omega)]
  · rw [h0_abs, h0_pool 1 1 0 (countW M) (by omega) (by omega) (by omega) (by omega),
      h1_pool 0 (countX M) (by omega) (by omega),
      h0_pool 9 0 2 (countY M) (by omega) (by omega) (by omega) (by omega)]
  · rw [h0_abs, h0_pool 1 1 0 (countW M) (by omega) (by omega) (by omega) (by omega),
      h0_pool 3 1 0 (countX M) (by omega) (by omega) (by omega) (by omega),
      h1_pool 2 (countY M) (by omega) (by omega)]

/-- Converse soundness: an `NMTS` solution for `threeDMToNMTSCore q M` yields a `3DM` matching
on `(q, M)`. -/
private theorem threeDMToNMTSCore_converse {q : ℕ} {M : List (ℕ × (ℕ × ℕ))}
    (hlt : ∀ t ∈ M, t.1 < q ∧ t.2.1 < q ∧ t.2.2 < q)
    (hcov : allCoordsCovered q M = true)
    (hmem : threeDMToNMTSCore q M ∈ NMTS) :
    ∃ S : List (ℕ × (ℕ × ℕ)),
      (∀ t ∈ S, t ∈ M) ∧
      (S.map Prod.fst).Perm (List.range q) ∧
      (S.map fun t => t.2.1).Perm (List.range q) ∧
      (S.map fun t => t.2.2).Perm (List.range q) := by
  obtain ⟨_, _, _, _, _, xs', ys', hpmx, hpmy, hzip⟩ := hmem
  let R := nmtsRadix q M.length
  have hR_def : R = 3 * M.length * M.length + 3 * M.length + 2 * q + 30 := rfl
  have h3kk : 3 * M.length * M.length = 3 * (M.length * M.length) := by ring
  obtain ⟨hlA, hlC, hlB, _, _, _⟩ := threeDMToNMTSCore_lengths_pos hlt hcov
  have hlx' : xs'.length = 6 * M.length := hpmx.length_eq.trans hlA
  have hly' : ys'.length = 6 * M.length := hpmy.length_eq.trans hlC
  have htarget_at : ∀ (r : ℕ) (hr : r < M.length) (j : ℕ) (hj : j < 6),
      xs'.getD (6 * r + j) 0 + ys'.getD (6 * r + j) 0 =
        ([pack6 R 2 2 (2 * r) (2 * r * r) q 2,
          pack6 R 2 2 (2 * r) (2 * r * r) q 3,
          pack6 R 2 6 (2 * r) (2 * r * r) q 2,
          pack6 R 2 6 (2 * r) (2 * r * r) q 3,
          pack6 R 2 18 (2 * r) (2 * r * r) q 4,
          pack6 R 2 18 (2 * r) (2 * r * r) q 2]).getD j 0 := by
    intro r hr j hj
    have hidx : 6 * r + j < 6 * M.length := by omega
    have hget := congrArg (fun l : List ℕ => l.getD (6 * r + j) 0) hzip
    have hlhs : (List.zipWith (· + ·) xs' ys').getD (6 * r + j) 0 =
        xs'.getD (6 * r + j) 0 + ys'.getD (6 * r + j) 0 := by
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by simp [hlx', hly', hidx]),
        List.getElem?_eq_getElem (by omega : 6 * r + j < xs'.length),
        List.getElem?_eq_getElem (by omega : 6 * r + j < ys'.length),
        List.getElem_zipWith]
      rfl
    rw [hlhs] at hget
    rw [hget]
    rw [threeDMToNMTSCore_targets]
    have hfm := getD_flatMap_const_len (List.range M.length) (fun r =>
        [pack6 R 2 2 (2 * r) (2 * r * r) q 2,
         pack6 R 2 2 (2 * r) (2 * r * r) q 3,
         pack6 R 2 6 (2 * r) (2 * r * r) q 2,
         pack6 R 2 6 (2 * r) (2 * r * r) q 3,
         pack6 R 2 18 (2 * r) (2 * r * r) q 4,
         pack6 R 2 18 (2 * r) (2 * r * r) q 2]) 6 0 (fun _ _ => rfl)
      (by simpa using hr) hj
    simpa only [List.getElem_range] using hfm
  have hpos : ∀ (r : ℕ) (hr : r < M.length),
      let a := fun j => xs'.getD (6 * r + j) 0
      let c := fun j => ys'.getD (6 * r + j) 0
      ((a 0 = pack6 R 0 1 0 0 (M.getD r default).1 0 ∧
          c 0 = pack6 R 2 1 (2 * r) (2 * r * r) (q - (M.getD r default).1) 2) ∨
        (a 0 = pack6 R 1 2 r (r * r) q 2 ∧ c 0 = pack6 R 1 0 r (r * r) 0 0)) ∧
      ((a 1 = pack6 R 0 1 0 0 (M.getD r default).1 1 ∧
          c 1 = pack6 R 2 1 (2 * r) (2 * r * r) (q - (M.getD r default).1) 2) ∨
        (a 1 = pack6 R 1 2 r (r * r) q 2 ∧ c 1 = pack6 R 1 0 r (r * r) 0 1)) ∧
      ((a 2 = pack6 R 0 3 0 0 (M.getD r default).2.1 0 ∧
          c 2 = pack6 R 2 3 (2 * r) (2 * r * r) (q - (M.getD r default).2.1) 2) ∨
        (a 2 = pack6 R 1 6 r (r * r) q 1 ∧ c 2 = pack6 R 1 0 r (r * r) 0 1)) ∧
      ((a 3 = pack6 R 0 3 0 0 (M.getD r default).2.1 1 ∧
          c 3 = pack6 R 2 3 (2 * r) (2 * r * r) (q - (M.getD r default).2.1) 2) ∨
        (a 3 = pack6 R 1 6 r (r * r) q 1 ∧ c 3 = pack6 R 1 0 r (r * r) 0 2)) ∧
      ((a 4 = pack6 R 0 9 0 0 (M.getD r default).2.2 2 ∧
          c 4 = pack6 R 2 9 (2 * r) (2 * r * r) (q - (M.getD r default).2.2) 2) ∨
        (a 4 = pack6 R 1 18 r (r * r) q 2 ∧ c 4 = pack6 R 1 0 r (r * r) 0 2)) ∧
      ((a 5 = pack6 R 0 9 0 0 (M.getD r default).2.2 0 ∧
          c 5 = pack6 R 2 9 (2 * r) (2 * r * r) (q - (M.getD r default).2.2) 2) ∨
        (a 5 = pack6 R 1 18 r (r * r) q 2 ∧ c 5 = pack6 R 1 0 r (r * r) 0 0)) := by
    intro r hr
    have hmem_a : ∀ j < 6, xs'.getD (6 * r + j) 0 ∈ (threeDMToNMTSCore q M).xs := fun j hj => by
      have hidx : 6 * r + j < xs'.length := by omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]
      exact hpmx.mem_iff.mp (List.getElem_mem hidx)
    have hmem_c : ∀ j < 6, ys'.getD (6 * r + j) 0 ∈ (threeDMToNMTSCore q M).ys := fun j hj => by
      have hidx : 6 * r + j < ys'.length := by omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]
      exact hpmy.mem_iff.mp (List.getElem_mem hidx)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · have h := classify_nmts_pair hlt hr (by simp)
        (hmem_a 0 (by omega)) (hmem_c 0 (by omega)) (htarget_at r hr 0 (by omega))
      rcases h with ⟨_, _, h⟩ | ⟨_, h, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ <;> omega
    · have h := classify_nmts_pair hlt hr (by simp)
        (hmem_a 1 (by omega)) (hmem_c 1 (by omega)) (htarget_at r hr 1 (by omega))
      rcases h with ⟨_, h, _⟩ | ⟨_, _, h⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ <;> omega
    · have h := classify_nmts_pair hlt hr (by simp)
        (hmem_a 2 (by omega)) (hmem_c 2 (by omega)) (htarget_at r hr 2 (by omega))
      rcases h with ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨_, _, h⟩ | ⟨_, h, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ <;> omega
    · have h := classify_nmts_pair hlt hr (by simp)
        (hmem_a 3 (by omega)) (hmem_c 3 (by omega)) (htarget_at r hr 3 (by omega))
      rcases h with ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨_, h, _⟩ | ⟨_, _, h⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ <;> omega
    · have h := classify_nmts_pair hlt hr (by simp)
        (hmem_a 4 (by omega)) (hmem_c 4 (by omega)) (htarget_at r hr 4 (by omega))
      rcases h with ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨_, _, h⟩ | ⟨_, h, _⟩ <;> omega
    · have h := classify_nmts_pair hlt hr (by simp)
        (hmem_a 5 (by omega)) (hmem_c 5 (by omega)) (htarget_at r hr 5 (by omega))
      rcases h with ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨_, h, _⟩ | ⟨_, _, h⟩ <;> omega
  have hcount_idx : ∀ (l : List ℕ) (v : ℕ),
      l.count v = ((List.range l.length).filter fun i => l.getD i 0 == v).length := by
    intro l v
    rw [List.count_eq_countP, List.countP_eq_length_filter]
    have hmap : (List.range l.length).map (fun i => l.getD i 0) = l := by
      apply List.ext_getElem
      · simp
      · intro i hi _
        have hi' : i < l.length := by simpa using hi
        simp only [List.getElem_map, List.getElem_range]
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi']; rfl
    conv_lhs => rw [← hmap, List.filter_map, List.length_map]
    rfl
  have hcount_one_ne : ∀ (l : List ℕ) (v i₁ i₂ : ℕ), l.count v = 1 →
      i₁ < l.length → i₂ < l.length → i₁ ≠ i₂ →
      l.getD i₁ 0 = v → l.getD i₂ 0 ≠ v := by
    intro l v i₁ i₂ hcnt hi1 hi2 hne he1 he2
    rw [hcount_idx] at hcnt
    set fl := (List.range l.length).filter fun i => l.getD i 0 == v
    have h1 : i₁ ∈ fl := List.mem_filter.mpr ⟨List.mem_range.mpr hi1, beq_iff_eq.mpr he1⟩
    have h2 : i₂ ∈ fl := List.mem_filter.mpr ⟨List.mem_range.mpr hi2, beq_iff_eq.mpr he2⟩
    obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp hcnt
    rw [hx, List.mem_singleton] at h1 h2
    exact hne (h1.trans h2.symm)
  let sel : ℕ → Bool := fun r => decide (xs'.getD (6 * r + 0) 0 = pack6 R 1 2 r (r * r) q 2)
  have hsync : ∀ (r : ℕ) (hr : r < M.length),
      (sel r = true →
        xs'.getD (6 * r + 0) 0 = pack6 R 1 2 r (r * r) q 2 ∧
        xs'.getD (6 * r + 1) 0 = pack6 R 0 1 0 0 (M.getD r default).1 1 ∧
        xs'.getD (6 * r + 2) 0 = pack6 R 1 6 r (r * r) q 1 ∧
        xs'.getD (6 * r + 3) 0 = pack6 R 0 3 0 0 (M.getD r default).2.1 1 ∧
        xs'.getD (6 * r + 4) 0 = pack6 R 1 18 r (r * r) q 2 ∧
        xs'.getD (6 * r + 5) 0 = pack6 R 0 9 0 0 (M.getD r default).2.2 0) ∧
      (sel r = false →
        xs'.getD (6 * r + 0) 0 = pack6 R 0 1 0 0 (M.getD r default).1 0 ∧
        xs'.getD (6 * r + 1) 0 = pack6 R 1 2 r (r * r) q 2 ∧
        xs'.getD (6 * r + 2) 0 = pack6 R 0 3 0 0 (M.getD r default).2.1 0 ∧
        xs'.getD (6 * r + 3) 0 = pack6 R 1 6 r (r * r) q 1 ∧
        xs'.getD (6 * r + 4) 0 = pack6 R 0 9 0 0 (M.getD r default).2.2 2 ∧
        xs'.getD (6 * r + 5) 0 = pack6 R 1 18 r (r * r) q 2) := by
    intro r hr
    obtain ⟨h0, h1, h2, h3, h4, h5⟩ := hpos r hr
    dsimp only at h0 h1 h2 h3 h4 h5
    have hrr : r * r < M.length * M.length := Nat.mul_lt_mul'' hr hr
    have ha_loc : ∀ (ty bi j1 j2 : ℕ),
        (ty = 2 ∧ bi = 2 ∧ j1 = 0 ∧ j2 = 1) ∨
        (ty = 6 ∧ bi = 1 ∧ j1 = 2 ∧ j2 = 3) ∨
        (ty = 18 ∧ bi = 2 ∧ j1 = 4 ∧ j2 = 5) →
        xs'.getD (6 * r + j1) 0 = pack6 R 1 ty r (r * r) q bi ∨
        xs'.getD (6 * r + j2) 0 = pack6 R 1 ty r (r * r) q bi := by
      intro ty bi j1 j2 hspec
      have hcnt1 : xs'.count (pack6 R 1 ty r (r * r) q bi) = 1 := by
        rw [hpmx.count_eq]
        exact count_absorber_eq_one hr (by rcases hspec with ⟨rfl, rfl, _, _⟩ |
          ⟨rfl, rfl, _, _⟩ | ⟨rfl, rfl, _, _⟩ <;> omega)
      rw [hcount_idx] at hcnt1
      have hne_nil : ((List.range xs'.length).filter fun i =>
          xs'.getD i 0 == pack6 R 1 ty r (r * r) q bi) ≠ [] := by
        intro hnil; rw [hnil] at hcnt1; simp at hcnt1
      obtain ⟨idx, hidx_mem⟩ := List.exists_mem_of_ne_nil _ hne_nil
      have hidx_lt : idx < 6 * M.length := by
        have := List.mem_range.mp (List.mem_filter.mp hidx_mem).1; omega
      have hidx_eq : xs'.getD idx 0 = pack6 R 1 ty r (r * r) q bi :=
        beq_iff_eq.mp (List.mem_filter.mp hidx_mem).2
      obtain ⟨r', j', hr', hj', hidx_rw⟩ :
          ∃ r' j', r' < M.length ∧ j' < 6 ∧ idx = 6 * r' + j' :=
        ⟨idx / 6, idx % 6, by omega, Nat.mod_lt _ (by omega), by omega⟩
      rw [hidx_rw] at hidx_eq
      have hrr' : r' * r' < M.length * M.length := Nat.mul_lt_mul'' hr' hr'
      have hpos' := hpos r' hr'
      dsimp only at hpos'
      clear h0 h1 h2 h3 h4 h5 hpos htarget_at
      have hMlt' : (M.getD r' default).1 < q ∧ (M.getD r' default).2.1 < q ∧
          (M.getD r' default).2.2 < q := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr']
        exact hlt M[r'] (List.getElem_mem hr')
      have hty_le : ty ≤ 18 := by
        rcases hspec with ⟨rfl, _, _, _⟩ | ⟨rfl, _, _, _⟩ | ⟨rfl, _, _, _⟩ <;> omega
      have hbi_le : bi ≤ 2 := by
        rcases hspec with ⟨_, rfl, _, _⟩ | ⟨_, rfl, _, _⟩ | ⟨_, rfl, _, _⟩ <;> omega
      have h0R : 0 < R := by omega
      have h2R : 2 < R := by omega
      have h18R : 18 < R := by omega
      have hqR : q < R := by omega
      have hrR : r < R := by omega
      have hrrR : r * r < R := by omega
      have hr'R : r' < R := by omega
      have hrr'R : r' * r' < R := by omega
      have htyR : ty < R := by omega
      have hbiR : bi < R := by omega
      have hne_pool : ∀ pt pb pe, pt < R → pb < R → pe < R →
          pack6 R 0 pt 0 0 pe pb ≠ pack6 R 1 ty r (r * r) q bi := fun pt pb pe hpt hpb hpe heq => by
        have := pack6_inj hpb hpe h0R h0R hpt hbiR hqR hrrR hrR htyR heq
        omega
      have heq_abs : ∀ aty abi, aty < R → abi < R →
          pack6 R 1 aty r' (r' * r') q abi = pack6 R 1 ty r (r * r) q bi →
          aty = ty ∧ r' = r := fun aty abi haty habi heq => by
        have hd := pack6_inj habi hqR hrr'R hr'R haty hbiR hqR hrrR hrR htyR heq
        exact ⟨hd.2.1, hd.2.2.1⟩
      have hj_cases : j' = 0 ∨ j' = 1 ∨ j' = 2 ∨ j' = 3 ∨ j' = 4 ∨ j' = 5 := by omega
      rcases hj_cases with rfl | rfl | rfl | rfl | rfl | rfl
      · rcases hpos'.1 with ⟨ha0, _⟩ | ⟨ha0, _⟩
        · rw [ha0] at hidx_eq
          exact absurd hidx_eq (hne_pool _ _ _ (by omega) (by omega) (by omega))
        · rw [ha0] at hidx_eq
          obtain ⟨htyeq, hreq⟩ := heq_abs 2 2 (by omega) (by omega) hidx_eq
          rcases hspec with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
          · left; rw [← hreq]; exact ha0
          · exfalso; omega
          · exfalso; omega
      · rcases hpos'.2.1 with ⟨ha1, _⟩ | ⟨ha1, _⟩
        · rw [ha1] at hidx_eq
          exact absurd hidx_eq (hne_pool _ _ _ (by omega) (by omega) (by omega))
        · rw [ha1] at hidx_eq
          obtain ⟨htyeq, hreq⟩ := heq_abs 2 2 (by omega) (by omega) hidx_eq
          rcases hspec with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
          · right; rw [← hreq]; exact ha1
          · exfalso; omega
          · exfalso; omega
      · rcases hpos'.2.2.1 with ⟨ha2, _⟩ | ⟨ha2, _⟩
        · rw [ha2] at hidx_eq
          exact absurd hidx_eq (hne_pool _ _ _ (by omega) (by omega) (by omega))
        · rw [ha2] at hidx_eq
          obtain ⟨htyeq, hreq⟩ := heq_abs 6 1 (by omega) (by omega) hidx_eq
          rcases hspec with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
          · exfalso; omega
          · left; rw [← hreq]; exact ha2
          · exfalso; omega
      · rcases hpos'.2.2.2.1 with ⟨ha3, _⟩ | ⟨ha3, _⟩
        · rw [ha3] at hidx_eq
          exact absurd hidx_eq (hne_pool _ _ _ (by omega) (by omega) (by omega))
        · rw [ha3] at hidx_eq
          obtain ⟨htyeq, hreq⟩ := heq_abs 6 1 (by omega) (by omega) hidx_eq
          rcases hspec with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
          · exfalso; omega
          · right; rw [← hreq]; exact ha3
          · exfalso; omega
      · rcases hpos'.2.2.2.2.1 with ⟨ha4, _⟩ | ⟨ha4, _⟩
        · rw [ha4] at hidx_eq
          exact absurd hidx_eq (hne_pool _ _ _ (by omega) (by omega) (by omega))
        · rw [ha4] at hidx_eq
          obtain ⟨htyeq, hreq⟩ := heq_abs 18 2 (by omega) (by omega) hidx_eq
          rcases hspec with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
          · exfalso; omega
          · exfalso; omega
          · left; rw [← hreq]; exact ha4
      · rcases hpos'.2.2.2.2.2 with ⟨ha5, _⟩ | ⟨ha5, _⟩
        · rw [ha5] at hidx_eq
          exact absurd hidx_eq (hne_pool _ _ _ (by omega) (by omega) (by omega))
        · rw [ha5] at hidx_eq
          obtain ⟨htyeq, hreq⟩ := heq_abs 18 2 (by omega) (by omega) hidx_eq
          rcases hspec with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
          · exfalso; omega
          · exfalso; omega
          · right; rw [← hreq]; exact ha5
    have hMlt_r : (M.getD r default).1 < q ∧ (M.getD r default).2.1 < q ∧
        (M.getD r default).2.2 < q := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr]
      exact hlt M[r] (List.getElem_mem hr)
    constructor
    · intro hsel
      have ha0 : xs'.getD (6 * r + 0) 0 = pack6 R 1 2 r (r * r) q 2 := decide_eq_true_eq.mp hsel
      have hc0 : ys'.getD (6 * r + 0) 0 = pack6 R 1 0 r (r * r) 0 0 := by
        rcases h0 with ⟨h0a, _⟩ | ⟨_, h0c⟩
        · rw [ha0] at h0a
          have := pack6_inj (by omega) (by omega) (by omega) (by omega) (by omega)
            (by omega) (by omega) (by omega) (by omega) (by omega) h0a; omega
        · exact h0c
      have ha1_ne : xs'.getD (6 * r + 1) 0 ≠ pack6 R 1 2 r (r * r) q 2 :=
        hcount_one_ne xs' _ (6 * r + 0) (6 * r + 1)
          (by rw [hpmx.count_eq]; exact count_absorber_eq_one hr (Or.inl ⟨rfl, rfl⟩))
          (by omega) (by omega) (by omega) ha0
      have ha1 : xs'.getD (6 * r + 1) 0 = pack6 R 0 1 0 0 (M.getD r default).1 1 :=
        h1.elim And.left (fun h => absurd h.1 ha1_ne)
      have hc5_ne : ys'.getD (6 * r + 5) 0 ≠ pack6 R 1 0 r (r * r) 0 0 :=
        hcount_one_ne ys' _ (6 * r + 0) (6 * r + 5)
          (by rw [hpmy.count_eq]; exact count_switch_eq_one hr (by simp))
          (by omega) (by omega) (by omega) hc0
      have ha5 : xs'.getD (6 * r + 5) 0 = pack6 R 0 9 0 0 (M.getD r default).2.2 0 :=
        h5.elim And.left (fun h => absurd h.2 hc5_ne)
      have ha4 : xs'.getD (6 * r + 4) 0 = pack6 R 1 18 r (r * r) q 2 := by
        rcases ha_loc 18 2 4 5 (Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl⟩)) with h | h
        · exact h
        · rw [ha5] at h
          have := pack6_inj (by omega) (by omega) (by omega) (by omega) (by omega)
            (by omega) (by omega) (by omega) (by omega) (by omega) h; omega
      have hc4 : ys'.getD (6 * r + 4) 0 = pack6 R 1 0 r (r * r) 0 2 := by
        rcases h4 with ⟨h4a, _⟩ | ⟨_, h4c⟩
        · rw [ha4] at h4a
          have := pack6_inj (by omega) (by omega) (by omega) (by omega) (by omega)
            (by omega) (by omega) (by omega) (by omega) (by omega) h4a; omega
        · exact h4c
      have hc3_ne : ys'.getD (6 * r + 3) 0 ≠ pack6 R 1 0 r (r * r) 0 2 :=
        hcount_one_ne ys' _ (6 * r + 4) (6 * r + 3)
          (by rw [hpmy.count_eq]; exact count_switch_eq_one hr (by simp))
          (by omega) (by omega) (by omega) hc4
      have ha3 : xs'.getD (6 * r + 3) 0 = pack6 R 0 3 0 0 (M.getD r default).2.1 1 :=
        h3.elim And.left (fun h => absurd h.2 hc3_ne)
      have ha2 : xs'.getD (6 * r + 2) 0 = pack6 R 1 6 r (r * r) q 1 := by
        rcases ha_loc 6 1 2 3 (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)) with h | h
        · exact h
        · rw [ha3] at h
          have := pack6_inj (by omega) (by omega) (by omega) (by omega) (by omega)
            (by omega) (by omega) (by omega) (by omega) (by omega) h; omega
      exact ⟨ha0, ha1, ha2, ha3, ha4, ha5⟩
    · intro hnsel
      have ha0_ne : xs'.getD (6 * r + 0) 0 ≠ pack6 R 1 2 r (r * r) q 2 :=
        decide_eq_false_iff_not.mp hnsel
      have ha0 : xs'.getD (6 * r + 0) 0 = pack6 R 0 1 0 0 (M.getD r default).1 0 :=
        h0.elim And.left (fun h => absurd h.1 ha0_ne)
      have ha1 : xs'.getD (6 * r + 1) 0 = pack6 R 1 2 r (r * r) q 2 :=
        (ha_loc 2 2 0 1 (Or.inl ⟨rfl, rfl, rfl, rfl⟩)).resolve_left ha0_ne
      have hc1 : ys'.getD (6 * r + 1) 0 = pack6 R 1 0 r (r * r) 0 1 := by
        rcases h1 with ⟨h1a, _⟩ | ⟨_, h1c⟩
        · rw [ha1] at h1a
          have := pack6_inj (by omega) (by omega) (by omega) (by omega) (by omega)
            (by omega) (by omega) (by omega) (by omega) (by omega) h1a; omega
        · exact h1c
      have hc2_ne : ys'.getD (6 * r + 2) 0 ≠ pack6 R 1 0 r (r * r) 0 1 :=
        hcount_one_ne ys' _ (6 * r + 1) (6 * r + 2)
          (by rw [hpmy.count_eq]; exact count_switch_eq_one hr (by simp))
          (by omega) (by omega) (by omega) hc1
      have ha2 : xs'.getD (6 * r + 2) 0 = pack6 R 0 3 0 0 (M.getD r default).2.1 0 :=
        h2.elim And.left (fun h => absurd h.2 hc2_ne)
      have ha3 : xs'.getD (6 * r + 3) 0 = pack6 R 1 6 r (r * r) q 1 := by
        rcases ha_loc 6 1 2 3 (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)) with h | h
        · rw [ha2] at h
          have := pack6_inj (by omega) (by omega) (by omega) (by omega) (by omega)
            (by omega) (by omega) (by omega) (by omega) (by omega) h; omega
        · exact h
      have hc3 : ys'.getD (6 * r + 3) 0 = pack6 R 1 0 r (r * r) 0 2 := by
        rcases h3 with ⟨h3a, _⟩ | ⟨_, h3c⟩
        · rw [ha3] at h3a
          have := pack6_inj (by omega) (by omega) (by omega) (by omega) (by omega)
            (by omega) (by omega) (by omega) (by omega) (by omega) h3a; omega
        · exact h3c
      have hc4_ne : ys'.getD (6 * r + 4) 0 ≠ pack6 R 1 0 r (r * r) 0 2 :=
        hcount_one_ne ys' _ (6 * r + 3) (6 * r + 4)
          (by rw [hpmy.count_eq]; exact count_switch_eq_one hr (by simp))
          (by omega) (by omega) (by omega) hc3
      have ha4 : xs'.getD (6 * r + 4) 0 = pack6 R 0 9 0 0 (M.getD r default).2.2 2 :=
        h4.elim And.left (fun h => absurd h.2 hc4_ne)
      have ha5 : xs'.getD (6 * r + 5) 0 = pack6 R 1 18 r (r * r) q 2 := by
        rcases ha_loc 18 2 4 5 (Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl⟩)) with h | h
        · rw [ha4] at h
          have := pack6_inj (by omega) (by omega) (by omega) (by omega) (by omega)
            (by omega) (by omega) (by omega) (by omega) (by omega) h; omega
        · exact h
      exact ⟨ha0, ha1, ha2, ha3, ha4, ha5⟩
  let S := ((List.range M.length).filter sel).map fun r => M.getD r default
  have hcount_blocks : ∀ v : ℕ, xs'.count v =
      ((List.range M.length).map fun r =>
        ([xs'.getD (6 * r + 0) 0, xs'.getD (6 * r + 1) 0, xs'.getD (6 * r + 2) 0,
          xs'.getD (6 * r + 3) 0, xs'.getD (6 * r + 4) 0,
          xs'.getD (6 * r + 5) 0]).count v).sum := by
    intro v
    rw [← count_flatMap_eq_sum]
    congr 1
    apply List.ext_getElem
    · rw [length_flatMap_const _ _ 6 (fun _ _ => rfl), List.length_range, hlx']
    · intro i hi _
      have hi' : i < 6 * M.length := by omega
      obtain ⟨r, j, hr, hj, hidx_eq⟩ : ∃ r j, r < M.length ∧ j < 6 ∧ 6 * r + j = i :=
        ⟨i / 6, i % 6, by omega, Nat.mod_lt _ (by omega), by omega⟩
      have hfm := getD_flatMap_const_len (List.range M.length) (fun r =>
          [xs'.getD (6 * r + 0) 0, xs'.getD (6 * r + 1) 0, xs'.getD (6 * r + 2) 0,
           xs'.getD (6 * r + 3) 0, xs'.getD (6 * r + 4) 0, xs'.getD (6 * r + 5) 0])
        6 0 (fun _ _ => rfl) (by simpa using hr) hj
      simp only [List.getElem_range] at hfm
      rw [hidx_eq] at hfm
      have hlen_fm : ((List.range M.length).flatMap fun r =>
          [xs'.getD (6 * r + 0) 0, xs'.getD (6 * r + 1) 0, xs'.getD (6 * r + 2) 0,
           xs'.getD (6 * r + 3) 0, xs'.getD (6 * r + 4) 0,
           xs'.getD (6 * r + 5) 0]).length = 6 * M.length := by
        rw [length_flatMap_const _ _ 6 (fun _ _ => rfl), List.length_range]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)] at hfm
      simp only [Option.getD_some] at hfm
      rw [hfm]
      have hjc : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
      rcases hjc with rfl | rfl | rfl | rfl | rfl | rfl <;>
      · simp only [List.getD_cons_zero, List.getD_cons_succ]
        rw [List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by omega : 6 * r + _ < xs'.length)]
        simp [hidx_eq]
  have hproj_perm : ∀ (proj : (ℕ × (ℕ × ℕ)) → ℕ) (ty bi : ℕ),
      ((ty = 1 ∧ bi = 1 ∧ proj = Prod.fst) ∨
       (ty = 3 ∧ bi = 1 ∧ proj = fun t => t.2.1) ∨
       (ty = 9 ∧ bi = 0 ∧ proj = fun t => t.2.2)) →
      (S.map proj).Perm (List.range q) := by
    intro proj ty bi hspec
    rw [List.perm_iff_count]
    intro u
    rw [List.count_range]
    by_cases hu : u < q
    · simp only [hu, ↓reduceIte]
      have hreal : xs'.count (pack6 R 0 ty 0 0 u bi) = 1 := by
        rw [hpmx.count_eq]
        exact count_real_pool_eq_one hu (by rcases hspec with ⟨rfl, rfl, rfl⟩ |
          ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> simp)
      rw [hcount_blocks] at hreal
      rw [← hreal]
      have hS_cnt : (S.map proj).count u =
          ((List.range M.length).map fun r =>
            if sel r = true ∧ proj (M.getD r default) = u then 1 else 0).sum := by
        have haux : ∀ l : List ℕ,
            ((l.filter sel).map fun r => proj (M.getD r default)).count u =
            (l.map fun r => if sel r = true ∧ proj (M.getD r default) = u then 1 else 0).sum := by
          intro l
          induction l with
          | nil => simp
          | cons r rs ih =>
            simp only [List.filter_cons, List.map_cons, List.sum_cons]
            cases hsr : sel r <;> simp only [Bool.false_eq_true, ↓reduceIte, false_and,
              List.map_cons, List.count_cons, beq_iff_eq, true_and] <;>
              (try split_ifs) <;> omega
        simpa only [S, List.map_map, Function.comp_def] using haux (List.range M.length)
      rw [hS_cnt]
      congr 1
      apply List.map_congr_left
      intro r hr
      have hrlt : r < M.length := List.mem_range.mp hr
      have hrr : r * r < M.length * M.length := Nat.mul_lt_mul'' hrlt hrlt
      have hMlt_r : (M.getD r default).1 < q ∧ (M.getD r default).2.1 < q ∧
          (M.getD r default).2.2 < q := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hrlt]
        exact hlt M[r] (List.getElem_mem hrlt)
      have hne_pack : ∀ {a5 a4 a3 a2 a1 a0 : ℕ},
          a5 ≤ 1 → a4 ≤ 18 → a3 < M.length → a2 < M.length * M.length → a1 ≤ q → a0 ≤ 2 →
          (a5 ≠ 0 ∨ a4 ≠ ty ∨ a0 ≠ bi) →
          pack6 R a5 a4 a3 a2 a1 a0 ≠ pack6 R 0 ty 0 0 u bi := by
        intro a5 a4 a3 a2 a1 a0 h5 h4 h3 h2 h1 h0 hdiff heq
        have hty_le : ty ≤ 9 := by
          rcases hspec with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ <;> omega
        have hbi_le : bi ≤ 1 := by
          rcases hspec with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ <;> omega
        have hd := pack6_inj (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega) (by omega) heq
        omega
      have hne_abs1 : pack6 R 1 2 r (r * r) q 2 ≠ pack6 R 0 ty 0 0 u bi :=
        hne_pack (by omega) (by omega) hrlt hrr (by omega) (by omega) (Or.inl (by omega))
      have hne_abs2 : pack6 R 1 6 r (r * r) q 1 ≠ pack6 R 0 ty 0 0 u bi :=
        hne_pack (by omega) (by omega) hrlt hrr (by omega) (by omega) (Or.inl (by omega))
      have hne_abs3 : pack6 R 1 18 r (r * r) q 2 ≠ pack6 R 0 ty 0 0 u bi :=
        hne_pack (by omega) (by omega) hrlt hrr (by omega) (by omega) (Or.inl (by omega))
      cases hsr : sel r
      · obtain ⟨e0, e1, e2, e3, e4, e5⟩ := (hsync r hrlt).2 hsr
        rw [e0, e1, e2, e3, e4, e5]
        have hnw : pack6 R 0 1 0 0 (M.getD r default).1 0 ≠ pack6 R 0 ty 0 0 u bi :=
          hne_pack (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            (by rcases hspec with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ <;> omega)
        have hnx : pack6 R 0 3 0 0 (M.getD r default).2.1 0 ≠ pack6 R 0 ty 0 0 u bi :=
          hne_pack (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            (by rcases hspec with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ <;> omega)
        have hny : pack6 R 0 9 0 0 (M.getD r default).2.2 2 ≠ pack6 R 0 ty 0 0 u bi :=
          hne_pack (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            (by rcases hspec with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ <;> omega)
        simp only [Bool.false_eq_true, false_and, ↓reduceIte, List.count_cons, List.count_nil,
          beq_eq_false_iff_ne.mpr hnw, beq_eq_false_iff_ne.mpr hnx, beq_eq_false_iff_ne.mpr hny,
          beq_eq_false_iff_ne.mpr hne_abs1, beq_eq_false_iff_ne.mpr hne_abs2,
          beq_eq_false_iff_ne.mpr hne_abs3]
      · obtain ⟨e0, e1, e2, e3, e4, e5⟩ := (hsync r hrlt).1 hsr
        rw [e0, e1, e2, e3, e4, e5]
        have hcount_eq :
            ([pack6 R 1 2 r (r * r) q 2, pack6 R 0 1 0 0 (M.getD r default).1 1,
              pack6 R 1 6 r (r * r) q 1, pack6 R 0 3 0 0 (M.getD r default).2.1 1,
              pack6 R 1 18 r (r * r) q 2, pack6 R 0 9 0 0 (M.getD r default).2.2 0]).count
              (pack6 R 0 ty 0 0 u bi) =
            (if pack6 R 0 ty 0 0 (proj (M.getD r default)) bi == pack6 R 0 ty 0 0 u bi then
              1 else 0) := by
          rcases hspec with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
          · have hnx : pack6 R 0 3 0 0 (M.getD r default).2.1 1 ≠ pack6 R 0 1 0 0 u 1 :=
              hne_pack (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
                (Or.inr (Or.inl (by omega)))
            have hny : pack6 R 0 9 0 0 (M.getD r default).2.2 0 ≠ pack6 R 0 1 0 0 u 1 :=
              hne_pack (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
                (Or.inr (Or.inl (by omega)))
            simp only [List.count_cons, List.count_nil, beq_eq_false_iff_ne.mpr hne_abs1,
              beq_eq_false_iff_ne.mpr hne_abs2, beq_eq_false_iff_ne.mpr hne_abs3,
              beq_eq_false_iff_ne.mpr hnx, beq_eq_false_iff_ne.mpr hny, Bool.false_eq_true,
              ↓reduceIte, Nat.zero_add, Nat.add_zero]
          · have hnw : pack6 R 0 1 0 0 (M.getD r default).1 1 ≠ pack6 R 0 3 0 0 u 1 :=
              hne_pack (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
                (Or.inr (Or.inl (by omega)))
            have hny : pack6 R 0 9 0 0 (M.getD r default).2.2 0 ≠ pack6 R 0 3 0 0 u 1 :=
              hne_pack (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
                (Or.inr (Or.inl (by omega)))
            simp only [List.count_cons, List.count_nil, beq_eq_false_iff_ne.mpr hne_abs1,
              beq_eq_false_iff_ne.mpr hne_abs2, beq_eq_false_iff_ne.mpr hne_abs3,
              beq_eq_false_iff_ne.mpr hnw, beq_eq_false_iff_ne.mpr hny, Bool.false_eq_true,
              ↓reduceIte, Nat.zero_add, Nat.add_zero]
          · have hnw : pack6 R 0 1 0 0 (M.getD r default).1 1 ≠ pack6 R 0 9 0 0 u 0 :=
              hne_pack (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
                (Or.inr (Or.inl (by omega)))
            have hnx : pack6 R 0 3 0 0 (M.getD r default).2.1 1 ≠ pack6 R 0 9 0 0 u 0 :=
              hne_pack (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
                (Or.inr (Or.inl (by omega)))
            simp only [List.count_cons, List.count_nil, beq_eq_false_iff_ne.mpr hne_abs1,
              beq_eq_false_iff_ne.mpr hne_abs2, beq_eq_false_iff_ne.mpr hne_abs3,
              beq_eq_false_iff_ne.mpr hnw, beq_eq_false_iff_ne.mpr hnx, Bool.false_eq_true,
              ↓reduceIte, Nat.zero_add, Nat.add_zero]
        rw [hcount_eq]
        have hproj_lt : proj (M.getD r default) < q := by
          rcases hspec with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
          · exact hMlt_r.1
          · exact hMlt_r.2.1
          · exact hMlt_r.2.2
        have hty_le : ty ≤ 9 := by
          rcases hspec with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ <;> omega
        have hbi_le : bi ≤ 1 := by
          rcases hspec with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ <;> omega
        by_cases heq_u : proj (M.getD r default) = u
        · simp only [true_and, heq_u, ↓reduceIte, beq_self_eq_true]
        · have hne_u : pack6 R 0 ty 0 0 (proj (M.getD r default)) bi ≠
              pack6 R 0 ty 0 0 u bi := fun h => by
            have hd := pack6_inj (by omega) (by omega) (by omega) (by omega) (by omega)
              (by omega) (by omega) (by omega) (by omega) (by omega) h
            exact heq_u hd.2.2.2.2.1
          simp only [true_and, heq_u, ↓reduceIte, beq_eq_false_iff_ne.mpr hne_u,
            Bool.false_eq_true]
    · simp only [hu, ↓reduceIte, List.count_eq_zero]
      intro hm
      obtain ⟨t, htS, rfl⟩ := List.mem_map.mp hm
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp htS
      have hrlt : r < M.length := List.mem_range.mp (List.mem_filter.mp hr).1
      have hMlt_r : (M.getD r default).1 < q ∧ (M.getD r default).2.1 < q ∧
          (M.getD r default).2.2 < q := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hrlt]
        exact hlt M[r] (List.getElem_mem hrlt)
      rcases hspec with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;>
        exact hu (by first | exact hMlt_r.1 | exact hMlt_r.2.1 | exact hMlt_r.2.2)
  refine ⟨S, fun t ht => ?_,
    hproj_perm Prod.fst 1 1 (Or.inl ⟨rfl, rfl, rfl⟩),
    hproj_perm (fun t => t.2.1) 3 1 (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)),
    hproj_perm (fun t => t.2.2) 9 0 (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))⟩
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ht
  have hrlt : r < M.length := List.mem_range.mp (List.mem_filter.mp hr).1
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hrlt]
  exact List.getElem_mem hrlt

private theorem threeDMToNMTS_mem_iff (I : ThreeDMInstance) :
    I ∈ ThreeDM ↔ threeDMToNMTS I ∈ NMTS := by
  by_cases hq0 : I.q = 0
  · rw [threeDMToNMTS_of_q_zero hq0]
    constructor
    · intro _
      refine ⟨rfl, rfl, by simp, by simp, by simp, [1], [1], List.Perm.refl _, List.Perm.refl _,
        rfl⟩
    · intro _
      exact ⟨[], fun _ h => absurd h List.not_mem_nil, by simp [hq0], by simp [hq0], by simp [hq0]⟩
  · set M := validTriples I
    have hM_sub : ∀ t ∈ M, t ∈ I.triples := fun t ht => (List.mem_filter.mp ht).1
    have hM_lt : ∀ t ∈ M, t.1 < I.q ∧ t.2.1 < I.q ∧ t.2.2 < I.q := fun t ht => by
      have h := (List.mem_filter.mp ht).2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      exact ⟨h.1.1, h.1.2, h.2⟩
    by_cases hcov : allCoordsCovered I.q M = true
    · rw [threeDMToNMTS_of_covered hq0 hcov]
      constructor
      · rintro ⟨S, hsub, hW, hX, hY⟩
        have hS_M : ∀ t ∈ S, t ∈ M := fun t ht => by
          refine List.mem_filter.mpr ⟨hsub t ht, ?_⟩
          have hw : t.1 < I.q := List.mem_range.mp (hW.mem_iff.mp (List.mem_map_of_mem ht))
          have hx : t.2.1 < I.q := List.mem_range.mp (hX.mem_iff.mp (List.mem_map_of_mem ht))
          have hy : t.2.2 < I.q := List.mem_range.mp (hY.mem_iff.mp (List.mem_map_of_mem ht))
          simp [hw, hx, hy]
        exact threeDMToNMTSCore_forward hM_lt hcov S hS_M hW hX hY
      · intro hnm
        obtain ⟨S, hsub, hW, hX, hY⟩ := threeDMToNMTSCore_converse hM_lt hcov hnm
        exact ⟨S, fun t ht => hM_sub t (hsub t ht), hW, hX, hY⟩
    · have hcf : allCoordsCovered I.q M = false := Bool.eq_false_iff.mpr hcov
      rw [threeDMToNMTS_of_not_covered hq0 hcf]
      constructor
      · rintro ⟨S, hsub, hW, hX, hY⟩
        exfalso
        apply hcov
        rw [allCoordsCovered_eq_all, List.all_eq_true]
        intro u hu
        have hS_M : ∀ t ∈ S, t ∈ M := fun t ht => by
          refine List.mem_filter.mpr ⟨hsub t ht, ?_⟩
          have hw : t.1 < I.q := List.mem_range.mp (hW.mem_iff.mp (List.mem_map_of_mem ht))
          have hx : t.2.1 < I.q := List.mem_range.mp (hX.mem_iff.mp (List.mem_map_of_mem ht))
          have hy : t.2.2 < I.q := List.mem_range.mp (hY.mem_iff.mp (List.mem_map_of_mem ht))
          simp [hw, hx, hy]
        obtain ⟨tw, htwS, htw⟩ := List.mem_map.mp (hW.mem_iff.mpr hu)
        obtain ⟨tx, htxS, htx⟩ := List.mem_map.mp (hX.mem_iff.mpr hu)
        obtain ⟨ty, htyS, hty⟩ := List.mem_map.mp (hY.mem_iff.mpr hu)
        have hcw : 0 < countW M u := List.countP_pos_iff.mpr ⟨tw, hS_M tw htwS, beq_iff_eq.mpr htw⟩
        have hcx : 0 < countX M u := List.countP_pos_iff.mpr ⟨tx, hS_M tx htxS, beq_iff_eq.mpr htx⟩
        have hcy : 0 < countY M u := List.countP_pos_iff.mpr ⟨ty, hS_M ty htyS, beq_iff_eq.mpr hty⟩
        simp [hcw, hcx, hcy]
      · rintro ⟨_, _, _, _, _, xs', ys', hpmx, hpmy, hzip⟩
        have hx1 : xs' = [1] := List.Perm.eq_singleton hpmx
        have hy1 : ys' = [1] := List.Perm.eq_singleton hpmy
        rw [hx1, hy1] at hzip
        simp at hzip

/-! ### Polynomial maximum-entry bound and polynomial-time computability -/

/-- Fixed polynomial bounding `maxValNMTS (threeDMToNMTS I)` in terms of
`(encNMTS (threeDMToNMTS I)).length`. -/
private noncomputable def nmtsBoundPoly : Polynomial ℕ :=
  Polynomial.C (3 * 38 ^ 5) * (Polynomial.X + 1) ^ 10

private theorem maxValNMTS_threeDMToNMTS_le (I : ThreeDMInstance) :
    maxValNMTS (threeDMToNMTS I) ≤ nmtsBoundPoly.eval (encNMTS (threeDMToNMTS I)).length := by
  have heval : ∀ n : ℕ, nmtsBoundPoly.eval n = 3 * 38 ^ 5 * (n + 1) ^ 10 := by
    intro n
    simp [nmtsBoundPoly, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add,
      Polynomial.eval_X]
  rw [heval]
  by_cases hq0 : I.q = 0
  · rw [threeDMToNMTS_of_q_zero hq0, maxValNMTS_eq_max]
    simp only [listMax_singleton]
    have : (1 : ℕ) ≤ ((encNMTS ⟨[1], [1], [2]⟩).length + 1) ^ 10 :=
      Nat.one_le_pow 10 _ (by omega)
    omega
  · set M := validTriples I
    by_cases hcov : allCoordsCovered I.q M = true
    · rw [threeDMToNMTS_of_covered hq0 hcov]
      let out := threeDMToNMTSCore I.q M
      let L := (encNMTS out).length
      let R := nmtsRadix I.q M.length
      have hM_lt : ∀ t ∈ M, t.1 < I.q ∧ t.2.1 < I.q ∧ t.2.2 < I.q := fun t ht => by
        have h := (List.mem_filter.mp ht).2
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        exact ⟨h.1.1, h.1.2, h.2⟩
      have hqk : I.q ≤ M.length := q_le_length_of_covered (fun t ht => (hM_lt t ht).1) hcov
      have hlenB : out.targets.length = 6 * M.length :=
        (threeDMToNMTSCore_lengths_pos hM_lt hcov).2.2.1
      have hkL : M.length ≤ L := by
        have hle1 : out.targets.length ≤ (encNatList out.targets).length :=
          length_le_length_encList encNat out.targets
        have hle2 : (encNatList out.targets).length ≤ L := by
          dsimp only [L]; rw [length_encNMTS]; omega
        omega
      have hR_le : R ≤ 38 * (L + 1) ^ 2 := by
        dsimp only [R]; rw [nmtsRadix_eq_poly]
        have hL1 : M.length ≤ L + 1 := by omega
        have hqL : I.q ≤ L + 1 := by omega
        nlinarith
      have hbound : 3 * R ^ 5 ≤ 3 * 38 ^ 5 * (L + 1) ^ 10 := by
        have hpow : R ^ 5 ≤ (38 * (L + 1) ^ 2) ^ 5 := Nat.pow_le_pow_left hR_le 5
        calc 3 * R ^ 5 ≤ 3 * (38 * (L + 1) ^ 2) ^ 5 := Nat.mul_le_mul_left 3 hpow
          _ = 3 * 38 ^ 5 * (L + 1) ^ 10 := by ring
      have hall_lt : ∀ x ∈ out.xs ++ out.ys ++ out.targets, x < 3 * R ^ 5 := by
        intro x hx
        dsimp only [out] at hx
        rw [threeDMToNMTSCore_xs, threeDMToNMTSCore_ys, threeDMToNMTSCore_targets] at hx
        simp only [List.mem_append, List.mem_flatMap, List.mem_range, List.mem_cons,
          List.mem_map, List.not_mem_nil, or_false] at hx
        have hR_def : nmtsRadix I.q M.length =
            3 * M.length * M.length + 3 * M.length + 2 * I.q + 30 := rfl
        have h3kk : 3 * M.length * M.length = 3 * (M.length * M.length) := by ring
        rcases hx with ((((⟨w, hw, rfl | ⟨_, _, rfl⟩⟩ | ⟨w, hw, rfl | ⟨_, _, rfl⟩⟩) |
            ⟨w, hw, rfl | ⟨_, _, rfl⟩⟩) | ⟨r, hr, rfl | rfl | rfl⟩) |
          (⟨r, hr, rfl | rfl | rfl⟩ | ⟨r, hr, rfl | rfl | rfl⟩)) |
          ⟨r, hr, rfl | rfl | rfl | rfl | rfl | rfl⟩
        all_goals
          apply pack6_lt_three_mul_pow (by omega) (by omega)
          · omega
          · first | omega | (have := Nat.mul_lt_mul'' hr hr; omega) |
              (have := Nat.mul_lt_mul'' hr hr; (have : 2 * r * r = 2 * (r * r) := by ring); omega)
          · omega
          · omega
      have hlist_le : ∀ l : List ℕ, (∀ x ∈ l, x < 3 * R ^ 5) → listMax l ≤ 3 * R ^ 5 :=
        fun _ hl => listMax_le_iff.mpr fun x hx => le_of_lt (hl x hx)
      have hx_le : listMax out.xs ≤ 3 * R ^ 5 :=
        hlist_le out.xs fun x hx => hall_lt x (by simp [hx])
      have hy_le : listMax out.ys ≤ 3 * R ^ 5 :=
        hlist_le out.ys fun x hx => hall_lt x (by simp [hx])
      have ht_le : listMax out.targets ≤ 3 * R ^ 5 :=
        hlist_le out.targets fun x hx => hall_lt x (by simp [hx])
      rw [maxValNMTS_eq_max]
      change max (max (listMax out.xs) (listMax out.ys)) (listMax out.targets) ≤
        3 * 38 ^ 5 * (L + 1) ^ 10
      omega
    · have hcf : allCoordsCovered I.q M = false := Bool.eq_false_iff.mpr hcov
      rw [threeDMToNMTS_of_not_covered hq0 hcf, maxValNMTS_eq_max]
      simp only [listMax_singleton]
      have : (1 : ℕ) ≤ ((encNMTS ⟨[1], [1], [1]⟩).length + 1) ^ 10 :=
        Nat.one_le_pow 10 _ (by omega)
      omega

/-! ### Modular polynomial-time computability of `threeDMToNMTS` -/

private abbrev encTripleU : (ℕ × (ℕ × ℕ)) ↪ List Bool :=
  encPair encUnary (encPair encUnary encUnary)

private abbrev encCoreIn : (ℕ × List (ℕ × (ℕ × ℕ))) ↪ List Bool :=
  encPair encUnary (encList encTripleU)

private theorem computableInPolyTime_pack6 {α : Type} {encIn : α ↪ List Bool}
    {R role typ tid tsq eid bit : α → ℕ}
    (hR : ComputableInPolyTime R encIn encNat)
    (h5 : ComputableInPolyTime role encIn encNat)
    (h4 : ComputableInPolyTime typ encIn encNat)
    (h3 : ComputableInPolyTime tid encIn encNat)
    (h2 : ComputableInPolyTime tsq encIn encNat)
    (h1 : ComputableInPolyTime eid encIn encNat)
    (h0 : ComputableInPolyTime bit encIn encNat) :
    ComputableInPolyTime (fun x => pack6 (R x) (role x) (typ x) (tid x) (tsq x) (eid x) (bit x))
      encIn encNat := by
  rw [show (fun x => pack6 (R x) (role x) (typ x) (tid x) (tsq x) (eid x) (bit x)) =
      fun x => bit x + R x * (eid x + R x * (tsq x + R x * (tid x + R x * (typ x + R x * role x))))
    from funext fun x => pack6_eq_horner (R x) (role x) (typ x) (tid x) (tsq x) (eid x) (bit x)]
  have mul : ∀ {f g : α → ℕ}, ComputableInPolyTime f encIn encNat →
      ComputableInPolyTime g encIn encNat →
      ComputableInPolyTime (fun x => f x * g x) encIn encNat := fun hf hg =>
    ComputableInPolyTime.binary_mul.comp (hf.prod hg)
  have s1 := ComputableInPolyTime.binary_add' h4 (mul hR h5)
  have s2 := ComputableInPolyTime.binary_add' h3 (mul hR s1)
  have s3 := ComputableInPolyTime.binary_add' h2 (mul hR s2)
  have s4 := ComputableInPolyTime.binary_add' h1 (mul hR s3)
  exact ComputableInPolyTime.binary_add' h0 (mul hR s4)

private theorem computableInPolyTime_nmtsRadix :
    ComputableInPolyTime (fun p : ℕ × List (ℕ × (ℕ × ℕ)) => nmtsRadix p.1 p.2.length)
      encCoreIn encNat := by
  rw [show (fun p : ℕ × List (ℕ × (ℕ × ℕ)) => nmtsRadix p.1 p.2.length) =
      fun p => 3 * p.2.length * p.2.length + 3 * p.2.length + 2 * p.1 + 30
    from funext fun p => nmtsRadix_eq_poly p.1 p.2.length]
  have hq : ComputableInPolyTime (fun p : ℕ × List (ℕ × (ℕ × ℕ)) => p.1) encCoreIn encUnary :=
    ComputableInPolyTime.fst encUnary (encList encTripleU)
  have hk : ComputableInPolyTime (fun p : ℕ × List (ℕ × (ℕ × ℕ)) => p.2.length)
      encCoreIn encUnary := by fun_prop
  have hkb := ComputableInPolyTime.unary_to_binary.comp hk
  have hqb := ComputableInPolyTime.unary_to_binary.comp hq
  have h3k := ComputableInPolyTime.binary_mul.comp ((ComputableInPolyTime.const 3).prod hkb)
  have h3kk := ComputableInPolyTime.binary_mul.comp (h3k.prod hkb)
  have h2q := ComputableInPolyTime.binary_mul.comp ((ComputableInPolyTime.const 2).prod hqb)
  exact ComputableInPolyTime.binary_add'
    (ComputableInPolyTime.binary_add' (ComputableInPolyTime.binary_add' h3kk h3k) h2q)
    (ComputableInPolyTime.const 30)

private theorem computableInPolyTime_poolItem (ty b1 b2 : ℕ)
    (cf : List (ℕ × (ℕ × ℕ)) → ℕ → ℕ)
    (hcf : ComputableInPolyTime (fun p : List (ℕ × (ℕ × ℕ)) × ℕ => cf p.1 p.2)
      (encPair (encList encTripleU) encUnary) encUnary) :
    ComputableInPolyTime (fun q : (ℕ × List (ℕ × (ℕ × ℕ))) × ℕ =>
      pack6 (nmtsRadix q.1.1 q.1.2.length) 0 ty 0 0 q.2 b1 ::
        (List.range (cf q.1.2 q.2 - 1)).map fun _ =>
          pack6 (nmtsRadix q.1.1 q.1.2.length) 0 ty 0 0 q.2 b2)
      (encPair encCoreIn encUnary) encNatList := by
  have hrep_eq : (fun q : (ℕ × List (ℕ × (ℕ × ℕ))) × ℕ =>
      pack6 (nmtsRadix q.1.1 q.1.2.length) 0 ty 0 0 q.2 b1 ::
        (List.range (cf q.1.2 q.2 - 1)).map fun _ =>
          pack6 (nmtsRadix q.1.1 q.1.2.length) 0 ty 0 0 q.2 b2) =
      (fun q =>
        (pack6 (nmtsRadix q.1.1 q.1.2.length) 0 ty 0 0 q.2 b1,
          List.replicate (cf q.1.2 q.2 - 1)
            (pack6 (nmtsRadix q.1.1 q.1.2.length) 0 ty 0 0 q.2 b2)).1 ::
        (pack6 (nmtsRadix q.1.1 q.1.2.length) 0 ty 0 0 q.2 b1,
          List.replicate (cf q.1.2 q.2 - 1)
            (pack6 (nmtsRadix q.1.1 q.1.2.length) 0 ty 0 0 q.2 b2)).2) := by
    funext q; simp only [List.map_const', List.length_range]
  rw [hrep_eq]
  have hR_inU : ComputableInPolyTime
      (fun q : (ℕ × List (ℕ × (ℕ × ℕ))) × ℕ => nmtsRadix q.1.1 q.1.2.length)
      (encPair encCoreIn encUnary) encNat :=
    computableInPolyTime_nmtsRadix.comp' (ComputableInPolyTime.fst encCoreIn encUnary)
  have hu_inU : ComputableInPolyTime (fun q : (ℕ × List (ℕ × (ℕ × ℕ))) × ℕ => q.2)
      (encPair encCoreIn encUnary) encNat :=
    ComputableInPolyTime.unary_to_binary.comp' (ComputableInPolyTime.snd encCoreIn encUnary)
  have hp1 : ComputableInPolyTime
      (fun q : (ℕ × List (ℕ × (ℕ × ℕ))) × ℕ =>
        pack6 (nmtsRadix q.1.1 q.1.2.length) 0 ty 0 0 q.2 b1)
      (encPair encCoreIn encUnary) encNat :=
    computableInPolyTime_pack6 hR_inU (ComputableInPolyTime.const 0)
      (ComputableInPolyTime.const ty) (ComputableInPolyTime.const 0)
      (ComputableInPolyTime.const 0) hu_inU (ComputableInPolyTime.const b1)
  have hp2 : ComputableInPolyTime
      (fun q : (ℕ × List (ℕ × (ℕ × ℕ))) × ℕ =>
        pack6 (nmtsRadix q.1.1 q.1.2.length) 0 ty 0 0 q.2 b2)
      (encPair encCoreIn encUnary) encNat :=
    computableInPolyTime_pack6 hR_inU (ComputableInPolyTime.const 0)
      (ComputableInPolyTime.const ty) (ComputableInPolyTime.const 0)
      (ComputableInPolyTime.const 0) hu_inU (ComputableInPolyTime.const b2)
  have harg_cf : ComputableInPolyTime
      (fun q : (ℕ × List (ℕ × (ℕ × ℕ))) × ℕ => (q.1.2, q.2))
      (encPair encCoreIn encUnary) (encPair (encList encTripleU) encUnary) :=
    ((ComputableInPolyTime.snd encUnary (encList encTripleU)).comp'
      (ComputableInPolyTime.fst encCoreIn encUnary)).prod
      (ComputableInPolyTime.snd encCoreIn encUnary)
  have hsub : ComputableInPolyTime
      (fun q : (ℕ × List (ℕ × (ℕ × ℕ))) × ℕ => cf q.1.2 q.2 - 1)
      (encPair encCoreIn encUnary) encUnary :=
    ComputableInPolyTime.unary_sub' (hcf.comp' harg_cf) (ComputableInPolyTime.const 1)
  have htail : ComputableInPolyTime
      (fun q : (ℕ × List (ℕ × (ℕ × ℕ))) × ℕ =>
        List.replicate (cf q.1.2 q.2 - 1)
          (pack6 (nmtsRadix q.1.1 q.1.2.length) 0 ty 0 0 q.2 b2))
      (encPair encCoreIn encUnary) encNatList :=
    ComputableInPolyTime.replicate hsub hp2
  exact (ComputableInPolyTime.cons encNat).comp' (hp1.prod htail)

private theorem computableInPolyTime_pool (ty b1 b2 : ℕ)
    (cf : List (ℕ × (ℕ × ℕ)) → ℕ → ℕ)
    (hcf : ComputableInPolyTime (fun p : List (ℕ × (ℕ × ℕ)) × ℕ => cf p.1 p.2)
      (encPair (encList encTripleU) encUnary) encUnary) :
    ComputableInPolyTime (fun p : ℕ × List (ℕ × (ℕ × ℕ)) =>
      (List.range p.1).flatMap fun u =>
        pack6 (nmtsRadix p.1 p.2.length) 0 ty 0 0 u b1 ::
          (List.range (cf p.2 u - 1)).map fun _ =>
            pack6 (nmtsRadix p.1 p.2.length) 0 ty 0 0 u b2)
      encCoreIn encNatList :=
  ComputableInPolyTime.flatMapWithInput
    (ComputableInPolyTime.unary_range' (ComputableInPolyTime.fst encUnary (encList encTripleU)))
    (computableInPolyTime_poolItem ty b1 b2 cf hcf)

private theorem computableInPolyTime_mk3 {α : Type} {encA : α ↪ List Bool}
    {f1 f2 f3 : α → ℕ}
    (h1 : ComputableInPolyTime f1 encA encNat)
    (h2 : ComputableInPolyTime f2 encA encNat)
    (h3 : ComputableInPolyTime f3 encA encNat) :
    ComputableInPolyTime (fun x => [f1 x, f2 x, f3 x]) encA encNatList := by
  have c3 := (ComputableInPolyTime.cons encNat).comp
    (h3.prod (ComputableInPolyTime.const ([] : List ℕ)))
  have c2 := (ComputableInPolyTime.cons encNat).comp (h2.prod c3)
  exact (ComputableInPolyTime.cons encNat).comp (h1.prod c2)

private theorem computableInPolyTime_mk6 {α : Type} {encA : α ↪ List Bool}
    {f1 f2 f3 f4 f5 f6 : α → ℕ}
    (h1 : ComputableInPolyTime f1 encA encNat)
    (h2 : ComputableInPolyTime f2 encA encNat)
    (h3 : ComputableInPolyTime f3 encA encNat)
    (h4 : ComputableInPolyTime f4 encA encNat)
    (h5 : ComputableInPolyTime f5 encA encNat)
    (h6 : ComputableInPolyTime f6 encA encNat) :
    ComputableInPolyTime (fun x => [f1 x, f2 x, f3 x, f4 x, f5 x, f6 x]) encA encNatList := by
  have c6 := (ComputableInPolyTime.cons encNat).comp
    (h6.prod (ComputableInPolyTime.const ([] : List ℕ)))
  have c5 := (ComputableInPolyTime.cons encNat).comp (h5.prod c6)
  have c4 := (ComputableInPolyTime.cons encNat).comp (h4.prod c5)
  have c3 := (ComputableInPolyTime.cons encNat).comp (h3.prod c4)
  have c2 := (ComputableInPolyTime.cons encNat).comp (h2.prod c3)
  exact (ComputableInPolyTime.cons encNat).comp (h1.prod c2)

private theorem computableInPolyTime_countW :
    ComputableInPolyTime (fun p : List (ℕ × (ℕ × ℕ)) × ℕ => countW p.1 p.2)
      (encPair (encList encTripleU) encUnary) encUnary := by
  rw [show (fun p : List (ℕ × (ℕ × ℕ)) × ℕ => countW p.1 p.2) =
      fun p => p.1.countP fun t => t.1 == p.2 from funext fun p => countW_eq_countP p.1 p.2]
  exact ComputableInPolyTime.countPWithInput (by fun_prop)
    (ComputableInPolyTime.unary_beq (by fun_prop) (by fun_prop))

private theorem computableInPolyTime_countX :
    ComputableInPolyTime (fun p : List (ℕ × (ℕ × ℕ)) × ℕ => countX p.1 p.2)
      (encPair (encList encTripleU) encUnary) encUnary := by
  rw [show (fun p : List (ℕ × (ℕ × ℕ)) × ℕ => countX p.1 p.2) =
      fun p => p.1.countP fun t => t.2.1 == p.2 from funext fun p => countX_eq_countP p.1 p.2]
  exact ComputableInPolyTime.countPWithInput (by fun_prop)
    (ComputableInPolyTime.unary_beq (by fun_prop) (by fun_prop))

private theorem computableInPolyTime_countY :
    ComputableInPolyTime (fun p : List (ℕ × (ℕ × ℕ)) × ℕ => countY p.1 p.2)
      (encPair (encList encTripleU) encUnary) encUnary := by
  rw [show (fun p : List (ℕ × (ℕ × ℕ)) × ℕ => countY p.1 p.2) =
      fun p => p.1.countP fun t => t.2.2 == p.2 from funext fun p => countY_eq_countP p.1 p.2]
  exact ComputableInPolyTime.countPWithInput (by fun_prop)
    (ComputableInPolyTime.unary_beq (by fun_prop) (by fun_prop))

private theorem computableInPolyTime_threeDMToNMTSCore :
    ComputableInPolyTime (fun p : ℕ × List (ℕ × (ℕ × ℕ)) => threeDMToNMTSCore p.1 p.2)
      encCoreIn encNMTS := by
  have haW := computableInPolyTime_pool 1 1 0 countW computableInPolyTime_countW
  have haX := computableInPolyTime_pool 3 1 0 countX computableInPolyTime_countX
  have haY := computableInPolyTime_pool 9 0 2 countY computableInPolyTime_countY
  have hrk : ComputableInPolyTime (fun p : ℕ × List (ℕ × (ℕ × ℕ)) => List.range p.2.length)
      encCoreIn (encList encUnary) := by fun_prop
  have hR_inU : ComputableInPolyTime
      (fun q : (ℕ × List (ℕ × (ℕ × ℕ))) × ℕ => nmtsRadix q.1.1 q.1.2.length)
      (encPair encCoreIn encUnary) encNat :=
    computableInPolyTime_nmtsRadix.comp (ComputableInPolyTime.fst encCoreIn encUnary)
  have hq_inU : ComputableInPolyTime (fun q : (ℕ × List (ℕ × (ℕ × ℕ))) × ℕ => q.1.1)
      (encPair encCoreIn encUnary) encNat :=
    ComputableInPolyTime.unary_to_binary.comp
      ((ComputableInPolyTime.fst encUnary (encList encTripleU)).comp
        (ComputableInPolyTime.fst encCoreIn encUnary))
  have hu_inU : ComputableInPolyTime (fun q : (ℕ × List (ℕ × (ℕ × ℕ))) × ℕ => q.2)
      (encPair encCoreIn encUnary) encNat :=
    ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd encCoreIn encUnary)
  have hrr_inU := ComputableInPolyTime.binary_mul.comp (hu_inU.prod hu_inU)
  have h2r_inU := ComputableInPolyTime.binary_mul.comp ((ComputableInPolyTime.const 2).prod hu_inU)
  have h2rr_inU := ComputableInPolyTime.binary_mul.comp (h2r_inU.prod hu_inU)
  have haAbs : ComputableInPolyTime (fun p : ℕ × List (ℕ × (ℕ × ℕ)) =>
      (List.range p.2.length).flatMap fun r =>
        [pack6 (nmtsRadix p.1 p.2.length) 1 2 r (r * r) p.1 2,
         pack6 (nmtsRadix p.1 p.2.length) 1 6 r (r * r) p.1 1,
         pack6 (nmtsRadix p.1 p.2.length) 1 18 r (r * r) p.1 2]) encCoreIn encNatList :=
    ComputableInPolyTime.flatMapWithInput hrk (computableInPolyTime_mk3
      (computableInPolyTime_pack6 hR_inU (ComputableInPolyTime.const 1)
        (ComputableInPolyTime.const 2) hu_inU hrr_inU hq_inU (ComputableInPolyTime.const 2))
      (computableInPolyTime_pack6 hR_inU (ComputableInPolyTime.const 1)
        (ComputableInPolyTime.const 6) hu_inU hrr_inU hq_inU (ComputableInPolyTime.const 1))
      (computableInPolyTime_pack6 hR_inU (ComputableInPolyTime.const 1)
        (ComputableInPolyTime.const 18) hu_inU hrr_inU hq_inU (ComputableInPolyTime.const 2)))
  have hgetM : ComputableInPolyTime
      (fun q : (ℕ × List (ℕ × (ℕ × ℕ))) × ℕ => q.1.2.getD q.2 default)
      (encPair encCoreIn encUnary) encTripleU :=
    ComputableInPolyTime.listGetDWithInput
      ((ComputableInPolyTime.snd encUnary (encList encTripleU)).comp
        (ComputableInPolyTime.fst encCoreIn encUnary))
      (ComputableInPolyTime.snd encCoreIn encUnary) default
  have ht1 := ComputableInPolyTime.binary_sub' hq_inU
    (ComputableInPolyTime.unary_to_binary.comp
      ((ComputableInPolyTime.fst encUnary (encPair encUnary encUnary)).comp hgetM))
  have ht2 := ComputableInPolyTime.binary_sub' hq_inU
    (ComputableInPolyTime.unary_to_binary.comp
      (((ComputableInPolyTime.fst encUnary encUnary).comp
        (ComputableInPolyTime.snd encUnary (encPair encUnary encUnary))).comp hgetM))
  have ht3 := ComputableInPolyTime.binary_sub' hq_inU
    (ComputableInPolyTime.unary_to_binary.comp
      (((ComputableInPolyTime.snd encUnary encUnary).comp
        (ComputableInPolyTime.snd encUnary (encPair encUnary encUnary))).comp hgetM))
  have hcConn : ComputableInPolyTime (fun p : ℕ × List (ℕ × (ℕ × ℕ)) =>
      (List.range p.2.length).flatMap fun r =>
        let t := p.2.getD r default
        [pack6 (nmtsRadix p.1 p.2.length) 2 1 (2 * r) (2 * r * r) (p.1 - t.1) 2,
         pack6 (nmtsRadix p.1 p.2.length) 2 3 (2 * r) (2 * r * r) (p.1 - t.2.1) 2,
         pack6 (nmtsRadix p.1 p.2.length) 2 9 (2 * r) (2 * r * r) (p.1 - t.2.2) 2])
      encCoreIn encNatList :=
    ComputableInPolyTime.flatMapWithInput hrk (computableInPolyTime_mk3
      (computableInPolyTime_pack6 hR_inU (ComputableInPolyTime.const 2)
        (ComputableInPolyTime.const 1) h2r_inU h2rr_inU ht1 (ComputableInPolyTime.const 2))
      (computableInPolyTime_pack6 hR_inU (ComputableInPolyTime.const 2)
        (ComputableInPolyTime.const 3) h2r_inU h2rr_inU ht2 (ComputableInPolyTime.const 2))
      (computableInPolyTime_pack6 hR_inU (ComputableInPolyTime.const 2)
        (ComputableInPolyTime.const 9) h2r_inU h2rr_inU ht3 (ComputableInPolyTime.const 2)))
  have hcSw : ComputableInPolyTime (fun p : ℕ × List (ℕ × (ℕ × ℕ)) =>
      (List.range p.2.length).flatMap fun r =>
        [pack6 (nmtsRadix p.1 p.2.length) 1 0 r (r * r) 0 0,
         pack6 (nmtsRadix p.1 p.2.length) 1 0 r (r * r) 0 1,
         pack6 (nmtsRadix p.1 p.2.length) 1 0 r (r * r) 0 2]) encCoreIn encNatList :=
    ComputableInPolyTime.flatMapWithInput hrk (computableInPolyTime_mk3
      (computableInPolyTime_pack6 hR_inU (ComputableInPolyTime.const 1)
        (ComputableInPolyTime.const 0) hu_inU hrr_inU (ComputableInPolyTime.const 0)
        (ComputableInPolyTime.const 0))
      (computableInPolyTime_pack6 hR_inU (ComputableInPolyTime.const 1)
        (ComputableInPolyTime.const 0) hu_inU hrr_inU (ComputableInPolyTime.const 0)
        (ComputableInPolyTime.const 1))
      (computableInPolyTime_pack6 hR_inU (ComputableInPolyTime.const 1)
        (ComputableInPolyTime.const 0) hu_inU hrr_inU (ComputableInPolyTime.const 0)
        (ComputableInPolyTime.const 2)))
  have hbTargets : ComputableInPolyTime (fun p : ℕ × List (ℕ × (ℕ × ℕ)) =>
      (List.range p.2.length).flatMap fun r =>
        [pack6 (nmtsRadix p.1 p.2.length) 2 2 (2 * r) (2 * r * r) p.1 2,
         pack6 (nmtsRadix p.1 p.2.length) 2 2 (2 * r) (2 * r * r) p.1 3,
         pack6 (nmtsRadix p.1 p.2.length) 2 6 (2 * r) (2 * r * r) p.1 2,
         pack6 (nmtsRadix p.1 p.2.length) 2 6 (2 * r) (2 * r * r) p.1 3,
         pack6 (nmtsRadix p.1 p.2.length) 2 18 (2 * r) (2 * r * r) p.1 4,
         pack6 (nmtsRadix p.1 p.2.length) 2 18 (2 * r) (2 * r * r) p.1 2]) encCoreIn encNatList :=
    ComputableInPolyTime.flatMapWithInput hrk (computableInPolyTime_mk6
      (computableInPolyTime_pack6 hR_inU (ComputableInPolyTime.const 2)
        (ComputableInPolyTime.const 2) h2r_inU h2rr_inU hq_inU (ComputableInPolyTime.const 2))
      (computableInPolyTime_pack6 hR_inU (ComputableInPolyTime.const 2)
        (ComputableInPolyTime.const 2) h2r_inU h2rr_inU hq_inU (ComputableInPolyTime.const 3))
      (computableInPolyTime_pack6 hR_inU (ComputableInPolyTime.const 2)
        (ComputableInPolyTime.const 6) h2r_inU h2rr_inU hq_inU (ComputableInPolyTime.const 2))
      (computableInPolyTime_pack6 hR_inU (ComputableInPolyTime.const 2)
        (ComputableInPolyTime.const 6) h2r_inU h2rr_inU hq_inU (ComputableInPolyTime.const 3))
      (computableInPolyTime_pack6 hR_inU (ComputableInPolyTime.const 2)
        (ComputableInPolyTime.const 18) h2r_inU h2rr_inU hq_inU (ComputableInPolyTime.const 4))
      (computableInPolyTime_pack6 hR_inU (ComputableInPolyTime.const 2)
        (ComputableInPolyTime.const 18) h2r_inU h2rr_inU hq_inU (ComputableInPolyTime.const 2)))
  have hxs := (ComputableInPolyTime.listAppend encNat).comp
    (((ComputableInPolyTime.listAppend encNat).comp
      (((ComputableInPolyTime.listAppend encNat).comp (haW.prod haX)).prod haY)).prod haAbs)
  have hys := (ComputableInPolyTime.listAppend encNat).comp (hcConn.prod hcSw)
  exact computableInPolyTime_nmts_mk.comp (hxs.prod (hys.prod hbTargets))

private theorem computableInPolyTime_validTriples :
    ComputableInPolyTime validTriples encThreeDM (encList encTripleU) := by
  rw [show validTriples = fun I : ThreeDMInstance =>
      I.triples.filter fun t => decide (t.1 < I.q) && decide (t.2.1 < I.q) && decide (t.2.2 < I.q)
    from funext validTriples_eq_filter]
  refine ComputableInPolyTime.filterWithInput computableInPolyTime_threeDM_triples ?_
  have hq := computableInPolyTime_threeDM_q.comp (ComputableInPolyTime.fst encThreeDM encTripleU)
  have ht := ComputableInPolyTime.snd encThreeDM encTripleU
  have ht1 := (ComputableInPolyTime.fst encUnary (encPair encUnary encUnary)).comp ht
  have ht23 := (ComputableInPolyTime.snd encUnary (encPair encUnary encUnary)).comp ht
  have ht2 := (ComputableInPolyTime.fst encUnary encUnary).comp ht23
  have ht3 := (ComputableInPolyTime.snd encUnary encUnary).comp ht23
  have h1 := ComputableInPolyTime.unary_lt' ht1 hq
  have h2 := ComputableInPolyTime.unary_lt' ht2 hq
  have h3 := ComputableInPolyTime.unary_lt' ht3 hq
  exact ComputableInPolyTime.bool_and.comp
    ((ComputableInPolyTime.bool_and.comp (h1.prod h2)).prod h3)

private theorem computableInPolyTime_allCoordsCovered_valid :
    ComputableInPolyTime
      (fun I : ThreeDMInstance => allCoordsCovered I.q (validTriples I))
      encThreeDM encBool := by
  rw [show (fun I : ThreeDMInstance => allCoordsCovered I.q (validTriples I)) =
      fun I => (List.range I.q).all fun u =>
        decide (0 < countW (validTriples I) u) &&
        decide (0 < countX (validTriples I) u) &&
        decide (0 < countY (validTriples I) u)
    from funext fun I => allCoordsCovered_eq_all I.q (validTriples I)]
  have hr : ComputableInPolyTime (fun I : ThreeDMInstance => List.range I.q)
      encThreeDM (encList encUnary) :=
    ComputableInPolyTime.unary_range' computableInPolyTime_threeDM_q
  refine ComputableInPolyTime.allWithInput hr ?_
  have hM_arg : ComputableInPolyTime
      (fun p : ThreeDMInstance × ℕ => (validTriples p.1, p.2))
      (encPair encThreeDM encUnary) (encPair (encList encTripleU) encUnary) :=
    (computableInPolyTime_validTriples.comp (ComputableInPolyTime.fst encThreeDM encUnary)).prod
      (ComputableInPolyTime.snd encThreeDM encUnary)
  have hw := ComputableInPolyTime.unary_lt' (ComputableInPolyTime.const 0)
    (computableInPolyTime_countW.comp hM_arg)
  have hx := ComputableInPolyTime.unary_lt' (ComputableInPolyTime.const 0)
    (computableInPolyTime_countX.comp hM_arg)
  have hy := ComputableInPolyTime.unary_lt' (ComputableInPolyTime.const 0)
    (computableInPolyTime_countY.comp hM_arg)
  exact ComputableInPolyTime.bool_and.comp
    ((ComputableInPolyTime.bool_and.comp (hw.prod hx)).prod hy)

private theorem computableInPolyTime_threeDMToNMTS :
    ComputableInPolyTime threeDMToNMTS encThreeDM encNMTS := by
  have heq : threeDMToNMTS = fun I =>
      if I.q == 0 then ⟨[1], [1], [2]⟩
      else if allCoordsCovered I.q (validTriples I) then
        (fun p : ℕ × List (ℕ × (ℕ × ℕ)) => threeDMToNMTSCore p.1 p.2) (I.q, validTriples I)
      else ⟨[1], [1], [1]⟩ :=
    funext threeDMToNMTS_eq_ite
  rw [heq]
  refine ComputableInPolyTime.ite'
    (ComputableInPolyTime.unary_beq computableInPolyTime_threeDM_q (ComputableInPolyTime.const 0))
    (ComputableInPolyTime.const (⟨[1], [1], [2]⟩ : NMTSInstance)) ?_
  have hcore : ComputableInPolyTime
      (fun I : ThreeDMInstance =>
        (fun p : ℕ × List (ℕ × (ℕ × ℕ)) => threeDMToNMTSCore p.1 p.2) (I.q, validTriples I))
      encThreeDM encNMTS :=
    ComputableInPolyTime.comp' (encMid := encCoreIn) computableInPolyTime_threeDMToNMTSCore
      (computableInPolyTime_threeDM_q.prod computableInPolyTime_validTriples)
  exact ComputableInPolyTime.ite' computableInPolyTime_allCoordsCovered_valid hcore
    (ComputableInPolyTime.const (⟨[1], [1], [1]⟩ : NMTSInstance))

/-! ### Theorem 3.1 (`theorem:nmts`): Strong NP-Completeness of `NMTS` -/

/-- Theorem 3.1 (`theorem:nmts`, Garey and Johnson): Numerical Matching with Target Sums (`NMTS`)
is Strongly NP-Complete. -/
theorem NMTS_stronglyNPComplete : StronglyNPComplete encNMTS maxValNMTS NMTS := by
  refine ⟨NMTS_mem_NP, nmtsBoundPoly,
    boundedSubproblem_mem_NP NMTS_mem_NP computableInPolyTime_maxValNMTS nmtsBoundPoly, ?_⟩
  have hred : PolyTimeReducible encThreeDM encNMTS ThreeDM
      (boundedSubproblem encNMTS maxValNMTS NMTS nmtsBoundPoly) := by
    refine ⟨threeDMToNMTS, computableInPolyTime_threeDMToNMTS, fun I => ?_⟩
    simp only [mem_boundedSubproblem, maxValNMTS_threeDMToNMTS_le I, and_true]
    exact threeDMToNMTS_mem_iff I
  exact ThreeDM_npHard.trans hred

/-- Corollary: `NMTS` is NP-Complete under the canonical binary encoding `encNMTS`. -/
theorem NMTS_npComplete : NPComplete encNMTS NMTS :=
  NMTS_stronglyNPComplete.npComplete computableInPolyTime_maxValNMTS
    ⟨⟨[1], [1], [1]⟩, fun ⟨_, _, _, _, _, xs', ys', hpmx, hpmy, hzip⟩ => by
      have hx1 : xs' = [1] := List.Perm.eq_singleton hpmx
      have hy1 : ys' = [1] := List.Perm.eq_singleton hpmy
      rw [hx1, hy1] at hzip; simp at hzip⟩

end Papers.arxiv_1510_00958
