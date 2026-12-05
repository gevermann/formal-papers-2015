/-
Copyright (c) 2026 FormalPapers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Holden Lee, "Quadratic polynomials of small
   modulus cannot represent OR", arXiv:1509.08896, https://arxiv.org/abs/1509.08896. Original
   paper copyright (c) 2015 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1509_08896.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import CslibFrontier.Foundations.Data.BitString.Weight
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Exponent
import Mathlib.GroupTheory.OrderOfElement
import TauCeti.Algebra.Group.AddChar

/-!
# Low-rank quadratic polynomials have many solutions (Section 3)

This module proves all results of Section 3 of Holden Lee, *"Quadratic polynomials of small
modulus cannot represent OR"* (`arXiv:1509.08896`) unconditionally under standard Lean axioms:

* **Theorem 3.5 (`thm:davenport`)**: `davenportConst_le_log` and `davenportConst_le_logb`, proving
  `d(G) ≤ (m - 1) + m * log(|G| / m)` (in both natural and base-2 logarithm) for every nontrivial
  finite abelian group `G` of exponent `m` via iterative character-annihilation on `AddChar G ℂ`.
* **Lemma 3.6 (`lem:dav-num`)**: `card_zeroSumSolns_mul_ball_ge` (exact Hamming-ball covering bound
  for all `n`) and `card_zeroSumSolns_ge` (the `2 ^ (n - (d(G) + 1) * log₂ n)` bound for `n ≥ 2`),
  together with `lem_dav_num_one_counterexample` witnessing the `n = 1` boundary case.
* **Theorem 3.3 (`thm:2soln2`)**: `card_linearSystem_solns_ge_two` and
  `card_linearSystem_solns_ge`, bounding Boolean solutions to systems of linear equations across
  prime-power moduli `q ‖ m`.
* **Theorem 3.2 (`thm:2soln`)**: `card_quadZero_ge_two` and `card_quadZero_ge`, translating low
  Boolean rank modulo each prime power `q ‖ m` into many zeros of `f` in `{0, 1}^n`.
-/

public section

namespace Papers.arxiv_1509_08896

open Finset
open scoped DirectSum Matrix

/-! ### 1. Theorem 3.5 (`thm:davenport`): Davenport constant upper bound -/

/-- Potential function `Φ_m(x)` used to analyze greedy character annihilation:
`Φ_m(x) = x` for `x ≤ m`, and `Φ_m(x) = m + m * log(x / m)` for `x > m`. -/
private noncomputable def davenportPotential (m x : ℕ) : ℝ :=
  if x ≤ m then (x : ℝ) else (m : ℝ) + (m : ℝ) * Real.log ((x : ℝ) / (m : ℝ))

private lemma davenportPotential_mono {m : ℕ} (hm : 1 ≤ m) {x y : ℕ} (hxy : x ≤ y) :
    davenportPotential m x ≤ davenportPotential m y := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  unfold davenportPotential
  split_ifs with hx hy hy
  · exact_mod_cast hxy
  · have hxm : (x : ℝ) ≤ (m : ℝ) := by exact_mod_cast hx
    have hmy : (m : ℝ) ≤ (y : ℝ) := by exact_mod_cast (le_of_not_ge hy)
    have hlog : 0 ≤ Real.log ((y : ℝ) / (m : ℝ)) :=
      Real.log_nonneg ((one_le_div hm_pos).mpr hmy)
    nlinarith
  · omega
  · have hx_pos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (by omega : 0 < x)
    have hdiv : (x : ℝ) / (m : ℝ) ≤ (y : ℝ) / (m : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast hxy) hm_pos.le
    have hlog := Real.log_le_log (div_pos hx_pos hm_pos) hdiv
    nlinarith

private lemma davenportPotential_step {m x : ℕ} (hm : 2 ≤ m) (hx : 1 ≤ x) :
    davenportPotential m (x - (x + m - 1) / m) ≤ davenportPotential m x - 1 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  set q := (x + m - 1) / m with hq_def
  have hq_ge1 : 1 ≤ q := Nat.div_pos (by omega) (by omega)
  have hq_mul_ge : x ≤ m * q := by
    have hdiv := Nat.div_add_mod (x + m - 1) m
    rw [← hq_def] at hdiv
    have hmod : (x + m - 1) % m ≤ m - 1 := Nat.le_pred_of_lt (Nat.mod_lt _ (by omega))
    omega
  by_cases hxm : x ≤ m
  · have hq1 : q = 1 := by
      have hle : q < 2 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
      omega
    have hx' : x - q ≤ m := by omega
    unfold davenportPotential
    rw [ite_eq_left hx', ite_eq_left hxm, hq1, Nat.cast_sub hx, Nat.cast_one]
  · have hxgt : m < x := lt_of_not_ge hxm
    by_cases hxm1 : x = m + 1
    · have hq2 : q = 2 := by
        rw [hq_def, hxm1, show m + 1 + m - 1 = 2 * m by omega,
          Nat.mul_div_cancel _ (by omega)]
      have hx' : x - q = m - 1 := by omega
      have hx'le : x - q ≤ m := by omega
      unfold davenportPotential
      rw [ite_eq_left hx'le, ite_eq_right hxm, hx']
      have hlog : 0 ≤ Real.log ((x : ℝ) / (m : ℝ)) :=
        Real.log_nonneg ((one_le_div hm_pos).mpr (by exact_mod_cast hxgt.le))
      rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
      nlinarith
    · have hxge : m + 2 ≤ x := by omega
      have hq_upper : m * (q - 1) ≤ x - 1 := by
        have hle : m * q ≤ x + m - 1 := Nat.mul_div_le (x + m - 1) m
        have hsub : m * (q - 1) = m * q - m := by
          rw [Nat.mul_sub_left_distrib, mul_one]
        omega
      have hq_ge2 : 2 ≤ q := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
      have hx'ge : m ≤ x - q := by
        by_cases hq2 : q = 2
        · omega
        · have hq3 : 3 ≤ q := by omega
          have ha : 2 * m ≤ m * (q - 1) := by
            rw [mul_comm 2 m]
            exact Nat.mul_le_mul_left m (by omega)
          have hb : 2 * (q - 1) ≤ m * (q - 1) := Nat.mul_le_mul_right (q - 1) (by omega)
          have h5 : m + (q - 1) ≤ m * (q - 1) := by omega
          omega
      have hx'eq : davenportPotential m (x - q) =
          (m : ℝ) + (m : ℝ) * Real.log (((x - q : ℕ) : ℝ) / (m : ℝ)) := by
        unfold davenportPotential
        by_cases hlt : x - q ≤ m
        · have heq : x - q = m := le_antisymm hlt hx'ge
          rw [ite_eq_left hlt, heq, div_self hm_pos.ne', Real.log_one, mul_zero, add_zero]
        · rw [ite_eq_right hlt]
      rw [hx'eq]
      unfold davenportPotential
      rw [ite_eq_right hxm]
      have hx_pos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (by omega : 0 < x)
      have hx'_pos : (0 : ℝ) < ((x - q : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < x - q)
      have hq_le_x : q ≤ x := by omega
      have hratio : ((x - q : ℕ) : ℝ) / (x : ℝ) ≤ 1 - 1 / (m : ℝ) := by
        rw [Nat.cast_sub hq_le_x, sub_div, div_self hx_pos.ne']
        have h1 : 1 / (m : ℝ) ≤ (q : ℝ) / (x : ℝ) := by
          rw [div_le_div_iff₀ hm_pos hx_pos, one_mul]
          have hmul_comm : x ≤ q * m := by simpa [mul_comm] using hq_mul_ge
          exact_mod_cast hmul_comm
        linarith
      have hlog_step : Real.log (((x - q : ℕ) : ℝ) / (m : ℝ)) -
          Real.log ((x : ℝ) / (m : ℝ)) ≤ -1 / (m : ℝ) := by
        rw [← Real.log_div (div_pos hx'_pos hm_pos).ne' (div_pos hx_pos hm_pos).ne',
          div_div_div_cancel_right₀ hm_pos.ne']
        have hpos : (0 : ℝ) < ((x - q : ℕ) : ℝ) / (x : ℝ) := div_pos hx'_pos hx_pos
        have hpos2 : (0 : ℝ) < 1 - 1 / (m : ℝ) := by
          have : (1 : ℝ) / (m : ℝ) < 1 :=
            (div_lt_one hm_pos).mpr (by exact_mod_cast (by omega : 1 < m))
          linarith
        calc
          Real.log (((x - q : ℕ) : ℝ) / (x : ℝ))
              ≤ Real.log (1 - 1 / (m : ℝ)) := Real.log_le_log hpos hratio
          _ ≤ (1 - 1 / (m : ℝ)) - 1 := Real.log_le_sub_one_of_pos hpos2
          _ = -1 / (m : ℝ) := by ring
      have hmul := mul_le_mul_of_nonneg_left hlog_step hm_pos.le
      have hm_cancel : (m : ℝ) * (-1 / (m : ℝ)) = -1 := by field_simp [hm_pos.ne']
      rw [hm_cancel] at hmul
      linarith

/-- Any nonzero `m` has at most `m` complex `m`-th roots of unity. -/
private lemma exists_rootsOfUnity_finset {m : ℕ} (hm : 1 ≤ m) :
    ∃ U : Finset ℂ, U.card ≤ m ∧ (∀ z : ℂ, z ^ m = 1 → z ∈ U) ∧ ∀ z ∈ U, z ≠ 0 := by
  classical
  let P : Polynomial ℂ := Polynomial.X ^ m - 1
  have hPne : P ≠ 0 := by
    intro h0
    have hcoeff := congrArg (fun Q : Polynomial ℂ => Q.coeff m) h0
    have h1 : P.coeff m = 1 := by
      simp [P, Polynomial.coeff_X_pow, Polynomial.coeff_one, show m ≠ 0 by omega]
    rw [h1, Polynomial.coeff_zero] at hcoeff
    exact one_ne_zero hcoeff
  have hdeg : P.natDegree ≤ m := by
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · exact Polynomial.natDegree_X_pow_le m
    · simp
  refine ⟨P.roots.toFinset, ?_, ?_, ?_⟩
  · exact (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' P).trans hdeg)
  · intro z hz
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hPne, Polynomial.IsRoot.def]
    simp [P, hz]
  · intro z hz h0
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hPne, Polynomial.IsRoot.def] at hz
    simp only [P, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_one, h0, zero_pow (by omega : m ≠ 0), zero_sub, neg_eq_zero,
      one_ne_zero] at hz

/-- Pigeonhole step on characters: given nonempty `X ⊆ AddChar G ℂ` and `g : G` with `m • g = 0`,
there exists `lam : ℂ` killing at least `⌈#X / m⌉` characters in `X`. -/
private lemma exists_kill_step {G : Type*} [AddCommGroup G] {m : ℕ} (hm : 1 ≤ m)
    (g : G) (hg : m • g = 0) (X : Finset (AddChar G ℂ)) (hX : X.Nonempty) :
    ∃ (lam : ℂ) (X' : Finset (AddChar G ℂ)),
      X' ⊆ X ∧
      (∀ ψ ∈ X, ψ ∉ X' → 1 + lam * ψ g = 0) ∧
      X'.card ≤ X.card - (X.card + m - 1) / m := by
  classical
  obtain ⟨U, hUcard, hUmem, hUne⟩ := exists_rootsOfUnity_finset hm
  have hmap : ∀ ψ ∈ X, ψ g ∈ U := fun ψ _ => hUmem (ψ g) (by
    rw [← AddChar.map_nsmul_eq_pow, hg, AddChar.map_zero_eq_one])
  have hex : ∃ ζ ∈ U, (X.card + m - 1) / m ≤ (X.filter fun ψ => ψ g = ζ).card := by
    by_contra hnone
    push Not at hnone
    have hsum : X.card = ∑ ζ ∈ U, (X.filter fun ψ => ψ g = ζ).card := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext ψ
        simp only [Finset.mem_biUnion, Finset.mem_filter]
        exact ⟨fun h => ⟨ψ g, hmap ψ h, h, rfl⟩, fun ⟨_, _, h, _⟩ => h⟩
      · intro a _ b _ hab
        exact Finset.disjoint_filter.mpr fun _ _ h1 h2 => hab (h1.symm.trans h2)
    have hXpos : 1 ≤ X.card := hX.card_pos
    have hq_pos : 1 ≤ (X.card + m - 1) / m := Nat.div_pos (by omega) (by omega)
    have hlt : ∑ ζ ∈ U, (X.filter fun ψ => ψ g = ζ).card ≤
        U.card * ((X.card + m - 1) / m - 1) := by
      calc
        ∑ ζ ∈ U, (X.filter fun ψ => ψ g = ζ).card
            ≤ ∑ _ζ ∈ U, ((X.card + m - 1) / m - 1) :=
          Finset.sum_le_sum fun ζ hζ => Nat.le_sub_one_of_lt (hnone ζ hζ)
        _ = U.card * ((X.card + m - 1) / m - 1) := by simp
    have hle2 : U.card * ((X.card + m - 1) / m - 1) ≤ m * ((X.card + m - 1) / m - 1) :=
      Nat.mul_le_mul_right _ hUcard
    have hle3 : m * ((X.card + m - 1) / m - 1) < X.card := by
      have hmul : m * ((X.card + m - 1) / m) ≤ X.card + m - 1 := Nat.mul_div_le _ _
      rw [Nat.mul_sub_left_distrib, mul_one]
      have hmq : m ≤ m * ((X.card + m - 1) / m) := Nat.le_mul_of_pos_right m hq_pos
      omega
    omega
  obtain ⟨ζ, hζU, hfib⟩ := hex
  have hζne : ζ ≠ 0 := hUne ζ hζU
  let killed := X.filter fun ψ => ψ g = ζ
  refine ⟨-ζ⁻¹, X \ killed, Finset.sdiff_subset, ?_, ?_⟩
  · intro ψ hψX hψnot
    have hψk : ψ ∈ killed := by
      by_contra hnot
      exact hψnot (Finset.mem_sdiff.mpr ⟨hψX, hnot⟩)
    have hval : ψ g = ζ := (Finset.mem_filter.mp hψk).2
    rw [hval]
    field_simp [hζne]
    ring
  · rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _)]
    exact Nat.sub_le_sub_left hfib X.card

private lemma addMonoid_exponent_dvd_card (G : Type*) [AddCommGroup G] [Fintype G] :
    AddMonoid.exponent G ∣ Fintype.card G :=
  AddMonoid.exponent_dvd_of_forall_nsmul_eq_zero fun _ => card_nsmul_eq_zero

/-- **Theorem 3.5 (`thm:davenport`, natural log)**: For every nontrivial finite abelian group `G`
of exponent `m`, `d(G) ≤ (m - 1) + m * log(|G| / m)`. -/
theorem davenportConst_le_log (G : Type*) [AddCommGroup G] [Fintype G] [Nontrivial G] :
    let m := AddMonoid.exponent G
    (davenportConst G : ℝ) ≤ (m - 1 : ℝ) + (m : ℝ) * Real.log ((Fintype.card G : ℝ) / (m : ℝ)) := by
  classical
  intro m
  have hcard_dvd : m ∣ Fintype.card G := addMonoid_exponent_dvd_card G
  have hm_pos : 0 < m := Nat.pos_of_dvd_of_pos hcard_dvd Fintype.card_pos
  have hm_ge2 : 2 ≤ m := by
    by_contra hlt
    have hm1 : m = 1 := by omega
    obtain ⟨x, y, hxy⟩ := exists_pair_ne G
    have hx : m • (x - y) = 0 := AddMonoid.exponent_nsmul_eq_zero (x - y)
    rw [hm1, one_nsmul, sub_eq_zero] at hx
    exact hxy hx
  have hm_le_card : m ≤ Fintype.card G := Nat.le_of_dvd Fintype.card_pos hcard_dvd
  set B : ℝ := (m - 1 : ℝ) + (m : ℝ) * Real.log ((Fintype.card G : ℝ) / (m : ℝ))
  have hB_nonneg : 0 ≤ B := by
    have hlog : 0 ≤ Real.log ((Fintype.card G : ℝ) / (m : ℝ)) :=
      Real.log_nonneg ((one_le_div (by exact_mod_cast hm_pos)).mpr (by exact_mod_cast hm_le_card))
    have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
    nlinarith
  suffices hbound : ∀ n : ℕ, ∀ g : Fin n → G, ¬ HasNontrivialZeroSum g → (n : ℝ) ≤ B by
    by_contra hgt
    push Not at hgt
    have hd_pos : 0 < davenportConst G := by
      have : (0 : ℝ) < (davenportConst G : ℝ) := lt_of_le_of_lt hB_nonneg hgt
      exact_mod_cast this
    have hnot_prev : ¬ (∀ n : ℕ, davenportConst G - 1 < n →
        ∀ g : Fin n → G, HasNontrivialZeroSum g) := fun h => by
      have := davenportConst_le h
      omega
    push Not at hnot_prev
    obtain ⟨n, hn, g, hno⟩ := hnot_prev
    have hn_le : (n : ℝ) ≤ B := hbound n g hno
    have hdg_le_n : davenportConst G ≤ n := by omega
    have : (davenportConst G : ℝ) ≤ (n : ℝ) := by exact_mod_cast hdg_le_n
    linarith
  intro n g hno
  have hstep : ∀ k : ℕ, ∃ (X : Finset (AddChar G ℂ)) (lam : Fin k → ℂ),
      (∀ ψ : AddChar G ℂ, ψ ∉ X →
        ∃ (i : Fin k) (hi : i.1 < n), 1 + lam i * ψ (g ⟨i.1, hi⟩) = 0) ∧
      (k ≤ n → davenportPotential m X.card ≤ davenportPotential m (Fintype.card G) - (k : ℝ)) := by
    intro k
    induction k with
    | zero =>
      refine ⟨Finset.univ, Fin.elim0, fun ψ h => (h (Finset.mem_univ ψ)).elim, fun _ => ?_⟩
      simp [AddChar.card_eq]
    | succ k ih =>
      obtain ⟨X, lam, hkill, hpot⟩ := ih
      by_cases hkn : k < n
      · by_cases hXne : X.Nonempty
        · obtain ⟨lamk, X', hsub, hkill', hcard'⟩ :=
            exists_kill_step (by omega : 1 ≤ m) (g ⟨k, hkn⟩)
              (AddMonoid.exponent_nsmul_eq_zero _) X hXne
          refine ⟨X', Fin.snoc lam lamk, ?_, fun hle => ?_⟩
          · intro ψ hnot
            by_cases hψX : ψ ∈ X
            · refine ⟨Fin.last k, hkn, ?_⟩
              simpa [Fin.snoc_last] using hkill' ψ hψX hnot
            · obtain ⟨i, hin, hi⟩ := hkill ψ hψX
              refine ⟨i.castSucc, hin, ?_⟩
              simpa [Fin.snoc_castSucc] using hi
          · have hpot_k := hpot (by omega)
            have hstep1 := davenportPotential_mono (by omega : 1 ≤ m) hcard'
            have hstep2 := davenportPotential_step hm_ge2 hXne.card_pos
            push_cast
            linarith
        · rw [Finset.not_nonempty_iff_eq_empty] at hXne
          refine ⟨∅, Fin.snoc lam 0, ?_, fun hle => ?_⟩
          · intro ψ _
            obtain ⟨i, hin, hi⟩ := hkill ψ (by simp [hXne])
            exact ⟨i.castSucc, hin, by simpa [Fin.snoc_castSucc] using hi⟩
          · exfalso
            have hprod0 : ∀ ψ : AddChar G ℂ,
                ∏ i : Fin k, (1 + lam i * ψ (g ⟨i.1, lt_trans i.2 hkn⟩)) = 0 := fun ψ => by
              obtain ⟨i, _, hi⟩ := hkill ψ (by simp [hXne])
              exact Finset.prod_eq_zero (Finset.mem_univ i) hi
            have hsum0 : ∑ ψ : AddChar G ℂ,
                ∏ i : Fin k, (1 + lam i * ψ (g ⟨i.1, lt_trans i.2 hkn⟩)) = 0 :=
              Finset.sum_eq_zero fun ψ _ => hprod0 ψ
            have hexpand : ∀ ψ : AddChar G ℂ,
                ∏ i : Fin k, (1 + lam i * ψ (g ⟨i.1, lt_trans i.2 hkn⟩)) =
                  ∑ S : Finset (Fin k), (∏ i ∈ S, lam i) *
                    ψ (∑ i ∈ S, g ⟨i.1, lt_trans i.2 hkn⟩) := fun ψ => by
              rw [Finset.prod_one_add]
              refine Finset.sum_congr rfl fun S _ => ?_
              rw [Finset.prod_mul_distrib, AddChar.map_sum_eq_prod]
            simp_rw [hexpand] at hsum0
            rw [Finset.sum_comm] at hsum0
            have hterm : ∀ S : Finset (Fin k),
                ∑ ψ : AddChar G ℂ, (∏ i ∈ S, lam i) * ψ (∑ i ∈ S, g ⟨i.1, lt_trans i.2 hkn⟩) =
                  if S = ∅ then (Fintype.card G : ℂ) else 0 := fun S => by
              rw [← Finset.mul_sum, AddChar.sum_apply_eq_ite]
              by_cases hS : S = ∅
              · subst hS; simp
              · have hne : ∑ i ∈ S, g ⟨i.1, lt_trans i.2 hkn⟩ ≠ 0 := by
                  intro hzero
                  apply hno
                  let x : Cslib.BitString n := fun j =>
                    decide (∃ i ∈ S, (i : ℕ) = j.1)
                  obtain ⟨i0, hi0⟩ := Finset.nonempty_iff_ne_empty.mpr hS
                  refine ⟨x, ⟨⟨i0.1, lt_trans i0.2 hkn⟩, by
                    simp only [x, decide_eq_true_eq]; exact ⟨i0, hi0, rfl⟩⟩, ?_⟩
                  have hsub : (Finset.univ.filter fun j : Fin n => x j = true) =
                      S.image (fun i : Fin k => (⟨i.1, lt_trans i.2 hkn⟩ : Fin n)) := by
                    ext j
                    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, x,
                      decide_eq_true_eq]
                    exact ⟨fun ⟨i, hi, h⟩ => ⟨i, hi, Fin.ext h⟩,
                      fun ⟨i, hi, h⟩ => ⟨i, hi, congrArg Fin.val h⟩⟩
                  rw [← Finset.sum_filter, hsub, Finset.sum_image]
                  · exact hzero
                  · intro a _ b _ hab
                    exact Fin.ext (congrArg (Fin.val : Fin n → ℕ) hab)
                simp [hS, hne]
            simp_rw [hterm] at hsum0
            simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hsum0
            exact (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) hsum0
      · refine ⟨X, Fin.snoc lam 0, ?_, fun hle => by omega⟩
        intro ψ hnot
        obtain ⟨i, hin, hi⟩ := hkill ψ hnot
        exact ⟨i.castSucc, hin, by simpa [Fin.snoc_castSucc] using hi⟩
  obtain ⟨X, lam, hkill, hpot⟩ := hstep n
  have hXne : X.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hprod0 : ∀ ψ : AddChar G ℂ, ∏ i : Fin n, (1 + lam i * ψ (g i)) = 0 := fun ψ => by
      obtain ⟨i, _, hi⟩ := hkill ψ (by simp [hemp])
      exact Finset.prod_eq_zero (Finset.mem_univ i) hi
    have hsum0 : ∑ ψ : AddChar G ℂ, ∏ i : Fin n, (1 + lam i * ψ (g i)) = 0 :=
      Finset.sum_eq_zero fun ψ _ => hprod0 ψ
    have hexpand : ∀ ψ : AddChar G ℂ,
        ∏ i : Fin n, (1 + lam i * ψ (g i)) =
          ∑ S : Finset (Fin n), (∏ i ∈ S, lam i) * ψ (∑ i ∈ S, g i) := fun ψ => by
      rw [Finset.prod_one_add]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [Finset.prod_mul_distrib, AddChar.map_sum_eq_prod]
    simp_rw [hexpand] at hsum0
    rw [Finset.sum_comm] at hsum0
    have hterm : ∀ S : Finset (Fin n),
        ∑ ψ : AddChar G ℂ, (∏ i ∈ S, lam i) * ψ (∑ i ∈ S, g i) =
          if S = ∅ then (Fintype.card G : ℂ) else 0 := fun S => by
      rw [← Finset.mul_sum, AddChar.sum_apply_eq_ite]
      by_cases hS : S = ∅
      · subst hS; simp
      · have hne : ∑ i ∈ S, g i ≠ 0 := by
          intro hzero
          apply hno
          obtain ⟨i0, hi0⟩ := Finset.nonempty_iff_ne_empty.mpr hS
          refine ⟨fun i => decide (i ∈ S), ⟨i0, by simp [hi0]⟩, ?_⟩
          simpa [← Finset.sum_filter] using hzero
        simp [hS, hne]
    simp_rw [hterm] at hsum0
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hsum0
    exact (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) hsum0
  have h1 : (1 : ℝ) ≤ davenportPotential m X.card := by
    have hmono := davenportPotential_mono (by omega : 1 ≤ m) hXne.card_pos
    simpa [davenportPotential, show 1 ≤ m by omega] using hmono
  have hpot_n := hpot le_rfl
  have hpot_G : davenportPotential m (Fintype.card G) =
      (m : ℝ) + (m : ℝ) * Real.log ((Fintype.card G : ℝ) / (m : ℝ)) := by
    unfold davenportPotential
    by_cases heq : Fintype.card G ≤ m
    · have hcardm : Fintype.card G = m := le_antisymm heq hm_le_card
      rw [ite_eq_left heq, hcardm, div_self (by exact_mod_cast hm_pos.ne'), Real.log_one, mul_zero,
        add_zero]
    · rw [ite_eq_right heq]
  rw [hpot_G] at hpot_n
  linarith

/-- **Theorem 3.5 (`thm:davenport`, base-2 log)**: For every nontrivial finite abelian group `G`
of exponent `m`, `d(G) ≤ (m - 1) + m * log₂(|G| / m)`. -/
theorem davenportConst_le_logb (G : Type*) [AddCommGroup G] [Fintype G] [Nontrivial G] :
    let m := AddMonoid.exponent G
    (davenportConst G : ℝ) ≤
      (m - 1 : ℝ) + (m : ℝ) * Real.logb 2 ((Fintype.card G : ℝ) / (m : ℝ)) := by
  intro m
  have hlog := davenportConst_le_log G
  have hcard_dvd : m ∣ Fintype.card G := addMonoid_exponent_dvd_card G
  have hm_pos : 0 < m := Nat.pos_of_dvd_of_pos hcard_dvd Fintype.card_pos
  have hm_le : m ≤ Fintype.card G := Nat.le_of_dvd Fintype.card_pos hcard_dvd
  have hlog_nonneg : 0 ≤ Real.log ((Fintype.card G : ℝ) / (m : ℝ)) :=
    Real.log_nonneg ((one_le_div (by exact_mod_cast hm_pos)).mpr (by exact_mod_cast hm_le))
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_le1 : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hle_logb : Real.log ((Fintype.card G : ℝ) / (m : ℝ)) ≤
      Real.logb 2 ((Fintype.card G : ℝ) / (m : ℝ)) := by
    rw [Real.logb, le_div_iff₀ hlog2_pos]
    nlinarith
  have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) := by positivity
  nlinarith

/-! ### 2. Lemma 3.6 (`lem:dav-num`): Counting zero-sum solutions in `{0, 1}^n` -/

/-- The set of Boolean solutions `x ∈ {0, 1}^n` to `∑ᵢ xᵢ gᵢ = 0`. -/
@[expose] def zeroSumSolns {G : Type*} [AddCommGroup G] [DecidableEq G] {n : ℕ} (g : Fin n → G) :
    Finset (Cslib.BitString n) :=
  Finset.univ.filter fun x => (∑ i : Fin n, if x i then g i else 0) = 0

/-- Every Hamming ball of radius `d(G)` in `{0, 1}^n` contains a solution to `∑ᵢ xᵢ gᵢ = 0`. -/
theorem exists_zeroSumSoln_hammingDist_le {G : Type*} [AddCommGroup G] [Finite G] [DecidableEq G]
    {n : ℕ} (g : Fin n → G) (y : Cslib.BitString n) :
    ∃ x ∈ zeroSumSolns g, hammingDist x y ≤ davenportConst G := by
  classical
  have hne : (zeroSumSolns g).Nonempty :=
    ⟨fun _ => false, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩
  obtain ⟨x, hxmem, hmin⟩ := Finset.exists_min_image (zeroSumSolns g) (fun z => hammingDist z y) hne
  refine ⟨x, hxmem, ?_⟩
  by_contra hgt
  push Not at hgt
  let S : Finset (Fin n) := Finset.univ.filter fun i => x i ≠ y i
  have hScard : S.card = hammingDist x y := rfl
  let eS : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let h : Fin S.card → G := fun j =>
    let i := (eS j).1
    if x i = false then g i else -(g i)
  have hlt : davenportConst G < S.card := hScard.symm ▸ hgt
  obtain ⟨z, ⟨j0, hj0⟩, hzsum⟩ := hasNontrivialZeroSum_of_davenportConst_lt hlt h
  let T : Finset (Fin n) := (Finset.univ.filter fun j : Fin S.card => z j = true).image
    (fun j => (eS j).1)
  have hTne : T.Nonempty := ⟨(eS j0).1, Finset.mem_image.mpr
    ⟨j0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj0⟩, rfl⟩⟩
  have hTsub : T ⊆ S := by
    intro i hi
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
    exact (eS j).2
  let x' : Cslib.BitString n := fun i => if i ∈ T then !(x i) else x i
  have hx'sol : x' ∈ zeroSumSolns g := by
    rw [zeroSumSolns, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    have hxsum : (∑ i : Fin n, if x i then g i else 0) = 0 := (Finset.mem_filter.mp hxmem).2
    have hTsum : (∑ i ∈ T, if x i = false then g i else -(g i)) = 0 := by
      dsimp only [T]
      rw [Finset.sum_image (fun a _ b _ hab => eS.injective (Subtype.ext hab)), Finset.sum_filter]
      exact hzsum
    have hdiff : (∑ i : Fin n, if x' i then g i else 0) =
        (∑ i : Fin n, if x i then g i else 0) +
          ∑ i ∈ T, if x i = false then g i else -(g i) := by
      have hT_as_univ : ∑ i ∈ T, (if x i = false then g i else -(g i)) =
          ∑ i : Fin n, if i ∈ T then (if x i = false then g i else -(g i)) else 0 := by
        rw [Finset.sum_ite_mem, Finset.univ_inter]
      rw [hT_as_univ, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : i ∈ T
      · cases hxi : x i <;> simp [x', hi, hxi]
      · simp [x', hi]
    rw [hdiff, hxsum, hTsum, add_zero]
  have hdist_lt : hammingDist x' y < hammingDist x y := by
    have hfilt : (Finset.univ.filter fun i : Fin n => x' i ≠ y i) = S \ T := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, S]
      by_cases hi : i ∈ T
      · have hiS : x i ≠ y i := (Finset.mem_filter.mp (hTsub hi)).2
        simp [x', hi, hiS]
      · simp [x', hi]
    change (Finset.univ.filter fun i : Fin n => x' i ≠ y i).card < S.card
    rw [hfilt, Finset.card_sdiff_of_subset hTsub]
    have hTle : T.card ≤ S.card := Finset.card_le_card hTsub
    have hTpos : 0 < T.card := hTne.card_pos
    omega
  exact (not_le_of_gt hdist_lt) (hmin x' hx'sol)

/-- **Lemma 3.6 (exact covering form, all `n`)**:
`2 ^ n ≤ #(zeroSumSolns g) * ∑ k ≤ d(G), n.choose k`. -/
theorem card_zeroSumSolns_mul_ball_ge {G : Type*} [AddCommGroup G] [Finite G] [DecidableEq G]
    {n : ℕ} (g : Fin n → G) :
    2 ^ n ≤ (zeroSumSolns g).card * ∑ k ∈ Finset.range (davenportConst G + 1), n.choose k := by
  classical
  let ball : Cslib.BitString n → Finset (Cslib.BitString n) := fun x =>
    Finset.univ.filter fun y => hammingDist x y ≤ davenportConst G
  have hcover : (Finset.univ : Finset (Cslib.BitString n)) ⊆ (zeroSumSolns g).biUnion ball := by
    intro y _
    obtain ⟨x, hx, hdist⟩ := exists_zeroSumSoln_hammingDist_le g y
    exact Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdist⟩⟩
  have hball_card : ∀ x : Cslib.BitString n,
      (ball x).card = ∑ k ∈ Finset.range (davenportConst G + 1), n.choose k := fun x => by
    let e : Cslib.BitString n ≃ Cslib.BitString n :=
      { toFun := fun y i => xor (x i) (y i)
        invFun := fun z i => xor (x i) (z i)
        left_inv := fun y => funext fun i => by
          cases hx : x i <;> cases hy : y i <;> simp [hx, hy]
        right_inv := fun z => funext fun i => by
          cases hx : x i <;> cases hz : z i <;> simp [hx, hz] }
    have hbij : (ball x).card =
        (Finset.univ.filter fun z : Cslib.BitString n =>
          Cslib.BitString.weight z ≤ davenportConst G).card := by
      refine Finset.card_bij (fun y _ => e y) ?_ ?_ ?_
      · intro y hy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, ball] at hy ⊢
        have hwt : Cslib.BitString.weight (e y) = hammingDist x y := by
          change (Finset.univ.filter fun i => xor (x i) (y i) = true).card =
            (Finset.univ.filter fun i => x i ≠ y i).card
          refine congrArg Finset.card (Finset.filter_congr fun i _ => ?_)
          cases x i <;> cases y i <;> decide
        rw [hwt]; exact hy
      · intro y₁ _ y₂ _ h; exact e.injective h
      · intro z hz
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
        refine ⟨e.symm z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.apply_symm_apply z⟩
        have hwt : hammingDist x (e.symm z) = Cslib.BitString.weight z := by
          change (Finset.univ.filter fun i => x i ≠ xor (x i) (z i)).card =
            (Finset.univ.filter fun i => z i = true).card
          refine congrArg Finset.card (Finset.filter_congr fun i _ => ?_)
          cases x i <;> cases z i <;> decide
        rw [hwt]; exact hz
    rw [hbij, Cslib.BitString.card_filter_weight_le, Fintype.card_fin]
  have h1 : (Finset.univ : Finset (Cslib.BitString n)).card ≤
      ((zeroSumSolns g).biUnion ball).card := Finset.card_le_card hcover
  have h2 : ((zeroSumSolns g).biUnion ball).card ≤ ∑ x ∈ zeroSumSolns g, (ball x).card :=
    Finset.card_biUnion_le
  have h3 : (Finset.univ : Finset (Cslib.BitString n)).card = 2 ^ n := by
    rw [Finset.card_univ, card_bitString]
  rw [h3] at h1
  refine h1.trans (h2.trans ?_)
  simp [hball_card]

private lemma choose_le_pow_nat (n k : ℕ) : n.choose k ≤ n ^ k := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    cases n with
    | zero => simp
    | succ m =>
      have hle : (m + 1).choose (k + 1) * (k + 1) ≤ (m + 1) * (m + 1) ^ k := by
        rw [← Nat.add_one_mul_choose_eq]
        have hch : m.choose k ≤ (m + 1) ^ k :=
          (Nat.choose_le_choose k (Nat.le_succ m)).trans (ih (m + 1))
        exact Nat.mul_le_mul_left (m + 1) hch
      calc
        (m + 1).choose (k + 1) ≤ (m + 1).choose (k + 1) * (k + 1) :=
          Nat.le_mul_of_pos_right _ (Nat.succ_pos k)
        _ ≤ (m + 1) * (m + 1) ^ k := hle
        _ = (m + 1) ^ (k + 1) := by rw [pow_succ']

private lemma sum_choose_le_pow {n d : ℕ} (hn : 2 ≤ n) :
    ∑ k ∈ Finset.range (d + 1), n.choose k ≤ n ^ (d + 1) := by
  have hgeom : (∑ k ∈ Finset.range (d + 1), n ^ k) * (n - 1) = n ^ (d + 1) - 1 := by
    induction d with
    | zero => simp
    | succ d ih =>
      rw [Finset.sum_range_succ, add_mul, ih]
      have hpow : 1 ≤ n ^ (d + 1) := Nat.one_le_pow _ _ (by omega)
      have hmul : n ^ (d + 1) * (n - 1) = n ^ (d + 1 + 1) - n ^ (d + 1) := by
        rw [Nat.mul_sub_left_distrib, mul_one, ← pow_succ]
      have hpow2 : n ^ (d + 1) ≤ n ^ (d + 1 + 1) :=
        Nat.pow_le_pow_right (by omega) (Nat.le_succ _)
      rw [hmul]
      omega
  have h1 : ∑ k ∈ Finset.range (d + 1), n.choose k ≤ ∑ k ∈ Finset.range (d + 1), n ^ k :=
    Finset.sum_le_sum fun k _ => choose_le_pow_nat n k
  have h2 : (n - 1) * ∑ k ∈ Finset.range (d + 1), n ^ k ≤ n ^ (d + 1) := by
    rw [mul_comm, hgeom]; exact Nat.sub_le _ _
  calc
    ∑ k ∈ Finset.range (d + 1), n.choose k
        ≤ ∑ k ∈ Finset.range (d + 1), n ^ k := h1
    _ ≤ (n - 1) * ∑ k ∈ Finset.range (d + 1), n ^ k := Nat.le_mul_of_pos_left _ (by omega)
    _ ≤ n ^ (d + 1) := h2

/-- **Lemma 3.6 (`lem:dav-num`, `n ≥ 2`)**: The number of Boolean solutions to `∑ᵢ xᵢ gᵢ = 0`
in `{0, 1}^n` is at least `2 ^ (n - (d(G) + 1) * log₂ n)`. -/
theorem card_zeroSumSolns_ge {G : Type*} [AddCommGroup G] [Finite G] [DecidableEq G]
    {n : ℕ} (hn : 2 ≤ n) (g : Fin n → G) :
    (2 : ℝ) ^ ((n : ℝ) - ((davenportConst G : ℝ) + 1) * Real.logb 2 (n : ℝ)) ≤
      ((zeroSumSolns g).card : ℝ) := by
  have hball := card_zeroSumSolns_mul_ball_ge g
  have hchoose : ∑ k ∈ Finset.range (davenportConst G + 1), n.choose k ≤
      n ^ (davenportConst G + 1) := sum_choose_le_pow hn
  have hmul : (2 : ℝ) ^ n ≤ ((zeroSumSolns g).card : ℝ) * (n : ℝ) ^ (davenportConst G + 1) := by
    exact_mod_cast hball.trans (Nat.mul_le_mul_left _ hchoose)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hrpow : (2 : ℝ) ^ (((davenportConst G : ℝ) + 1) * Real.logb 2 (n : ℝ)) =
      (n : ℝ) ^ (davenportConst G + 1) := by
    rw [mul_comm, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      Real.rpow_logb (by norm_num) (by norm_num) hn_pos]
    norm_cast
  rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_natCast, hrpow]
  exact (div_le_iff₀ (pow_pos hn_pos _)).mpr hmul

/-- **Compiling counterexample to Lemma 3.6 (`or_poly.tex:222-233`) at `n = 1`**:
For `G = ZMod 2`, `n = 1`, and `g = ![1]`, `d(G) = 1`, there is only `1` solution (`x = ![false]`),
while `2 ^ (1 - (1 + 1) * log₂ 1) = 2 > 1`. -/
theorem lem_dav_num_one_counterexample :
    let g : Fin 1 → ZMod 2 := ![1]
    (zeroSumSolns g).card = 1 ∧
      ((zeroSumSolns g).card : ℝ) <
        (2 : ℝ) ^ ((1 : ℝ) - ((davenportConst (ZMod 2) : ℝ) + 1) * Real.logb 2 (1 : ℝ)) := by
  intro g
  have hcard : (zeroSumSolns g).card = 1 := by
    have hset : zeroSumSolns g = {fun _ => false} := by
      ext x
      simp only [zeroSumSolns, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton, Fin.sum_univ_one]
      cases hx : x 0 with
      | false =>
        have : x = fun _ => false := funext fun i => by fin_cases i; exact hx
        simp [this]
      | true =>
        have hne : x ≠ fun _ => false := fun h => by
          have := congrFun h 0; simp [hx] at this
        simp [g, hne]
    rw [hset, Finset.card_singleton]
  refine ⟨hcard, ?_⟩
  rw [hcard, Real.logb_one, mul_zero, sub_zero, Real.rpow_one]
  norm_num

/-! ### 3. Theorem 3.3 (`thm:2soln2`) and Theorem 3.2 (`thm:2soln`) -/

/-- Prime-power component `p ^ (m.factorization p)` for `p ∈ m.primeFactors`. -/
@[expose] def primePowMod (m p : ℕ) : ℕ := p ^ (m.factorization p)

theorem primePowMod_eq (m p : ℕ) : primePowMod m p = p ^ (m.factorization p) := rfl

/-- The set of Boolean solutions `x ∈ {0, 1}^n` to a system of linear equations over `ZMod q`
indexed by prime powers `q ‖ m`. -/
@[expose] def linearSystemSolns {n m : ℕ} (r : m.primeFactors → ℕ)
    (v : ∀ p : m.primeFactors, Fin (r p) → Fin n → ZMod (primePowMod m p.1)) :
    Finset (Cslib.BitString n) :=
  Finset.univ.filter fun x =>
    ∀ (p : m.primeFactors) (j : Fin (r p)),
      v p j ⬝ᵥ bitVec (ZMod (primePowMod m p.1)) x = 0

/-- Core Davenport bound for `G = ∀ p : m.primeFactors, Fin (r p) → ZMod (primePowMod m p)`. -/
private lemma davenportConst_primePowProd_le {m : ℕ} (hm : 2 ≤ m) (r : m.primeFactors → ℕ)
    (hr : 1 ≤ ∑ p : m.primeFactors, r p) :
    let G := ∀ p : m.primeFactors, Fin (r p) → ZMod (primePowMod m p.1)
    have : Finite G := by
      have : ∀ p : m.primeFactors, NeZero (primePowMod m p.1) := fun p =>
        ⟨pow_ne_zero _ (Nat.prime_of_mem_primeFactors p.2).ne_zero⟩
      infer_instance
    (davenportConst G : ℝ) + 1 ≤
      (m : ℝ) * ((∑ p : m.primeFactors, r p : ℕ) : ℝ) * Real.logb 2 (m : ℝ) := by
  classical
  intro G
  have hNZ : ∀ p : m.primeFactors, NeZero (primePowMod m p.1) := fun p =>
    ⟨pow_ne_zero _ (Nat.prime_of_mem_primeFactors p.2).ne_zero⟩
  have hex_p : ∃ p : m.primeFactors, 0 < r p := by
    by_contra h0
    push Not at h0
    have hsum0 : ∑ p : m.primeFactors, r p = 0 :=
      Finset.sum_eq_zero fun p _ => Nat.le_zero.mp (h0 p)
    omega
  obtain ⟨p0, hp0⟩ := hex_p
  have hp0_ge2 : 2 ≤ primePowMod m p0.1 := by
    have hprime : p0.1.Prime := Nat.prime_of_mem_primeFactors p0.2
    have hfac : 1 ≤ m.factorization p0.1 :=
      Nat.Prime.factorization_pos_of_dvd hprime (by omega) (Nat.dvd_of_mem_primeFactors p0.2)
    calc
      2 ≤ p0.1 := hprime.two_le
      _ = p0.1 ^ 1 := (pow_one _).symm
      _ ≤ p0.1 ^ m.factorization p0.1 := Nat.pow_le_pow_right hprime.pos hfac
  have : Nontrivial (ZMod (primePowMod m p0.1)) := ZMod.nontrivial_iff.mpr (by omega)
  have hNontrivG : Nontrivial G := by
    refine ⟨⟨0, fun p _ => if h : p = p0 then h ▸ (1 : ZMod (primePowMod m p0.1)) else 0, ?_⟩⟩
    intro heq
    have := congrFun (congrFun heq p0) ⟨0, hp0⟩
    simp only [↓reduceDIte] at this
    exact zero_ne_one this
  have hdav := davenportConst_le_log G
  set e := AddMonoid.exponent G with he_def
  have he_dvd_m : e ∣ m := by
    refine AddMonoid.exponent_dvd_of_forall_nsmul_eq_zero fun x => ?_
    funext p j
    change m • x p j = 0
    rw [nsmul_eq_mul]
    have hdvd : primePowMod m p.1 ∣ m := Nat.ordProj_dvd m p.1
    have hm0 : (m : ZMod (primePowMod m p.1)) = 0 :=
      (ZMod.natCast_eq_zero_iff m (primePowMod m p.1)).mpr hdvd
    rw [hm0, zero_mul]
  have he_le_m : e ≤ m := Nat.le_of_dvd (by omega) he_dvd_m
  have he_pos : 0 < e := Nat.pos_of_dvd_of_pos he_dvd_m (by omega)
  have he_ge2 : 2 ≤ e := by
    by_contra hlt
    have he1 : e = 1 := by omega
    obtain ⟨x, y, hxy⟩ := exists_pair_ne G
    have hx : e • (x - y) = 0 := AddMonoid.exponent_nsmul_eq_zero (x - y)
    rw [he1, one_nsmul, sub_eq_zero] at hx
    exact hxy hx
  set R := ∑ p : m.primeFactors, r p
  have hcardG : Fintype.card G ≤ m ^ R := by
    have hpi : Fintype.card G =
        ∏ p : m.primeFactors, Fintype.card (Fin (r p) → ZMod (primePowMod m p.1)) :=
      Fintype.card_pi
    rw [hpi]
    have hprod : ∏ p : m.primeFactors, Fintype.card (Fin (r p) → ZMod (primePowMod m p.1)) =
        ∏ p : m.primeFactors, (primePowMod m p.1) ^ (r p) :=
      Finset.prod_congr rfl fun p _ => by rw [Fintype.card_fun, Fintype.card_fin, ZMod.card]
    rw [hprod]
    calc
      ∏ p : m.primeFactors, (primePowMod m p.1) ^ (r p)
          ≤ ∏ p : m.primeFactors, m ^ (r p) :=
        Finset.prod_le_prod fun p _ =>
          Nat.pow_le_pow_left (Nat.le_of_dvd (by omega) (Nat.ordProj_dvd m p.1)) _
      _ = m ^ R := by rw [Finset.prod_pow_eq_pow_sum]
  have he_pos_r : (0 : ℝ) < (e : ℝ) := by exact_mod_cast he_pos
  have hm_pos_r : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hcard_pos_r : (0 : ℝ) < (Fintype.card G : ℝ) := by exact_mod_cast Fintype.card_pos (α := G)
  have he_le_m_r : (e : ℝ) ≤ (m : ℝ) := by exact_mod_cast he_le_m
  have hstep1 : (e : ℝ) + (e : ℝ) * Real.log ((Fintype.card G : ℝ) / (e : ℝ)) ≤
      (e : ℝ) * (1 + (R : ℝ) * Real.log (m : ℝ) - Real.log (e : ℝ)) := by
    have hlogG : Real.log ((Fintype.card G : ℝ) / (e : ℝ)) ≤
        (R : ℝ) * Real.log (m : ℝ) - Real.log (e : ℝ) := by
      rw [Real.log_div hcard_pos_r.ne' he_pos_r.ne']
      have hle : Real.log (Fintype.card G : ℝ) ≤ Real.log ((m : ℝ) ^ R) :=
        Real.log_le_log hcard_pos_r (by exact_mod_cast hcardG)
      rw [Real.log_pow] at hle
      linarith
    nlinarith
  have hstep2 : (e : ℝ) * (1 + (R : ℝ) * Real.log (m : ℝ) - Real.log (e : ℝ)) ≤
      (m : ℝ) * (1 + ((R : ℝ) - 1) * Real.log (m : ℝ)) := by
    have hlog_me : Real.log ((m : ℝ) / (e : ℝ)) ≤ (m : ℝ) / (e : ℝ) - 1 :=
      Real.log_le_sub_one_of_pos (div_pos hm_pos_r he_pos_r)
    rw [Real.log_div hm_pos_r.ne' he_pos_r.ne'] at hlog_me
    have he_mul : (e : ℝ) * (Real.log (m : ℝ) - Real.log (e : ℝ)) ≤ (m : ℝ) - (e : ℝ) := by
      have := mul_le_mul_of_nonneg_left hlog_me he_pos_r.le
      have hmul : (e : ℝ) * ((m : ℝ) / (e : ℝ) - 1) = (m : ℝ) - (e : ℝ) := by
        field_simp [he_pos_r.ne']
      linarith
    have hR1 : (0 : ℝ) ≤ (R : ℝ) - 1 := by
      have : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hr
      linarith
    have hlogm : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ m))
    have hdiff : (m : ℝ) * (1 + ((R : ℝ) - 1) * Real.log (m : ℝ)) -
        (e : ℝ) * (1 + (R : ℝ) * Real.log (m : ℝ) - Real.log (e : ℝ)) =
        ((m : ℝ) - (e : ℝ) - (e : ℝ) * (Real.log (m : ℝ) - Real.log (e : ℝ))) +
        ((m : ℝ) - (e : ℝ)) * (((R : ℝ) - 1) * Real.log (m : ℝ)) := by ring
    have hterm2 : 0 ≤ ((m : ℝ) - (e : ℝ)) * (((R : ℝ) - 1) * Real.log (m : ℝ)) :=
      mul_nonneg (by linarith) (mul_nonneg hR1 hlogm)
    linarith
  have hstep3 : 1 + ((R : ℝ) - 1) * Real.log (m : ℝ) ≤ (R : ℝ) * Real.logb 2 (m : ℝ) := by
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog2_le1 : Real.log 2 ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hlogb_ge1 : 1 ≤ Real.logb 2 (m : ℝ) := by
      rw [Real.logb, one_le_div hlog2_pos]
      exact Real.log_le_log (by norm_num) (by exact_mod_cast hm)
    have hlog_le_logb : Real.log (m : ℝ) ≤ Real.logb 2 (m : ℝ) := by
      rw [Real.logb, le_div_iff₀ hlog2_pos]
      have hlogm : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ m))
      nlinarith
    have hR1 : (0 : ℝ) ≤ (R : ℝ) - 1 := by
      have : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hr
      linarith
    nlinarith
  have hmul3 := mul_le_mul_of_nonneg_left hstep3 hm_pos_r.le
  linarith

/-- **Theorem 3.3 (`thm:2soln2`, Part 1)**: If `n ≥ m * r * log₂ m` (with `m ≥ 2` and `n ≥ 1`),
a system of `r = ∑_{q ‖ m} r_q` linear equations modulo prime powers `q ‖ m` has at least `2`
solutions in `{0, 1}^n`. -/
theorem card_linearSystem_solns_ge_two {n m : ℕ} (hm : 2 ≤ m) (hn1 : 1 ≤ n)
    (r : m.primeFactors → ℕ)
    (v : ∀ p : m.primeFactors, Fin (r p) → Fin n → ZMod (primePowMod m p.1))
    (hn : (m : ℝ) * ((∑ p : m.primeFactors, r p : ℕ) : ℝ) * Real.logb 2 (m : ℝ) ≤ (n : ℝ)) :
    2 ≤ (linearSystemSolns r v).card := by
  classical
  by_cases hr0 : ∑ p : m.primeFactors, r p = 0
  · have hall : linearSystemSolns r v = Finset.univ := by
      ext x
      simp only [linearSystemSolns, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      intro p j
      have hrp : r p = 0 :=
        Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ p)).trans hr0.le)
      exact (Nat.not_lt_zero j.1 (by omega)).elim
    rw [hall, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
    exact le_trans (by norm_num : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by norm_num) hn1)
  · have : ∀ p : m.primeFactors, NeZero (primePowMod m p.1) := fun p =>
      ⟨pow_ne_zero _ (Nat.prime_of_mem_primeFactors p.2).ne_zero⟩
    let G := ∀ p : m.primeFactors, Fin (r p) → ZMod (primePowMod m p.1)
    have hbound := davenportConst_primePowProd_le hm r (Nat.one_le_iff_ne_zero.mpr hr0)
    have hdlt : davenportConst G < n := by
      have : (davenportConst G : ℝ) < (n : ℝ) := by linarith
      exact_mod_cast this
    let g : Fin n → G := fun i p j => v p j i
    obtain ⟨x, ⟨i0, hi0⟩, hsum⟩ := hasNontrivialZeroSum_of_davenportConst_lt hdlt g
    have hmem_zero : (fun _ : Fin n => false) ∈ linearSystemSolns r v := by
      simp [linearSystemSolns, bitVec_apply, Cslib.BitString.bitVal, dotProduct]
    have hmem_x : x ∈ linearSystemSolns r v := by
      simp only [linearSystemSolns, Finset.mem_filter, Finset.mem_univ, true_and]
      intro p j
      have hcoord : (∑ i : Fin n, if x i = true then v p j i else 0) = 0 := by
        have h1 := congrFun (congrFun hsum p) j
        rw [Finset.sum_apply, Finset.sum_apply] at h1
        have hterm : ∀ i : Fin n,
            (if x i = true then g i else (0 : G)) p j = if x i = true then v p j i else 0 :=
          fun i => by cases x i <;> rfl
        change (∑ i : Fin n, (if x i = true then g i else (0 : G)) p j) = 0 at h1
        simpa only [hterm] using h1
      rw [← hcoord]
      simp only [dotProduct, bitVec_apply, Cslib.BitString.bitVal]
      refine Finset.sum_congr rfl fun i _ => by cases x i <;> simp
    have hne : x ≠ (fun _ : Fin n => false) := fun h => by
      have := congrFun h i0; simp [hi0] at this
    have hpair : ({x, fun _ : Fin n => false} : Finset (Cslib.BitString n)) ⊆
        linearSystemSolns r v := by
      intro y hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl <;> assumption
    calc
      2 = ({x, fun _ : Fin n => false} : Finset (Cslib.BitString n)).card :=
        (Finset.card_pair hne).symm
      _ ≤ (linearSystemSolns r v).card := Finset.card_le_card hpair

/-- **Theorem 3.3 (`thm:2soln2`, Part 2)**: For `m ≥ 2` and `n ≥ 2`, the number of Boolean
solutions to the linear system is at least `2 ^ (n - m * r * log₂ m * log₂ n)`. -/
theorem card_linearSystem_solns_ge {n m : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    (r : m.primeFactors → ℕ)
    (v : ∀ p : m.primeFactors, Fin (r p) → Fin n → ZMod (primePowMod m p.1)) :
    (2 : ℝ) ^ ((n : ℝ) - (m : ℝ) * ((∑ p : m.primeFactors, r p : ℕ) : ℝ) *
        Real.logb 2 (m : ℝ) * Real.logb 2 (n : ℝ)) ≤
      ((linearSystemSolns r v).card : ℝ) := by
  classical
  by_cases hr0 : ∑ p : m.primeFactors, r p = 0
  · have hall : linearSystemSolns r v = Finset.univ := by
      ext x
      simp only [linearSystemSolns, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      intro p j
      have hrp : r p = 0 :=
        Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ p)).trans hr0.le)
      exact (Nat.not_lt_zero j.1 (by omega)).elim
    rw [hr0, Nat.cast_zero, mul_zero, zero_mul, zero_mul, sub_zero, Real.rpow_natCast, hall,
      Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
    norm_cast
  · have : ∀ p : m.primeFactors, NeZero (primePowMod m p.1) := fun p =>
      ⟨pow_ne_zero _ (Nat.prime_of_mem_primeFactors p.2).ne_zero⟩
    let G := ∀ p : m.primeFactors, Fin (r p) → ZMod (primePowMod m p.1)
    let g : Fin n → G := fun i p j => v p j i
    have heq : linearSystemSolns r v = zeroSumSolns g := by
      ext x
      simp only [linearSystemSolns, zeroSumSolns, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hx
        funext p j
        rw [Finset.sum_apply, Finset.sum_apply]
        change (∑ i : Fin n, (if x i = true then g i else (0 : G)) p j) = 0
        rw [← hx p j]
        simp only [dotProduct, bitVec_apply, Cslib.BitString.bitVal]
        refine Finset.sum_congr rfl fun i _ => by
          cases x i
          · simp only [Bool.false_eq_true, ↓reduceIte, mul_zero]; rfl
          · simp [g]
      · intro hx p j
        have hcoord : (∑ i : Fin n, if x i = true then v p j i else 0) = 0 := by
          have h1 := congrFun (congrFun hx p) j
          rw [Finset.sum_apply, Finset.sum_apply] at h1
          have hterm : ∀ i : Fin n,
              (if x i = true then g i else (0 : G)) p j = if x i = true then v p j i else 0 :=
            fun i => by cases x i <;> rfl
          change (∑ i : Fin n, (if x i = true then g i else (0 : G)) p j) = 0 at h1
          simpa only [hterm] using h1
        rw [← hcoord]
        simp only [dotProduct, bitVec_apply, Cslib.BitString.bitVal]
        refine Finset.sum_congr rfl fun i _ => by cases x i <;> simp
    rw [heq]
    have hdav_num := card_zeroSumSolns_ge hn g
    have hbound := davenportConst_primePowProd_le hm r (Nat.one_le_iff_ne_zero.mpr hr0)
    have hlogn : 0 ≤ Real.logb 2 (n : ℝ) :=
      Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1 ≤ n))
    refine le_trans ?_ hdav_num
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    nlinarith

/-- Reduce a `ZMod m`-valued Boolean function modulo a prime power `q ‖ m`. -/
@[expose] def modPrimePow {n m : ℕ} (f : Cslib.BitString n → ZMod m) (p : m.primeFactors) :
    Cslib.BitString n → ZMod (primePowMod m p.1) :=
  fun x => ZMod.castHom (Nat.ordProj_dvd m p.1) (ZMod (primePowMod m p.1)) (f x)

theorem modPrimePow_apply {n m : ℕ} (f : Cslib.BitString n → ZMod m) (p : m.primeFactors)
    (x : Cslib.BitString n) :
    modPrimePow f p x = ZMod.castHom (Nat.ordProj_dvd m p.1) (ZMod (primePowMod m p.1)) (f x) :=
  rfl

/-- Chinese remainder check: an element of `ZMod m` is `0` iff it reduces to `0` modulo every
maximal prime power `q ‖ m`. -/
private lemma zmod_eq_zero_of_forall_primePow {m : ℕ} (hm : 1 ≤ m) (a : ZMod m)
    (h : ∀ p : m.primeFactors,
      ZMod.castHom (Nat.ordProj_dvd m p.1) (ZMod (primePowMod m p.1)) a = 0) :
    a = 0 := by
  have : NeZero m := ⟨by omega⟩
  rw [← ZMod.natCast_zmod_val a, ZMod.natCast_eq_zero_iff]
  have hprod : ∏ p ∈ m.primeFactors, primePowMod m p = m := by
    have hfac := Nat.factorization_prod_pow_eq_self (f := m.factorization) (fun p hp =>
      Nat.prime_of_mem_primeFactors (Nat.support_factorization m ▸ hp))
    have hne : m.factorization.prod (· ^ ·) ≠ 0 := by
      rw [Finsupp.prod]
      exact Finset.prod_ne_zero_iff.mpr fun p hp =>
        pow_ne_zero _ (Nat.prime_of_mem_primeFactors (Nat.support_factorization m ▸ hp)).ne_zero
    have heq := Nat.factorization_inj hne (by omega : m ≠ 0) hfac
    simpa [Finsupp.prod, primePowMod, Nat.support_factorization] using heq
  have hdvd_prod : (∏ p ∈ m.primeFactors, primePowMod m p) ∣ a.val := by
    have haux : ∀ s : Finset ℕ, s ⊆ m.primeFactors → (∏ p ∈ s, primePowMod m p) ∣ a.val := by
      intro s
      induction s using Finset.induction with
      | empty => intro _; simp
      | insert q s hq ih =>
        intro hsub
        rw [Finset.prod_insert hq]
        have hqm : q ∈ m.primeFactors := hsub (Finset.mem_insert_self q s)
        have hs : s ⊆ m.primeFactors := (Finset.subset_insert q s).trans hsub
        have hdvdq : primePowMod m q ∣ a.val := by
          have h0 := h ⟨q, hqm⟩
          rw [← ZMod.natCast_zmod_val a, map_natCast, ZMod.natCast_eq_zero_iff] at h0
          exact h0
        have hcop : Nat.Coprime (primePowMod m q) (∏ p ∈ s, primePowMod m p) :=
          Nat.Coprime.prod_right fun p hp =>
            ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hqm)
              (Nat.prime_of_mem_primeFactors (hs hp))).mpr (fun heq => hq (heq ▸ hp))).pow _ _
        exact hcop.mul_dvd_of_dvd_of_dvd hdvdq (ih hs)
    exact haux m.primeFactors Finset.Subset.rfl
  rwa [hprod] at hdvd_prod

/-- Reduction of `f` by bit-flipping around a zero `x₀` produces linear forms whose common Boolean
solutions map injectively into zeros of `f`. -/
private lemma exists_linearSystem_sub_zeros {n m : ℕ} (hm : 2 ≤ m)
    (f : Cslib.BitString n → ZMod m) {x₀ : Cslib.BitString n} (hx₀ : f x₀ = 0) :
    ∃ v : ∀ p : m.primeFactors,
        Fin (boolRank (modPrimePow f p)) → Fin n → ZMod (primePowMod m p.1),
      (linearSystemSolns (fun p => boolRank (modPrimePow f p)) v).card ≤
        (Finset.univ.filter fun x : Cslib.BitString n => f x = 0).card := by
  classical
  have hfac : ∀ p : m.primeFactors,
      ∃ (u : Fin (boolRank (modPrimePow f p)) → Fin n → ZMod (primePowMod m p.1))
        (F : (Fin (boolRank (modPrimePow f p)) → ZMod (primePowMod m p.1)) →
          ZMod (primePowMod m p.1)),
        ∀ x : Cslib.BitString n,
          modPrimePow f p x = F (fun i => u i ⬝ᵥ bitVec (ZMod (primePowMod m p.1)) x) := fun p =>
    factorsThroughBoolLinear_boolRank
      (Nat.one_le_pow _ _ (Nat.prime_of_mem_primeFactors p.2).pos) (modPrimePow f p)
  choose u F hF using hfac
  let v : ∀ p : m.primeFactors,
      Fin (boolRank (modPrimePow f p)) → Fin n → ZMod (primePowMod m p.1) :=
    fun p j i => if x₀ i then -(u p j i) else u p j i
  refine ⟨v, ?_⟩
  let flip : Cslib.BitString n ≃ Cslib.BitString n :=
    { toFun := fun y i => xor (x₀ i) (y i)
      invFun := fun x i => xor (x₀ i) (x i)
      left_inv := fun y => funext fun i => by
        cases hx : x₀ i <;> cases hy : y i <;> simp [hx, hy]
      right_inv := fun x => funext fun i => by
        cases hx : x₀ i <;> cases hxi : x i <;> simp [hx, hxi] }
  refine Finset.card_le_card_of_injOn flip ?_ (fun _ _ _ _ h => flip.injective h)
  intro y hy
  simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
  refine zmod_eq_zero_of_forall_primePow (by omega) (f (flip y)) fun p => ?_
  change modPrimePow f p (flip y) = 0
  have hfx0 : modPrimePow f p x₀ = 0 := by simp [modPrimePow, hx₀]
  rw [← hfx0, hF p (flip y), hF p x₀]
  congr 1
  funext j
  have hyj : v p j ⬝ᵥ bitVec (ZMod (primePowMod m p.1)) y = 0 :=
    (Finset.mem_filter.mp hy).2 p j
  have hdot : u p j ⬝ᵥ bitVec (ZMod (primePowMod m p.1)) (flip y) =
      u p j ⬝ᵥ bitVec (ZMod (primePowMod m p.1)) x₀ +
        v p j ⬝ᵥ bitVec (ZMod (primePowMod m p.1)) y := by
    simp only [dotProduct, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    cases hx : x₀ i <;> cases hyi : y i <;>
      simp [flip, v, hx, hyi, bitVec_apply, Cslib.BitString.bitVal]
  rw [hdot, hyj, add_zero]

/-- **Theorem 3.2 (`thm:2soln`, Part 1)**: Let `f : {0, 1}^n → ZMod m` (`m ≥ 2`) have a zero in
`{0, 1}^n`, and let `r = ∑_{q ‖ m} brank(f mod q)`. If `n ≥ m * r * log₂ m` (and `n ≥ 1`), then
`f` has at least `2` zeros in `{0, 1}^n`. -/
theorem card_quadZero_ge_two {n m : ℕ} (hm : 2 ≤ m) (hn1 : 1 ≤ n)
    (f : Cslib.BitString n → ZMod m) (hzero : ∃ x₀ : Cslib.BitString n, f x₀ = 0)
    (hn : (m : ℝ) * ((∑ p : m.primeFactors, boolRank (modPrimePow f p) : ℕ) : ℝ) *
        Real.logb 2 (m : ℝ) ≤ (n : ℝ)) :
    2 ≤ (Finset.univ.filter fun x : Cslib.BitString n => f x = 0).card := by
  classical
  obtain ⟨x₀, hx₀⟩ := hzero
  obtain ⟨v, hle⟩ := exists_linearSystem_sub_zeros hm f hx₀
  exact (card_linearSystem_solns_ge_two hm hn1 (fun p => boolRank (modPrimePow f p)) v hn).trans hle

/-- **Theorem 3.2 (`thm:2soln`, Part 2)**: Under the same hypotheses with `n ≥ 2`, `f` has at least
`2 ^ (n - m * r * log₂ m * log₂ n)` zeros in `{0, 1}^n`. -/
theorem card_quadZero_ge {n m : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    (f : Cslib.BitString n → ZMod m) (hzero : ∃ x₀ : Cslib.BitString n, f x₀ = 0) :
    (2 : ℝ) ^ ((n : ℝ) - (m : ℝ) *
        ((∑ p : m.primeFactors, boolRank (modPrimePow f p) : ℕ) : ℝ) *
        Real.logb 2 (m : ℝ) * Real.logb 2 (n : ℝ)) ≤
      ((Finset.univ.filter fun x : Cslib.BitString n => f x = 0).card : ℝ) := by
  classical
  obtain ⟨x₀, hx₀⟩ := hzero
  obtain ⟨v, hle⟩ := exists_linearSystem_sub_zeros hm f hx₀
  exact (card_linearSystem_solns_ge hm hn (fun p => boolRank (modPrimePow f p)) v).trans
    (by exact_mod_cast hle)

/-- **Compiling counterexample to Theorems 3.2 and 3.3 (`or_poly.tex:177-202`) at `n = 1`**:
For `m = 2`, `n = 1`, `f(x₀) = x₀` (so `r = brank(f) = 1`), `f` has only `1` zero (`x = ![false]`),
while `2 ^ (1 - 2 * 1 * log₂ 2 * log₂ 1) = 2 > 1`. -/
theorem thm_2soln_one_counterexample :
    let f : Cslib.BitString 1 → ZMod 2 := fun x => bitVec (ZMod 2) x 0
    f (fun _ => false) = 0 ∧
      (Finset.univ.filter fun x : Cslib.BitString 1 => f x = 0).card = 1 ∧
      ((Finset.univ.filter fun x : Cslib.BitString 1 => f x = 0).card : ℝ) <
        (2 : ℝ) ^ ((1 : ℝ) - (2 : ℝ) *
          ((∑ p : (2 : ℕ).primeFactors, boolRank (modPrimePow f p) : ℕ) : ℝ) *
          Real.logb 2 (2 : ℝ) * Real.logb 2 (1 : ℝ)) := by
  intro f
  have h0 : f (fun _ => false) = 0 := rfl
  have hcard : (Finset.univ.filter fun x : Cslib.BitString 1 => f x = 0).card = 1 := by
    have hset : (Finset.univ.filter fun x : Cslib.BitString 1 => f x = 0) = {fun _ => false} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      cases hx : x 0 with
      | false =>
        have : x = fun _ => false := funext fun i => by fin_cases i; exact hx
        simp [f, this, bitVec_apply, Cslib.BitString.bitVal]
      | true =>
        have hne : x ≠ fun _ => false := fun h => by
          have := congrFun h 0; simp [hx] at this
        simp [f, hx, hne, bitVec_apply, Cslib.BitString.bitVal]
    rw [hset, Finset.card_singleton]
  refine ⟨h0, hcard, ?_⟩
  rw [hcard, Real.logb_one, mul_zero, sub_zero, Real.rpow_one]
  norm_num

end Papers.arxiv_1509_08896
