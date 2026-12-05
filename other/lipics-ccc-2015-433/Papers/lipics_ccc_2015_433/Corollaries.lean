module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicola Galesi, Pavel Pudlák, Neil Thapen,
   "The Space Complexity of Cutting Planes Refutations", lipics-ccc-2015-433, DOI:
   https://doi.org/10.4230/LIPIcs.CCC.2015.433. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_ccc_2015_433.SpaceUpperBound
public import Papers.lipics_ccc_2015_433.VarSpaceWidth
public import Papers.lipics_ccc_2015_433.RandomCNFWidth
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import Papers.lipics_ccc_2015_433.PigeonholeSpace
import Papers.lipics_ccc_2015_433.SpaceLowerBound
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 4 Corollaries: Total Space, Coefficient Bounds, and Random $k$-CNFs

Formalization of the remaining results of Section 4 of Galesi, Pudlák, and Thapen (CCC 2015),
*The Space Complexity of Cutting Planes Refutations*, under standard Lean axioms:

* **Corollary 4.1** (`corollary_4_1_explicit`, `corollary_4_1`): every unsatisfiable family of
  linear inequalities on $n$ variables with coefficients and constant terms bounded by $2^{O(n)}$
  admits a Cutting Planes refutation in total space $O(n^2)$ and coefficients bounded by
  $2^{O(n)}$ (with inequality space at most $5$).
* **Proposition 4.2** (`maxIneqWeight`, `proposition_4_2`): every unsatisfiable family `F` of
  linear inequalities admits a Cutting Planes refutation in which all variable coefficients are
  bounded in absolute value by $\max_{I \in F} (\sum_i |\lambda_i| + |t|)$.
* **Corollary 4.4** (`corollary_4_4`, `corollary_4_4_varSetSpace`, `corollary_4_4_std`): for
  $k \ge 3$ and clause density $\Delta > 2^k \ln 2$ (including $\Delta = 2^k$), with high
  probability a random $k$-CNF is unsatisfiable and has Cutting Planes variable instance space
  (and variable space without repetitions) $\Theta(n)$.
* **Non-vacuity** (`nonvacuity_cp_space_bounds`): explicit concrete witness instantiating
  $\mathrm{CT}_4$ and $\mathrm{PHP}_2$.
-/

public section

namespace Papers.lipics_ccc_2015_433

open scoped Papers.lipics_ccc_2015_433
open ProofComplexity.CuttingPlanes PropositionalResolution

/-! ### 1. Corollary 4.1: Total Space $O(n^2)$ for Exponentially Bounded Coefficients -/

section Corollary41

/-- **Corollary 4.1 (explicit bound)**: Every unsatisfiable family `F` of inequalities on `Fin n`
whose variable coefficients and RHS are bounded in absolute value by `B` has a Cutting Planes
refutation in inequality space at most `5`, with coefficients bounded by
`B' = max (2 ^ (n + 1)) ((n + 1) * max 1 B)` and total space at most
`5 * (n * B'.size + R'.size)`. -/
theorem corollary_4_1_explicit {n B : ℕ} {F : Finset (LinIneq (Fin n))}
    (hF : ProofComplexity.CuttingPlanes.IsUnsatisfiable F)
    (hB : ∀ I ∈ F, CoeffBounded B I ∧ I.rhs.natAbs ≤ B) :
    let B' : ℕ := max (2 ^ (n + 1)) ((n + 1) * max 1 B)
    let R' : ℕ := max (2 ^ (n + 2) + n + 1) ((n + 2) * ((n + 1) * max 1 B) + n + 1)
    ∃ π : CPSpaceDeriv F,
      π.IsRefutation ∧ π.ineqSpace ≤ 5 ∧ π.CoeffBounded B' ∧
      π.totalSpace ≤ 5 * (n * B'.size + R'.size) := by
  intro B' R'
  let B₀ : ℕ := (n + 1) * max 1 B
  have hB₀_pos : 1 ≤ B₀ := Nat.mul_pos (Nat.succ_pos n) (by omega)
  have hmaxB₀ : max 1 B₀ = B₀ := max_eq_right hB₀_pos
  have hsum : ∀ I ∈ F, (∑ i : Fin n, (I.coeff i).natAbs) + I.rhs.natAbs ≤ B₀ := by
    intro I hIF
    rcases hB I hIF with ⟨hc, hr⟩
    rw [coeffBounded_iff] at hc
    have hsum_c : ∑ i : Fin n, (I.coeff i).natAbs ≤ n * B := by
      calc ∑ i : Fin n, (I.coeff i).natAbs
          ≤ ∑ _i : Fin n, B := Finset.sum_le_sum fun i _ ↦ hc i
        _ = n * B := by simp
    have hB_le : B ≤ max 1 B := le_max_right 1 B
    calc (∑ i : Fin n, (I.coeff i).natAbs) + I.rhs.natAbs
        ≤ n * B + B := Nat.add_le_add hsum_c hr
      _ = (n + 1) * B := by ring
      _ ≤ (n + 1) * max 1 B := Nat.mul_le_mul_left (n + 1) hB_le
  rcases theorem_3_4_bounded hF hsum with ⟨π, href, hspace, hbound⟩
  rw [hmaxB₀] at hbound
  have hB'1 : 1 ≤ B' := Nat.le_trans Nat.one_le_two_pow (le_max_left _ _)
  have hR'1 : 1 ≤ R' := Nat.le_trans (Nat.le_add_left 1 _) (le_max_left _ _)
  refine ⟨π, href, hspace, ?_, ?_⟩
  · rw [CPSpaceDeriv.coeffBounded_iff]
    exact fun M hM I hI ↦ (hbound M hM I hI).1
  · rw [CPSpaceDeriv.totalSpace_le_iff]
    intro M hM
    have hMcard : M.card ≤ 5 := (π.ineqSpace_le_iff 5).mp hspace M hM
    have hineq : ∀ I ∈ M, ineqTotalSpace I ≤ n * B'.size + R'.size := by
      intro I hI
      rcases hbound M hM I hI with ⟨hcI, hrI⟩
      rw [coeffBounded_iff] at hcI
      rw [ineqTotalSpace_eq]
      have hcoeff_bits : ∑ x ∈ I.coeff.support, intBitLength (I.coeff x) ≤ n * B'.size := by
        calc ∑ x ∈ I.coeff.support, intBitLength (I.coeff x)
            ≤ ∑ _x ∈ I.coeff.support, B'.size :=
              Finset.sum_le_sum fun x _ ↦ intBitLength_le_of_natAbs_le hB'1 (hcI x)
          _ = I.coeff.support.card * B'.size := by simp
          _ ≤ n * B'.size := by
              gcongr
              exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
      have hrhs_bits : intBitLength I.rhs ≤ R'.size := intBitLength_le_of_natAbs_le hR'1 hrI
      exact Nat.add_le_add hcoeff_bits hrhs_bits
    calc totalSpaceConfig M
        = ∑ I ∈ M, ineqTotalSpace I := totalSpaceConfig_eq M
      _ ≤ ∑ _I ∈ M, (n * B'.size + R'.size) := Finset.sum_le_sum hineq
      _ = M.card * (n * B'.size + R'.size) := by simp
      _ ≤ 5 * (n * B'.size + R'.size) := Nat.mul_le_mul_right _ hMcard

private lemma nat_add_one_le_two_pow (n : ℕ) : n + 1 ≤ 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ']
    have : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    omega

/-- **Corollary 4.1 (asymptotic $O(n^2)$ total space, $2^{O(n)}$ coefficients)**: For any
constants `C₀ c : ℕ`, there exist `c' C : ℕ` such that for all `n ≥ 1`, any unsatisfiable set
`F` of inequalities on `Fin n` with coefficients and RHS bounded by `C₀ * 2 ^ (c * n)` has a
Cutting Planes refutation in inequality space `≤ 5`, coefficients bounded by `2 ^ (c' * n)`, and
total space at most `C * n ^ 2`. -/
theorem corollary_4_1 (C₀ c : ℕ) :
    ∃ c' C : ℕ, ∀ (n : ℕ) (F : Finset (LinIneq (Fin n))),
      1 ≤ n →
      ProofComplexity.CuttingPlanes.IsUnsatisfiable F →
      (∀ I ∈ F, CoeffBounded (C₀ * 2 ^ (c * n)) I ∧ I.rhs.natAbs ≤ C₀ * 2 ^ (c * n)) →
      ∃ π : CPSpaceDeriv F,
        π.IsRefutation ∧ π.ineqSpace ≤ 5 ∧
        π.CoeffBounded (2 ^ (c' * n)) ∧
        π.totalSpace ≤ C * n ^ 2 := by
  let k₀ : ℕ := C₀.size
  let c' : ℕ := k₀ + c + 2
  let c'' : ℕ := k₀ + c + 4
  let C : ℕ := 5 * (c' + c'' + 2)
  refine ⟨c', C, fun n F hn hF hB ↦ ?_⟩
  rcases corollary_4_1_explicit hF hB with ⟨π, href, hspace, hcb, htot⟩
  let B : ℕ := C₀ * 2 ^ (c * n)
  let B' : ℕ := max (2 ^ (n + 1)) ((n + 1) * max 1 B)
  let R' : ℕ := max (2 ^ (n + 2) + n + 1) ((n + 2) * ((n + 1) * max 1 B) + n + 1)
  have hk₀ : max 1 C₀ ≤ 2 ^ k₀ := by
    refine max_le Nat.one_le_two_pow ?_
    exact (Nat.size_le.mp (le_refl k₀)).le
  have hmaxB : max 1 B ≤ 2 ^ ((k₀ + c) * n) := by
    have h1 : 1 ≤ 2 ^ k₀ * 2 ^ (c * n) :=
      Nat.mul_pos Nat.one_le_two_pow Nat.one_le_two_pow
    have h2 : B ≤ 2 ^ k₀ * 2 ^ (c * n) :=
      Nat.mul_le_mul_right _ ((le_max_right 1 C₀).trans hk₀)
    have h3 : k₀ + c * n ≤ (k₀ + c) * n := by
      have : k₀ * 1 ≤ k₀ * n := Nat.mul_le_mul_left k₀ hn
      linarith
    calc max 1 B
        ≤ 2 ^ k₀ * 2 ^ (c * n) := max_le h1 h2
      _ = 2 ^ (k₀ + c * n) := (pow_add 2 k₀ (c * n)).symm
      _ ≤ 2 ^ ((k₀ + c) * n) := Nat.pow_le_pow_right (by omega) h3
  have hn1 : n + 1 ≤ 2 ^ n := nat_add_one_le_two_pow n
  have hn2 : n + 2 ≤ 2 ^ (n + 1) := nat_add_one_le_two_pow (n + 1)
  have hn2' : n + 2 ≤ 2 ^ (2 * n) :=
    hn2.trans (Nat.pow_le_pow_right (by omega) (by omega))
  have hB'_le : B' ≤ 2 ^ (c' * n) := by
    refine max_le ?_ ?_
    · refine Nat.pow_le_pow_right (by omega) ?_
      have : n + 1 ≤ 2 * n := by omega
      have : 2 ≤ c' := by dsimp [c']; omega
      nlinarith
    · calc (n + 1) * max 1 B
          ≤ 2 ^ n * 2 ^ ((k₀ + c) * n) := Nat.mul_le_mul hn1 hmaxB
        _ = 2 ^ (n + (k₀ + c) * n) := (pow_add 2 n _).symm
        _ ≤ 2 ^ (c' * n) := by
            refine Nat.pow_le_pow_right (by omega) ?_
            dsimp [c']
            nlinarith
  have hR'_le : R' ≤ 2 ^ (c'' * n) := by
    refine max_le ?_ ?_
    · have hp1 : 2 ^ (n + 2) ≤ 2 ^ (3 * n) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      have hp2 : n + 1 ≤ 2 ^ (3 * n) :=
        hn1.trans (Nat.pow_le_pow_right (by omega) (by omega))
      calc 2 ^ (n + 2) + n + 1
          ≤ 2 ^ (3 * n) + 2 ^ (3 * n) := by omega
        _ = 2 ^ (3 * n + 1) := by rw [pow_succ]; ring
        _ ≤ 2 ^ (c'' * n) := by
            refine Nat.pow_le_pow_right (by omega) ?_
            dsimp [c'']
            nlinarith
    · have hp1 : (n + 2) * ((n + 1) * max 1 B) ≤ 2 ^ ((k₀ + c + 3) * n) := by
        calc (n + 2) * ((n + 1) * max 1 B)
            ≤ 2 ^ (2 * n) * (2 ^ n * 2 ^ ((k₀ + c) * n)) :=
              Nat.mul_le_mul hn2' (Nat.mul_le_mul hn1 hmaxB)
          _ = 2 ^ (2 * n + (n + (k₀ + c) * n)) := by rw [← pow_add, ← pow_add]
          _ = 2 ^ ((k₀ + c + 3) * n) := by ring_nf
      have hp2 : n + 1 ≤ 2 ^ ((k₀ + c + 3) * n) :=
        hn1.trans (Nat.pow_le_pow_right (by omega) (by nlinarith))
      calc (n + 2) * ((n + 1) * max 1 B) + n + 1
          ≤ 2 ^ ((k₀ + c + 3) * n) + 2 ^ ((k₀ + c + 3) * n) := by omega
        _ = 2 ^ ((k₀ + c + 3) * n + 1) := by rw [pow_succ]; ring
        _ ≤ 2 ^ (c'' * n) := by
            refine Nat.pow_le_pow_right (by omega) ?_
            dsimp [c'']
            nlinarith
  have hB'_size : B'.size ≤ c' * n + 1 := by
    refine Nat.size_le.mpr ?_
    calc B' ≤ 2 ^ (c' * n) := hB'_le
      _ < 2 ^ (c' * n + 1) := Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self _)
  have hR'_size : R'.size ≤ c'' * n + 1 := by
    refine Nat.size_le.mpr ?_
    calc R' ≤ 2 ^ (c'' * n) := hR'_le
      _ < 2 ^ (c'' * n + 1) := Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self _)
  refine ⟨π, href, hspace, ?_, ?_⟩
  · rw [CPSpaceDeriv.coeffBounded_iff]
    rw [CPSpaceDeriv.coeffBounded_iff] at hcb
    exact fun M hM I hI ↦ (hcb M hM I hI).mono hB'_le
  · have hB'n : B'.size ≤ (c' + 1) * n := by nlinarith
    have hR'n : R'.size ≤ (c'' + 1) * n := by nlinarith
    have hn_sq : n ≤ n ^ 2 := by nlinarith
    calc π.totalSpace
        ≤ 5 * (n * B'.size + R'.size) := htot
      _ ≤ 5 * (n * ((c' + 1) * n) + (c'' + 1) * n) := by gcongr
      _ ≤ 5 * (n * ((c' + 1) * n) + (c'' + 1) * n ^ 2) := by gcongr
      _ = C * n ^ 2 := by dsimp [C]; ring

end Corollary41

/-! ### 2. Proposition 4.2: Coefficient Upper Bound $\sigma$ -/

section Proposition42

/-- The maximum $\ell_1$-norm weight $\sum_i |\lambda_i| + |t|$ over all inequalities in `F`. -/
def maxIneqWeight {n : ℕ} (F : Finset (LinIneq (Fin n))) : ℕ :=
  F.sup fun I ↦ (∑ i : Fin n, (I.coeff i).natAbs) + I.rhs.natAbs

theorem maxIneqWeight_def {n : ℕ} (F : Finset (LinIneq (Fin n))) :
    maxIneqWeight F = F.sup fun I ↦ (∑ i : Fin n, (I.coeff i).natAbs) + I.rhs.natAbs := by
  rfl

theorem le_maxIneqWeight_of_mem {n : ℕ} {F : Finset (LinIneq (Fin n))} {I : LinIneq (Fin n)}
    (hI : I ∈ F) :
    (∑ i : Fin n, (I.coeff i).natAbs) + I.rhs.natAbs ≤ maxIneqWeight F :=
  Finset.le_sup (f := fun J : LinIneq (Fin n) ↦
    (∑ i : Fin n, (J.coeff i).natAbs) + J.rhs.natAbs) hI

theorem one_le_maxIneqWeight_of_unsatisfiable {n : ℕ} {F : Finset (LinIneq (Fin n))}
    (hF : ProofComplexity.CuttingPlanes.IsUnsatisfiable F) :
    1 ≤ maxIneqWeight F := by
  have hex : ∃ I ∈ F, ¬ I.eval (fun _ ↦ false) := by
    by_contra hall
    push Not at hall
    exact ProofComplexity.CuttingPlanes.isUnsatisfiable_iff.mp hF
      (ProofComplexity.CuttingPlanes.isSatisfiable_iff.mpr ⟨fun _ ↦ false, hall⟩)
  rcases hex with ⟨I, hIF, hfalse⟩
  rw [LinIneq.eval_def] at hfalse
  simp only [Bool.false_eq_true, ↓reduceIte, mul_zero, Finset.sum_const_zero] at hfalse
  have hr : 1 ≤ I.rhs.natAbs := by omega
  exact hr.trans ((Nat.le_add_left _ _).trans (le_maxIneqWeight_of_mem hIF))

private noncomputable def ctPartialIneq (n r : ℕ) (p : Fin r → Bool) :
    LinIneq (Fin n) :=
  clauseToLinIneq
    (Finset.univ.filter fun i : Fin n ↦ ∃ hi : i.1 < r, p ⟨i.1, hi⟩ = false)
    (Finset.univ.filter fun i : Fin n ↦ ∃ hi : i.1 < r, p ⟨i.1, hi⟩ = true)

private lemma ctPartialIneq_coeff (n r : ℕ) (p : Fin r → Bool) (i : Fin n) :
    (ctPartialIneq n r p).coeff i =
      if hi : i.1 < r then if p ⟨i.1, hi⟩ then -1 else 1 else 0 := by
  classical
  unfold ctPartialIneq
  rw [clauseToLinIneq_def, Finsupp.add_apply, finset_sum_single_apply, finset_sum_single_apply]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases hi : i.1 < r
  · cases hp : p ⟨i.1, hi⟩
    · simp [hi, hp]
    · simp [hi, hp]
  · simp [hi]

private lemma ctPartialIneq_rhs (n r : ℕ) (p : Fin r → Bool) :
    (ctPartialIneq n r p).rhs =
      1 - ((Finset.univ.filter fun i : Fin n ↦ ∃ hi : i.1 < r, p ⟨i.1, hi⟩ = true).card : ℤ) := by
  unfold ctPartialIneq
  rw [clauseToLinIneq_def]

private lemma coeffBounded_ctPartialIneq (n r : ℕ) (p : Fin r → Bool) :
    CoeffBounded 1 (ctPartialIneq n r p) := by
  rw [coeffBounded_iff]
  intro i
  rw [ctPartialIneq_coeff]
  split_ifs <;> simp

private lemma ctPartialIneq_full (n : ℕ) (p : Fin n → Bool) :
    ctPartialIneq n n p = ctIneq n p := by
  ext i
  · rw [ctPartialIneq_coeff, ctIneq_coeff]
    have hi : i.1 < n := i.2
    simp only [hi, ↓reduceDIte, Fin.eta]
  · rw [ctPartialIneq_rhs, ctIneq_rhs]
    have hfilt : (Finset.univ.filter fun j : Fin n ↦ ∃ hj : j.1 < n, p ⟨j.1, hj⟩ = true) =
        Finset.univ.filter fun j : Fin n ↦ p j = true := by
      ext j
      simp
    rw [hfilt]

private lemma ctPartialIneq_zero (n : ℕ) :
    ctPartialIneq n 0 Fin.elim0 = LinIneq.zeroLeOne := by
  ext i
  · rw [ctPartialIneq_coeff, LinIneq.coeff_zeroLeOne]
    simp
  · rw [ctPartialIneq_rhs, LinIneq.rhs_zeroLeOne]
    have hfilt : (Finset.univ.filter fun j : Fin n ↦ ∃ hj : j.1 < 0, Fin.elim0 ⟨j.1, hj⟩ = true) =
        ∅ := by
      ext j; simp
    rw [hfilt]
    simp

private lemma ctPartialIneq_snoc_add (n r : ℕ) (hr : r + 1 ≤ n) (p : Fin r → Bool) :
    let I₀ := ctPartialIneq n (r + 1) (Fin.snoc p false)
    let I₁ := ctPartialIneq n (r + 1) (Fin.snoc p true)
    let P := ctPartialIneq n r p
    (∀ i : Fin n, (I₀ + I₁).coeff i = 2 * P.coeff i) ∧
    (I₀ + I₁).rhs = 2 * P.rhs - 1 ∧
    CoeffBounded 2 (I₀ + I₁) := by
  intro I₀ I₁ P
  have hcoeff : ∀ i : Fin n, (I₀ + I₁).coeff i = 2 * P.coeff i := by
    intro i
    rw [LinIneq.coeff_add, Finsupp.add_apply, ctPartialIneq_coeff, ctPartialIneq_coeff,
      ctPartialIneq_coeff]
    by_cases hir : i.1 < r
    · have hir1 : i.1 < r + 1 := Nat.lt_succ_of_lt hir
      have hcast : (⟨i.1, hir1⟩ : Fin (r + 1)) = (⟨i.1, hir⟩ : Fin r).castSucc := rfl
      simp only [hir1, ↓reduceDIte, hir, hcast, Fin.snoc_castSucc]
      cases p ⟨i.1, hir⟩ <;> simp
    · by_cases hreq : i.1 = r
      · have hir1 : i.1 < r + 1 := by omega
        have hlast : (⟨i.1, hir1⟩ : Fin (r + 1)) = Fin.last r := Fin.ext hreq
        simp only [hir1, ↓reduceDIte, hir, hlast, Fin.snoc_last]
        simp
      · have hnir1 : ¬ i.1 < r + 1 := by omega
        simp [hir, hnir1]
  have hrhs : (I₀ + I₁).rhs = 2 * P.rhs - 1 := by
    let pf : Fin (r + 1) → Bool := Fin.snoc p false
    let pt : Fin (r + 1) → Bool := Fin.snoc p true
    let T₀ := Finset.univ.filter fun j : Fin n ↦
      ∃ hj : j.1 < r + 1, pf ⟨j.1, hj⟩ = true
    let T₁ := Finset.univ.filter fun j : Fin n ↦
      ∃ hj : j.1 < r + 1, pt ⟨j.1, hj⟩ = true
    let T := Finset.univ.filter fun j : Fin n ↦
      ∃ hj : j.1 < r, p ⟨j.1, hj⟩ = true
    have hT₀ : T₀ = T := by
      ext j
      simp only [T₀, T, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hj, hp⟩
        by_cases hjr : j.1 < r
        · refine ⟨hjr, ?_⟩
          have hcast : (⟨j.1, hj⟩ : Fin (r + 1)) = (⟨j.1, hjr⟩ : Fin r).castSucc := rfl
          dsimp [pf] at hp
          rwa [hcast, Fin.snoc_castSucc] at hp
        · have hjeq : j.1 = r := by omega
          have hlast : (⟨j.1, hj⟩ : Fin (r + 1)) = Fin.last r := Fin.ext hjeq
          dsimp [pf] at hp
          rw [hlast, Fin.snoc_last] at hp
          simp at hp
      · rintro ⟨hjr, hp⟩
        refine ⟨Nat.lt_succ_of_lt hjr, ?_⟩
        have hcast : (⟨j.1, Nat.lt_succ_of_lt hjr⟩ : Fin (r + 1)) =
            (⟨j.1, hjr⟩ : Fin r).castSucc := rfl
        dsimp [pf]
        rwa [hcast, Fin.snoc_castSucc]
    let rFin : Fin n := ⟨r, hr⟩
    have hrNotMem : rFin ∉ T := by
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, not_exists, rFin]
      intro h; omega
    have hT₁ : T₁ = insert rFin T := by
      ext j
      simp only [T₁, T, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, rFin]
      constructor
      · rintro ⟨hj, hp⟩
        by_cases hjr : j.1 < r
        · right
          refine ⟨hjr, ?_⟩
          have hcast : (⟨j.1, hj⟩ : Fin (r + 1)) = (⟨j.1, hjr⟩ : Fin r).castSucc := rfl
          dsimp [pt] at hp
          rwa [hcast, Fin.snoc_castSucc] at hp
        · left
          exact Fin.ext (by dsimp [rFin]; omega)
      · rintro (rfl | ⟨hjr, hp⟩)
        · refine ⟨Nat.lt_succ_self r, ?_⟩
          have hlast : (⟨r, Nat.lt_succ_self r⟩ : Fin (r + 1)) = Fin.last r := rfl
          dsimp [pt]
          rw [hlast, Fin.snoc_last]
        · refine ⟨Nat.lt_succ_of_lt hjr, ?_⟩
          have hcast : (⟨j.1, Nat.lt_succ_of_lt hjr⟩ : Fin (r + 1)) =
              (⟨j.1, hjr⟩ : Fin r).castSucc := rfl
          dsimp [pt]
          rwa [hcast, Fin.snoc_castSucc]
    rw [LinIneq.rhs_add, ctPartialIneq_rhs, ctPartialIneq_rhs, ctPartialIneq_rhs]
    change (1 - (T₀.card : ℤ)) + (1 - (T₁.card : ℤ)) = 2 * (1 - (T.card : ℤ)) - 1
    rw [hT₀, hT₁, Finset.card_insert_of_notMem hrNotMem]
    push_cast
    ring
  have hcb : CoeffBounded 2 (I₀ + I₁) := by
    rw [coeffBounded_iff]
    intro i
    rw [hcoeff i]
    have hP := (coeffBounded_iff 1 P).mp (coeffBounded_ctPartialIneq n r p) i
    omega
  exact ⟨hcoeff, hrhs, hcb⟩

private lemma ctPartialIneq_divCeil (n r : ℕ) (hr : r + 1 ≤ n) (p : Fin r → Bool) :
    ((ctPartialIneq n (r + 1) (Fin.snoc p false) +
      ctPartialIneq n (r + 1) (Fin.snoc p true)).divCeil 2) =
      ctPartialIneq n r p := by
  rcases ctPartialIneq_snoc_add n r hr p with ⟨hcoeff, hrhs, _⟩
  ext i
  · rw [LinIneq.coeff_divCeil, hcoeff i]
    omega
  · rw [LinIneq.rhs_divCeil, hrhs]
    omega

private noncomputable def prop42Trace {n : ℕ} {F : Finset (LinIneq (Fin n))}
    (hF : ProofComplexity.CuttingPlanes.IsUnsatisfiable F)
    (hσ : 2 ≤ maxIneqWeight F) :
    ∀ (d r : ℕ), r + d = n → (p : Fin r → Bool) →
      CPTrace F (fun X ↦ ∀ Y ∈ X, CoeffBounded (maxIneqWeight F) Y) ∅
        {ctPartialIneq n r p}
  | 0, r, hd, p => by
    rcases (show r = n from hd) with rfl
    have hex : ∃ I ∈ F, ¬ I.eval p := by
      by_contra hall
      push Not at hall
      exact ProofComplexity.CuttingPlanes.isUnsatisfiable_iff.mp hF
        (ProofComplexity.CuttingPlanes.isSatisfiable_iff.mpr ⟨p, hall⟩)
    let I : LinIneq (Fin r) := Classical.choose hex
    have hIF : I ∈ F := (Classical.choose_spec hex).1
    have hfalse : ¬ I.eval p := (Classical.choose_spec hex).2
    have hBI_le : max 1 ((∑ i : Fin r, (I.coeff i).natAbs) + I.rhs.natAbs) ≤
        maxIneqWeight F :=
      max_le (by omega) (le_maxIneqWeight_of_mem hIF)
    have htrace : CPTrace F (fun X ↦ ∀ Y ∈ X, CoeffBounded (maxIneqWeight F) Y) ∅
        {ctIneq r p} :=
      (derive_ctIneq_from_ineq hIF hfalse).mono Finset.Subset.rfl
        fun _ ⟨_, hY⟩ Y hYX ↦ (hY Y hYX).coeffBounded.mono hBI_le
    rw [ctPartialIneq_full]
    exact htrace
  | d + 1, r, hd, p => by
    classical
    let σ : ℕ := maxIneqWeight F
    let P : Finset (LinIneq (Fin n)) → Prop := fun X ↦ ∀ Y ∈ X, CoeffBounded σ Y
    have hr1 : r + 1 ≤ n := by omega
    let I₀ : LinIneq (Fin n) := ctPartialIneq n (r + 1) (Fin.snoc p false)
    let I₁ : LinIneq (Fin n) := ctPartialIneq n (r + 1) (Fin.snoc p true)
    let I_res : LinIneq (Fin n) := ctPartialIneq n r p
    let t₀ : CPTrace F P ∅ {I₀} := prop42Trace hF hσ d (r + 1) (by omega) (Fin.snoc p false)
    let t₁_base : CPTrace F P ∅ {I₁} :=
      prop42Trace hF hσ d (r + 1) (by omega) (Fin.snoc p true)
    have hI₀_cb : CoeffBounded σ I₀ :=
      (coeffBounded_ctPartialIneq n (r + 1) _).mono (by omega)
    let t₁ : CPTrace F P ({I₀} ∪ ∅) ({I₀} ∪ {I₁}) :=
      (t₁_base.mono Finset.subset_union_left (fun _ h ↦ h)).frameWithAxioms
        (K := {I₀}) (P' := P) (fun M hM Y hY ↦ by
          rcases Finset.mem_union.mp hY with hYI₀ | hYM
          · rw [Finset.mem_singleton] at hYI₀; subst hYI₀; exact hI₀_cb
          · exact hM Y hYM)
    have hU0 : ({I₀} ∪ (∅ : Finset (LinIneq (Fin n)))) = {I₀} := by simp
    have hU1 : ({I₀} ∪ ({I₁} : Finset (LinIneq (Fin n)))) = {I₀, I₁} := by
      ext Y; simp
    let t₁' : CPTrace F P {I₀} {I₀, I₁} := hU0 ▸ hU1 ▸ t₁
    rcases ctPartialIneq_snoc_add n r hr1 p with ⟨hcoeff_div, _, hcb_sum⟩
    have hP_pair : P {I₀, I₁} := by
      intro Y hY
      simp only [Finset.mem_insert, Finset.mem_singleton] at hY
      rcases hY with rfl | rfl
      · exact hI₀_cb
      · exact (coeffBounded_ctPartialIneq n (r + 1) _).mono (by omega)
    have hP_sum : P (insert (I₀ + I₁) {I₀, I₁}) := by
      intro Y hY
      rcases Finset.mem_insert.mp hY with rfl | hY'
      · exact hcb_sum.mono hσ
      · exact hP_pair Y hY'
    have hstep_add : IsCPStep F {I₀, I₁} (insert (I₀ + I₁) {I₀, I₁}) :=
      IsCPStep.of_inference
        (IsCPInference.of_posLinComb (IsPosLinComb.add (by simp) (by simp)))
        (isInsertConfig_insert {I₀, I₁} (I₀ + I₁))
    let t₂ : CPTrace F P {I₀, I₁} (insert (I₀ + I₁) {I₀, I₁}) :=
      CPTrace.single hstep_add hP_pair hP_sum
    have hdiv : ∀ i : Fin n, (2 : ℤ) ∣ (I₀ + I₁).coeff i := fun i ↦ by
      rw [hcoeff_div i]; exact dvd_mul_right 2 _
    have hcut : IsCutRule (insert (I₀ + I₁) {I₀, I₁}) I_res := by
      dsimp only [I_res, I₀, I₁]
      rw [← ctPartialIneq_divCeil n r hr1 p]
      exact IsCutRule.of_divCeil (Finset.mem_insert_self _ _) (by omega) hdiv
    have hP_res : P (insert I_res (insert (I₀ + I₁) {I₀, I₁})) := by
      intro Y hY
      rcases Finset.mem_insert.mp hY with rfl | hY'
      · exact (coeffBounded_ctPartialIneq n r p).mono (by omega)
      · exact hP_sum Y hY'
    have hstep_div : IsCPStep F (insert (I₀ + I₁) {I₀, I₁})
        (insert I_res (insert (I₀ + I₁) {I₀, I₁})) :=
      IsCPStep.of_inference (IsCPInference.of_cutRule hcut) (isInsertConfig_insert _ I_res)
    let t₃ : CPTrace F P (insert (I₀ + I₁) {I₀, I₁})
        (insert I_res (insert (I₀ + I₁) {I₀, I₁})) :=
      CPTrace.single hstep_div hP_sum hP_res
    have hP_end : P {I_res} := fun Y hY ↦ by
      rw [Finset.mem_singleton] at hY; subst hY
      exact (coeffBounded_ctPartialIneq n r p).mono (by omega)
    let t₄ : CPTrace F P (insert I_res (insert (I₀ + I₁) {I₀, I₁})) {I_res} :=
      CPTrace.single (IsCPStep.of_subset (Finset.singleton_subset_iff.mpr
        (Finset.mem_insert_self _ _))) hP_res hP_end
    exact (((t₀.trans t₁').trans t₂).trans t₃).trans t₄

/-- **Proposition 4.2**: Any unsatisfiable finite set `F` of linear inequalities has a Cutting
Planes refutation in which all variable coefficients are bounded in absolute value by
`maxIneqWeight F` ($\max_{I \in F} (\sum_i |\lambda_i| + |t|)$). -/
theorem proposition_4_2 {n : ℕ} {F : Finset (LinIneq (Fin n))}
    (hF : ProofComplexity.CuttingPlanes.IsUnsatisfiable F) :
    ∃ π : CPSpaceDeriv F, π.IsRefutation ∧ π.CoeffBounded (maxIneqWeight F) := by
  have h1 : 1 ≤ maxIneqWeight F := one_le_maxIneqWeight_of_unsatisfiable hF
  by_cases h2 : maxIneqWeight F = 1
  · have hex : ∃ I ∈ F, ¬ I.eval (fun _ ↦ false) := by
      by_contra hall
      push Not at hall
      exact ProofComplexity.CuttingPlanes.isUnsatisfiable_iff.mp hF
        (ProofComplexity.CuttingPlanes.isSatisfiable_iff.mpr ⟨fun _ ↦ false, hall⟩)
    rcases hex with ⟨I, hIF, hfalse⟩
    rw [LinIneq.eval_def] at hfalse
    simp only [Bool.false_eq_true, ↓reduceIte, mul_zero, Finset.sum_const_zero] at hfalse
    have hI_le : (∑ i : Fin n, (I.coeff i).natAbs) + I.rhs.natAbs ≤ 1 := by
      have := le_maxIneqWeight_of_mem hIF
      omega
    have _hr_pos : 0 < I.rhs := by omega
    have hr_abs : I.rhs.natAbs = 1 := by omega
    have hr_eq : I.rhs = 1 := by omega
    have hsum_zero : ∑ i : Fin n, (I.coeff i).natAbs = 0 := by omega
    have hcoeff_zero : ∀ i : Fin n, I.coeff i = 0 := by
      intro i
      have hle := Finset.single_le_sum (f := fun j : Fin n ↦ (I.coeff j).natAbs)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
      omega
    have hI_eq : I = LinIneq.zeroLeOne := by
      ext i
      · rw [LinIneq.coeff_zeroLeOne, Finsupp.zero_apply, hcoeff_zero i]
      · rw [LinIneq.rhs_zeroLeOne, hr_eq]
    have hzero_mem : (LinIneq.zeroLeOne : LinIneq (Fin n)) ∈ F := hI_eq ▸ hIF
    have hP0 : ∀ Y ∈ (∅ : Finset (LinIneq (Fin n))), CoeffBounded (maxIneqWeight F) Y :=
      fun _ hY ↦ absurd hY (Finset.notMem_empty _)
    have hP1 : ∀ Y ∈ ({LinIneq.zeroLeOne} : Finset (LinIneq (Fin n))),
        CoeffBounded (maxIneqWeight F) Y := by
      intro Y hY
      rw [Finset.mem_singleton] at hY; subst hY
      exact CoeffBounded.zeroLeOne _
    let t : CPTrace F (fun X ↦ ∀ Y ∈ X, CoeffBounded (maxIneqWeight F) Y)
        ∅ {LinIneq.zeroLeOne} :=
      CPTrace.single (IsCPStep.of_axiom hzero_mem (isInsertConfig_empty_singleton _)) hP0 hP1
    exact ⟨t.toCPSpaceDeriv, t.toCPSpaceDeriv_isRefutation (Finset.mem_singleton_self _),
      t.toCPSpaceDeriv_coeffBounded fun _ h ↦ h⟩
  · have hge2 : 2 ≤ maxIneqWeight F := by omega
    let t_raw := prop42Trace hF hge2 n 0 (Nat.zero_add n) Fin.elim0
    let t : CPTrace F (fun X ↦ ∀ Y ∈ X, CoeffBounded (maxIneqWeight F) Y)
        ∅ {LinIneq.zeroLeOne} :=
      ctPartialIneq_zero n ▸ t_raw
    exact ⟨t.toCPSpaceDeriv, t.toCPSpaceDeriv_isRefutation (Finset.mem_singleton_self _),
      t.toCPSpaceDeriv_coeffBounded fun _ h ↦ h⟩

end Proposition42

/-! ### 3. Corollary 4.4: Tight $\Theta(n)$ Variable Space for Random $k$-CNFs -/

section Corollary44

private lemma varSpace_bounds_of_unsat_and_width {n : ℕ} {F : CNFFormula (Fin n)} {c : ℝ}
    (hUnsat : ¬ PropositionalResolution.IsSatisfiable F)
    (hWidth : c * (n : ℝ) ≤ (PropositionalResolution.minRefutationWidth F : ℝ)) :
    (c * (n : ℝ) ≤ (minVarInstanceSpace (cnfToCP F) : ℝ) ∧
      minVarInstanceSpace (cnfToCP F) ≤ 5 * n) ∧
    (c * (n : ℝ) ≤ (minVarSetSpace (cnfToCP F) : ℝ) ∧
      minVarSetSpace (cnfToCP F) ≤ 5 * n) := by
  rcases theorem_3_3 hUnsat with ⟨π, href, hspace⟩
  have hvarInst_le : minVarInstanceSpace (cnfToCP F) ≤ 5 * n := by
    calc minVarInstanceSpace (cnfToCP F)
        ≤ π.varInstanceSpace := minVarInstanceSpace_le href
      _ ≤ Fintype.card (Fin n) * π.ineqSpace := π.varInstanceSpace_le_mul_ineqSpace
      _ = n * π.ineqSpace := by rw [Fintype.card_fin]
      _ ≤ n * 5 := Nat.mul_le_mul_left n hspace
      _ = 5 * n := mul_comm n 5
  have hvarSet_le : minVarSetSpace (cnfToCP F) ≤ 5 * n :=
    (minVarSetSpace_le_minVarInstanceSpace ⟨π, href⟩).trans hvarInst_le
  have h43_inst : (PropositionalResolution.minRefutationWidth F : ℝ) ≤
      (minVarInstanceSpace (cnfToCP F) : ℝ) :=
    Nat.cast_le.mpr (lemma_4_3 ⟨π, href⟩)
  have h43_set : (PropositionalResolution.minRefutationWidth F : ℝ) ≤
      (minVarSetSpace (cnfToCP F) : ℝ) :=
    Nat.cast_le.mpr (lemma_4_3_varSetSpace ⟨π, href⟩)
  exact ⟨⟨hWidth.trans h43_inst, hvarInst_le⟩, ⟨hWidth.trans h43_set, hvarSet_le⟩⟩

/-- **Corollary 4.4 (variable instance space)**: For `k ≥ 3` and clause density
`Δ > 2 ^ k * Real.log 2`, there exists `c > 0` such that with probability tending to `1` as
`n → ∞`, a random `k`-CNF with `Δ * n` clauses is unsatisfiable and has Cutting Planes variable
instance space in `[c * n, 5 * n]`. -/
theorem corollary_4_4 (k Δ : ℕ) (hk : 3 ≤ k) (hΔ : (2 : ℝ) ^ k * Real.log 2 < (Δ : ℝ)) :
    ∃ c : ℝ, 0 < c ∧
      Filter.Tendsto
        (fun n : ℕ ↦ uniformProb
          { ω : RandomKCNF n k (Δ * n) |
            ¬ PropositionalResolution.IsSatisfiable ω.toCNF ∧
            c * (n : ℝ) ≤ (minVarInstanceSpace (cnfToCP ω.toCNF) : ℝ) ∧
            minVarInstanceSpace (cnfToCP ω.toCNF) ≤ 5 * n })
        Filter.atTop (nhds 1) := by
  rcases randomKCNF_unsat_and_linear_width k Δ hk hΔ with ⟨c, hc_pos, hlim⟩
  refine ⟨c, hc_pos, ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlim tendsto_const_nhds ?_ ?_
  · intro n
    refine uniformProb_mono fun ω ⟨hUnsat, hWidth⟩ ↦ ?_
    exact ⟨hUnsat, (varSpace_bounds_of_unsat_and_width hUnsat hWidth).1⟩
  · intro n
    exact uniformProb_le_one _

/-- **Corollary 4.4 (variable space without repetitions)**: Same $\Theta(n)$ concentration result
for `minVarSetSpace`. -/
theorem corollary_4_4_varSetSpace (k Δ : ℕ) (hk : 3 ≤ k)
    (hΔ : (2 : ℝ) ^ k * Real.log 2 < (Δ : ℝ)) :
    ∃ c : ℝ, 0 < c ∧
      Filter.Tendsto
        (fun n : ℕ ↦ uniformProb
          { ω : RandomKCNF n k (Δ * n) |
            ¬ PropositionalResolution.IsSatisfiable ω.toCNF ∧
            c * (n : ℝ) ≤ (minVarSetSpace (cnfToCP ω.toCNF) : ℝ) ∧
            minVarSetSpace (cnfToCP ω.toCNF) ≤ 5 * n })
        Filter.atTop (nhds 1) := by
  rcases randomKCNF_unsat_and_linear_width k Δ hk hΔ with ⟨c, hc_pos, hlim⟩
  refine ⟨c, hc_pos, ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlim tendsto_const_nhds ?_ ?_
  · intro n
    refine uniformProb_mono fun ω ⟨hUnsat, hWidth⟩ ↦ ?_
    exact ⟨hUnsat, (varSpace_bounds_of_unsat_and_width hUnsat hWidth).2⟩
  · intro n
    exact uniformProb_le_one _

/-- **Corollary 4.4 (standard density $\Delta = 2^k$)**: Specialization of `corollary_4_4` to
$\Delta = 2^k$. -/
theorem corollary_4_4_std (k : ℕ) (hk : 3 ≤ k) :
    ∃ c : ℝ, 0 < c ∧
      Filter.Tendsto
        (fun n : ℕ ↦ uniformProb
          { ω : RandomKCNF n k (2 ^ k * n) |
            ¬ PropositionalResolution.IsSatisfiable ω.toCNF ∧
            c * (n : ℝ) ≤ (minVarInstanceSpace (cnfToCP ω.toCNF) : ℝ) ∧
            minVarInstanceSpace (cnfToCP ω.toCNF) ≤ 5 * n })
        Filter.atTop (nhds 1) := by
  have hlog : Real.log 2 < 1 := by
    have hsum : ∑ i ∈ Finset.range 3, (1 : ℝ) ^ i / (i.factorial : ℝ) ≤ Real.exp 1 :=
      Real.sum_le_exp_of_nonneg (by norm_num) 3
    have _hval : ∑ i ∈ Finset.range 3, (1 : ℝ) ^ i / (i.factorial : ℝ) = 5 / 2 := by
      simp [Finset.sum_range_succ, Nat.factorial]
      norm_num
    have hexp2 : (2 : ℝ) < Real.exp 1 := by linarith
    have hlt := Real.log_lt_log (by norm_num) hexp2
    rwa [Real.log_exp] at hlt
  have hΔ : (2 : ℝ) ^ k * Real.log 2 < ((2 ^ k : ℕ) : ℝ) := by
    push_cast
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    simpa using mul_lt_mul_of_pos_left hlog h2pos
  exact corollary_4_4 k (2 ^ k) hk hΔ

end Corollary44

/-! ### 4. Concrete Non-Vacuity Witness -/

section NonVacuity

/-- Concrete non-vacuity witness for the Cutting Planes space bounds:
on `n = 4`, `ctCP 4` has a Cutting Planes refutation in inequality space `≤ 5` with coefficients
bounded by `2 ^ 5` witnessing `theorem_3_3`, `theorem_3_4`, `proposition_4_2`, `lemma_4_3`,
`theorem_6_5`, and `theorem_6_6`; and `phpCP 2` admits a space-`≤ 5` $\mathrm{CP}^2$ refutation
witnessing `theorem_5_1`. -/
theorem nonvacuity_cp_space_bounds :
    (∃ π : CPSpaceDeriv (ctCP 4),
      π.IsRefutation ∧ π.ineqSpace ≤ 5 ∧ π.CoeffBounded (2 ^ 5) ∧
      PropositionalResolution.minRefutationWidth (ctCNF 4) ≤ minVarInstanceSpace (ctCP 4) ∧
      Real.sqrt (Real.logb 2 (Real.logb 2 4)) ≤ (((2 * (2 ^ 5) + 1) ^ 5 : ℕ) : ℝ) ∧
      Real.logb 2 (Real.logb 2 (Real.logb 2 4)) / (2 * Real.logb 2 (2 * (2 ^ 5 : ℕ) + 2)) ≤
        (5 : ℝ)) ∧
    (∃ π' : CPSpaceDeriv (ctCP 4),
      π'.IsRefutation ∧ π'.CoeffBounded (maxIneqWeight (ctCP 4)) ∧
      maxIneqWeight (ctCP 4) ≤ 8) ∧
    (∃ π_php : CPSpaceDeriv (phpCP 2),
      π_php.IsRefutation ∧ π_php.ineqSpace ≤ 5 ∧ π_php.CoeffBounded 2) := by
  have hct_sum : ∀ I ∈ ctCP 4, (∑ i : Fin 4, (I.coeff i).natAbs) + I.rhs.natAbs ≤ 8 := by
    intro I hI
    rcases (mem_ctCP_iff 4 I).mp hI with ⟨α, rfl⟩
    have hc : ∑ i : Fin 4, ((ctIneq 4 α).coeff i).natAbs ≤ 4 := by
      calc ∑ i : Fin 4, ((ctIneq 4 α).coeff i).natAbs
          ≤ ∑ _i : Fin 4, 1 := Finset.sum_le_sum fun i _ ↦ by
            rw [ctIneq_coeff]; split_ifs <;> simp
        _ = 4 := by simp
    have hr : (ctIneq 4 α).rhs.natAbs ≤ 4 := by
      rw [ctIneq_rhs]
      have hcard : (Finset.univ.filter fun j : Fin 4 ↦ α j = true).card ≤ 4 :=
        (Finset.card_le_univ _).trans (by simp)
      omega
    omega
  rcases theorem_3_4_bounded (ctCP_unsatisfiable 4) hct_sum with ⟨π, href, hspace, hbound⟩
  have hmax : max (2 ^ (4 + 1)) (max 1 8) = 2 ^ 5 := by decide
  have hcb : π.CoeffBounded (2 ^ 5) := by
    rw [CPSpaceDeriv.coeffBounded_iff, ← hmax]
    exact fun M hM I hI ↦ (hbound M hM I hI).1
  have hct_eq : ctCP 4 = cnfToCP (ctCNF 4) := by
    ext I
    simp only [mem_ctCP_iff, mem_cnfToCP_iff, mem_ctCNF_iff]
    constructor
    · rintro ⟨α, rfl⟩
      exact ⟨ctClause 4 α, ⟨α, rfl⟩, (ctIneq_eq 4 α).symm⟩
    · rintro ⟨C, ⟨α, rfl⟩, rfl⟩
      exact ⟨α, (ctIneq_eq 4 α).symm⟩
  have h43 : PropositionalResolution.minRefutationWidth (ctCNF 4) ≤
      minVarInstanceSpace (ctCP 4) := by
    rw [hct_eq]
    exact lemma_4_3 (hct_eq ▸ ⟨π, href⟩)
  have hdist : π.DistinctCoeffBounded (2 * (2 ^ 5) + 1) := by
    rw [CPSpaceDeriv.distinctCoeffBounded_iff]
    rw [CPSpaceDeriv.coeffBounded_iff] at hcb
    exact fun M hM I hI ↦ distinctCoeffCount_le_of_coeffBounded (hcb M hM I hI)
  have h65 := theorem_6_5 (by decide : 2 ≤ 4) π href hspace hdist
  have h66 := theorem_6_6 (by decide : 4 ≤ 4) π href hcb hspace
  rcases proposition_4_2 (ctCP_unsatisfiable 4) with ⟨π', href', hcb'⟩
  have hw8 : maxIneqWeight (ctCP 4) ≤ 8 := by
    rw [maxIneqWeight_def]
    exact Finset.sup_le hct_sum
  rcases theorem_5_1 2 with ⟨π_php, href_php, hspace_php, hcb_php, _⟩
  exact ⟨⟨π, href, hspace, hcb, h43, h65, h66⟩, ⟨π', href', hcb', hw8⟩,
    ⟨π_php, href_php, hspace_php, hcb_php⟩⟩

end NonVacuity

end Papers.lipics_ccc_2015_433
