module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abhishek Bhowmick, Shachar Lovett,
   "Nonclassical Polynomials as a Barrier to Polynomial Lower Bounds", lipics-ccc-2015-72, DOI:
   https://doi.org/10.4230/LIPIcs.CCC.2015.72. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.lipics_ccc_2015_72.Defs

import Mathlib.Data.Nat.Log
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Tactic
import PaperLib.Algebra.Polynomial.BooleanCubeSymmetric

/-!
# Improved Weak OR Representation by Classical Polynomials (Appendix A)

Formalization of Appendix A (Theorem A.1, numbered Theorem 1.1 in Appendix A) of Abhishek Bhowmick
and Shachar Lovett, *Nonclassical Polynomials as a Barrier to Polynomial Lower Bounds*
(LIPIcs CCC 2015, doi:10.4230/LIPIcs.CCC.2015.72).

For any product $m = \prod_{i=1}^r p_i$ of $r \ge 1$ pairwise distinct primes, we construct a
classical polynomial $P \in \mathbb{Z}_m[x_1, \dots, x_n]$ of total degree at most
$2 \lceil n^{1/r} \rceil$ that weakly represents the OR function modulo $m$, using standard Lean
axioms.
-/

namespace Papers.lipics_ccc_2015_72

open scoped BigOperators

public section

private theorem boolCubePoint_eq_boolToZMod {m n : ℕ} (b : Fin n → Bool) :
    PaperLib.MvPolynomial.boolCubePoint (ZMod m) b = boolToZMod b := by
  funext i
  cases h : b i
  · rw [PaperLib.MvPolynomial.boolCubePoint_false (ZMod m) b h]
    change (0 : ZMod m) = if b i then 1 else 0
    rw [h]
    rfl
  · rw [PaperLib.MvPolynomial.boolCubePoint_true (ZMod m) b h]
    change (1 : ZMod m) = if b i then 1 else 0
    rw [h]
    rfl

private theorem exists_base_digit_ne_zero {p e w : ℕ} (hndvd : ¬ p ^ e ∣ w) :
    ∃ j < e, (w / p ^ j) % p ≠ 0 := by
  induction e generalizing w with
  | zero =>
    simp at hndvd
  | succ e ih =>
    by_cases hmod : w % p ≠ 0
    · exact ⟨0, Nat.succ_pos e, by simpa using hmod⟩
    · push Not at hmod
      have hpdvd : p ∣ w := Nat.dvd_of_mod_eq_zero hmod
      have hndvd' : ¬ p ^ e ∣ w / p := by
        intro hdvd
        apply hndvd
        rw [pow_succ']
        calc
          p * p ^ e ∣ p * (w / p) := mul_dvd_mul_left p hdvd
          _ = w := Nat.mul_div_cancel' hpdvd
      rcases ih hndvd' with ⟨j, hj, hdigit⟩
      refine ⟨j + 1, Nat.succ_lt_succ hj, ?_⟩
      rw [pow_succ', ← Nat.div_div_eq_div_mul]
      exact hdigit

private theorem geomSum_mul_sub_one {p : ℕ} (hp : 1 ≤ p) (k : ℕ) :
    ∑ j ∈ Finset.range k, (p - 1) * p ^ j = p ^ k - 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    have hpk : 1 ≤ p ^ k := Nat.one_le_pow k p hp
    have hmul : (p - 1) * p ^ k + p ^ k = p ^ (k + 1) := by
      rw [pow_succ']
      calc
        (p - 1) * p ^ k + p ^ k = ((p - 1) + 1) * p ^ k := by ring
        _ = p * p ^ k := by rw [Nat.sub_add_cancel hp]
    omega

private theorem prod_dvd_of_natCoprime {ι : Type*} (s : Finset ι)
    (f : ι → ℕ) {n : ℕ} (hcop : (s : Set ι).Pairwise fun i j ↦ Nat.Coprime (f i) (f j))
    (hdvd : ∀ i ∈ s, f i ∣ n) : (∏ i ∈ s, f i) ∣ n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have hcop_s : (s : Set ι).Pairwise fun i j ↦ Nat.Coprime (f i) (f j) :=
      hcop.mono (by simp)
    have hs_dvd : (∏ i ∈ s, f i) ∣ n :=
      ih hcop_s (fun i hi ↦ hdvd i (Finset.mem_insert_of_mem hi))
    have ha_dvd : f a ∣ n := hdvd a (Finset.mem_insert_self a s)
    have ha_cop : Nat.Coprime (f a) (∏ i ∈ s, f i) :=
      Nat.Coprime.prod_right fun i hi ↦
        hcop (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hi) (fun h ↦ ha (h ▸ hi))
    exact ha_cop.mul_dvd_of_dvd_of_dvd ha_dvd hs_dvd

private theorem totalDegree_sum_le {σ R ι : Type*} [CommSemiring R] (s : Finset ι)
    (f : ι → MvPolynomial σ R) (d : ℕ) (hf : ∀ i ∈ s, (f i).totalDegree ≤ d) :
    (∑ i ∈ s, f i).totalDegree ≤ d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (MvPolynomial.totalDegree_add _ _).trans
      (max_le (hf a (Finset.mem_insert_self a s))
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))

private theorem totalDegree_prod_le {σ R ι : Type*} [CommSemiring R] (s : Finset ι)
    (f : ι → MvPolynomial σ R) :
    (∏ i ∈ s, f i).totalDegree ≤ ∑ i ∈ s, (f i).totalDegree := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add_left ih _)

private theorem totalDegree_esymm_le {σ R : Type*} [Fintype σ] [CommSemiring R] [Nontrivial R]
    (k : ℕ) : (MvPolynomial.esymm σ R k).totalDegree ≤ k := by
  rw [MvPolynomial.esymm]
  refine totalDegree_sum_le _ _ k fun t ht ↦ ?_
  refine (totalDegree_prod_le t _).trans ?_
  calc
    ∑ i ∈ t, (MvPolynomial.X i : MvPolynomial σ R).totalDegree
      = ∑ _i ∈ t, 1 := Finset.sum_congr rfl fun i _ ↦ MvPolynomial.totalDegree_X i
    _ = t.card := by simp
    _ ≤ k := (Finset.mem_powersetCard.mp ht).2.le

private noncomputable def polyQ (p n e : ℕ) : MvPolynomial (Fin n) (ZMod p) :=
  1 - ∏ j ∈ Finset.range (e - 1),
    (1 - MvPolynomial.esymm (Fin n) (ZMod p) (p ^ j) ^ (p - 1))

private noncomputable def polyR (p n e : ℕ) : MvPolynomial (Fin n) (ZMod p) :=
  MvPolynomial.esymm (Fin n) (ZMod p) (p ^ (e - 1))

private theorem eval_esymm_prime_pow_zero {p n j : ℕ} [hp : Fact p.Prime] :
    MvPolynomial.eval (0 : Fin n → ZMod p) (MvPolynomial.esymm (Fin n) (ZMod p) (p ^ j)) = 0 := by
  have h0 : (0 : Fin n → ZMod p) =
      PaperLib.MvPolynomial.boolCubePoint (ZMod p) (fun _ : Fin n ↦ false) := by
    rw [boolCubePoint_eq_boolToZMod, boolToZMod_false]
  rw [h0, PaperLib.MvPolynomial.eval_esymm_prime_pow_boolCubePoint p]
  simp

private theorem eval_polyR_zero {p n e : ℕ} [Fact p.Prime] :
    MvPolynomial.eval (0 : Fin n → ZMod p) (polyR p n e) = 0 :=
  eval_esymm_prime_pow_zero

private theorem eval_polyQ_zero {p n e : ℕ} [hp : Fact p.Prime] :
    MvPolynomial.eval (0 : Fin n → ZMod p) (polyQ p n e) = 0 := by
  have hp1 : p - 1 ≠ 0 := Nat.sub_ne_zero_of_lt hp.out.one_lt
  simp only [polyQ, map_sub, map_one, map_prod, map_pow, eval_esymm_prime_pow_zero,
    zero_pow hp1, sub_zero, Finset.prod_const_one, sub_self]

private theorem totalDegree_polyR_le (p n e : ℕ) [Fact p.Prime] :
    (polyR p n e).totalDegree ≤ p ^ (e - 1) :=
  totalDegree_esymm_le (p ^ (e - 1))

private theorem totalDegree_polyQ_le {p : ℕ} [hp : Fact p.Prime] (n e : ℕ) :
    (polyQ p n e).totalDegree ≤ p ^ (e - 1) := by
  unfold polyQ
  refine (MvPolynomial.totalDegree_sub _ _).trans ?_
  rw [MvPolynomial.totalDegree_one, max_eq_right (Nat.zero_le _)]
  refine (totalDegree_prod_le _ _).trans ?_
  calc
    ∑ j ∈ Finset.range (e - 1),
        (1 - MvPolynomial.esymm (Fin n) (ZMod p) (p ^ j) ^ (p - 1)).totalDegree
      ≤ ∑ j ∈ Finset.range (e - 1), (p - 1) * p ^ j := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        refine (MvPolynomial.totalDegree_sub _ _).trans ?_
        rw [MvPolynomial.totalDegree_one, max_eq_right (Nat.zero_le _)]
        exact (MvPolynomial.totalDegree_pow _ _).trans
          (Nat.mul_le_mul_left _ (totalDegree_esymm_le (p ^ j)))
    _ = p ^ (e - 1) - 1 := geomSum_mul_sub_one hp.out.one_lt.le (e - 1)
    _ ≤ p ^ (e - 1) := Nat.sub_le _ _

private theorem zmod2_quad_ne_zero {q r : ZMod 2} (h : q ≠ 0 ∨ r ≠ 0) :
    q ^ 2 + q * r + r ^ 2 ≠ 0 := by
  revert q r h
  decide

private theorem eval_polyQ_or_polyR_ne_zero {p n e : ℕ} [hp : Fact p.Prime]
    {b : Fin n → Bool} (hndvd : ¬ p ^ e ∣ boolWeight b) :
    MvPolynomial.eval (boolToZMod b) (polyQ p n e) ≠ 0 ∨
      MvPolynomial.eval (boolToZMod b) (polyR p n e) ≠ 0 := by
  rcases exists_base_digit_ne_zero hndvd with ⟨j, hj, hdigit⟩
  have hlt : (boolWeight b / p ^ j) % p < p := Nat.mod_lt _ hp.out.pos
  have hcast : (((boolWeight b / p ^ j) % p : ℕ) : ZMod p) ≠ 0 := by
    intro hzero
    have hdvd : p ∣ (boolWeight b / p ^ j) % p := (ZMod.natCast_eq_zero_iff _ _).mp hzero
    exact hdigit (Nat.eq_zero_of_dvd_of_lt hdvd hlt)
  have heval_j :
      MvPolynomial.eval (boolToZMod b) (MvPolynomial.esymm (Fin n) (ZMod p) (p ^ j)) =
        (((boolWeight b / p ^ j) % p : ℕ) : ZMod p) := by
    rw [← boolCubePoint_eq_boolToZMod]
    exact PaperLib.MvPolynomial.eval_esymm_prime_pow_boolCubePoint p b j
  by_cases hj_last : j = e - 1
  · right
    unfold polyR
    rw [← hj_last, heval_j]
    exact hcast
  · left
    have hj_lt : j < e - 1 := by omega
    have hpow :
        (MvPolynomial.eval (boolToZMod b)
          (MvPolynomial.esymm (Fin n) (ZMod p) (p ^ j))) ^ (p - 1) = 1 := by
      rw [heval_j]
      exact ZMod.pow_card_sub_one_eq_one hcast
    have hprod_zero :
        ∏ k ∈ Finset.range (e - 1),
          (1 - MvPolynomial.eval (boolToZMod b)
            (MvPolynomial.esymm (Fin n) (ZMod p) (p ^ k)) ^ (p - 1)) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_range.mpr hj_lt) ?_
      rw [hpow, sub_self]
    simp only [polyQ, map_sub, map_one, map_prod, map_pow]
    rw [hprod_zero, sub_zero]
    exact one_ne_zero

private theorem exists_prime_poly (p n e : ℕ) [hp : Fact p.Prime] :
    ∃ P : MvPolynomial (Fin n) (ZMod p),
      P.totalDegree ≤ 2 * p ^ (e - 1) ∧
        MvPolynomial.eval 0 P = 0 ∧
        ∀ b : Fin n → Bool, ¬ p ^ e ∣ boolWeight b →
          MvPolynomial.eval (boolToZMod b) P ≠ 0 := by
  have hQdeg : (polyQ p n e).totalDegree ≤ p ^ (e - 1) := totalDegree_polyQ_le n e
  have hRdeg : (polyR p n e).totalDegree ≤ p ^ (e - 1) := totalDegree_polyR_le p n e
  by_cases hp2 : p = 2
  · subst hp2
    refine ⟨polyQ 2 n e ^ 2 + polyQ 2 n e * polyR 2 n e + polyR 2 n e ^ 2, ?_, ?_, ?_⟩
    · refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
      · refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
        · exact (MvPolynomial.totalDegree_pow _ _).trans (by omega)
        · exact (MvPolynomial.totalDegree_mul _ _).trans (by omega)
      · exact (MvPolynomial.totalDegree_pow _ _).trans (by omega)
    · simp only [map_add, map_pow, map_mul, eval_polyQ_zero, eval_polyR_zero,
        zero_pow two_ne_zero, mul_zero, add_zero]
    · intro b hndvd
      have hne := eval_polyQ_or_polyR_ne_zero (p := 2) (n := n) (e := e) hndvd
      simp only [map_add, map_pow, map_mul]
      exact zmod2_quad_ne_zero hne
  · have hchar : ringChar (ZMod p) ≠ 2 := by
      rw [ZMod.ringChar_zmod_n]
      exact hp2
    rcases FiniteField.exists_nonsquare hchar with ⟨γ, hγ⟩
    refine ⟨polyQ p n e ^ 2 - MvPolynomial.C γ * polyR p n e ^ 2, ?_, ?_, ?_⟩
    · refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
      · exact (MvPolynomial.totalDegree_pow _ _).trans (by omega)
      · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        rw [MvPolynomial.totalDegree_C, zero_add]
        exact (MvPolynomial.totalDegree_pow _ _).trans (by omega)
    · simp only [map_sub, map_pow, map_mul, MvPolynomial.eval_C, eval_polyQ_zero, eval_polyR_zero,
        zero_pow two_ne_zero, mul_zero, sub_self]
    · intro b hndvd hzero
      have hne := eval_polyQ_or_polyR_ne_zero (p := p) (n := n) (e := e) hndvd
      simp only [map_sub, map_pow, map_mul, MvPolynomial.eval_C] at hzero
      set q : ZMod p := MvPolynomial.eval (boolToZMod b) (polyQ p n e)
      set r : ZMod p := MvPolynomial.eval (boolToZMod b) (polyR p n e)
      have hqr : q ^ 2 = γ * r ^ 2 := sub_eq_zero.mp hzero
      by_cases hr0 : r = 0
      · rw [hr0, zero_pow two_ne_zero, mul_zero] at hqr
        have hq0 : q = 0 := sq_eq_zero_iff.mp hqr
        rcases hne with hq | hr
        · exact hq hq0
        · exact hr hr0
      · apply hγ
        refine ⟨q * r⁻¹, ?_⟩
        field_simp [hr0]
        linear_combination -hqr

private noncomputable def zmodProdEquiv {r : ℕ} (p : Fin r → ℕ)
    (hp : ∀ i, Nat.Prime (p i)) (hpair : Pairwise (fun i j ↦ p i ≠ p j)) :
    ZMod (∏ i : Fin r, p i) ≃+* (∀ i : Fin r, ZMod (p i)) := by
  have : ∀ i, NeZero (p i) := fun i ↦ ⟨(hp i).ne_zero⟩
  have hm_pos : 0 < ∏ i : Fin r, p i := Finset.prod_pos fun i _ ↦ (hp i).pos
  have : NeZero (∏ i : Fin r, p i) := ⟨hm_pos.ne'⟩
  let f : ZMod (∏ i : Fin r, p i) →+* (∀ i : Fin r, ZMod (p i)) :=
    RingHom.pi fun i ↦
      ZMod.castHom (Finset.dvd_prod_of_mem p (Finset.mem_univ i)) (ZMod (p i))
  have hf_inj : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have hdvd_all : ∀ i ∈ (Finset.univ : Finset (Fin r)), p i ∣ x.val := by
      intro i _
      have hi : ZMod.castHom (Finset.dvd_prod_of_mem p (Finset.mem_univ i)) (ZMod (p i)) x = 0 :=
        congrFun hx i
      have hcast : ((x.val : ℕ) : ZMod (p i)) = 0 := by
        rw [← ZMod.natCast_zmod_val x] at hi
        rwa [map_natCast] at hi
      exact (ZMod.natCast_eq_zero_iff x.val (p i)).mp hcast
    have hcop : Set.Pairwise (Finset.univ : Finset (Fin r)) (fun i j ↦ Nat.Coprime (p i) (p j)) :=
      fun i _ j _ hij ↦ (Nat.coprime_primes (hp i) (hp j)).mpr (hpair hij)
    have hprod_dvd : (∏ i : Fin r, p i) ∣ x.val :=
      prod_dvd_of_natCoprime Finset.univ p hcop hdvd_all
    have hx0 : ((x.val : ℕ) : ZMod (∏ i : Fin r, p i)) = 0 :=
      (ZMod.natCast_eq_zero_iff x.val (∏ i : Fin r, p i)).mpr hprod_dvd
    simpa [ZMod.natCast_zmod_val] using hx0
  have hcard :
      Fintype.card (ZMod (∏ i : Fin r, p i)) = Fintype.card (∀ i : Fin r, ZMod (p i)) := by
    rw [ZMod.card, Fintype.card_pi]
    simp [ZMod.card]
  exact RingEquiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, hcard⟩)

private theorem zmodProdEquiv_apply {r : ℕ} (p : Fin r → ℕ)
    (hp : ∀ i, Nat.Prime (p i)) (hpair : Pairwise (fun i j ↦ p i ≠ p j))
    (x : ZMod (∏ i : Fin r, p i)) (i : Fin r) :
    zmodProdEquiv p hp hpair x i =
      ZMod.castHom (Finset.dvd_prod_of_mem p (Finset.mem_univ i)) (ZMod (p i)) x :=
  rfl

private theorem nat_le_ceil_rpow_pow {r n : ℕ} (hr : 1 ≤ r) :
    n ≤ (Nat.ceil ((n : ℝ) ^ ((1 : ℝ) / (r : ℝ)))) ^ r := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hbase_nonneg : (0 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / (r : ℝ)) :=
    Real.rpow_nonneg (Nat.cast_nonneg n) _
  have hceil : (n : ℝ) ^ ((1 : ℝ) / (r : ℝ)) ≤ (Nat.ceil ((n : ℝ) ^ ((1 : ℝ) / (r : ℝ))) : ℝ) :=
    Nat.le_ceil _
  have hpow := pow_le_pow_left₀ hbase_nonneg hceil r
  have hlhs : ((n : ℝ) ^ ((1 : ℝ) / (r : ℝ))) ^ r = (n : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n),
      one_div_mul_cancel hr_pos.ne', Real.rpow_one]
  rw [hlhs] at hpow
  exact_mod_cast hpow

private theorem boolWeight_pos_of_ne_false {n : ℕ} {b : Fin n → Bool}
    (hb : b ≠ fun _ ↦ false) : 0 < boolWeight b := by
  rw [Nat.pos_iff_ne_zero]
  intro hzero
  apply hb
  funext i
  by_contra hbi
  have htrue : b i = true := by cases h : b i <;> simp_all
  have hmem : i ∈ Finset.univ.filter (fun j : Fin n ↦ b j = true) := by simp [htrue]
  exact Finset.card_ne_zero_of_mem hmem hzero

private theorem boolWeight_le {n : ℕ} (b : Fin n → Bool) : boolWeight b ≤ n := by
  calc
    boolWeight b = (Finset.univ.filter fun i : Fin n ↦ b i = true).card := rfl
    _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le _ _
    _ = n := Fintype.card_fin n

/-- **Theorem A.1** (numbered Theorem 1.1 in Appendix A): For any product $m = \prod_{i=1}^r p_i$
of $r \ge 1$ pairwise distinct primes and any $n \in \mathbb{N}$, there exists a classical
polynomial $P \in \mathbb{Z}_m[x_1, \dots, x_n]$ of total degree at most
$2 \lceil n^{1/r} \rceil$ that weakly represents the OR function modulo $m$. -/
theorem theorem_app_A_1 (r n : ℕ) (hr : 1 ≤ r) (p : Fin r → ℕ)
    (hp : ∀ i, Nat.Prime (p i)) (hpair : Pairwise (fun i j ↦ p i ≠ p j)) :
    ∃ P : MvPolynomial (Fin n) (ZMod (∏ i : Fin r, p i)),
      P.totalDegree ≤ 2 * Nat.ceil ((n : ℝ) ^ ((1 : ℝ) / r)) ∧
        WeaklyRepresentsORMod (∏ i : Fin r, p i) n P := by
  classical
  set m : ℕ := ∏ i : Fin r, p i
  by_cases hn : n = 0
  · subst hn
    refine ⟨0, by simp, ?_⟩
    rw [weaklyRepresentsORMod_iff]
    refine ⟨by simp, fun b hb ↦ absurd (funext fun i ↦ i.elim0) hb⟩
  · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
    set c : ℕ := Nat.ceil ((n : ℝ) ^ ((1 : ℝ) / r))
    have hn_le_cr : n ≤ c ^ r := nat_le_ceil_rpow_pow hr
    have hc_pos : 0 < c := by
      by_contra hc0
      have hc_eq : c = 0 := by omega
      rw [hc_eq, zero_pow (by omega : r ≠ 0)] at hn_le_cr
      omega
    let e : Fin r → ℕ := fun i ↦ Nat.clog (p i) (c + 1)
    have he_gt : ∀ i : Fin r, c < p i ^ (e i) := fun i ↦
      Nat.lt_of_succ_le (Nat.le_pow_clog (hp i).one_lt (c + 1))
    have he_pred_le : ∀ i : Fin r, p i ^ (e i - 1) ≤ c := by
      intro i
      have hlt : p i ^ (e i - 1) < c + 1 :=
        Nat.pow_pred_clog_lt_self (p i) (by omega : 1 < c + 1)
      omega
    have hPi_exists :
        ∀ i : Fin r, ∃ Pi : MvPolynomial (Fin n) (ZMod (p i)),
          Pi.totalDegree ≤ 2 * p i ^ (e i - 1) ∧
            MvPolynomial.eval 0 Pi = 0 ∧
            ∀ b : Fin n → Bool, ¬ p i ^ (e i) ∣ boolWeight b →
              MvPolynomial.eval (boolToZMod b) Pi ≠ 0 := by
      intro i
      have : Fact (p i).Prime := ⟨hp i⟩
      exact exists_prime_poly (p i) n (e i)
    choose Pi hPi_deg hPi_zero hPi_nonzero using hPi_exists
    let equiv := zmodProdEquiv p hp hpair
    let S : Finset (Fin n →₀ ℕ) := Finset.univ.biUnion fun i : Fin r ↦ (Pi i).support
    let P : MvPolynomial (Fin n) (ZMod m) :=
      ∑ d ∈ S, MvPolynomial.monomial d (equiv.symm fun i ↦ (Pi i).coeff d)
    have hP_coeff : ∀ d : Fin n →₀ ℕ, P.coeff d = equiv.symm fun i ↦ (Pi i).coeff d := by
      intro d
      simp only [P, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, Finset.sum_ite_eq']
      split_ifs with hd
      · rfl
      · have hzero : (fun i : Fin r ↦ (Pi i).coeff d) = 0 := by
          funext i
          by_contra hne
          have hmem : d ∈ S := Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
            MvPolynomial.mem_support_iff.mpr hne⟩
          exact hd hmem
        rw [hzero, map_zero]
    have hP_map : ∀ i : Fin r,
        MvPolynomial.map
          (ZMod.castHom (Finset.dvd_prod_of_mem p (Finset.mem_univ i)) (ZMod (p i))) P = Pi i := by
      intro i
      ext d
      rw [MvPolynomial.coeff_map, hP_coeff d]
      change equiv (equiv.symm fun j ↦ (Pi j).coeff d) i = (Pi i).coeff d
      rw [equiv.apply_symm_apply]
    have hP_deg : P.totalDegree ≤ 2 * c := by
      rw [MvPolynomial.totalDegree]
      refine Finset.sup_le fun d hd ↦ ?_
      have hd_ne : P.coeff d ≠ 0 := MvPolynomial.mem_support_iff.mp hd
      rw [hP_coeff d] at hd_ne
      have hvec_ne : (fun i : Fin r ↦ (Pi i).coeff d) ≠ 0 := by
        intro h0
        rw [h0, map_zero] at hd_ne
        exact hd_ne rfl
      obtain ⟨i, hi⟩ : ∃ i : Fin r, (Pi i).coeff d ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hvec_ne (funext hall)
      have hd_mem : d ∈ (Pi i).support := MvPolynomial.mem_support_iff.mpr hi
      have hd_le : d.sum (fun _ k ↦ k) ≤ (Pi i).totalDegree :=
        Finset.le_sup (f := fun s : Fin n →₀ ℕ ↦ s.sum fun _ k ↦ k) hd_mem
      exact hd_le.trans ((hPi_deg i).trans (Nat.mul_le_mul_left 2 (he_pred_le i)))
    have hP_zero : MvPolynomial.eval 0 P = 0 := by
      apply equiv.injective
      rw [map_zero]
      funext i
      rw [zmodProdEquiv_apply]
      let φ := ZMod.castHom (Finset.dvd_prod_of_mem p (Finset.mem_univ i)) (ZMod (p i))
      have heval : φ (MvPolynomial.eval 0 P) =
          MvPolynomial.eval (φ ∘ (0 : Fin n → ZMod m)) (MvPolynomial.map φ P) := by
        rw [MvPolynomial.eval_map, MvPolynomial.eval, MvPolynomial.coe_eval₂Hom,
          MvPolynomial.hom_eval₂]
        simp
      have hcomp : φ ∘ (0 : Fin n → ZMod m) = 0 := by
        funext j
        simp
      rw [heval, hcomp, hP_map i, hPi_zero i]
      rfl
    have hP_nonzero :
        ∀ b : Fin n → Bool, b ≠ (fun _ ↦ false) → MvPolynomial.eval (boolToZMod b) P ≠ 0 := by
      intro b hb hzero
      have hwt_pos : 0 < boolWeight b := boolWeight_pos_of_ne_false hb
      have hwt_lt : boolWeight b < ∏ i : Fin r, p i ^ (e i) := by
        calc
          boolWeight b ≤ n := boolWeight_le b
          _ ≤ c ^ r := hn_le_cr
          _ < (c + 1) ^ r := Nat.pow_lt_pow_left (Nat.lt_succ_self c) (by omega)
          _ = ∏ _ : Fin r, (c + 1) := by simp
          _ ≤ ∏ i : Fin r, p i ^ (e i) :=
            Finset.prod_le_prod fun i _ ↦ he_gt i
      have hex : ∃ i : Fin r, ¬ p i ^ (e i) ∣ boolWeight b := by
        by_contra hall
        push Not at hall
        have hcop : Set.Pairwise (Finset.univ : Finset (Fin r))
            (fun i j ↦ Nat.Coprime (p i ^ (e i)) (p j ^ (e j))) := by
          intro i _ j _ hij
          exact ((Nat.coprime_primes (hp i) (hp j)).mpr (hpair hij)).pow _ _
        have hprod_dvd : (∏ i : Fin r, p i ^ (e i)) ∣ boolWeight b :=
          prod_dvd_of_natCoprime Finset.univ (fun i ↦ p i ^ (e i)) hcop fun i _ ↦ hall i
        exact (Nat.le_of_dvd hwt_pos hprod_dvd).not_gt hwt_lt
      rcases hex with ⟨i, hi⟩
      let φ := ZMod.castHom (Finset.dvd_prod_of_mem p (Finset.mem_univ i)) (ZMod (p i))
      have heval : φ (MvPolynomial.eval (boolToZMod b) P) =
          MvPolynomial.eval (φ ∘ boolToZMod b) (MvPolynomial.map φ P) := by
        rw [MvPolynomial.eval_map, MvPolynomial.eval, MvPolynomial.coe_eval₂Hom,
          MvPolynomial.hom_eval₂]
        simp only [RingHom.comp_id]
        rfl
      have hcomp : φ ∘ boolToZMod (m := m) b = boolToZMod (m := p i) b := by
        funext j
        change φ (if b j then 1 else 0) = if b j then 1 else 0
        cases b j <;> simp
      have hPi_val : MvPolynomial.eval (boolToZMod b) (Pi i) = 0 := by
        rw [← hP_map i, ← hcomp, ← heval, hzero, map_zero]
      exact hPi_nonzero i b hi hPi_val
    refine ⟨P, hP_deg, ?_⟩
    rw [weaklyRepresentsORMod_iff]
    exact ⟨hP_zero, hP_nonzero⟩

end

end Papers.lipics_ccc_2015_72
