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

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Log
public import Papers.lipics_ccc_2015_72.Defs

import Mathlib.Tactic
import PaperLib.Combinatorics.Additive.NonClassicalPolynomial
import Papers.lipics_ccc_2015_72.TaoZiegler

/-!
# Weak Representation of OR by Nonclassical Polynomials (Section 5 & Theorem 1.5)

Formalization of Section 5 (Lemma 5.2, Theorem 5.3, Claims 5.4–5.6, Lemma 5.7) and Theorem 1.5
of Abhishek Bhowmick and Shachar Lovett, *Nonclassical Polynomials as a Barrier to Polynomial Lower
Bounds* (LIPIcs CCC 2015, doi:10.4230/LIPIcs.CCC.2015.72).

All proofs use standard Lean axioms only.

## Main results

* `lemma_5_2` and `theorem_1_5_upper`: explicit $O(\log n)$-degree nonclassical polynomial over
  $\mathbb{F}_p^n$ weakly representing the OR function.
* `claim_5_4` and `claim_5_5`: existence of nonzero Boolean roots for a single polynomial and for a
  family of bounded-degree, bounded-depth nonclassical polynomials.
* `claim_5_6`: the Hamming ball $B(n, d)$ is an interpolating set on $\{0,1\}^n$ for degree-$d$
  nonclassical polynomials.
* `lemma_5_7`: finding a large combinatorial cube on which a low-degree, low-depth nonclassical
  polynomial vanishes identically.
* `theorem_5_3_exp`, `theorem_5_3`, `theorem_1_5_lower`: $\Omega((\log_p n)^{1/r})$ degree lower
  bound for any $r$-tuple of nonclassical polynomials weakly representing the OR function (the
  bound holds for any primes $p_1, \dots, p_r$, without needing pairwise distinctness).
* `weaklyRepresentsORSingle_witness`, `weaklyRepresentsOR_witness`: non-degenerate concrete
  witnesses for `WeaklyRepresentsORSingle` and `WeaklyRepresentsOR`.
-/

namespace Papers.lipics_ccc_2015_72

open Finset
open scoped BigOperators fwdDiff

public section

/-! ### Section 5: Upper Bound Construction (Lemma 5.2 & Theorem 1.5 Upper Bound) -/

private lemma isGroupPolynomialOfDegLe_sum {Y G ι : Type*} [AddCommMonoid Y] [AddCommGroup G]
    {d : ℕ} (s : Finset ι) {f : ι → Y → G}
    (hf : ∀ i ∈ s, GroupPolynomial.IsGroupPolynomialOfDegLe d (f i)) :
    GroupPolynomial.IsGroupPolynomialOfDegLe d (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma coe_real_ne_zero_of_Ioo {r : ℝ} (h0 : 0 < r) (h1 : r < 1) :
    (r : UnitAddCircle) ≠ 0 := by
  intro h
  rw [QuotientAddGroup.eq_zero_iff] at h
  rcases h with ⟨z, hz⟩
  have hz' : (z : ℝ) = r := by simpa [zsmul_eq_mul] using hz
  have hz0 : (0 : ℤ) < z := Int.cast_pos.mp (hz'.symm ▸ h0)
  have hz1 : z < (1 : ℤ) := Int.cast_lt.mp (by simpa using hz'.symm ▸ h1)
  omega

private lemma boolWeight_pos_of_ne_false {n : ℕ} {b : Fin n → Bool}
    (hb : b ≠ fun _ ↦ false) : 0 < boolWeight b := by
  rw [Nat.pos_iff_ne_zero]
  intro hzero
  apply hb
  funext i
  by_contra hbi
  have htrue : b i = true := by cases h : b i <;> simp_all
  have hmem : i ∈ Finset.univ.filter (fun j : Fin n ↦ b j = true) := by simp [htrue]
  exact Finset.card_ne_zero_of_mem hmem hzero

private lemma boolWeight_le {n : ℕ} (b : Fin n → Bool) : boolWeight b ≤ n :=
  (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin n)

private lemma boolToZMod_apply {m n : ℕ} (b : Fin n → Bool) (i : Fin n) :
    boolToZMod (m := m) b i = if b i then 1 else 0 := rfl

private lemma hammingWeight_zero {p n : ℕ} : hammingWeight (p := p) (n := n) 0 = 0 := by
  change ∑ i : Fin n, ((0 : Fin n → ZMod p) i).val = 0
  simp

private lemma isNonclassicalPolyOfDegLe_hammingWeight_div_pow {p n k : ℕ} [hp : Fact p.Prime]
    (hk : 1 ≤ k) :
    IsNonclassicalPolyOfDegLe p n (1 + (p - 1) * (k - 1))
      (fun x : Fin n → ZMod p ↦ (((hammingWeight x : ℝ) / (p : ℝ) ^ k : ℝ) : UnitAddCircle)) := by
  let d : ℕ := 1 + (p - 1) * (k - 1)
  have hd1 : 1 ≤ d := Nat.le_add_right 1 _
  have hmono (j : Fin n) :
      GroupPolynomial.IsGroupPolynomialOfDegLe d
        (MultilinearMap.nonClassicalMonomial p d (Pi.single j 1)) := by
    apply MultilinearMap.isGroupPolynomialOfDegLe_nonClassicalMonomial
    have hsum1 : ∑ i : Fin n, Pi.single j (1 : ℕ) i = 1 := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hij; simp [Pi.single_eq_of_ne hij]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    omega
  have hsum :
      GroupPolynomial.IsGroupPolynomialOfDegLe d
        (∑ j : Fin n, MultilinearMap.nonClassicalMonomial p d (Pi.single j 1)) :=
    isGroupPolynomialOfDegLe_sum Finset.univ fun j _ ↦ hmono j
  convert hsum using 1
  ext x
  simp only [Finset.sum_apply, MultilinearMap.nonClassicalMonomial_apply]
  have hterm (j : Fin n) :
      (((∏ i : Fin n, ((x i).val : ℤ) ^ (Pi.single j (1 : ℕ) i) : ℤ) : ℝ) /
          ((p : ℕ) : ℝ) ^ ((d - ∑ i : Fin n, Pi.single j (1 : ℕ) i) / (p - 1) + 1) :
            UnitAddCircle) =
        ((((x j).val : ℝ) / (p : ℝ) ^ k : ℝ) : UnitAddCircle) := by
    have hprod : (∏ i : Fin n, ((x i).val : ℤ) ^ (Pi.single j (1 : ℕ) i)) = ((x j).val : ℤ) := by
      rw [Finset.prod_eq_single j]
      · simp
      · intro i _ hij; simp [Pi.single_eq_of_ne hij]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    have hsum1 : ∑ i : Fin n, Pi.single j (1 : ℕ) i = 1 := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hij; simp [Pi.single_eq_of_ne hij]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    have hexp : (d - ∑ i : Fin n, Pi.single j (1 : ℕ) i) / (p - 1) + 1 = k := by
      rw [hsum1, show d - 1 = (p - 1) * (k - 1) by simp [d],
        Nat.mul_div_right (k - 1) (Nat.sub_pos_of_lt hp.out.one_lt)]
      omega
    rw [hprod, hexp]
    push_cast
    rfl
  rw [Finset.sum_congr rfl fun j _ ↦ hterm j, ← QuotientAddGroup.mk_sum]
  congr 1
  simp only [hammingWeight, Nat.cast_sum]
  rw [Finset.sum_div]

/-- **Lemma 5.2**: For any prime $p$ and $n \in \mathbb{N}$, there exists a nonclassical polynomial
$f : \mathbb{F}_p^n \to \mathbb{T}$ of degree at most $1 + (p - 1)(\lceil \log_p(n + 1) \rceil - 1)$
that weakly represents the OR function. -/
theorem lemma_5_2 (p n : ℕ) [hp : Fact p.Prime] :
    ∃ f : (Fin n → ZMod p) → UnitAddCircle,
      IsNonclassicalPolyOfDegLe p n (1 + (p - 1) * (Nat.clog p (n + 1) - 1)) f ∧
        WeaklyRepresentsORSingle p n f := by
  let k : ℕ := max 1 (Nat.clog p (n + 1))
  have hk1 : 1 ≤ k := le_max_left 1 _
  have hk_sub : k - 1 = Nat.clog p (n + 1) - 1 := by omega
  have hn_lt : n < p ^ k := by
    by_cases hn0 : n = 0
    · subst hn0
      calc 0 < 1 := Nat.zero_lt_one
        _ < p := hp.out.one_lt
        _ = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ k := Nat.pow_le_pow_right hp.out.pos hk1
    · have hle : n + 1 ≤ p ^ Nat.clog p (n + 1) := Nat.le_pow_clog hp.out.one_lt (n + 1)
      have hpow : p ^ Nat.clog p (n + 1) ≤ p ^ k :=
        Nat.pow_le_pow_right hp.out.pos (le_max_right 1 _)
      omega
  let f : (Fin n → ZMod p) → UnitAddCircle :=
    fun x ↦ (((hammingWeight x : ℝ) / (p : ℝ) ^ k : ℝ) : UnitAddCircle)
  refine ⟨f, ?_, ?_⟩
  · simpa [hk_sub] using isNonclassicalPolyOfDegLe_hammingWeight_div_pow (p := p) (n := n) hk1
  · rw [weaklyRepresentsORSingle_iff]
    refine ⟨?_, fun b hb ↦ ?_⟩
    · simp [f, hammingWeight_zero]
    · have hpos : 0 < hammingWeight (boolToZMod (m := p) b) := by
        rw [hammingWeight_boolToZMod]
        exact boolWeight_pos_of_ne_false hb
      have hlt : hammingWeight (boolToZMod (m := p) b) < p ^ k := by
        rw [hammingWeight_boolToZMod]
        exact (boolWeight_le b).trans_lt hn_lt
      have hp_pos : (0 : ℝ) < (p : ℝ) ^ k := pow_pos (Nat.cast_pos.mpr hp.out.pos) k
      have hr0 : (0 : ℝ) < (hammingWeight (boolToZMod (m := p) b) : ℝ) / (p : ℝ) ^ k :=
        div_pos (Nat.cast_pos.mpr hpos) hp_pos
      have hr1 : (hammingWeight (boolToZMod (m := p) b) : ℝ) / (p : ℝ) ^ k < 1 :=
        (div_lt_one hp_pos).mpr (by exact_mod_cast hlt)
      exact coe_real_ne_zero_of_Ioo hr0 hr1

private lemma nat_clog_le_ceil_logb {p m : ℕ} (hp : 1 < p) (hm : 1 ≤ m) :
    Nat.clog p m ≤ Nat.ceil (Real.logb p m) := by
  rw [Nat.clog_le_iff_le_pow hp]
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hle : Real.logb p m ≤ (Nat.ceil (Real.logb p m) : ℝ) := Nat.le_ceil _
  have hrpow : (m : ℝ) ≤ (p : ℝ) ^ (Nat.ceil (Real.logb p m) : ℝ) := by
    calc (m : ℝ) = (p : ℝ) ^ Real.logb p m :=
          (Real.rpow_logb (by linarith) hp1.ne' hm_pos).symm
      _ ≤ (p : ℝ) ^ (Nat.ceil (Real.logb p m) : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hp1.le hle
  rw [Real.rpow_natCast] at hrpow
  exact_mod_cast hrpow

/-- Ceiling-logarithm form of Lemma 5.2. -/
theorem lemma_5_2_ceil_logb (p n : ℕ) [hp : Fact p.Prime] :
    ∃ f : (Fin n → ZMod p) → UnitAddCircle,
      IsNonclassicalPolyOfDegLe p n (1 + (p - 1) * Nat.ceil (Real.logb p (n + 1))) f ∧
        WeaklyRepresentsORSingle p n f := by
  obtain ⟨f, hdeg, hrep⟩ := lemma_5_2 p n
  refine ⟨f, hdeg.mono ?_, hrep⟩
  have hclog : Nat.clog p (n + 1) - 1 ≤ Nat.ceil (Real.logb p (n + 1)) := by
    have h1 := nat_clog_le_ceil_logb hp.out.one_lt (by omega : 1 ≤ n + 1)
    push_cast at h1
    exact (Nat.sub_le _ 1).trans h1
  exact Nat.add_le_add_left (Nat.mul_le_mul_left (p - 1) hclog) 1

/-- **Theorem 1.5 (Upper bound)**: For any prime $p$ and $n \in \mathbb{N}$, there exists a
nonclassical polynomial $f : \mathbb{F}_p^n \to \mathbb{T}$ of degree at most
$p(\lceil \log_p(n + 1) \rceil + 1)$ weakly representing OR. -/
theorem theorem_1_5_upper (p n : ℕ) [hp : Fact p.Prime] :
    ∃ f : (Fin n → ZMod p) → UnitAddCircle,
      IsNonclassicalPolyOfDegLe p n (p * (Nat.clog p (n + 1) + 1)) f ∧
        WeaklyRepresentsORSingle p n f := by
  obtain ⟨f, hdeg, hrep⟩ := lemma_5_2 p n
  refine ⟨f, hdeg.mono ?_, hrep⟩
  calc 1 + (p - 1) * (Nat.clog p (n + 1) - 1)
      ≤ p + p * Nat.clog p (n + 1) := by
        gcongr
        · exact hp.out.one_lt.le
        · exact Nat.sub_le p 1
        · exact Nat.sub_le _ 1
    _ = p * (Nat.clog p (n + 1) + 1) := by ring

/-- Logarithmic-degree form of Theorem 1.5 (Upper bound): for fixed prime $p$, $O(\log n)$
degree suffices for all $n \ge 2$. -/
theorem theorem_1_5_upper_log (p : ℕ) [hp : Fact p.Prime] :
    ∃ C : ℝ, 0 < C ∧
      ∀ n : ℕ, 2 ≤ n →
        ∃ f : (Fin n → ZMod p) → UnitAddCircle,
          IsNonclassicalPolyOfDegLe p n (Nat.floor (C * Real.log n)) f ∧
            WeaklyRepresentsORSingle p n f := by
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.one_lt
  have hlogp : 0 < Real.log p := Real.log_pos hp1
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨2 * (p : ℝ) / Real.log 2 + 2 * (p : ℝ) / Real.log p, by positivity, fun n hn ↦ ?_⟩
  obtain ⟨f, hdeg, hrep⟩ := theorem_1_5_upper p n
  refine ⟨f, hdeg.mono ?_, hrep⟩
  apply Nat.le_floor
  have hn_real : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlogn_ge : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) hn_real
  have hclog_lt : (Nat.clog p (n + 1) : ℝ) < Real.logb p (n + 1) + 1 := by
    have hc : Nat.clog p (n + 1) ≤ Nat.ceil (Real.logb p (n + 1)) := by
      have h1 := nat_clog_le_ceil_logb hp.out.one_lt (by omega : 1 ≤ n + 1)
      push_cast at h1
      exact h1
    have hlogb_nonneg : 0 ≤ Real.logb p (n + 1) :=
      Real.logb_nonneg hp1 (by exact_mod_cast (by omega : 1 ≤ n + 1))
    calc (Nat.clog p (n + 1) : ℝ)
        ≤ (Nat.ceil (Real.logb p (n + 1)) : ℝ) := by exact_mod_cast hc
      _ < Real.logb p (n + 1) + 1 := Nat.ceil_lt_add_one hlogb_nonneg
  have hlog_np1 : Real.log (n + 1) ≤ 2 * Real.log n := by
    have h1 : (n : ℝ) + 1 ≤ (n : ℝ) ^ 2 := by nlinarith
    calc Real.log (n + 1) ≤ Real.log ((n : ℝ) ^ 2) := Real.log_le_log (by positivity) h1
      _ = 2 * Real.log n := by rw [Real.log_pow]; norm_num
  have hlogb_le : Real.logb p (n + 1) ≤ 2 * Real.log n / Real.log p := by
    rw [Real.logb]
    exact div_le_div_of_nonneg_right hlog_np1 hlogp.le
  have hdiv2 : 1 ≤ Real.log n / Real.log 2 := (one_le_div hlog2).mpr hlogn_ge
  calc ((p * (Nat.clog p (n + 1) + 1) : ℕ) : ℝ)
      = (p : ℝ) * ((Nat.clog p (n + 1) : ℝ) + 1) := by push_cast; ring
    _ ≤ (p : ℝ) * (2 * Real.log n / Real.log p + 2) := by nlinarith
    _ = 2 * (p : ℝ) * 1 + (2 * (p : ℝ) / Real.log p) * Real.log n := by ring
    _ ≤ 2 * (p : ℝ) * (Real.log n / Real.log 2) +
          (2 * (p : ℝ) / Real.log p) * Real.log n := by nlinarith
    _ = (2 * (p : ℝ) / Real.log 2 + 2 * (p : ℝ) / Real.log p) * Real.log n := by ring

/-! ### Section 5: Claims 5.4, 5.5, and 5.6 -/

/-- **Claim 5.4**: If $f : \mathbb{F}_p^n \to \mathbb{T}$ has degree $\le d$, depth $< k$, and
$f(0) = 0$, and $(p^k - 1) d < n$, then $f$ vanishes at some nonzero point in $\{0,1\}^n$. -/
theorem claim_5_4 {p n d k : ℕ} [Fact p.Prime]
    {f : (Fin n → ZMod p) → UnitAddCircle}
    (hf_deg : IsNonclassicalPolyOfDegLe p n d f) (hf_depth : HasDepthLt p n k f)
    (hf0 : f 0 = 0) (hn : (p ^ k - 1) * d < n) :
    ∃ b : Fin n → Bool, b ≠ (fun _ ↦ false) ∧ f (boolToZMod b) = 0 := by
  classical
  let φ : torusSubgroup p k → ZMod p := fun x ↦ if x.1 = 0 then 0 else 1
  have hmem0 : f 0 ∈ torusSubgroup p k := hf0.symm ▸ (torusSubgroup p k).zero_mem
  obtain ⟨g, hg_deg, hg_eval⟩ := lemma_2_2 hf_deg hf_depth hmem0 φ
  by_contra hnone
  push Not at hnone
  have h0 : MvPolynomial.eval 0 g = 0 := by
    rw [← boolToZMod_false (m := p), hg_eval, boolToZMod_false]
    simp [φ, hf0]
  have h1 : ∀ b : Fin n → Bool, b ≠ (fun _ ↦ false) → MvPolynomial.eval (boolToZMod b) g = 1 := by
    intro b hb
    rw [hg_eval]
    simp [φ, hnone b hb]
  have hge : n ≤ g.totalDegree := totalDegree_ge_of_computes_OR h0 h1
  omega

/-- **Claim 5.5**: If $f_1, \dots, f_r : \mathbb{F}_p^n \to \mathbb{T}$ all have degree $\le d$,
depth $< k$, and $f_i(0) = 0$, and $(p^k - 1) d r < n$, then they share a common root in
$\{0,1\}^n \setminus \{0^n\}$. -/
theorem claim_5_5 {p n d k r : ℕ} [Fact p.Prime]
    {f : Fin r → (Fin n → ZMod p) → UnitAddCircle}
    (hf_deg : ∀ i, IsNonclassicalPolyOfDegLe p n d (f i))
    (hf_depth : ∀ i, HasDepthLt p n k (f i))
    (hf0 : ∀ i, f i 0 = 0) (hn : (p ^ k - 1) * d * r < n) :
    ∃ b : Fin n → Bool, b ≠ (fun _ ↦ false) ∧ ∀ i, f i (boolToZMod b) = 0 := by
  classical
  let φ : torusSubgroup p k → ZMod p := fun x ↦ if x.1 = 0 then 0 else 1
  have hg_ex : ∀ i : Fin r, ∃ gi : MvPolynomial (Fin n) (ZMod p),
      gi.totalDegree ≤ (p ^ k - 1) * d ∧
      ∀ b : Fin n → Bool,
        MvPolynomial.eval (boolToZMod b) gi =
          φ ⟨f i (boolToZMod b), mem_torusSubgroup_of_hasDepthLt_of_zero (hf_depth i) (hf0 i) _⟩ :=
    fun i ↦ lemma_2_2 (hf_deg i) (hf_depth i)
      ((hf0 i).symm ▸ (torusSubgroup p k).zero_mem) φ
  choose g hg_deg hg_eval using hg_ex
  let G : MvPolynomial (Fin n) (ZMod p) := 1 - ∏ i : Fin r, (1 - g i)
  have hG_deg : G.totalDegree ≤ (p ^ k - 1) * d * r := by
    refine (MvPolynomial.totalDegree_sub _ _).trans ?_
    rw [MvPolynomial.totalDegree_one, max_eq_right (Nat.zero_le _)]
    refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
    calc ∑ i : Fin r, (1 - g i).totalDegree
        ≤ ∑ i : Fin r, (g i).totalDegree := by
          refine Finset.sum_le_sum fun i _ ↦ (MvPolynomial.totalDegree_sub _ _).trans ?_
          rw [MvPolynomial.totalDegree_one, max_eq_right (Nat.zero_le _)]
      _ ≤ ∑ _i : Fin r, (p ^ k - 1) * d := Finset.sum_le_sum fun i _ ↦ hg_deg i
      _ = (p ^ k - 1) * d * r := by simp [mul_comm]
  by_contra hnone
  push Not at hnone
  have h0 : MvPolynomial.eval 0 G = 0 := by
    have hgi0 (i : Fin r) : MvPolynomial.eval (0 : Fin n → ZMod p) (g i) = 0 := by
      rw [← boolToZMod_false (m := p), hg_eval i, boolToZMod_false]
      simp [φ, hf0 i]
    dsimp only [G]
    rw [map_sub, map_one, map_prod]
    simp_rw [map_sub, map_one, hgi0, sub_zero, Finset.prod_const_one, sub_self]
  have h1 : ∀ b : Fin n → Bool, b ≠ (fun _ ↦ false) → MvPolynomial.eval (boolToZMod b) G = 1 := by
    intro b hb
    obtain ⟨i, hi⟩ := hnone b hb
    have hgi1 : MvPolynomial.eval (boolToZMod b) (g i) = 1 := by
      rw [hg_eval i]
      simp [φ, hi]
    have hprod0 : ∏ j : Fin r, (1 - MvPolynomial.eval (boolToZMod b) (g j)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hgi1, sub_self])
    simp only [G, map_sub, map_one, map_prod]
    rw [hprod0, sub_zero]
  have hge : n ≤ G.totalDegree := totalDegree_ge_of_computes_OR h0 h1
  omega

private lemma fwdDiffList_eq_neg_one_pow_smul_of_sublist_zero {Y G : Type*}
    [AddCommMonoid Y] [AddCommGroup G] :
    ∀ (l : List Y) (f : Y → G) (x : Y),
      (∀ sl : List Y, sl.Sublist l → sl ≠ [] → f (x + sl.sum) = 0) →
      TauCeti.fwdDiffList l f x = (-1 : ℤ) ^ l.length • f x
  | [], f, x, _ => by
    rw [TauCeti.fwdDiffList_nil]
    simp
  | a :: tl, f, x, h => by
    rw [TauCeti.fwdDiffList_cons, fwdDiff_apply]
    have htl_x : TauCeti.fwdDiffList tl f x = (-1 : ℤ) ^ tl.length • f x :=
      fwdDiffList_eq_neg_one_pow_smul_of_sublist_zero tl f x
        fun sl hsl hne ↦ h sl (hsl.cons a) hne
    have hxh : f (x + a) = 0 := by
      simpa using h [a] (List.Sublist.cons_cons a (List.nil_sublist tl)) (by simp)
    have htl_xh : TauCeti.fwdDiffList tl f (x + a) = (-1 : ℤ) ^ tl.length • f (x + a) :=
      fwdDiffList_eq_neg_one_pow_smul_of_sublist_zero tl f (x + a) fun sl hsl _ ↦ by
        simpa [add_assoc] using h (a :: sl) (hsl.cons_cons a) (by simp)
    rw [htl_xh, htl_x, hxh, smul_zero, zero_sub, List.length_cons, pow_succ',
      neg_one_mul, neg_smul]

private lemma exists_sublist_map_of_sublist {α β : Type*} (φ : α → β) :
    ∀ {l : List α} {sl : List β}, sl.Sublist (l.map φ) →
      ∃ sub : List α, sub.Sublist l ∧ sl = sub.map φ
  | [], _, hsl => by
    simp only [List.map_nil, List.sublist_nil] at hsl
    exact ⟨[], List.Sublist.slnil, hsl⟩
  | a :: l, sl, hsl => by
    rw [List.map_cons] at hsl
    cases hsl with
    | cons _ hsl' =>
      obtain ⟨sub, hsub, rfl⟩ := exists_sublist_map_of_sublist φ hsl'
      exact ⟨sub, hsub.cons a, rfl⟩
    | cons_cons _ hsl' =>
      obtain ⟨sub, hsub, rfl⟩ := exists_sublist_map_of_sublist φ hsl'
      exact ⟨a :: sub, hsub.cons_cons a, rfl⟩

private lemma list_map_neg_piSingle_sum_apply {p n : ℕ} :
    ∀ (sub : List (Fin n)), sub.Nodup → ∀ j : Fin n,
      ((sub.map fun i ↦ - Pi.single i (1 : ZMod p)).sum) j = if j ∈ sub then -1 else 0
  | [], _, _ => by simp
  | a :: tl, hnd, j => by
    simp only [List.nodup_cons] at hnd
    rw [List.map_cons, List.sum_cons, Pi.add_apply, Pi.neg_apply,
      list_map_neg_piSingle_sum_apply tl hnd.2 j]
    by_cases hja : j = a
    · subst hja
      simp [hnd.1]
    · simp [hja]

/-- **Claim 5.6**: If $f : \mathbb{F}_p^n \to \mathbb{T}$ has degree $\le d$ and vanishes on the
Hamming ball $B(n, d) \subseteq \{0,1\}^n$, then $f$ vanishes on the entire Boolean cube
$\{0,1\}^n$. -/
theorem claim_5_6 {p n d : ℕ} [Fact p.Prime]
    {f : (Fin n → ZMod p) → UnitAddCircle}
    (hf_deg : IsNonclassicalPolyOfDegLe p n d f)
    (hball : ∀ b ∈ hammingBall n d, f (boolToZMod b) = 0) :
    ∀ b : Fin n → Bool, f (boolToZMod b) = 0 := by
  intro b
  suffices h : ∀ w (b : Fin n → Bool), boolWeight b = w → f (boolToZMod b) = 0 from
    h (boolWeight b) b rfl
  intro w
  induction w using Nat.strong_induction_on with | _ w ih =>
    intro b hw
    by_cases hwd : w ≤ d
    · exact hball b (mem_hammingBall_iff.mpr (hw ▸ hwd))
    · have : d + 1 ≤ w := by omega
      let S : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ b i = true)
      have hScard : S.card = w := hw
      let idx : List (Fin n) := S.toList.take (d + 1)
      have hidx_len : idx.length = d + 1 := by
        simp [idx, S.length_toList, hScard]
        omega
      have hidx_nd : idx.Nodup := (Finset.nodup_toList S).take
      have hidx_true : ∀ i ∈ idx, b i = true := fun i hi ↦
        (Finset.mem_filter.mp ((Finset.mem_toList).mp (List.mem_of_mem_take hi))).2
      let l : List (Fin n → ZMod p) := idx.map (fun i ↦ - Pi.single i (1 : ZMod p))
      have hl_len : l.length = d + 1 := by simp [l, hidx_len]
      have hderiv : TauCeti.fwdDiffList l f (boolToZMod b) = 0 :=
        GroupPolynomial.isGroupPolynomialOfDegLe_iff_apply.mp hf_deg l hl_len (boolToZMod b)
      have hsub_zero : ∀ sl : List (Fin n → ZMod p), sl.Sublist l → sl ≠ [] →
          f (boolToZMod b + sl.sum) = 0 := by
        intro sl hsl hne
        obtain ⟨sub, hsub, rfl⟩ := exists_sublist_map_of_sublist _ hsl
        have hsub_ne : sub ≠ [] := fun h0 ↦ hne (by simp [h0])
        have hsub_nd : sub.Nodup := hsub.nodup hidx_nd
        have hsub_true : ∀ i ∈ sub, b i = true := fun i hi ↦ hidx_true i (hsub.subset hi)
        let b' : Fin n → Bool := fun j ↦ if j ∈ sub then false else b j
        have hvec : boolToZMod (m := p) b +
            (sub.map fun i ↦ - Pi.single i (1 : ZMod p)).sum = boolToZMod b' := by
          ext j
          rw [Pi.add_apply, list_map_neg_piSingle_sum_apply sub hsub_nd j,
            boolToZMod_apply, boolToZMod_apply]
          by_cases hj : j ∈ sub
          · simp [b', hj, hsub_true j hj]
          · simp [b', hj]
        have hwt_lt : boolWeight b' < w := by
          rw [← hw]
          refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
          · intro j hj
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
            by_cases hjs : j ∈ sub
            · simp [b', hjs] at hj
            · simpa [b', hjs] using hj
          · intro heq
            cases sub with
            | nil => exact hsub_ne rfl
            | cons j₀ tl =>
              have hj₀ : j₀ ∈ Finset.univ.filter (fun j : Fin n ↦ b j = true) := by
                simp [hsub_true j₀ List.mem_cons_self]
              rw [← heq, Finset.mem_filter] at hj₀
              simp [b'] at hj₀
        rw [hvec]
        exact ih (boolWeight b') hwt_lt b' rfl
      have hsmul : (-1 : ℤ) ^ l.length • f (boolToZMod b) = 0 :=
        (fwdDiffList_eq_neg_one_pow_smul_of_sublist_zero l f (boolToZMod b) hsub_zero).symm.trans
          hderiv
      have h1 : f (boolToZMod b) = (-1 : ℤ) ^ l.length • ((-1 : ℤ) ^ l.length • f (boolToZMod b)) :=
        by rw [← mul_smul, ← mul_pow]; norm_num
      rw [h1, hsmul, smul_zero]

/-! ### Section 5: Combinatorial Cube Vanishing (Lemma 5.7) -/

private lemma nat_choose_le_pow (j i : ℕ) : Nat.choose j i ≤ j ^ i := by
  have h1 : Nat.choose j i * i.factorial = j.descFactorial i :=
    Nat.descFactorial_eq_factorial_mul_choose j i ▸ mul_comm _ _
  have h2 : j.descFactorial i ≤ j ^ i := Nat.descFactorial_le_pow j i
  have hfac : 1 ≤ i.factorial := Nat.factorial_pos i
  calc Nat.choose j i ≤ Nat.choose j i * i.factorial := Nat.le_mul_of_pos_right _ hfac
    _ = j.descFactorial i := h1
    _ ≤ j ^ i := h2

private lemma geomSum_sub_one_mul (j m : ℕ) (hj : 1 ≤ j) :
    (j - 1) * ∑ i ∈ Finset.range m, j ^ i = j ^ m - 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih, pow_succ']
    have hjm : 1 ≤ j ^ m := Nat.one_le_pow m j hj
    have hjm1 : 1 ≤ j * j ^ m := Nat.mul_pos hj hjm
    zify [hj, hjm, hjm1]
    ring

private lemma sum_choose_le_two_mul_pow {j d : ℕ} (hj : 1 ≤ j) (hd : 1 ≤ d) :
    ∑ i ∈ Finset.range (d + 1), Nat.choose j i ≤ 2 * j ^ d := by
  by_cases hj1 : j = 1
  · subst hj1
    have hsplit : ∑ i ∈ Finset.range (d + 1), Nat.choose 1 i =
        (∑ i ∈ Finset.range 2, Nat.choose 1 i) +
          ∑ i ∈ Finset.Ico 2 (d + 1), Nat.choose 1 i := by
      rw [Finset.sum_range_add_sum_Ico _ (by omega : 2 ≤ d + 1)]
    have hzero : ∑ i ∈ Finset.Ico 2 (d + 1), Nat.choose 1 i = 0 :=
      Finset.sum_eq_zero fun i hi ↦
        Nat.choose_eq_zero_of_lt (by have h := (Finset.mem_Ico.mp hi).1; omega)
    rw [hsplit, hzero, add_zero]
    simp [Finset.sum_range_succ]
  · have hj2 : 2 ≤ j := by omega
    have hle_pow : ∑ i ∈ Finset.range (d + 1), Nat.choose j i ≤
        ∑ i ∈ Finset.range (d + 1), j ^ i :=
      Finset.sum_le_sum fun i _ ↦ nat_choose_le_pow j i
    have hgeom : (j - 1) * ∑ i ∈ Finset.range (d + 1), j ^ i = j ^ (d + 1) - 1 :=
      geomSum_sub_one_mul j (d + 1) hj
    have hmul : j * ∑ i ∈ Finset.range (d + 1), j ^ i ≤ j * (2 * j ^ d) := by
      calc j * ∑ i ∈ Finset.range (d + 1), j ^ i
          ≤ 2 * (j - 1) * ∑ i ∈ Finset.range (d + 1), j ^ i :=
            Nat.mul_le_mul_right _ (by omega)
        _ = 2 * ((j - 1) * ∑ i ∈ Finset.range (d + 1), j ^ i) := by ring
        _ = 2 * (j ^ (d + 1) - 1) := by rw [hgeom]
        _ ≤ 2 * j ^ (d + 1) := Nat.mul_le_mul_left 2 (Nat.sub_le _ _)
        _ = j * (2 * j ^ d) := by rw [pow_succ']; ring
    exact hle_pow.trans (Nat.le_of_mul_le_mul_left hmul hj)

private lemma card_hammingBall_le {j d : ℕ} (hj : 1 ≤ j) (hd : 1 ≤ d) :
    (Finset.univ.filter (fun y : Fin j → Bool ↦ boolWeight y ≤ d)).card ≤ 2 * j ^ d := by
  let e : (Fin j → Bool) ≃ Finset (Fin j) :=
    { toFun := fun y ↦ Finset.univ.filter (fun t ↦ y t = true)
      invFun := fun s t ↦ decide (t ∈ s)
      left_inv := fun y ↦ by ext t; cases h : y t <;> simp [h]
      right_inv := fun s ↦ by ext t; simp }
  have hwt (y : Fin j → Bool) : boolWeight y = (e y).card := rfl
  have hcard_eq :
      (Finset.univ.filter (fun y : Fin j → Bool ↦ boolWeight y ≤ d)).card =
        (Finset.univ.filter (fun s : Finset (Fin j) ↦ s.card ≤ d)).card := by
    refine Finset.card_bij (fun y _ ↦ e y) ?_ ?_ ?_
    · intro y hy; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢; exact hy
    · intro y₁ _ y₂ _ heq; exact e.injective heq
    · intro s hs
      refine ⟨e.symm s, ?_, e.apply_symm_apply s⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
      rwa [hwt, e.apply_symm_apply]
  have hbi :
      (Finset.univ.filter (fun s : Finset (Fin j) ↦ s.card ≤ d)) =
        (Finset.range (d + 1)).biUnion fun i ↦ Finset.univ.powersetCard i := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_range, Finset.mem_powersetCard, Finset.subset_univ]
    constructor
    · intro hs; exact ⟨s.card, Nat.lt_succ_of_le hs, rfl⟩
    · rintro ⟨i, hi, rfl⟩; omega
  rw [hcard_eq, hbi, Finset.card_biUnion]
  · calc ∑ i ∈ Finset.range (d + 1), (Finset.univ.powersetCard i : Finset (Finset (Fin j))).card
        = ∑ i ∈ Finset.range (d + 1), Nat.choose j i := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      _ ≤ 2 * j ^ d := sum_choose_le_two_mul_pow hj hd
  · intro a _ b _ hab
    exact Finset.disjoint_left.mpr fun s hsa hsb ↦
      hab ((Finset.mem_powersetCard.mp hsa).2.symm.trans (Finset.mem_powersetCard.mp hsb).2)

private def embedVec {p m n : ℕ} (e : Fin m ↪ Fin n) :
    (Fin m → ZMod p) →+ (Fin n → ZMod p) where
  toFun v := ∑ i : Fin m, Pi.single (e i) (v i)
  map_zero' := by simp
  map_add' v w := by
    simp only [Pi.add_apply, Pi.single_add, Finset.sum_add_distrib]

private lemma embedVec_boolToZMod {p m n : ℕ} (e : Fin m ↪ Fin n) (b : Fin m → Bool) :
    embedVec (p := p) e (boolToZMod b) =
      boolToZMod (fun a ↦ decide (∃ i : Fin m, e i = a ∧ b i = true)) := by
  ext a
  simp only [embedVec, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Finset.sum_apply, boolToZMod_apply]
  by_cases ha : ∃ i : Fin m, e i = a
  · obtain ⟨i₀, hi₀⟩ := ha
    rw [Finset.sum_eq_single i₀]
    · subst hi₀
      simp
    · intro i _ hne
      have : a ≠ e i := fun h ↦ hne (e.injective (hi₀.trans h)).symm
      simp [Pi.single_eq_of_ne this]
    · intro hi; exact absurd (Finset.mem_univ i₀) hi
  · have hex : ¬ (∃ i : Fin m, e i = a ∧ b i = true) := fun ⟨i, hi, _⟩ ↦ ha ⟨i, hi⟩
    rw [Finset.sum_eq_zero]
    · simp [hex]
    · intro i _
      have : a ≠ e i := fun h ↦ ha ⟨i, h.symm⟩
      simp [Pi.single_eq_of_ne this]

private def cubeBool {m n : ℕ} (S : Fin m → Finset (Fin n)) (y : Fin m → Bool) :
    Fin n → Bool :=
  fun a ↦ decide (∃ j : Fin m, y j = true ∧ a ∈ S j)

private def cubeHom {p m n : ℕ} (S : Fin m → Finset (Fin n)) :
    (Fin m → ZMod p) →+ (Fin n → ZMod p) where
  toFun y a := ∑ i : Fin m, if a ∈ S i then y i else 0
  map_zero' := by ext; simp
  map_add' y z := by
    ext a
    simp only [Pi.add_apply]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp

private lemma cubeHom_boolToZMod {p m n : ℕ} {S : Fin m → Finset (Fin n)}
    (hdisj : Pairwise (fun i j ↦ Disjoint (S i) (S j))) (y : Fin m → Bool) :
    cubeHom (p := p) S (boolToZMod y) =
      boolToZMod (fun a ↦ decide (∃ i : Fin m, y i = true ∧ a ∈ S i)) := by
  ext a
  simp only [cubeHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, boolToZMod_apply]
  by_cases ha : ∃ i : Fin m, a ∈ S i
  · obtain ⟨i₀, hi₀⟩ := ha
    rw [Finset.sum_eq_single i₀]
    · have hex : (∃ i : Fin m, y i = true ∧ a ∈ S i) ↔ y i₀ = true := by
        refine ⟨fun ⟨i, hyi, hai⟩ ↦ ?_, fun h ↦ ⟨i₀, h, hi₀⟩⟩
        rcases eq_or_ne i i₀ with rfl | hne
        · exact hyi
        · exact absurd hai (Finset.disjoint_left.mp (hdisj hne.symm) hi₀)
      simp [hi₀, hex]
    · intro i _ hne
      have hni : a ∉ S i := Finset.disjoint_left.mp (hdisj hne.symm) hi₀
      simp [hni]
    · intro hi; exact absurd (Finset.mem_univ i₀) hi
  · push Not at ha
    have hex : ¬ (∃ i : Fin m, y i = true ∧ a ∈ S i) := fun ⟨i, _, hai⟩ ↦ ha i hai
    rw [Finset.sum_eq_zero]
    · simp [hex]
    · intro i _; simp [ha i]

private lemma cubeBool_biUnion {k l n : ℕ} (T : Fin l → Finset (Fin k))
    (S : Fin k → Finset (Fin n)) (z : Fin l → Bool) :
    cubeBool (fun u ↦ (T u).biUnion S) z = cubeBool S (cubeBool T z) := by
  classical
  ext a
  simp only [cubeBool, decide_eq_decide, Finset.mem_biUnion, decide_eq_true_eq]
  constructor
  · rintro ⟨u, hzu, j, hj, haj⟩
    exact ⟨j, ⟨u, hzu, hj⟩, haj⟩
  · rintro ⟨j, ⟨u, hzu, hj⟩, haj⟩
    exact ⟨u, hzu, j, hj, haj⟩

private lemma hasDepthLt_shift_comp_hom {p m n k : ℕ} {f : (Fin n → ZMod p) → UnitAddCircle}
    (hf : HasDepthLt p n k f) (base : Fin n → ZMod p)
    (L : (Fin m → ZMod p) →+ (Fin n → ZMod p)) :
    HasDepthLt p m k (fun x ↦ f (base + L x)) := by
  rw [hasDepthLt_iff]
  intro x
  have h1 := hasDepthLt_iff.mp hf (base + L x)
  have h2 := hasDepthLt_iff.mp hf base
  simp only [map_zero, add_zero]
  rw [show f (base + L x) - f base = (f (base + L x) - f 0) - (f base - f 0) by abel,
    smul_sub, h1, h2, sub_zero]

/-- **Lemma 5.7**: Let $f : \mathbb{F}_p^n \to \mathbb{T}$ have degree $\le d$ ($d \ge 1$),
depth $< k$, and $f(0) = 0$. If $2 d p^k \ell^{d+1} \le n$ ($\ell \ge 1$), there exist pairwise
disjoint nonempty sets $S_1, \dots, S_\ell \subseteq [n]$ such that $f$ vanishes on every
combinatorial-cube point $\sum_{i=1}^\ell y_i S_i$ ($y \in \{0,1\}^\ell$). -/
theorem lemma_5_7 {p n d k l : ℕ} [hp : Fact p.Prime]
    {f : (Fin n → ZMod p) → UnitAddCircle}
    (hd : 1 ≤ d) (hl : 1 ≤ l)
    (hf_deg : IsNonclassicalPolyOfDegLe p n d f) (hf_depth : HasDepthLt p n k f)
    (hf0 : f 0 = 0) (hn : 2 * d * p ^ k * l ^ (d + 1) ≤ n) :
    ∃ S : Fin l → Finset (Fin n),
      Pairwise (fun i j ↦ Disjoint (S i) (S j)) ∧
        (∀ i, (S i).Nonempty) ∧
        ∀ y : Fin l → Bool,
          f (boolToZMod (fun a ↦ decide (∃ i, y i = true ∧ a ∈ S i))) = 0 := by
  let sz : ℕ → ℕ := fun m ↦ if m = 0 then p ^ k * d else 2 * d * m ^ d * p ^ k
  let off : ℕ → ℕ := fun m ↦ ∑ i ∈ Finset.range m, sz i
  have hoff_step (m : ℕ) : off (m + 1) = off m + sz m := Finset.sum_range_succ sz m
  have hoff_mono : Monotone off := monotone_nat_of_le_succ fun m ↦ by
    rw [hoff_step]; exact Nat.le_add_right _ _
  have hoff_l : off l ≤ n := by
    have hsplit : off l = sz 0 + ∑ j ∈ Finset.range (l - 1), sz (j + 1) := by
      have hl1 : l = (l - 1) + 1 := (Nat.sub_add_cancel hl).symm
      dsimp only [off]
      conv_lhs => rw [hl1]
      rw [Finset.sum_range_succ', add_comm]
    have hsum_le : ∑ j ∈ Finset.range (l - 1), sz (j + 1) ≤
        (l - 1) * (2 * d * l ^ d * p ^ k) := by
      calc ∑ j ∈ Finset.range (l - 1), sz (j + 1)
          ≤ ∑ _j ∈ Finset.range (l - 1), (2 * d * l ^ d * p ^ k) := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            simp only [sz, Nat.succ_ne_zero, ↓reduceIte]
            have hj1 : j + 1 ≤ l := by have := Finset.mem_range.mp hj; omega
            gcongr
        _ = (l - 1) * (2 * d * l ^ d * p ^ k) := by simp
    have hsz0 : sz 0 ≤ 2 * d * p ^ k * 1 := by
      simp only [sz, ↓reduceIte]
      nlinarith [Nat.one_le_pow k p hp.out.pos]
    have hld : 1 ≤ l ^ d := Nat.one_le_pow d l hl
    have hl_add : 1 + (l - 1) = l := by omega
    calc off l = sz 0 + ∑ j ∈ Finset.range (l - 1), sz (j + 1) := hsplit
      _ ≤ 2 * d * p ^ k * 1 + (l - 1) * (2 * d * l ^ d * p ^ k) := Nat.add_le_add hsz0 hsum_le
      _ ≤ 2 * d * p ^ k * l ^ d + (l - 1) * (2 * d * p ^ k * l ^ d) := by nlinarith
      _ = (1 + (l - 1)) * (2 * d * p ^ k * l ^ d) := by ring
      _ = l * (2 * d * p ^ k * l ^ d) := by rw [hl_add]
      _ = 2 * d * p ^ k * l ^ (d + 1) := by rw [pow_succ']; ring
      _ ≤ n := hn
  let e : ∀ m : ℕ, m < l → Fin (sz m) ↪ Fin n := fun m hm ↦
    { toFun := fun t ↦ ⟨off m + t.1, by
        have h1 : off m + t.1 < off (m + 1) := by rw [hoff_step]; exact Nat.add_lt_add_left t.2 _
        exact h1.trans_le ((hoff_mono hm).trans hoff_l)⟩
      inj' := fun s t hst ↦ Fin.ext (by
        have := congrArg Fin.val hst
        dsimp at this
        omega) }
  let A : ∀ m : ℕ, m < l → Finset (Fin n) := fun m hm ↦ Finset.univ.map (e m hm)
  have hA_disj {i j : ℕ} (hi : i < l) (hj : j < l) (hij : i ≠ j) :
      Disjoint (A i hi) (A j hj) := by
    rw [Finset.disjoint_left]
    intro a hai haj
    obtain ⟨si, _, hsi⟩ := Finset.mem_map.mp hai
    obtain ⟨sj, _, hsj⟩ := Finset.mem_map.mp haj
    have heq : off i + si.1 = off j + sj.1 := congrArg Fin.val (hsi.trans hsj.symm)
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have : off i + si.1 < off (i + 1) := by rw [hoff_step]; exact Nat.add_lt_add_left si.2 _
      have : off (i + 1) ≤ off j := hoff_mono hlt
      omega
    · have : off j + sj.1 < off (j + 1) := by rw [hoff_step]; exact Nat.add_lt_add_left sj.2 _
      have : off (j + 1) ≤ off i := hoff_mono hgt
      omega
  have hind : ∀ (m : ℕ), 1 ≤ m → ∀ (hml : m ≤ l),
      ∃ S : Fin m → Finset (Fin n),
        Pairwise (fun i j ↦ Disjoint (S i) (S j)) ∧
        (∀ i, (S i).Nonempty) ∧
        (∀ i : Fin m, S i ⊆ A i.1 (i.2.trans_le hml)) ∧
        ∀ y : Fin m → Bool,
          f (boolToZMod (fun a ↦ decide (∃ i, y i = true ∧ a ∈ S i))) = 0 := by
    intro m hm1 hml
    induction m with
    | zero => omega
    | succ m ih =>
      by_cases hm0 : m = 0
      · subst hm0
        let f₀ : (Fin (sz 0) → ZMod p) → UnitAddCircle :=
          fun x ↦ f (embedVec (e 0 hl) x)
        have hf₀_deg : IsNonclassicalPolyOfDegLe p (sz 0) d f₀ :=
          hf_deg.comp_addMonoidHom (embedVec (e 0 hl))
        have hf₀_depth : HasDepthLt p (sz 0) k f₀ := by
          simpa [f₀] using hasDepthLt_shift_comp_hom hf_depth 0 (embedVec (e 0 hl))
        have hf₀_0 : f₀ 0 = 0 := by simp [f₀, hf0]
        have hcard0 : (p ^ k - 1) * d < sz 0 := by
          simp only [sz, ↓reduceIte]
          have hpk : 1 ≤ p ^ k := Nat.one_le_pow k p hp.out.pos
          calc (p ^ k - 1) * d < (p ^ k - 1) * d + d := Nat.lt_add_of_pos_right hd
            _ = p ^ k * d := by rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel
                (Nat.le_mul_of_pos_left d hpk)]
        obtain ⟨b, hb_ne, hfb⟩ := claim_5_4 hf₀_deg hf₀_depth hf₀_0 hcard0
        let S₀ : Finset (Fin n) :=
          (Finset.univ.filter fun t : Fin (sz 0) ↦ b t = true).map (e 0 hl)
        refine ⟨fun _ ↦ S₀, fun i j hij ↦ absurd (Fin.ext (by omega)) hij, ?_, ?_, ?_⟩
        · intro _
          have hpos : 0 < (Finset.univ.filter fun t : Fin (sz 0) ↦ b t = true).card :=
            boolWeight_pos_of_ne_false hb_ne
          exact Finset.map_nonempty.mpr (Finset.card_pos.mp hpos)
        · intro i a ha
          fin_cases i
          obtain ⟨t, _, rfl⟩ := Finset.mem_map.mp ha
          exact Finset.mem_map.mpr ⟨t, Finset.mem_univ t, rfl⟩
        · intro y
          by_cases hy0 : y 0 = true
          · have hvec :
                boolToZMod (m := p) (fun a ↦ decide (∃ i : Fin 1, y i = true ∧ a ∈ S₀)) =
                  embedVec (e 0 hl) (boolToZMod b) := by
              rw [embedVec_boolToZMod]
              congr 1
              ext a
              simp only [S₀, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
                Fin.exists_fin_one, hy0, decide_eq_decide]
              constructor
              · rintro ⟨t, hbt, rfl⟩; exact ⟨t, rfl, hbt⟩
              · rintro ⟨t, rfl, hbt⟩; exact ⟨t, hbt, rfl⟩
            rw [hvec]
            exact hfb
          · have hyf : ∀ i : Fin 1, y i = false := fun i ↦ by
              fin_cases i; cases h : y 0 <;> simp_all
            have hvec :
                boolToZMod (m := p) (fun a ↦ decide (∃ i : Fin 1, y i = true ∧ a ∈ S₀)) = 0 := by
              ext a; simp [boolToZMod_apply, hyf]
            rw [hvec, hf0]
      · have hm_pos : 1 ≤ m := Nat.pos_of_ne_zero hm0
        obtain ⟨S, hS_disj, hS_ne, hS_sub, hS_zero⟩ := ih hm_pos (Nat.le_of_succ_le hml)
        let Bfin : Finset (Fin m → Bool) := Finset.univ.filter (fun y ↦ boolWeight y ≤ d)
        let r : ℕ := Fintype.card Bfin
        let eqv : Bfin ≃ Fin r := Fintype.equivFin Bfin
        let f_y : Fin r → (Fin (sz m) → ZMod p) → UnitAddCircle := fun q x ↦
          f (cubeHom S (boolToZMod (eqv.symm q).1) + embedVec (e m hml) x)
        have hf_y_deg (q : Fin r) : IsNonclassicalPolyOfDegLe p (sz m) d (f_y q) := by
          have hf_y_eq :
              f_y q = (fun z ↦ f (z + cubeHom S (boolToZMod (eqv.symm q).1))) ∘
                embedVec (e m hml) := by
            ext x
            simp [f_y, add_comm]
          rw [hf_y_eq]
          exact (hf_deg.shift (cubeHom S (boolToZMod (eqv.symm q).1))).comp_addMonoidHom
            (embedVec (e m hml))
        have hf_y_depth (q : Fin r) : HasDepthLt p (sz m) k (f_y q) :=
          hasDepthLt_shift_comp_hom hf_depth (cubeHom S (boolToZMod (eqv.symm q).1))
            (embedVec (e m hml))
        have hf_y_0 (q : Fin r) : f_y q 0 = 0 := by
          simp only [f_y, map_zero, add_zero, cubeHom_boolToZMod hS_disj]
          exact hS_zero (eqv.symm q).1
        have hr_le : r ≤ 2 * m ^ d := by
          change Fintype.card Bfin ≤ 2 * m ^ d
          rw [Fintype.card_coe Bfin]
          exact card_hammingBall_le hm_pos hd
        have hcard_m : (p ^ k - 1) * d * r < sz m := by
          simp only [sz, hm0, ↓reduceIte]
          have hpk : 1 ≤ p ^ k := Nat.one_le_pow k p hp.out.pos
          have hpos_m : 0 < 2 * d * m ^ d := by positivity
          calc (p ^ k - 1) * d * r
              ≤ (p ^ k - 1) * d * (2 * m ^ d) := Nat.mul_le_mul_left _ hr_le
            _ = (p ^ k - 1) * (2 * d * m ^ d) := by ring
            _ < (p ^ k - 1) * (2 * d * m ^ d) + 2 * d * m ^ d :=
                Nat.lt_add_of_pos_right hpos_m
            _ = 2 * d * m ^ d * p ^ k := by
                rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel
                  (Nat.le_mul_of_pos_left _ hpk)]
                ring
        obtain ⟨b, hb_ne, hfb⟩ := claim_5_5 hf_y_deg hf_y_depth hf_y_0 hcard_m
        let S_new : Finset (Fin n) :=
          (Finset.univ.filter fun t : Fin (sz m) ↦ b t = true).map (e m hml)
        have hS_new_sub : S_new ⊆ A m hml := fun a ha ↦ by
          obtain ⟨t, _, rfl⟩ := Finset.mem_map.mp ha
          exact Finset.mem_map.mpr ⟨t, Finset.mem_univ t, rfl⟩
        have hS_new_ne : S_new.Nonempty :=
          Finset.map_nonempty.mpr (Finset.card_pos.mp (boolWeight_pos_of_ne_false hb_ne))
        let S' : Fin (m + 1) → Finset (Fin n) := fun i ↦
          if h : i.1 < m then S ⟨i.1, h⟩ else S_new
        have hS'_sub (i : Fin (m + 1)) : S' i ⊆ A i.1 (i.2.trans_le hml) := by
          dsimp only [S']
          split_ifs with h
          · exact hS_sub ⟨i.1, h⟩
          · have : i.1 < m + 1 := i.2
            have hi : i.1 = m := by omega
            have hA_eq : A i.1 (i.2.trans_le hml) = A m hml := by
              have hfun : ∀ {a b : ℕ} (ha : a < l) (hb : b < l), a = b → A a ha = A b hb :=
                fun ha hb hab ↦ by subst hab; rfl
              exact hfun (i.2.trans_le hml) hml hi
            rw [hA_eq]
            exact hS_new_sub
        have hS'_disj : Pairwise (fun i j ↦ Disjoint (S' i) (S' j)) := by
          intro i j hij
          dsimp only [S']
          split_ifs with hi hj hj
          · exact hS_disj (fun heq ↦ hij (Fin.ext (by simpa using congrArg Fin.val heq)))
          · have : j.1 < m + 1 := j.2
            have : j.1 = m := by omega
            have hsub_i := hS_sub ⟨i.1, hi⟩
            exact Disjoint.mono hsub_i hS_new_sub
              (hA_disj (hi.trans hml) hml (by omega))
          · have : i.1 < m + 1 := i.2
            have : i.1 = m := by omega
            have hsub_j := hS_sub ⟨j.1, hj⟩
            exact Disjoint.mono hS_new_sub hsub_j
              (hA_disj hml (hj.trans hml) (by omega))
          · have : i.1 < m + 1 := i.2
            have : j.1 < m + 1 := j.2
            exact absurd (Fin.ext (by omega)) hij
        have hS'_ne (i : Fin (m + 1)) : (S' i).Nonempty := by
          dsimp only [S']
          split_ifs with h
          · exact hS_ne ⟨i.1, h⟩
          · exact hS_new_ne
        let g : (Fin m → ZMod p) → UnitAddCircle :=
          fun z ↦ f (cubeHom S z + embedVec (e m hml) (boolToZMod b))
        have hg_deg : IsNonclassicalPolyOfDegLe p m d g := by
          change IsNonclassicalPolyOfDegLe p m d
            ((fun w ↦ f (w + embedVec (e m hml) (boolToZMod b))) ∘ cubeHom S)
          exact (hf_deg.shift _).comp_addMonoidHom (cubeHom S)
        have hg_ball : ∀ y ∈ hammingBall m d, g (boolToZMod y) = 0 := by
          intro y hy
          have hyB : y ∈ Bfin :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ y, mem_hammingBall_iff.mp hy⟩
          have hq := hfb (eqv ⟨y, hyB⟩)
          simpa [g, f_y, Equiv.symm_apply_apply] using hq
        have hg_all : ∀ y : Fin m → Bool, g (boolToZMod y) = 0 := claim_5_6 hg_deg hg_ball
        refine ⟨S', hS'_disj, hS'_ne, hS'_sub, fun y ↦ ?_⟩
        by_cases hlast : y ⟨m, Nat.lt_succ_self m⟩ = true
        · let y₀ : Fin m → Bool := fun i ↦ y ⟨i.1, i.2.trans (Nat.lt_succ_self m)⟩
          have hvec :
              boolToZMod (m := p) (fun a ↦ decide (∃ i : Fin (m + 1), y i = true ∧ a ∈ S' i)) =
                cubeHom S (boolToZMod y₀) + embedVec (e m hml) (boolToZMod b) := by
            rw [cubeHom_boolToZMod hS_disj, embedVec_boolToZMod]
            have hdisj_LR : Disjoint
                (Finset.univ.filter fun a : Fin n ↦ ∃ i : Fin m, y₀ i = true ∧ a ∈ S i)
                S_new := by
              rw [Finset.disjoint_left]
              intro a ha1 ha2
              obtain ⟨i, _, hai⟩ := (Finset.mem_filter.mp ha1).2
              exact Finset.disjoint_left.mp
                (hA_disj (i.2.trans hml) hml (by omega)) (hS_sub i hai) (hS_new_sub ha2)
            ext a
            simp only [Pi.add_apply, boolToZMod_apply]
            have hiff1 : (∃ i : Fin (m + 1), y i = true ∧ a ∈ S' i) ↔
                (∃ i : Fin m, y₀ i = true ∧ a ∈ S i) ∨ a ∈ S_new := by
              constructor
              · rintro ⟨i, hyi, hai⟩
                by_cases hi : i.1 < m
                · left; exact ⟨⟨i.1, hi⟩, by simpa [y₀] using hyi, by simpa [S', hi] using hai⟩
                · right; simpa [S', hi] using hai
              · rintro (⟨i, hyi, hai⟩ | haS)
                · exact ⟨⟨i.1, i.2.trans (Nat.lt_succ_self m)⟩, hyi, by simp [S', i.2, hai]⟩
                · exact ⟨⟨m, Nat.lt_succ_self m⟩, hlast, by simp [S', haS]⟩
            have hiff2 : (∃ t : Fin (sz m), e m hml t = a ∧ b t = true) ↔ a ∈ S_new := by
              simp only [S_new, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨fun ⟨t, h1, h2⟩ ↦ ⟨t, h2, h1⟩, fun ⟨t, h1, h2⟩ ↦ ⟨t, h2, h1⟩⟩
            by_cases hL : ∃ i : Fin m, y₀ i = true ∧ a ∈ S i <;>
              by_cases hR : a ∈ S_new
            · exact absurd hR (Finset.disjoint_left.mp hdisj_LR
                (Finset.mem_filter.mpr ⟨Finset.mem_univ a, hL⟩))
            · have htot : ∃ i : Fin (m + 1), y i = true ∧ a ∈ S' i := hiff1.mpr (Or.inl hL)
              have hnr : ¬ ∃ t : Fin (sz m), e m hml t = a ∧ b t = true := hiff2.not.mpr hR
              simp [htot, hL, hnr]
            · have htot : ∃ i : Fin (m + 1), y i = true ∧ a ∈ S' i := hiff1.mpr (Or.inr hR)
              have hr : ∃ t : Fin (sz m), e m hml t = a ∧ b t = true := hiff2.mpr hR
              simp [htot, hL, hr]
            · have hntot : ¬ ∃ i : Fin (m + 1), y i = true ∧ a ∈ S' i := by
                rw [hiff1]; exact not_or.mpr ⟨hL, hR⟩
              have hnr : ¬ ∃ t : Fin (sz m), e m hml t = a ∧ b t = true := hiff2.not.mpr hR
              simp [hntot, hL, hnr]
          rw [hvec]
          exact hg_all y₀
        · let y₀ : Fin m → Bool := fun i ↦ y ⟨i.1, i.2.trans (Nat.lt_succ_self m)⟩
          have hlast_f : y ⟨m, Nat.lt_succ_self m⟩ = false := by
            cases h : y ⟨m, Nat.lt_succ_self m⟩ <;> simp_all
          have hvec :
              (fun a ↦ decide (∃ i : Fin (m + 1), y i = true ∧ a ∈ S' i)) =
                fun a ↦ decide (∃ i : Fin m, y₀ i = true ∧ a ∈ S i) := by
            ext a
            simp only [decide_eq_decide]
            constructor
            · rintro ⟨i, hyi, hai⟩
              by_cases hi : i.1 < m
              · exact ⟨⟨i.1, hi⟩, by simpa [y₀] using hyi, by simpa [S', hi] using hai⟩
              · have him : i = ⟨m, Nat.lt_succ_self m⟩ :=
                  Fin.ext (Nat.le_antisymm (Nat.lt_succ_iff.mp i.2) (Nat.not_lt.mp hi))
                rw [him, hlast_f] at hyi
                exact absurd hyi Bool.false_ne_true
            · rintro ⟨i, hyi, hai⟩
              exact ⟨⟨i.1, i.2.trans (Nat.lt_succ_self m)⟩, hyi, by simp [S', i.2, hai]⟩
          rw [hvec]
          exact hS_zero y₀
  obtain ⟨S, hdisj, hne, _, hzero⟩ := hind l hl le_rfl
  exact ⟨S, hdisj, hne, hzero⟩

/-! ### Section 5 & Theorem 1.5: Lower Bound for Weakly Representing OR -/

private lemma prime_le_two_pow_sub_one {p : ℕ} (hp : 2 ≤ p) : p ≤ 2 ^ (p - 1) := by
  induction p with
  | zero => omega
  | succ p ih =>
    by_cases hp1 : p ≤ 1
    · have : p = 1 := by omega
      subst this
      norm_num
    · have hp2 : 2 ≤ p := by omega
      have ih' := ih hp2
      calc p + 1 ≤ 2 * p := by omega
        _ ≤ 2 * 2 ^ (p - 1) := Nat.mul_le_mul_left 2 ih'
        _ = 2 ^ p := by rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ p)]

private lemma prime_pow_depth_le {p d : ℕ} [hp : Fact p.Prime] :
    p ^ (d / (p - 1) + 1) ≤ 2 ^ d * p := by
  rw [pow_succ]
  refine Nat.mul_le_mul_right p ?_
  have h1 : p ^ (d / (p - 1)) ≤ (2 ^ (p - 1)) ^ (d / (p - 1)) :=
    Nat.pow_le_pow_left (prime_le_two_pow_sub_one hp.out.two_le) _
  have h2 : (2 ^ (p - 1)) ^ (d / (p - 1)) = 2 ^ ((p - 1) * (d / (p - 1))) := by rw [← pow_mul]
  have h3 : (p - 1) * (d / (p - 1)) ≤ d := Nat.mul_div_le d (p - 1)
  exact h1.trans (h2 ▸ Nat.pow_le_pow_right (by decide) h3)

private lemma two_mul_le_two_pow {d : ℕ} (hd : 1 ≤ d) : 2 * d ≤ 2 ^ d := by
  induction d with
  | zero => omega
  | succ d ih =>
    by_cases hd0 : d = 0
    · subst hd0; norm_num
    · have hd1 : 1 ≤ d := Nat.pos_of_ne_zero hd0
      calc 2 * (d + 1) = 2 * d + 2 := by ring
        _ ≤ 2 ^ d + 2 ^ d := Nat.add_le_add (ih hd1) (by
            calc 2 = 2 ^ 1 := (pow_one 2).symm
              _ ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) hd1)
        _ = 2 ^ (d + 1) := by rw [pow_succ']; ring

/-- **Theorem 5.3 (Exponential form)**: Let $p_1, \dots, p_r$ ($r \ge 1$) be primes, and let
$f_i : \mathbb{F}_{p_i}^n \to \mathbb{T}$ be nonclassical polynomials of degree $\le d$ that
weakly represent the OR function. Then $n < (\max_i p_i)^{4(d+1)^r}$. -/
theorem theorem_5_3_exp {r n d : ℕ} (hr : 1 ≤ r) (p : Fin r → ℕ)
    (hp : ∀ i, Nat.Prime (p i))
    (f : ∀ i : Fin r, (Fin n → ZMod (p i)) → UnitAddCircle)
    (hdeg : ∀ i, IsNonclassicalPolyOfDegLe (p i) n d (f i))
    (hrep : WeaklyRepresentsOR p f) :
    n < (Finset.univ.sup' ⟨⟨0, hr⟩, Finset.mem_univ _⟩ p) ^ (4 * (d + 1) ^ r) := by
  obtain ⟨hrep0, hrep1⟩ := weaklyRepresentsOR_iff.mp hrep
  let pMax : ℕ := Finset.univ.sup' ⟨⟨0, hr⟩, Finset.mem_univ _⟩ p
  have hpMax_ge2 : 2 ≤ pMax :=
    (hp ⟨0, hr⟩).two_le.trans (Finset.le_sup' p (Finset.mem_univ ⟨0, hr⟩))
  have hpMax_pos : 0 < pMax := by omega
  by_contra hge
  push Not at hge
  by_cases hd0 : d = 0
  · subst hd0
    have hn_pos : 0 < n := lt_of_lt_of_le (pow_pos hpMax_pos _) hge
    let b1 : Fin n → Bool := fun _ ↦ true
    have hb1 : b1 ≠ fun _ ↦ false := fun h ↦ by
      have := congrFun h ⟨0, hn_pos⟩
      simp [b1] at this
    obtain ⟨i, hi⟩ := hrep1 b1 hb1
    have hconst : f i (boolToZMod b1) = f i 0 := by
      have h0 := GroupPolynomial.isGroupPolynomialOfDegLe_zero_iff.mp (hdeg i) (boolToZMod b1)
      have := congrFun h0 0
      simpa [fwdDiff_apply] using sub_eq_zero.mp this
    exact hi (hconst.trans (hrep0 i))
  · have hd1 : 1 ≤ d := Nat.pos_of_ne_zero hd0
    let M : ℕ := 2 * d * (2 ^ d * pMax)
    have hM_pos : 1 ≤ M :=
      Nat.mul_pos (Nat.mul_pos (by omega) hd1)
        (Nat.mul_pos (Nat.pow_pos (by decide : 0 < 2)) hpMax_pos)
    have hM_le : M ≤ pMax ^ (2 * d + 1) := by
      have h2d : 2 * d ≤ 2 ^ d := two_mul_le_two_pow hd1
      have h4d : (2 ^ d) * (2 ^ d) = 4 ^ d := by rw [← mul_pow]; norm_num
      have h4p : 4 ^ d ≤ pMax ^ (2 * d) := by
        calc 4 ^ d = (2 ^ 2) ^ d := by norm_num
          _ ≤ (pMax ^ 2) ^ d := Nat.pow_le_pow_left (Nat.pow_le_pow_left hpMax_ge2 2) d
          _ = pMax ^ (2 * d) := by rw [← pow_mul]
      calc M = (2 * d) * 2 ^ d * pMax := by dsimp [M]; ring
        _ ≤ 2 ^ d * 2 ^ d * pMax := by gcongr
        _ = 4 ^ d * pMax := by rw [h4d]
        _ ≤ pMax ^ (2 * d) * pMax := Nat.mul_le_mul_right pMax h4p
        _ = pMax ^ (2 * d + 1) := by rw [pow_succ]
    let L : ℕ → ℕ := Nat.rec 1 (fun _ prev ↦ M * prev ^ (d + 1))
    have hL_pos : ∀ t, 1 ≤ L t := fun t ↦ by
      induction t with
      | zero => exact le_rfl
      | succ t ih =>
        change 1 ≤ M * (L t) ^ (d + 1)
        exact Nat.mul_pos hM_pos (pow_pos ih (d + 1))
    have hL_bound : ∀ t, L t ≤ pMax ^ (4 * ((d + 1) ^ t - 1)) := fun t ↦ by
      induction t with
      | zero => simp [L]
      | succ t ih =>
        change M * (L t) ^ (d + 1) ≤ pMax ^ (4 * ((d + 1) ^ (t + 1) - 1))
        have hpow_ge : 1 ≤ (d + 1) ^ t := Nat.one_le_pow t (d + 1) (by omega)
        have h1 : M * (L t) ^ (d + 1) ≤
            pMax ^ (2 * d + 1) * (pMax ^ (4 * ((d + 1) ^ t - 1))) ^ (d + 1) :=
          Nat.mul_le_mul hM_le (Nat.pow_le_pow_left ih (d + 1))
        have h2 : pMax ^ (2 * d + 1) * (pMax ^ (4 * ((d + 1) ^ t - 1))) ^ (d + 1) =
            pMax ^ (2 * d + 1 + 4 * ((d + 1) ^ t - 1) * (d + 1)) := by
          rw [← pow_mul, ← pow_add]
        have hexp : 2 * d + 1 + 4 * ((d + 1) ^ t - 1) * (d + 1) ≤
            4 * ((d + 1) ^ (t + 1) - 1) := by
          have hsub : ((d + 1) ^ t - 1) * (d + 1) + (d + 1) = (d + 1) ^ (t + 1) := by
            rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel
              (Nat.le_mul_of_pos_left (d + 1) hpow_ge), pow_succ]
          have hpow_succ_ge : 1 ≤ (d + 1) ^ (t + 1) := Nat.one_le_pow (t + 1) (d + 1) (by omega)
          zify [hpow_ge, hpow_succ_ge] at hsub ⊢
          nlinarith
        exact h1.trans (h2 ▸ Nat.pow_le_pow_right hpMax_pos hexp)
    have hLr_le_n : L r ≤ n := by
      have hexp : 4 * ((d + 1) ^ r - 1) ≤ 4 * (d + 1) ^ r :=
        Nat.mul_le_mul_left 4 (Nat.sub_le _ 1)
      exact (hL_bound r).trans ((Nat.pow_le_pow_right hpMax_pos hexp).trans hge)
    have hstep : ∀ m : ℕ, m ≤ r →
        ∃ S : Fin (L (r - m)) → Finset (Fin n),
          Pairwise (fun i j ↦ Disjoint (S i) (S j)) ∧
          (∀ i, (S i).Nonempty) ∧
          ∀ (i : Fin r), i.1 < m →
            ∀ y : Fin (L (r - m)) → Bool,
              f i (boolToZMod (cubeBool S y)) = 0 := by
      intro m hmr
      induction m with
      | zero =>
        have hLr0 : L (r - 0) ≤ n := by simpa using hLr_le_n
        let S : Fin (L (r - 0)) → Finset (Fin n) := fun j ↦ {⟨j.1, j.2.trans_le hLr0⟩}
        refine ⟨S, fun i j hij ↦ ?_, fun i ↦ Finset.singleton_nonempty _, fun i hi ↦ by omega⟩
        dsimp only [S]
        rw [Finset.disjoint_singleton]
        intro heq
        exact hij (Fin.ext (by simpa using congrArg Fin.val heq))
      | succ m ih =>
        have hmr' : m ≤ r := Nat.le_of_succ_le hmr
        obtain ⟨S, hS_disj, hS_ne, hS_zero⟩ := ih hmr'
        have hm_lt : m < r := by omega
        let i₀ : Fin r := ⟨m, hm_lt⟩
        let l_prev : ℕ := L (r - m)
        let l_next : ℕ := L (r - (m + 1))
        have hl_eq : l_prev = M * l_next ^ (d + 1) := by
          have : r - m = (r - (m + 1)) + 1 := by omega
          dsimp only [l_prev, l_next]
          rw [this]
        have hl_next_pos : 1 ≤ l_next := hL_pos (r - (m + 1))
        let g : (Fin l_prev → ZMod (p i₀)) → UnitAddCircle :=
          fun y ↦ f i₀ (cubeHom S y)
        have hg_deg : IsNonclassicalPolyOfDegLe (p i₀) l_prev d g :=
          (hdeg i₀).comp_addMonoidHom (cubeHom S)
        have : Fact (p i₀).Prime := ⟨hp i₀⟩
        let k' : ℕ := d / (p i₀ - 1) + 1
        have hf_depth : HasDepthLt (p i₀) n k' (f i₀) :=
          hasDepthLt_of_isNonclassicalPolyOfDegLe (hdeg i₀)
        have hg_depth : HasDepthLt (p i₀) l_prev k' g := by
          simpa [g] using hasDepthLt_shift_comp_hom hf_depth 0 (cubeHom S)
        have hg0 : g 0 = 0 := by
          simp [g, hrep0 i₀]
        have hpi_le : (p i₀) ^ k' ≤ 2 ^ d * pMax := by
          have h1 : (p i₀) ^ k' ≤ 2 ^ d * p i₀ := prime_pow_depth_le
          have h2 : p i₀ ≤ pMax := Finset.le_sup' p (Finset.mem_univ i₀)
          exact h1.trans (Nat.mul_le_mul_left (2 ^ d) h2)
        have hprev_ge : 2 * d * (p i₀) ^ k' * l_next ^ (d + 1) ≤ l_prev := by
          rw [hl_eq]
          calc 2 * d * (p i₀) ^ k' * l_next ^ (d + 1)
              ≤ 2 * d * (2 ^ d * pMax) * l_next ^ (d + 1) := by gcongr
            _ = M * l_next ^ (d + 1) := rfl
        obtain ⟨T, hT_disj, hT_ne, hT_zero⟩ :=
          lemma_5_7 hd1 hl_next_pos hg_deg hg_depth hg0 hprev_ge
        let S' : Fin l_next → Finset (Fin n) := fun u ↦ (T u).biUnion S
        have hS'_disj : Pairwise (fun u v ↦ Disjoint (S' u) (S' v)) := by
          intro u v huv
          rw [Finset.disjoint_left]
          intro a hau hav
          obtain ⟨j₁, hj₁, haj₁⟩ := Finset.mem_biUnion.mp hau
          obtain ⟨j₂, hj₂, haj₂⟩ := Finset.mem_biUnion.mp hav
          have hj_ne : j₁ ≠ j₂ := fun h ↦
            Finset.disjoint_left.mp (hT_disj huv) hj₁ (h ▸ hj₂)
          exact Finset.disjoint_left.mp (hS_disj hj_ne) haj₁ haj₂
        have hS'_ne (u : Fin l_next) : (S' u).Nonempty := by
          obtain ⟨j, hj⟩ := hT_ne u
          obtain ⟨a, ha⟩ := hS_ne j
          exact ⟨a, Finset.mem_biUnion.mpr ⟨j, hj, ha⟩⟩
        refine ⟨S', hS'_disj, hS'_ne, fun i hi z ↦ ?_⟩
        let y : Fin l_prev → Bool := cubeBool T z
        have hbool_eq : cubeBool S' z = cubeBool S y := cubeBool_biUnion T S z
        rw [hbool_eq]
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | hi_eq
        · exact hS_zero i hi' y
        · have hi_i0 : i = i₀ := Fin.ext hi_eq
          have hy_eq : boolToZMod (m := p i₀) (cubeBool S y) =
              cubeHom S (boolToZMod y) := by
            rw [cubeHom_boolToZMod hS_disj y]
            rfl
          rw [hi_i0, hy_eq]
          exact hT_zero z
    obtain ⟨S, _, hS_ne, hS_zero⟩ := hstep r le_rfl
    have hL0 : L (r - r) = 1 := by simp [L]
    let j₀ : Fin (L (r - r)) := ⟨0, by rw [hL0]; exact Nat.zero_lt_one⟩
    obtain ⟨a₀, ha₀⟩ := hS_ne j₀
    let b : Fin n → Bool := cubeBool S (fun _ ↦ true)
    have hb_ne : b ≠ fun _ ↦ false := fun h ↦ by
      have hba : b a₀ = false := congrFun h a₀
      have hbt : b a₀ = true := by
        dsimp only [b, cubeBool]
        rw [decide_eq_true_eq]
        exact ⟨j₀, rfl, ha₀⟩
      exact Bool.false_ne_true (hba.symm.trans hbt)
    obtain ⟨i, hi⟩ := hrep1 b hb_ne
    exact hi (hS_zero i i.2 (fun _ ↦ true))

private lemma weakOR_deg_pos {r n d : ℕ} (hn : 1 ≤ n) (p : Fin r → ℕ)
    (f : ∀ i : Fin r, (Fin n → ZMod (p i)) → UnitAddCircle)
    (hdeg : ∀ i, IsNonclassicalPolyOfDegLe (p i) n d (f i))
    (hrep : WeaklyRepresentsOR p f) : 1 ≤ d := by
  obtain ⟨hrep0, hrep1⟩ := weaklyRepresentsOR_iff.mp hrep
  by_contra hd0
  have hd_eq : d = 0 := by omega
  subst hd_eq
  let b1 : Fin n → Bool := fun _ ↦ true
  have hb1 : b1 ≠ fun _ ↦ false := fun h ↦ by
    have := congrFun h ⟨0, hn⟩
    simp [b1] at this
  obtain ⟨i, hi⟩ := hrep1 b1 hb1
  have hconst : f i (boolToZMod b1) = f i 0 := by
    have h0 := GroupPolynomial.isGroupPolynomialOfDegLe_zero_iff.mp (hdeg i) (boolToZMod b1)
    have := congrFun h0 0
    simpa [fwdDiff_apply] using sub_eq_zero.mp this
  exact hi (hconst.trans (hrep0 i))

/-- **Theorem 5.3 (Explicit degree lower bound)**: Under the hypotheses of `theorem_5_3_exp` with
$n \ge 1$, letting $p_{\max} = \max_i p_i$, we have
$d \ge \frac{1}{8} (\log_{p_{\max}} n)^{1/r}$. -/
theorem theorem_5_3 {r n d : ℕ} (hr : 1 ≤ r) (hn : 1 ≤ n) (p : Fin r → ℕ)
    (hp : ∀ i, Nat.Prime (p i))
    (f : ∀ i : Fin r, (Fin n → ZMod (p i)) → UnitAddCircle)
    (hdeg : ∀ i, IsNonclassicalPolyOfDegLe (p i) n d (f i))
    (hrep : WeaklyRepresentsOR p f) :
    let pMax := Finset.univ.sup' ⟨⟨0, hr⟩, Finset.mem_univ _⟩ p
    (1 / 8 : ℝ) * (Real.logb pMax n) ^ ((1 : ℝ) / r) ≤ (d : ℝ) := by
  intro pMax
  have hd1 : 1 ≤ d := weakOR_deg_pos hn p f hdeg hrep
  have hexp : n < pMax ^ (4 * (d + 1) ^ r) :=
    theorem_5_3_exp hr p hp f hdeg hrep
  have hpMax_gt1 : (1 : ℝ) < (pMax : ℝ) := by
    have : 2 ≤ pMax := (hp ⟨0, hr⟩).two_le.trans (Finset.le_sup' p (Finset.mem_univ ⟨0, hr⟩))
    exact_mod_cast (by omega : 1 < pMax)
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  by_cases hn1 : n = 1
  · subst hn1
    have hlog1 : Real.logb (pMax : ℝ) (1 : ℕ) = 0 := by simp
    rw [hlog1, Real.zero_rpow (by positivity), mul_zero]
    exact Nat.cast_nonneg d
  · have hn2 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
    have hlog_pos : 0 < Real.logb (pMax : ℝ) n := Real.logb_pos hpMax_gt1 hn2
    have hreal_lt : (n : ℝ) < (pMax : ℝ) ^ ((4 * (d + 1) ^ r : ℕ) : ℝ) := by
      rw [Real.rpow_natCast]
      exact_mod_cast hexp
    have hlog_lt : Real.logb (pMax : ℝ) n < 4 * ((d : ℝ) + 1) ^ (r : ℝ) := by
      calc Real.logb (pMax : ℝ) n
          < Real.logb (pMax : ℝ) ((pMax : ℝ) ^ ((4 * (d + 1) ^ r : ℕ) : ℝ)) :=
            Real.logb_lt_logb hpMax_gt1 (by positivity) hreal_lt
        _ = ((4 * (d + 1) ^ r : ℕ) : ℝ) :=
            Real.logb_rpow (by linarith) hpMax_gt1.ne'
        _ = 4 * ((d : ℝ) + 1) ^ (r : ℝ) := by
            push_cast
            rw [Real.rpow_natCast]
    have hdiv_le : Real.logb (pMax : ℝ) n / 4 ≤ ((d : ℝ) + 1) ^ (r : ℝ) := by linarith
    have hrpow_le : (Real.logb (pMax : ℝ) n / 4) ^ ((1 : ℝ) / r) ≤ (d : ℝ) + 1 := by
      calc (Real.logb (pMax : ℝ) n / 4) ^ ((1 : ℝ) / r)
          ≤ (((d : ℝ) + 1) ^ (r : ℝ)) ^ ((1 : ℝ) / r) :=
            Real.rpow_le_rpow (by positivity) hdiv_le (by positivity)
        _ = (d : ℝ) + 1 := by
            rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hr_pos.ne', Real.rpow_one]
    have hsplit : (Real.logb (pMax : ℝ) n / 4) ^ ((1 : ℝ) / r) =
        ((1 / 4 : ℝ) ^ ((1 : ℝ) / r)) * (Real.logb (pMax : ℝ) n) ^ ((1 : ℝ) / r) := by
      rw [div_eq_mul_inv, mul_comm, Real.mul_rpow (by norm_num) hlog_pos.le]
      norm_num
    have hquarter : (1 / 4 : ℝ) ≤ (1 / 4 : ℝ) ^ ((1 : ℝ) / r) := by
      have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
      have hexp_le : (1 : ℝ) / r ≤ 1 := div_le_one_of_le₀ hr1 hr_pos.le
      calc (1 / 4 : ℝ) = (1 / 4 : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (1 / 4 : ℝ) ^ ((1 : ℝ) / r) :=
            Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hexp_le
    have hd_real : (d : ℝ) + 1 ≤ 2 * (d : ℝ) := by
      have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
      linarith
    have hmul_le : (1 / 4 : ℝ) * (Real.logb (pMax : ℝ) n) ^ ((1 : ℝ) / r) ≤
        ((1 / 4 : ℝ) ^ ((1 : ℝ) / r)) * (Real.logb (pMax : ℝ) n) ^ ((1 : ℝ) / r) :=
      mul_le_mul_of_nonneg_right hquarter (Real.rpow_nonneg hlog_pos.le _)
    linarith

/-- **Theorem 1.5 (Lower bound)**: For fixed primes $p_1, \dots, p_r$ ($r \ge 1$), any
nonclassical polynomials $f_i : \mathbb{F}_{p_i}^n \to \mathbb{T}$ ($n \ge 1$) that weakly
represent the OR function must satisfy $\max_i \deg(f_i) \ge \Omega(\log^{1/r} n)$. -/
theorem theorem_1_5_lower {r : ℕ} (hr : 1 ≤ r) (p : Fin r → ℕ)
    (hp : ∀ i, Nat.Prime (p i)) :
    ∃ c : ℝ, 0 < c ∧
      ∀ (n : ℕ), 1 ≤ n →
        ∀ (f : ∀ i : Fin r, (Fin n → ZMod (p i)) → UnitAddCircle),
          (∀ i, GroupPolynomial.IsGroupPolynomial (f i)) →
          WeaklyRepresentsOR p f →
          c * (Real.log n) ^ ((1 : ℝ) / r) ≤
            (Nat.cast (Finset.univ.sup' ⟨⟨0, hr⟩, Finset.mem_univ _⟩
              (fun i ↦ nonclassicalDeg (p i) n (f i))) : ℝ) := by
  let pMax : ℕ := Finset.univ.sup' ⟨⟨0, hr⟩, Finset.mem_univ _⟩ p
  have hpMax_gt1 : (1 : ℝ) < (pMax : ℝ) := by
    have : 2 ≤ pMax := (hp ⟨0, hr⟩).two_le.trans (Finset.le_sup' p (Finset.mem_univ ⟨0, hr⟩))
    exact_mod_cast (by omega : 1 < pMax)
  have hlog_pMax : 0 < Real.log pMax := Real.log_pos hpMax_gt1
  refine ⟨(1 / 8 : ℝ) * (1 / Real.log pMax) ^ ((1 : ℝ) / r), by positivity,
    fun n hn f hpoly hrep ↦ ?_⟩
  let d : ℕ := Finset.univ.sup' ⟨⟨0, hr⟩, Finset.mem_univ _⟩
    (fun i ↦ nonclassicalDeg (p i) n (f i))
  have hdeg : ∀ i, IsNonclassicalPolyOfDegLe (p i) n d (f i) := fun i ↦
    (hpoly i).isGroupPolynomialOfDegLe_degree.mono
      (Finset.le_sup' (fun j ↦ nonclassicalDeg (p j) n (f j)) (Finset.mem_univ i))
  have h53 := theorem_5_3 hr hn p hp f hdeg hrep
  dsimp only at h53
  have hlog_eq : Real.logb pMax n = (1 / Real.log pMax) * Real.log n := by
    rw [Real.logb, div_eq_inv_mul, one_div]
  have hn1 : (0 : ℝ) ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
  rw [hlog_eq, Real.mul_rpow (by positivity) hn1] at h53
  rw [mul_assoc]
  exact h53

/-! ### Non-Degenerate Witness Theorems for `WeaklyRepresentsOR` / `WeaklyRepresentsORSingle` -/

/-- Non-degenerate concrete witness for `WeaklyRepresentsORSingle` and `IsNonclassicalPolyOfDegLe`
at $p = 2$, $n = 4$, $d = 3$. -/
theorem weaklyRepresentsORSingle_witness :
    ∃ f : (Fin 4 → ZMod 2) → UnitAddCircle,
      IsNonclassicalPolyOfDegLe 2 4 3 f ∧ WeaklyRepresentsORSingle 2 4 f ∧ f ≠ 0 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨f, hdeg, hrep⟩ := lemma_5_2 2 4
  have hclog : Nat.clog 2 5 = 3 := by decide
  have hdeg3 : IsNonclassicalPolyOfDegLe 2 4 3 f := by
    simpa [hclog] using hdeg
  obtain ⟨_, hrep1⟩ := weaklyRepresentsORSingle_iff.mp hrep
  have hne : f ≠ 0 := by
    intro h0
    let b1 : Fin 4 → Bool := fun _ ↦ true
    have hb1 : b1 ≠ fun _ ↦ false := fun h ↦ by
      have := congrFun h 0
      simp [b1] at this
    exact hrep1 b1 hb1 (by simp [h0])
  exact ⟨f, hdeg3, hrep, hne⟩

/-- Non-degenerate concrete witness showing `WeaklyRepresentsOR`, `IsNonclassicalPolyOfDegLe`,
prime distinctness, and non-vanishing are jointly satisfied for $r = 2$, $p = (2, 3)$, $n = 4$,
and $d = 3$. -/
theorem weaklyRepresentsOR_witness :
    let p : Fin 2 → ℕ := ![2, 3]
    ∃ f : ∀ i : Fin 2, (Fin 4 → ZMod (p i)) → UnitAddCircle,
      (∀ i, Nat.Prime (p i)) ∧
      Pairwise (fun i j ↦ p i ≠ p j) ∧
      (∀ i, IsNonclassicalPolyOfDegLe (p i) 4 3 (f i)) ∧
      WeaklyRepresentsOR p f ∧
      (∀ i, f i ≠ 0) := by
  intro p
  have hp0 : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hp1 : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨f₀, hdeg₀, hrep₀⟩ := lemma_5_2 2 4
  obtain ⟨f₁, hdeg₁, hrep₁⟩ := lemma_5_2 3 4
  have hclog2 : Nat.clog 2 5 = 3 := by decide
  have hclog3 : Nat.clog 3 5 = 2 := by decide
  have hdeg₀' : IsNonclassicalPolyOfDegLe 2 4 3 f₀ := by simpa [hclog2] using hdeg₀
  have hdeg₁' : IsNonclassicalPolyOfDegLe 3 4 3 f₁ := by simpa [hclog3] using hdeg₁
  obtain ⟨hrep₀0, hrep₀1⟩ := weaklyRepresentsORSingle_iff.mp hrep₀
  obtain ⟨hrep₁0, hrep₁1⟩ := weaklyRepresentsORSingle_iff.mp hrep₁
  let f : ∀ i : Fin 2, (Fin 4 → ZMod (p i)) → UnitAddCircle := fun i ↦
    match i with
    | ⟨0, _⟩ => f₀
    | ⟨1, _⟩ => f₁
  refine ⟨f, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact Nat.prime_two
    · exact Nat.prime_three
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [p]
  · intro i
    fin_cases i
    · exact hdeg₀'
    · exact hdeg₁'
  · rw [weaklyRepresentsOR_iff]
    refine ⟨fun i ↦ ?_, fun b hb ↦ ?_⟩
    · fin_cases i
      · exact hrep₀0
      · exact hrep₁0
    · exact ⟨0, hrep₀1 b hb⟩
  · intro i
    let b1 : Fin 4 → Bool := fun _ ↦ true
    have hb1 : b1 ≠ fun _ ↦ false := fun h ↦ by
      have := congrFun h 0
      simp [b1] at this
    fin_cases i
    · intro h0
      have h0' : f₀ = 0 := h0
      exact hrep₀1 b1 hb1 (congrFun h0' (boolToZMod b1))
    · intro h0
      have h1' : f₁ = 0 := h0
      exact hrep₁1 b1 hb1 (congrFun h1' (boolToZMod b1))

end

end Papers.lipics_ccc_2015_72
