module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shi-Wen Deng, Ji-Qing Han, "Ramanujan
   subspace pursuit for signal periodic decomposition", arXiv:1512.08112 (v1),
   https://arxiv.org/abs/1512.08112. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.NumberTheory.DirichletCharacter.RamanujanSum
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Circulant

import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Moebius

/-!
# Periodicity Definitions, Ramanujan Sums, and Ramanujan Subspaces

This module formalizes Section 2 of Shi-Wen Deng and Ji-Qing Han, *Ramanujan subspace pursuit
for signal periodic decomposition* (`arXiv:1512.08112v1`).

## Main declarations

* `IsPeriodicSignal`, `IsCyclicPeriodicSignal`, `IsExactlyPeriodicSignal`,
  `IsExactlyPeriodicSeq`: $q$-periodic and exactly $q$-periodic signals (Definitions 1–2,
  Equation (1)).
* `periodicExtend`, `periodicSubspace`: periodic extension operator from $\mathbb{R}^q$ to
  $\mathbb{R}^N$ and the $q$-periodic subspace $\mathcal{P}_q \subseteq \mathbb{R}^N$.
* `intRamanujanSum_prime`, `intRamanujanSum_prime_pow`,
  `intRamanujanSum_eq_prod_primeFactors`: prime-power evaluation and prime-factorization
  product formula for Ramanujan sums (Section 2.2, Equation (6)), building on
  `ZMod.intRamanujanSum`.
* `ramanujanMatrix`, `ramanujanProjMatrix`, `ramanujanSubspaceBase`, `ramanujanSubspace`:
  the integer circulant Ramanujan matrix $\mathbf{B}_q$, the projector matrix
  $\mathbf{P}_q = \mathbf{B}_q / q$ (Equation (8)), and the Ramanujan subspace
  $\mathcal{S}_q \subseteq \mathbb{R}^N$ (Section 2.3).

## Source correspondence (`arXiv:1512.08112v1`, `script_RSP.tex`)

* Definition 1, Equation (1) (`script_RSP.tex:634-640`): `IsPeriodicSignal`, `periodicSubspace`,
  `mem_periodicSubspace_iff`.
* Definition 2 (`script_RSP.tex:646-648`): `IsExactlyPeriodicSignal`,
  `IsExactlyCyclicPeriodicSignal`, `IsExactlyPeriodicSeq`.
* Section 2.2, Equation (6) (`script_RSP.tex:664-733`): `intRamanujanSum_prime`,
  `intRamanujanSum_prime_pow`, `intRamanujanSum_eq_prod_primeFactors`,
  `intRamanujanSum_twelve_values`.
* Section 2.3, Equation (8) (`script_RSP.tex:736-767`): `ramanujanMatrix`,
  `ramanujanProjMatrix`, `ramanujanSubspaceBase`, `ramanujanSubspace`.

## Formalization notes

Informal prose after Definition 2 (`script_RSP.tex:656`) describes $\mathcal{S}_q$ as the set
of all exactly $q$-periodic signals, which is not closed under addition for $q > 1$; Section 2.3
defines $\mathcal{S}_q = \mathrm{Range}(\mathbf{B}_q)$, formalized by `ramanujanSubspaceBase` and
`ramanujanSubspace`. See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_1512_08112

open scoped ArithmeticFunction.Moebius
open Matrix

/-! ### Periodic and exactly periodic signals -/

/-- Definition 1 (Equation (1), `script_RSP.tex:634-640`): a signal
`x : EuclideanSpace ℝ (Fin N)` of length `N` is `q`-periodic if `1 ≤ q` and `x(n + q) = x(n)`
whenever `n + q < N`. -/
def IsPeriodicSignal {N : ℕ} (q : ℕ) (x : EuclideanSpace ℝ (Fin N)) : Prop :=
  1 ≤ q ∧ ∀ (i : ℕ) (hi : i < N) (hiq : i + q < N), x ⟨i + q, hiq⟩ = x ⟨i, hi⟩

/-- Unfolding lemma for `IsPeriodicSignal`. -/
@[simp]
theorem isPeriodicSignal_iff {N : ℕ} (q : ℕ) (x : EuclideanSpace ℝ (Fin N)) :
    IsPeriodicSignal q x ↔
      1 ≤ q ∧ ∀ (i : ℕ) (hi : i < N) (hiq : i + q < N), x ⟨i + q, hiq⟩ = x ⟨i, hi⟩ :=
  Iff.rfl

/-- Any `q`-periodic signal is also `(q * M)`-periodic for every positive integer `M ≥ 1`. -/
theorem IsPeriodicSignal.mul_right {N q M : ℕ} (hM : 1 ≤ M) {x : EuclideanSpace ℝ (Fin N)}
    (hx : IsPeriodicSignal q x) : IsPeriodicSignal (q * M) x := by
  refine ⟨Nat.mul_pos hx.1 hM, fun i hi hiqM ↦ ?_⟩
  induction M, hM using Nat.le_induction generalizing i with
  | base => simpa using hx.2 i hi (by simpa using hiqM)
  | succ k hk ih =>
    have hik : i + q * k < N := lt_of_le_of_lt (by gcongr; exact Nat.le_succ k) hiqM
    have h1 : x ⟨i + q * k + q, by simpa [Nat.mul_succ, add_assoc] using hiqM⟩ =
        x ⟨i + q * k, hik⟩ :=
      hx.2 (i + q * k) hik (by simpa [Nat.mul_succ, add_assoc] using hiqM)
    have h2 : x ⟨i + q * k, hik⟩ = x ⟨i, hi⟩ := ih i hi hik
    simpa [Nat.mul_succ, add_assoc] using h1.trans h2

/-- A signal `x : EuclideanSpace ℝ (Fin N)` is cyclically `q`-periodic if `1 ≤ q` and shifting
indices modulo `N` by `q` preserves `x`. -/
def IsCyclicPeriodicSignal {N : ℕ} (q : ℕ) (x : EuclideanSpace ℝ (Fin N)) : Prop :=
  1 ≤ q ∧ ∀ i : Fin N, x ⟨(i.1 + q) % N, Nat.mod_lt _ (Fin.pos i)⟩ = x i

/-- Unfolding lemma for `IsCyclicPeriodicSignal`. -/
@[simp]
theorem isCyclicPeriodicSignal_iff {N : ℕ} (q : ℕ) (x : EuclideanSpace ℝ (Fin N)) :
    IsCyclicPeriodicSignal q x ↔
      1 ≤ q ∧ ∀ i : Fin N, x ⟨(i.1 + q) % N, Nat.mod_lt _ (Fin.pos i)⟩ = x i :=
  Iff.rfl

/-- Definition 2 (`script_RSP.tex:646-648`): a signal `x : EuclideanSpace ℝ (Fin N)` is exactly
`q`-periodic if `q` is the smallest positive period of `x`. -/
def IsExactlyPeriodicSignal {N : ℕ} (q : ℕ) (x : EuclideanSpace ℝ (Fin N)) : Prop :=
  IsPeriodicSignal q x ∧ ∀ p : ℕ, 1 ≤ p → IsPeriodicSignal p x → q ≤ p

/-- Unfolding lemma for `IsExactlyPeriodicSignal`. -/
@[simp]
theorem isExactlyPeriodicSignal_iff {N : ℕ} (q : ℕ) (x : EuclideanSpace ℝ (Fin N)) :
    IsExactlyPeriodicSignal q x ↔
      IsPeriodicSignal q x ∧ ∀ p : ℕ, 1 ≤ p → IsPeriodicSignal p x → q ≤ p :=
  Iff.rfl

/-- A signal `x : EuclideanSpace ℝ (Fin N)` is cyclically exactly `q`-periodic if `q` is the
smallest positive cyclic period of `x`. -/
def IsExactlyCyclicPeriodicSignal {N : ℕ} (q : ℕ) (x : EuclideanSpace ℝ (Fin N)) : Prop :=
  IsCyclicPeriodicSignal q x ∧ ∀ p : ℕ, 1 ≤ p → IsCyclicPeriodicSignal p x → q ≤ p

/-- Unfolding lemma for `IsExactlyCyclicPeriodicSignal`. -/
@[simp]
theorem isExactlyCyclicPeriodicSignal_iff {N : ℕ} (q : ℕ) (x : EuclideanSpace ℝ (Fin N)) :
    IsExactlyCyclicPeriodicSignal q x ↔
      IsCyclicPeriodicSignal q x ∧ ∀ p : ℕ, 1 ≤ p → IsCyclicPeriodicSignal p x → q ≤ p :=
  Iff.rfl

/-- An infinite sequence `x : ℤ → ℝ` is exactly `q`-periodic if `1 ≤ q` is the smallest positive
period of `x`. -/
def IsExactlyPeriodicSeq (q : ℕ) (x : ℤ → ℝ) : Prop :=
  1 ≤ q ∧ Function.Periodic x (q : ℤ) ∧
    ∀ p : ℕ, 1 ≤ p → Function.Periodic x (p : ℤ) → q ≤ p

/-- Unfolding lemma for `IsExactlyPeriodicSeq`. -/
@[simp]
theorem isExactlyPeriodicSeq_iff (q : ℕ) (x : ℤ → ℝ) :
    IsExactlyPeriodicSeq q x ↔
      1 ≤ q ∧ Function.Periodic x (q : ℤ) ∧
        ∀ p : ℕ, 1 ≤ p → Function.Periodic x (p : ℤ) → q ≤ p :=
  Iff.rfl

/-- Periodic extension linear map sending a period-`q` vector `v ∈ ℝ^q` to a length-`N` signal
in `ℝ^N` via `i ↦ v (i mod q)`. -/
noncomputable def periodicExtend (q N : ℕ) [NeZero q] :
    EuclideanSpace ℝ (Fin q) →ₗ[ℝ] EuclideanSpace ℝ (Fin N) where
  toFun v := WithLp.toLp 2 (fun i : Fin N ↦ v ⟨i.1 % q, Nat.mod_lt i.1 (NeZero.pos q)⟩)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Coordinate formula for `periodicExtend`. -/
@[simp]
theorem periodicExtend_apply (q N : ℕ) [NeZero q] (v : EuclideanSpace ℝ (Fin q)) (i : Fin N) :
    periodicExtend q N v i = v ⟨i.1 % q, Nat.mod_lt i.1 (NeZero.pos q)⟩ := by
  rfl

/-- Composition of periodic extensions across divisors `d ∣ q`. -/
theorem periodicExtend_comp_of_dvd {d q N : ℕ} [NeZero d] [NeZero q] (hdq : d ∣ q)
    (v : EuclideanSpace ℝ (Fin d)) :
    periodicExtend q N (periodicExtend d q v) = periodicExtend d N v := by
  ext i
  simp [Nat.mod_mod_of_dvd _ hdq]

/-- `periodicExtend q N` is injective whenever `q ≤ N`. -/
theorem periodicExtend_injective_of_le {q N : ℕ} [NeZero q] (hqN : q ≤ N) :
    Function.Injective (periodicExtend q N) := by
  intro u v huv
  ext j
  have hjN : j.1 < N := lt_of_lt_of_le j.2 hqN
  have h := congr_fun (congrArg WithLp.ofLp huv) ⟨j.1, hjN⟩
  simpa [Nat.mod_eq_of_lt j.2] using h

/-- The `q`-periodic subspace `𝒫_q ⊆ ℝ^N`, defined as the range of `periodicExtend q N`. -/
noncomputable def periodicSubspace (q N : ℕ) [NeZero q] :
    Submodule ℝ (EuclideanSpace ℝ (Fin N)) :=
  LinearMap.range (periodicExtend q N)

/-- Definition lemma for `periodicSubspace`. -/
theorem periodicSubspace_def (q N : ℕ) [NeZero q] :
    periodicSubspace q N = LinearMap.range (periodicExtend q N) := by
  rfl

private lemma isPeriodicSignal_eq_mod {N q : ℕ} (hq : 1 ≤ q) {x : EuclideanSpace ℝ (Fin N)}
    (hx : ∀ (i : ℕ) (hi : i < N) (hiq : i + q < N), x ⟨i + q, hiq⟩ = x ⟨i, hi⟩) :
    ∀ (i : ℕ) (hi : i < N), x ⟨i, hi⟩ = x ⟨i % q, lt_of_le_of_lt (Nat.mod_le i q) hi⟩ := by
  intro i hi
  induction i using Nat.strong_induction_on with
  | ind k ih =>
    by_cases hk : k < q
    · simp [Nat.mod_eq_of_lt hk]
    · have hkq : q ≤ k := not_lt.mp hk
      let m := k - q
      have hm_lt : m < k := Nat.sub_lt (lt_of_lt_of_le hq hkq) hq
      have hm_N : m < N := lt_trans hm_lt hi
      have hmk : m + q = k := Nat.sub_add_cancel hkq
      have hstep : x ⟨k, hi⟩ = x ⟨m, hm_N⟩ := by
        simpa [hmk] using hx m hm_N (by simpa [hmk] using hi)
      have hmod : k % q = m % q := by
        conv_lhs => rw [← hmk, Nat.add_mod_right]
      rw [hstep, ih m hm_lt hm_N]
      exact congrArg (x ·) (Fin.ext hmod.symm)

/-- A length-`N` signal lies in `periodicSubspace q N` iff it is `q`-periodic (`IsPeriodicSignal`).
-/
@[simp]
theorem mem_periodicSubspace_iff {q N : ℕ} [NeZero q] (x : EuclideanSpace ℝ (Fin N)) :
    x ∈ periodicSubspace q N ↔ IsPeriodicSignal q x := by
  constructor
  · rintro ⟨v, rfl⟩
    refine ⟨NeZero.pos q, fun i hi hiq ↦ ?_⟩
    simp [Nat.add_mod_right]
  · rintro ⟨hq, hx⟩
    refine ⟨WithLp.toLp 2 (fun j : Fin q ↦ if hj : j.1 < N then x ⟨j.1, hj⟩ else 0), ?_⟩
    ext i
    simp only [periodicExtend_apply]
    have hmod_N : i.1 % q < N := lt_of_le_of_lt (Nat.mod_le i.1 q) i.2
    rw [dite_eq_left hmod_N]
    exact (isPeriodicSignal_eq_mod hq hx i.1 i.2).symm

/-- For `d ∣ q`, the `d`-periodic subspace is contained in the `q`-periodic subspace. -/
theorem periodicSubspace_le_of_dvd {d q N : ℕ} [NeZero d] [NeZero q] (hdq : d ∣ q) :
    periodicSubspace d N ≤ periodicSubspace q N := by
  rintro x ⟨v, rfl⟩
  refine ⟨periodicExtend d q v, ?_⟩
  exact periodicExtend_comp_of_dvd hdq v

/-- When `q ∣ N` with `1 ≤ N`, cyclic `q`-periodicity coincides with `IsPeriodicSignal q`. -/
theorem isCyclicPeriodicSignal_iff_isPeriodicSignal_of_dvd {q N : ℕ} [NeZero N] (hdvd : q ∣ N)
    (x : EuclideanSpace ℝ (Fin N)) :
    IsCyclicPeriodicSignal q x ↔ IsPeriodicSignal q x := by
  constructor
  · rintro ⟨hq, hcyc⟩
    refine ⟨hq, fun i hi hiq ↦ ?_⟩
    have := hcyc ⟨i, hi⟩
    simpa [Nat.mod_eq_of_lt hiq] using this
  · rintro ⟨hq, hx⟩
    refine ⟨hq, fun i ↦ ?_⟩
    have : NeZero q := ⟨by omega⟩
    obtain ⟨v, rfl⟩ := (mem_periodicSubspace_iff x).mpr ⟨hq, hx⟩
    simp only [periodicExtend_apply]
    obtain ⟨M, rfl⟩ := hdvd
    have hmod : ((i.1 + q) % (q * M)) % q = i.1 % q := by
      have hqm : q ∣ q * M := dvd_mul_right q M
      rw [Nat.mod_mod_of_dvd _ hqm, Nat.add_mod_right]
    exact congrArg (v ·) (Fin.ext hmod)

/-- The dimension of `periodicSubspace q N` equals `q` whenever `q ≤ N` (in particular when
`q ∣ N` for `1 ≤ N`). -/
theorem finrank_periodicSubspace_of_le {q N : ℕ} [NeZero q] (hqN : q ≤ N) :
    Module.finrank ℝ (periodicSubspace q N) = q := by
  rw [periodicSubspace_def,
    LinearMap.finrank_range_of_inj (periodicExtend_injective_of_le hqN),
    finrank_euclideanSpace_fin]

/-! ### Ramanujan sums: prime, prime-power, and factorization formulas -/

/-- Prime evaluation of Ramanujan sums: for prime `p`, `c_p(n) = p - 1` if `p ∣ n` and `-1`
otherwise. -/
theorem intRamanujanSum_prime {p : ℕ} (hp : p.Prime) (n : ℤ) :
    ZMod.intRamanujanSum p n = if (p : ℤ) ∣ n then (p : ℤ) - 1 else -1 := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  apply Int.cast_injective (α := ℂ)
  rw [← ZMod.ramanujanSum_intCast_eq_intRamanujanSum, ZMod.ramanujanSum_prime]
  by_cases h : (p : ℤ) ∣ n
  · have hz : (n : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd n p).mpr h
    rw [ite_eq_left h, ite_eq_left hz]
    have hp1 : 1 ≤ p := hp.pos
    rw [Int.cast_sub, Int.cast_natCast, Int.cast_one, Nat.cast_sub hp1, Nat.cast_one]
  · have hz : (n : ZMod p) ≠ 0 := mt (ZMod.intCast_zmod_eq_zero_iff_dvd n p).mp h
    simp [h, hz]

/-- Prime-power evaluation of Ramanujan sums: for prime `p` and `1 ≤ m`, `c_{p^m}(n)` equals `0`
if `p^(m-1) ∤ n`, `-p^(m-1)` if `p^(m-1) ∣ n` and `p^m ∤ n`, and `p^(m-1) * (p - 1)` if
`p^m ∣ n`. -/
theorem intRamanujanSum_prime_pow {p m : ℕ} (hp : p.Prime) (hm : 1 ≤ m) (n : ℤ) :
    ZMod.intRamanujanSum (p ^ m) n =
      if ¬ ((p ^ (m - 1) : ℕ) : ℤ) ∣ n then 0
      else if ¬ ((p ^ m : ℕ) : ℤ) ∣ n then -((p ^ (m - 1) : ℕ) : ℤ)
      else ((p ^ (m - 1) : ℕ) : ℤ) * ((p : ℤ) - 1) := by
  have : NeZero (p ^ m) := ⟨pow_ne_zero m hp.ne_zero⟩
  rw [ZMod.intRamanujanSum_eq_holder]
  have hgcd_dvd : Int.gcd n ((p ^ m : ℕ) : ℤ) ∣ p ^ m :=
    Int.natCast_dvd_natCast.mp (Int.gcd_dvd_right n _)
  obtain ⟨r, hr_le, hgcd_eq⟩ := (Nat.dvd_prime_pow hp).mp hgcd_dvd
  have hgcd_dvd_iff : ∀ k ≤ m, ((p ^ k : ℕ) : ℤ) ∣ n ↔ k ≤ r := by
    intro k hk
    have hpk_dvd : ((p ^ k : ℕ) : ℤ) ∣ ((p ^ m : ℕ) : ℤ) :=
      Int.natCast_dvd_natCast.mpr (Nat.pow_dvd_pow p hk)
    constructor
    · intro hkn
      have hk_gcd : p ^ k ∣ Int.gcd n ((p ^ m : ℕ) : ℤ) := Int.dvd_gcd hkn hpk_dvd
      rw [hgcd_eq] at hk_gcd
      exact (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hk_gcd
    · intro hkr
      have hk_gcd : ((p ^ k : ℕ) : ℤ) ∣ (Int.gcd n ((p ^ m : ℕ) : ℤ) : ℤ) := by
        rw [hgcd_eq]
        exact Int.natCast_dvd_natCast.mpr (Nat.pow_dvd_pow p hkr)
      exact hk_gcd.trans (Int.gcd_dvd_left n _)
  have hdiv : p ^ m / Int.gcd n ((p ^ m : ℕ) : ℤ) = p ^ (m - r) := by
    rw [hgcd_eq, Nat.pow_div hr_le hp.pos]
  rw [hdiv]
  have hp1_pos : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
  by_cases h1 : ((p ^ (m - 1) : ℕ) : ℤ) ∣ n
  · have hm1_r : m - 1 ≤ r := (hgcd_dvd_iff (m - 1) (Nat.sub_le m 1)).mp h1
    rw [ite_eq_right (not_not.mpr h1)]
    by_cases h2 : ((p ^ m : ℕ) : ℤ) ∣ n
    · have hmr : m ≤ r := (hgcd_dvd_iff m le_rfl).mp h2
      have rfl_mr : m = r := le_antisymm hmr hr_le
      subst rfl_mr
      rw [ite_eq_right (not_not.mpr h2), Nat.sub_self, pow_zero,
        ArithmeticFunction.moebius_apply_one, Nat.totient_one, Nat.div_one,
        Nat.totient_prime_pow hp hm]
      simp only [one_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hp.pos]
      norm_num
    · have hr_lt : r < m := lt_of_not_ge (mt (hgcd_dvd_iff m le_rfl).mpr h2)
      have hr_eq : r = m - 1 := by omega
      have hmr_eq : m - r = 1 := by omega
      rw [ite_eq_left h2, hmr_eq, pow_one,
        ArithmeticFunction.moebius_apply_prime hp, Nat.totient_prime_pow hp hm,
        Nat.totient_prime hp, Nat.mul_div_left _ hp1_pos, ← hr_eq]
      simp
  · have hr_lt : r < m - 1 := lt_of_not_ge (mt (hgcd_dvd_iff (m - 1) (Nat.sub_le m 1)).mpr h1)
    have hmr_ne0 : m - r ≠ 0 := by omega
    have hmr_ne1 : m - r ≠ 1 := by omega
    rw [ite_eq_left h1, ArithmeticFunction.moebius_apply_prime_pow hp hmr_ne0,
      ite_eq_right hmr_ne1]
    simp

/-- Section 2.2, Equation (6) (`script_RSP.tex:703-717`): prime-factorization product formula for
Ramanujan sums: for `q ≥ 1` and `n : ℤ`,
`c_q(n) = ∏ p ∈ q.primeFactors, c_{p^{v_p(q)}}(n)`. -/
theorem intRamanujanSum_eq_prod_primeFactors {q : ℕ} (hq : 1 ≤ q) (n : ℤ) :
    ZMod.intRamanujanSum q n =
      ∏ p ∈ q.primeFactors, ZMod.intRamanujanSum (p ^ q.factorization p) n := by
  have hq0 : q ≠ 0 := by omega
  let f : ℕ → ℤ := fun m ↦ ZMod.intRamanujanSum m n
  have hf_one : f 1 = 1 := ZMod.intRamanujanSum_one_left n
  have hf_mul : ∀ a b, Nat.Coprime a b → f (a * b) = f a * f b :=
    fun a b hab ↦ ZMod.intRamanujanSum_mul_of_coprime hab n
  have hprod : ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime) →
      f (∏ p ∈ s, p ^ q.factorization p) = ∏ p ∈ s, f (p ^ q.factorization p) := by
    intro s hs
    classical
    induction s using Finset.induction_on with
    | empty => simpa using hf_one
    | @insert p s hp_not ih =>
      have hp : p.Prime := hs p (Finset.mem_insert_self p s)
      have hs' : ∀ r ∈ s, r.Prime := fun r hr ↦ hs r (Finset.mem_insert_of_mem hr)
      have hcop : Nat.Coprime (p ^ q.factorization p) (∏ r ∈ s, r ^ q.factorization r) := by
        refine Nat.coprime_prod_right_iff.mpr fun r hr ↦ ?_
        have hr_prime : r.Prime := hs' r hr
        have hpr : p ≠ r := fun h ↦ hp_not (h ▸ hr)
        exact ((Nat.coprime_primes hp hr_prime).mpr hpr).pow _ _
      rw [Finset.prod_insert hp_not, Finset.prod_insert hp_not, hf_mul _ _ hcop, ih hs']
  have hfact : q.factorization.prod (fun p k ↦ p ^ k) = q :=
    Nat.prod_factorization_pow_eq_self hq0
  have hsupp : q.factorization.support = q.primeFactors := Nat.support_factorization q
  have heq : ∏ p ∈ q.primeFactors, p ^ q.factorization p = q := by
    rw [← hsupp]
    exact hfact
  conv_lhs => rw [← heq]
  exact hprod q.primeFactors fun p hp ↦ Nat.prime_of_mem_primeFactors hp

private lemma intRamanujanSum_twelve_eq (n : ℤ) :
    ZMod.intRamanujanSum 12 n =
      ZMod.intRamanujanSum (2 ^ 2) n * ZMod.intRamanujanSum 3 n := by
  have hcop : Nat.Coprime (2 ^ 2) 3 := by decide
  simpa using ZMod.intRamanujanSum_mul_of_coprime hcop n

/-- Exact values of the `q = 12` Ramanujan sum `c_{12}(n)` for `0 ≤ n < 12`, matching
`[4, 0, 2, 0, -2, 0, -4, 0, -2, 0, 2, 0]`. -/
theorem intRamanujanSum_twelve_values :
    (List.range 12).map (fun n ↦ ZMod.intRamanujanSum 12 n) =
      [4, 0, 2, 0, -2, 0, -4, 0, -2, 0, 2, 0] := by
  have h4 : ∀ n : ℤ, ZMod.intRamanujanSum (2 ^ 2) n =
      if ¬ (2 : ℤ) ∣ n then 0 else if ¬ (4 : ℤ) ∣ n then -2 else 2 := by
    intro n
    simpa using intRamanujanSum_prime_pow Nat.prime_two (by omega : 1 ≤ 2) n
  have h3 : ∀ n : ℤ, ZMod.intRamanujanSum 3 n = if (3 : ℤ) ∣ n then 2 else -1 :=
    fun n ↦ by simpa using intRamanujanSum_prime Nat.prime_three n
  simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append,
    intRamanujanSum_twelve_eq, h4, h3]
  norm_num

/-! ### Ramanujan matrix, orthogonal projector matrix, and Ramanujan subspace -/

/-- The `q × q` integer circulant Ramanujan matrix `B_q` with `(i, j)`-entry `c_q(i - j)`. -/
def ramanujanMatrix (q : ℕ) : Matrix (Fin q) (Fin q) ℝ :=
  Matrix.circulant (fun i : Fin q ↦ (ZMod.intRamanujanSum q (i.1 : ℤ) : ℝ))

/-- Unfolding lemma for `ramanujanMatrix`. -/
theorem ramanujanMatrix_def (q : ℕ) :
    ramanujanMatrix q =
      Matrix.circulant (fun i : Fin q ↦ (ZMod.intRamanujanSum q (i.1 : ℤ) : ℝ)) := by
  rfl

/-- Entry formula for `ramanujanMatrix` using `Fin q` subtraction. -/
@[simp]
theorem ramanujanMatrix_apply (q : ℕ) (i j : Fin q) :
    ramanujanMatrix q i j = (ZMod.intRamanujanSum q ((i - j : Fin q).1 : ℤ) : ℝ) := by
  rfl

/-- Entry formula for `ramanujanMatrix` in terms of integer difference `(i : ℤ) - (j : ℤ)`. -/
theorem ramanujanMatrix_apply_int {q : ℕ} (i j : Fin q) :
    ramanujanMatrix q i j = (ZMod.intRamanujanSum q ((i.1 : ℤ) - (j.1 : ℤ)) : ℝ) := by
  simp only [ramanujanMatrix_apply]
  congr 1
  have hmod : (((i - j : Fin q).1 : ℤ)) = ((i.1 : ℤ) - (j.1 : ℤ)) % (q : ℤ) := by
    rw [Fin.val_sub]
    have hj_le : j.1 ≤ q := le_of_lt j.2
    have hval : ((q - j.1 + i.1 : ℕ) : ℤ) = (q : ℤ) - j.1 + i.1 := by
      rw [Nat.cast_add, Int.ofNat_sub hj_le]
    rw [Int.natCast_emod, hval]
    have heq : (i.1 : ℤ) - j.1 = ((q : ℤ) - j.1 + i.1) + (-1) * (q : ℤ) := by ring
    rw [heq, Int.add_mul_emod_self_right]
  rw [hmod, ZMod.intRamanujanSum_emod]

/-- Equation (8) (`script_RSP.tex:762-764`): the orthogonal projection matrix `P_q = B_q / q` onto
the base Ramanujan subspace in `ℝ^q`. -/
noncomputable def ramanujanProjMatrix (q : ℕ) : Matrix (Fin q) (Fin q) ℝ :=
  (1 / (q : ℝ)) • ramanujanMatrix q

/-- Unfolding lemma for `ramanujanProjMatrix`. -/
theorem ramanujanProjMatrix_def (q : ℕ) :
    ramanujanProjMatrix q = (1 / (q : ℝ)) • ramanujanMatrix q := by
  rfl

/-- Entry formula for `ramanujanProjMatrix`. -/
@[simp]
theorem ramanujanProjMatrix_apply (q : ℕ) (i j : Fin q) :
    ramanujanProjMatrix q i j = ramanujanMatrix q i j / (q : ℝ) := by
  simp [ramanujanProjMatrix_def, div_eq_inv_mul]

/-- The base Ramanujan subspace `𝒮_q = Range(B_q) ⊆ ℝ^q`. -/
noncomputable def ramanujanSubspaceBase (q : ℕ) :
    Submodule ℝ (EuclideanSpace ℝ (Fin q)) :=
  LinearMap.range (Matrix.toEuclideanLin (ramanujanMatrix q))

/-- Unfolding lemma for `ramanujanSubspaceBase`. -/
theorem ramanujanSubspaceBase_def (q : ℕ) :
    ramanujanSubspaceBase q = LinearMap.range (Matrix.toEuclideanLin (ramanujanMatrix q)) := by
  rfl

/-- For `q ≥ 1`, `ramanujanSubspaceBase q` equals the range of `P_q = B_q / q`. -/
theorem ramanujanSubspaceBase_eq_range_proj (q : ℕ) [NeZero q] :
    ramanujanSubspaceBase q = LinearMap.range (Matrix.toEuclideanLin (ramanujanProjMatrix q)) := by
  have hq : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  rw [ramanujanSubspaceBase_def, ramanujanProjMatrix_def, map_smul]
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    refine ⟨(q : ℝ) • y, ?_⟩
    simp [hq]
  · rintro ⟨y, rfl⟩
    refine ⟨(1 / (q : ℝ)) • y, ?_⟩
    simp

/-- Every vector in `ramanujanSubspaceBase q` has zero entry sum for `q > 1`. -/
theorem sum_eq_zero_of_mem_ramanujanSubspaceBase {q : ℕ} (hq : 1 < q)
    {v : EuclideanSpace ℝ (Fin q)} (hv : v ∈ ramanujanSubspaceBase q) :
    ∑ i : Fin q, v i = 0 := by
  have : NeZero q := ⟨by omega⟩
  rw [ramanujanSubspaceBase_def] at hv
  obtain ⟨w, rfl⟩ := hv
  have hcol : ∀ j : Fin q, ∑ i : Fin q, ramanujanMatrix q i j = 0 := by
    intro j
    have hsum : ∑ i : Fin q, (ZMod.intRamanujanSum q ((i - j : Fin q).1 : ℤ) : ℂ) = 0 := by
      have hshift : ∑ i : Fin q, (ZMod.intRamanujanSum q ((i - j : Fin q).1 : ℤ) : ℂ) =
          ∑ k : Fin q, (ZMod.intRamanujanSum q (k.1 : ℤ) : ℂ) :=
        Fintype.sum_equiv (Equiv.subRight j) _ _ fun _ ↦ rfl
      have hrange : ∑ k : Fin q, (ZMod.intRamanujanSum q (k.1 : ℤ) : ℂ) =
          ∑ k : ZMod q, ZMod.ramanujanSum q k := by
        refine Fintype.sum_bijective (fun k : Fin q ↦ (k.1 : ZMod q))
          ⟨fun a b hab ↦ Fin.ext (by
              have h1 := congrArg ZMod.val hab
              rwa [ZMod.val_natCast, Nat.mod_eq_of_lt a.2, ZMod.val_natCast,
                Nat.mod_eq_of_lt b.2] at h1),
           fun z ↦ ⟨⟨z.val, ZMod.val_lt z⟩, ZMod.natCast_zmod_val z⟩⟩ _ _ fun k ↦ ?_
        rw [ZMod.ramanujanSum_natCast_eq_intRamanujanSum]
      rw [hshift, hrange, ZMod.sum_ramanujanSum q, ite_eq_right (by omega)]
    exact Complex.ofReal_injective (by simpa [ramanujanMatrix_apply] using hsum)
  calc
    ∑ i : Fin q, (Matrix.toEuclideanLin (ramanujanMatrix q) w) i
        = ∑ i : Fin q, ∑ j : Fin q, ramanujanMatrix q i j * w j := by
          simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    _ = ∑ j : Fin q, w j * ∑ i : Fin q, ramanujanMatrix q i j := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    _ = 0 := by
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          rw [hcol j, mul_zero]

/-- Section 2.3 (`script_RSP.tex:736-767`): the Ramanujan subspace `𝒮_q ⊆ ℝ^N` for signals of
length `N`, defined as the image of `ramanujanSubspaceBase q` under the periodic extension
`periodicExtend q N`. -/
noncomputable def ramanujanSubspace (q N : ℕ) [NeZero q] :
    Submodule ℝ (EuclideanSpace ℝ (Fin N)) :=
  (ramanujanSubspaceBase q).map (periodicExtend q N)

/-- Unfolding lemma for `ramanujanSubspace`. -/
theorem ramanujanSubspace_def (q N : ℕ) [NeZero q] :
    ramanujanSubspace q N = (ramanujanSubspaceBase q).map (periodicExtend q N) := by
  rfl

/-- At `N = q`, `ramanujanSubspace q q` coincides with `ramanujanSubspaceBase q`. -/
@[simp]
theorem ramanujanSubspace_self (q : ℕ) [NeZero q] :
    ramanujanSubspace q q = ramanujanSubspaceBase q := by
  rw [ramanujanSubspace_def]
  have hid : periodicExtend q q = LinearMap.id := by
    ext v i
    simp [Nat.mod_eq_of_lt i.2]
  rw [hid, Submodule.map_id]

/-- Every element of `ramanujanSubspace q N` is `q`-periodic (`𝒮_q ⊆ 𝒫_q`). -/
theorem ramanujanSubspace_le_periodicSubspace (q N : ℕ) [NeZero q] :
    ramanujanSubspace q N ≤ periodicSubspace q N := by
  rintro x hx
  rw [ramanujanSubspace_def, Submodule.mem_map] at hx
  obtain ⟨v, _, rfl⟩ := hx
  exact ⟨v, rfl⟩

/-- Membership characterization of `ramanujanSubspace q N` in terms of `periodicExtend q N` and
`ramanujanSubspaceBase q`. -/
theorem mem_ramanujanSubspace_iff {q N : ℕ} [NeZero q] {x : EuclideanSpace ℝ (Fin N)} :
    x ∈ ramanujanSubspace q N ↔ ∃ v ∈ ramanujanSubspaceBase q, periodicExtend q N v = x := by
  rw [ramanujanSubspace_def, Submodule.mem_map]

/-- Counterexample showing that for `q = 2, N = 4`, the set of signals satisfying
`IsExactlyPeriodicSignal 2` is not closed under addition and does not coincide with
`ramanujanSubspace 2 4`: `u = (1, 0, 1, 0)` and `v = (0, 1, 0, 1)` are both
`IsExactlyPeriodicSignal 2`, whereas `u + v = (1, 1, 1, 1)` has period `1` and does not belong
to `ramanujanSubspace 2 4`. -/
theorem isExactlyPeriodicSignal_not_add_closed_counterexample :
    let u : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![1, 0, 1, 0]
    let v : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![0, 1, 0, 1]
    IsExactlyPeriodicSignal 2 u ∧ IsExactlyPeriodicSignal 2 v ∧
      ¬ IsExactlyPeriodicSignal 2 (u + v) ∧ (u + v) ∉ ramanujanSubspace 2 4 := by
  intro u v
  refine ⟨⟨⟨by omega, fun i hi hiq ↦ ?_⟩, fun p hp hp_per ↦ ?_⟩,
          ⟨⟨by omega, fun i hi hiq ↦ ?_⟩, fun p hp hp_per ↦ ?_⟩,
          fun huv ↦ ?_, fun hmem ↦ ?_⟩
  · have hi01 : i = 0 ∨ i = 1 := by omega
    rcases hi01 with rfl | rfl <;> norm_num [u]
  · by_contra hlt
    have hp1 : p = 1 := by omega
    subst hp1
    have h01 := hp_per.2 0 (by omega) (by omega)
    norm_num [u] at h01
  · have hi01 : i = 0 ∨ i = 1 := by omega
    rcases hi01 with rfl | rfl <;> norm_num [v]
  · by_contra hlt
    have hp1 : p = 1 := by omega
    subst hp1
    have h01 := hp_per.2 0 (by omega) (by omega)
    norm_num [v] at h01
  · have h1 : IsPeriodicSignal 1 (u + v) := by
      refine ⟨by omega, fun i hi hi1 ↦ ?_⟩
      have hi012 : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases hi012 with rfl | rfl | rfl <;> norm_num [u, v]
    have hle := huv.2 1 (by omega) h1
    omega
  · rw [mem_ramanujanSubspace_iff] at hmem
    obtain ⟨w, hw, hw_ext⟩ := hmem
    have hw0 := congrArg (fun z : EuclideanSpace ℝ (Fin 4) ↦ z 0) hw_ext
    have hw1 := congrArg (fun z : EuclideanSpace ℝ (Fin 4) ↦ z 1) hw_ext
    simp only [periodicExtend_apply] at hw0 hw1
    have hsum := sum_eq_zero_of_mem_ramanujanSubspaceBase (by omega : 1 < 2) hw
    rw [Fin.sum_univ_two] at hsum
    have hw0' : w 0 = 1 := by simpa [u, v] using hw0
    have hw1' : w 1 = 1 := by simpa [u, v] using hw1
    linarith

end Papers.arxiv_1512_08112
