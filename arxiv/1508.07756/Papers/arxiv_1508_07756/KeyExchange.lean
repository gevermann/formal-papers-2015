module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samir Bouftass, "On a new fast public key
   cryptosystem", arXiv:1508.07756, https://arxiv.org/abs/1508.07756. Original paper copyright
   (c) 2015 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Crypto.Negligible
public import Cslib.Probability.PMF
public import CslibFrontier.Crypto.Computational.KeyExchange
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_1508_07756.Defs
import CslibFrontier.Crypto.Negligible.Dyadic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Secret Key Exchange and Public-Key Encryption Analysis (§2, §3, Appendix A)

Exact algebraic characterization, deterministic carry-guard sufficiency, exact bit-flip halving
law, negligibility in the guard parameter `r`, concrete discrepancy witnesses, and public-key
encryption correctness for Sections 2–3 and Appendix A of Samir Bouftass,
*On a new fast public key cryptosystem* (`arXiv:1508.07756`, `main.tex:46-105,318-430`).

## Main definitions

- `Papers.arxiv_1508_07756.kexBadZ`: exact disagreement event `W_a ≠ W_b` on `(m, q, r, x, y, Z)`.
- `Papers.arxiv_1508_07756.kexDisagreeProb`, `kexAvgDisagreeProb`: exact finite-sample
  disagreement probabilities over `Z` and over `(X, Y, Z)`.
- `Papers.arxiv_1508_07756.kexExecution`, `kexProtocol`: instantiation as a canonical
  `Cslib.Crypto.KeyExchange` protocol.

## Main results

- `Papers.arxiv_1508_07756.mod_div_eq_of_add_mod_eq`, `mod_div_agree_iff`, `mod_div_zmod_diff`:
  exact modular truncation and off-by-one characterization shared by §2 and §4.
- `Papers.arxiv_1508_07756.kex_agree_iff`, `kex_agree_of_nonzero_guard_bits`: exact and
  guard-bit sufficient conditions for `W_a = W_b` (§2, `main.tex:62-70`).
- `Papers.arxiv_1508_07756.kex_zmod_diff_le_one`, `kex_not_abs_diff_one_in_int`: modular
  `W_a ≡ W_b` or `W_b ± 1 (mod 2 ^ keyBits)` and concrete counterexample showing integer
  `|W_a - W_b| = 1` fails on wraparound (Appendix A, `main.tex:373`).
- `Papers.arxiv_1508_07756.card_filter_kexBadZ_succ`, `kexDisagreeProb_eq_half_pow_mul_zero`,
  `kexDisagreeProb_negligible`, `kexAvgDisagreeProb_negligible`: exact halving per increment of `r`
  (Appendix A, `main.tex:373-374`) and `Cslib.Crypto.Negligible` failure probability (§2,
  `main.tex:65-67`).
- `Papers.arxiv_1508_07756.pkeDecryptWith_pkeEncryptWith_eq_of_agree`,
  `pkeDecryptXor_pkeEncryptXor_eq_iff`, `pkeXorFailureProb_negligible`: §3 PKE correctness.
-/

public section

namespace Papers.arxiv_1508_07756

open Cslib.Crypto Cslib.Probability
open scoped NNReal

/-! ### General Modular Truncation Lemmas -/

/-- Uniqueness of a residue modulo `M` shifted by `e < M`. -/
private theorem eq_of_add_mod_eq {a b e M : ℕ} (ha : a < M) (hb : b < M) (he : e < M)
    (h : (a + e) % M = (b + e) % M) : a = b := by
  have haM : a + e < 2 * M := by omega
  have hbM : b + e < 2 * M := by omega
  by_cases ha1 : a + e < M <;> by_cases hb1 : b + e < M
  · rw [Nat.mod_eq_of_lt ha1, Nat.mod_eq_of_lt hb1] at h; omega
  · have hbm : (b + e) % M = b + e - M := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [Nat.mod_eq_of_lt ha1, hbm] at h; omega
  · have ham : (a + e) % M = a + e - M := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [ham, Nat.mod_eq_of_lt hb1] at h; omega
  · have ham : (a + e) % M = a + e - M := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    have hbm : (b + e) % M = b + e - M := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [ham, hbm] at h; omega

/-- Exact quotient formula under bounded additive perturbation modulo `M = K * D`: if
`(A + e) % M = S % M` with `0 < D`, `D ∣ M`, `2 ≤ M / D`, and `e < D`, then `(A % M) / D` equals
`Q = (S % M) / D` when `e ≤ (S % M) % D`, and `(Q + M / D - 1) % (M / D)` otherwise. -/
theorem mod_div_eq_of_add_mod_eq {A S e M D : ℕ} (hD : 0 < D) (hDM : D ∣ M)
    (h2 : 2 ≤ M / D) (he : e < D) (hcong : (A + e) % M = S % M) :
    A % M / D =
      if e ≤ S % M % D then S % M / D
      else (S % M / D + M / D - 1) % (M / D) := by
  set K := M / D with hK_def
  have h2K : 2 ≤ K := h2
  have hKD : K * D = M := Nat.div_mul_cancel hDM
  have hMpos : 0 < M := by nlinarith
  have heM : e < M := by nlinarith
  set s := S % M
  set Q := s / D
  set R := s % D
  have hs_lt : s < M := Nat.mod_lt S hMpos
  have hs_eq : Q * D + R = s := by
    rw [mul_comm]
    exact Nat.div_add_mod s D
  have hR_lt : R < D := Nat.mod_lt s hD
  have hQ_lt : Q < K := by
    rw [Nat.div_lt_iff_lt_mul hD, hKD]
    exact hs_lt
  set a := A % M
  have ha_lt : a < M := Nat.mod_lt A hMpos
  have ha_cong : (a + e) % M = s := by
    rw [← hcong, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  by_cases hle : e ≤ R
  · simp only [hle, ↓reduceIte]
    let a' := Q * D + (R - e)
    have ha'_add : a' + e = s := by omega
    have ha'_lt : a' < M := by omega
    have ha_eq : a = a' :=
      eq_of_add_mod_eq ha_lt ha'_lt heM (by rw [ha_cong, ha'_add, Nat.mod_eq_of_lt hs_lt])
    rw [ha_eq]
    have hdiv : (Q * D + (R - e)) / D = Q + (R - e) / D := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hD, Nat.add_comm]
    rw [hdiv, Nat.div_eq_of_lt (by omega), Nat.add_zero]
  · simp only [hle, ↓reduceIte]
    have hR_lt_e : R < e := Nat.lt_of_not_ge hle
    by_cases hQ0 : Q = 0
    · let a' := (K - 1) * D + (D + R - e)
      have hsR : s = R := by rw [← hs_eq, hQ0, zero_mul, zero_add]
      have hKmul : (K - 1) * D + D = M := by
        rw [← hKD, Nat.sub_mul, one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left D (by omega))]
      have ha'_add : a' + e = M + s := by omega
      have ha'_lt : a' < M := by omega
      have ha_eq : a = a' :=
        eq_of_add_mod_eq ha_lt ha'_lt heM
          (by rw [ha_cong, ha'_add, Nat.add_mod_left, Nat.mod_eq_of_lt hs_lt])
      rw [ha_eq]
      have hdiv : ((K - 1) * D + (D + R - e)) / D = (K - 1) + (D + R - e) / D := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hD, Nat.add_comm]
      rw [hdiv, Nat.div_eq_of_lt (by omega), Nat.add_zero, hQ0, Nat.zero_add,
        Nat.mod_eq_of_lt (by omega)]
    · let a' := (Q - 1) * D + (D + R - e)
      have hQ1 : 1 ≤ Q := Nat.pos_of_ne_zero hQ0
      have hQmul : (Q - 1) * D + D = Q * D := by
        rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left D hQ1)]
      have ha'_add : a' + e = s := by omega
      have ha'_lt : a' < M := by omega
      have ha_eq : a = a' :=
        eq_of_add_mod_eq ha_lt ha'_lt heM (by rw [ha_cong, ha'_add, Nat.mod_eq_of_lt hs_lt])
      rw [ha_eq]
      have hdiv : ((Q - 1) * D + (D + R - e)) / D = (Q - 1) + (D + R - e) / D := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hD, Nat.add_comm]
      rw [hdiv, Nat.div_eq_of_lt (by omega), Nat.add_zero]
      have hmod : (Q + K - 1) % K = Q - 1 := by
        have hsum : Q + K - 1 = (Q - 1) + K := by omega
        rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      exact hmod.symm

/-- Exact agreement characterization for two bounded additive perturbations of `S` modulo `M`. -/
theorem mod_div_agree_iff {A B S eA eB M D : ℕ} (hD : 0 < D) (hDM : D ∣ M) (h2 : 2 ≤ M / D)
    (heA : eA < D) (heB : eB < D) (hA : (A + eA) % M = S % M) (hB : (B + eB) % M = S % M) :
    A % M / D = B % M / D ↔ (eA ≤ S % M % D ↔ eB ≤ S % M % D) := by
  rw [mod_div_eq_of_add_mod_eq hD hDM h2 heA hA, mod_div_eq_of_add_mod_eq hD hDM h2 heB hB]
  set K := M / D
  set Q := S % M / D
  have hKD : K * D = M := Nat.div_mul_cancel hDM
  have hQ_lt : Q < K := by
    rw [Nat.div_lt_iff_lt_mul hD, hKD]
    exact Nat.mod_lt S (by nlinarith)
  have hne : Q ≠ (Q + K - 1) % K := by
    intro h
    by_cases hQ0 : Q = 0
    · rw [hQ0, Nat.zero_add, Nat.mod_eq_of_lt (by omega)] at h; omega
    · have hsum : Q + K - 1 = (Q - 1) + K := by omega
      rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h; omega
  by_cases h1 : eA ≤ S % M % D <;> by_cases h2' : eB ≤ S % M % D <;>
    simp [h1, h2', hne, Ne.symm hne]

/-- Exact disagreement interval characterization: two truncated quotients disagree iff the
remainder `S % M % D` falls in `[min eA eB, max eA eB)`. -/
theorem mod_div_ne_iff {A B S eA eB M D : ℕ} (hD : 0 < D) (hDM : D ∣ M) (h2 : 2 ≤ M / D)
    (heA : eA < D) (heB : eB < D) (hA : (A + eA) % M = S % M) (hB : (B + eB) % M = S % M) :
    A % M / D ≠ B % M / D ↔ min eA eB ≤ S % M % D ∧ S % M % D < max eA eB := by
  rw [ne_eq, mod_div_agree_iff hD hDM h2 heA heB hA hB]
  omega

/-- Modular off-by-one property in `ZMod (M / D)`: the two truncated quotients are either equal or
differ by `± 1` modulo `M / D`. -/
theorem mod_div_zmod_diff {A B S eA eB M D : ℕ} (hD : 0 < D) (hDM : D ∣ M) (h2 : 2 ≤ M / D)
    (heA : eA < D) (heB : eB < D) (hA : (A + eA) % M = S % M) (hB : (B + eB) % M = S % M) :
    ((A % M / D : ℕ) : ZMod (M / D)) = ((B % M / D : ℕ) : ZMod (M / D)) ∨
      ((A % M / D : ℕ) : ZMod (M / D)) = ((B % M / D : ℕ) : ZMod (M / D)) + 1 ∨
      ((B % M / D : ℕ) : ZMod (M / D)) = ((A % M / D : ℕ) : ZMod (M / D)) + 1 := by
  rw [mod_div_eq_of_add_mod_eq hD hDM h2 heA hA, mod_div_eq_of_add_mod_eq hD hDM h2 heB hB]
  set K := M / D
  have h2K : 2 ≤ K := h2
  set Q := S % M / D
  have hcast : (((Q + K - 1) % K : ℕ) : ZMod K) + 1 = (Q : ZMod K) := by
    rw [ZMod.natCast_mod]
    have h1 : Q + K - 1 + 1 = Q + K :=
      Nat.sub_add_cancel (le_trans (by decide : 1 ≤ 2) (le_trans h2K (Nat.le_add_left K Q)))
    norm_cast
    rw [h1, Nat.cast_add, ZMod.natCast_self, add_zero]
  by_cases h1 : eA ≤ S % M % D <;> by_cases h2' : eB ≤ S % M % D
  · left; simp [h1, h2']
  · right; left; simp only [h1, h2', ↓reduceIte]; exact hcast.symm
  · right; right; simp only [h1, h2', ↓reduceIte]; exact hcast.symm
  · left; simp [h1, h2']

/-! ### Section 2: Secret Key Exchange Algebra -/

/-- Upper bound on the key-exchange carry error: for `y < 2 ^ P.m`, `kexError P x y < 2 ^ P.m`. -/
theorem kexError_lt (P : KexParams) (x : ℕ) {y : ℕ} (hy : y < 2 ^ P.m) :
    kexError P x y < 2 ^ P.m := by
  rw [kexError_eq_div, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos P.q)]
  have hrem : x * P.Z % 2 ^ P.q < 2 ^ P.q := Nat.mod_lt _ (Nat.two_pow_pos P.q)
  calc
    y * (x * P.Z % 2 ^ P.q) ≤ y * 2 ^ P.q := Nat.mul_le_mul_left y (Nat.le_of_lt hrem)
    _ < 2 ^ P.m * 2 ^ P.q := Nat.mul_lt_mul_of_pos_right hy (Nat.two_pow_pos P.q)

/-- Key-exchange congruence for Alice:
`(y * U + e(x, y)) % 2 ^ (p - q) = S`, where `S = ((x * y * Z) % 2 ^ p) / 2 ^ q`. -/
theorem kex_congruence_alice (P : KexParams) (x y : ℕ) :
    (y * kexShare P x + kexError P x y) % 2 ^ (P.p - P.q) = kexJoint P x y := by
  have hq : P.q ≤ P.p := P.q_le_p
  have hrec := kexShare_mul_two_pow_add_mod P x
  have hmul : y * kexShare P x * 2 ^ P.q + y * (x * P.Z % 2 ^ P.q) = y * (x * P.Z % 2 ^ P.p) := by
    calc
      y * kexShare P x * 2 ^ P.q + y * (x * P.Z % 2 ^ P.q)
          = y * (kexShare P x * 2 ^ P.q + x * P.Z % 2 ^ P.q) := by ring
      _ = y * (x * P.Z % 2 ^ P.p) := by rw [hrec]
  have hdiv :
      (y * (x * P.Z % 2 ^ P.p)) / 2 ^ P.q = y * kexShare P x + kexError P x y := by
    rw [← hmul, Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos P.q), Nat.add_comm,
      ← kexError_eq_div]
  have hmodp : y * (x * P.Z % 2 ^ P.p) % 2 ^ P.p = x * y * P.Z % 2 ^ P.p := by
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    ring_nf
  have hmd := modDiv_eq_div_mod 1 hq (y * (x * P.Z % 2 ^ P.p))
  rw [one_mul, modDiv_eq_mod_div, one_mul] at hmd
  rw [← hdiv, ← hmd, hmodp, ← kexJoint_eq_mod_div]

/-- Key-exchange congruence for Bob:
`(x * V + e(y, x)) % 2 ^ (p - q) = S`. -/
theorem kex_congruence_bob (P : KexParams) (x y : ℕ) :
    (x * kexShare P y + kexError P y x) % 2 ^ (P.p - P.q) = kexJoint P x y := by
  rw [kexJoint_comm P x y]
  exact kex_congruence_alice P y x

/-- Shared modular setup facts for Bob's and Alice's key-exchange derivations. -/
private theorem kex_mod_setup (P : KexParams) {x y : ℕ} (hx : x < 2 ^ P.m) (hy : y < 2 ^ P.m) :
    0 < 2 ^ (P.m + P.r) ∧
      2 ^ (P.m + P.r) ∣ 2 ^ (P.p - P.q) ∧
      2 ≤ 2 ^ (P.p - P.q) / 2 ^ (P.m + P.r) ∧
      kexError P y x < 2 ^ (P.m + P.r) ∧
      kexError P x y < 2 ^ (P.m + P.r) ∧
      kexJoint P x y % 2 ^ (P.p - P.q) = kexJoint P x y ∧
      (kexShare P y * x + kexError P y x) % 2 ^ (P.p - P.q) =
        kexJoint P x y % 2 ^ (P.p - P.q) ∧
      (kexShare P x * y + kexError P x y) % 2 ^ (P.p - P.q) =
        kexJoint P x y % 2 ^ (P.p - P.q) := by
  have hmle : 2 ^ P.m ≤ 2 ^ (P.m + P.r) := Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _)
  have hSmod : kexJoint P x y % 2 ^ (P.p - P.q) = kexJoint P x y :=
    Nat.mod_eq_of_lt (kexJoint_lt P x y)
  refine ⟨Nat.two_pow_pos _, Nat.pow_dvd_pow 2 P.m_add_r_le_p_sub_q, ?_,
    lt_of_lt_of_le (kexError_lt P y hx) hmle, lt_of_lt_of_le (kexError_lt P x hy) hmle,
    hSmod, ?_, ?_⟩
  · rw [P.two_pow_div_keyBits]; exact P.two_le_two_pow_keyBits
  · rw [hSmod, mul_comm]; exact kex_congruence_bob P x y
  · rw [hSmod, mul_comm]; exact kex_congruence_alice P x y

/-- Exact characterization of Bob and Alice deriving the same key (§2, `main.tex:62-70`):
`W_a = W_b` iff both errors `e(y, x)` and `e(x, y)` lie on the same side of the low `(m + r)` bits
of `S = ((X * Y * Z) % 2 ^ p) / 2 ^ q`. -/
theorem kex_agree_iff (P : KexParams) {x y : ℕ} (hx : x < 2 ^ P.m) (hy : y < 2 ^ P.m) :
    kexBobKey P x y = kexAliceKey P x y ↔
      (kexError P y x ≤ kexJoint P x y % 2 ^ (P.m + P.r) ↔
        kexError P x y ≤ kexJoint P x y % 2 ^ (P.m + P.r)) := by
  obtain ⟨hD, hDM, h2, heA, heB, hSmod, hA, hB⟩ := kex_mod_setup P hx hy
  have h := mod_div_agree_iff hD hDM h2 heA heB hA hB
  rw [hSmod, ← kexBobKey_eq_mod_div, ← kexAliceKey_eq_mod_div] at h
  exact h

/-- Deterministic sufficient guard-bit condition for exact key agreement: whenever the `r` guard
bits `(kexJoint P x y % 2 ^ (P.m + P.r)) / 2 ^ P.m` of `X * Y * Z` are not all zero, Bob and Alice
derive the exact same key `W_a = W_b = kexJoint P x y / 2 ^ (P.m + P.r)`. -/
theorem kex_agree_of_nonzero_guard_bits (P : KexParams) {x y : ℕ}
    (hx : x < 2 ^ P.m) (hy : y < 2 ^ P.m)
    (hguard : (kexJoint P x y % 2 ^ (P.m + P.r)) / 2 ^ P.m ≠ 0) :
    kexBobKey P x y = kexAliceKey P x y ∧
      kexBobKey P x y = kexJoint P x y / 2 ^ (P.m + P.r) := by
  have hge : 2 ^ P.m ≤ kexJoint P x y % 2 ^ (P.m + P.r) := by
    by_contra hlt
    exact hguard (Nat.div_eq_of_lt (Nat.lt_of_not_ge hlt))
  have heA : kexError P y x ≤ kexJoint P x y % 2 ^ (P.m + P.r) :=
    le_trans (Nat.le_of_lt (kexError_lt P y hx)) hge
  have heB : kexError P x y ≤ kexJoint P x y % 2 ^ (P.m + P.r) :=
    le_trans (Nat.le_of_lt (kexError_lt P x hy)) hge
  have hagree : kexBobKey P x y = kexAliceKey P x y :=
    (kex_agree_iff P hx hy).2 ⟨fun _ => heB, fun _ => heA⟩
  obtain ⟨hD, hDM, h2, heAlt, _, hSmod, hA, _⟩ := kex_mod_setup P hx hy
  have hval := mod_div_eq_of_add_mod_eq hD hDM h2 heAlt hA
  simp only [hSmod, heA, ↓reduceIte, ← kexBobKey_eq_mod_div] at hval
  exact ⟨hagree, hval⟩

/-- Modular off-by-one theorem for key exchange (repaired version of Appendix A, `main.tex:373`):
for all `x, y < 2 ^ P.m`, `W_a` and `W_b` are either equal or differ by `± 1` in
`ZMod (2 ^ P.keyBits)`. -/
theorem kex_zmod_diff_le_one (P : KexParams) {x y : ℕ} (hx : x < 2 ^ P.m) (hy : y < 2 ^ P.m) :
    ((kexBobKey P x y : ℕ) : ZMod (2 ^ P.keyBits)) = (kexAliceKey P x y : ZMod (2 ^ P.keyBits)) ∨
      ((kexBobKey P x y : ℕ) : ZMod (2 ^ P.keyBits)) =
        (kexAliceKey P x y : ZMod (2 ^ P.keyBits)) + 1 ∨
      ((kexAliceKey P x y : ℕ) : ZMod (2 ^ P.keyBits)) =
        (kexBobKey P x y : ZMod (2 ^ P.keyBits)) + 1 := by
  obtain ⟨hD, hDM, h2, heA, heB, _, hA, hB⟩ := kex_mod_setup P hx hy
  have h := mod_div_zmod_diff hD hDM h2 heA heB hA hB
  rw [P.two_pow_div_keyBits, ← kexBobKey_eq_mod_div, ← kexAliceKey_eq_mod_div] at h
  exact h

/-- Concrete counterexample showing that the literal integer relation `W_a = W_b ± 1` stated in
Appendix A (`main.tex:373`) fails on modular wraparound (and simultaneously showing §2,
`main.tex:70` does not hold deterministically): for `l = 6, m = 2, p = 6, q = 2, r = 0, Z = 43`
(exact `6`-bit) and exact `2`-bit secrets `X = 2, Y = 3`, we get `W_a = 0` and `W_b = 3` (which
satisfies `W_a ≡ W_b + 1 (mod 4)` while `|W_a - W_b| = 3 ≠ 1`). -/
theorem kex_not_abs_diff_one_in_int :
    ∃ (P : KexParams) (x y : ℕ),
      2 ^ (P.l - 1) ≤ P.Z ∧ P.r = 0 ∧
      2 ^ (P.m - 1) ≤ x ∧ x < 2 ^ P.m ∧
      2 ^ (P.m - 1) ≤ y ∧ y < 2 ^ P.m ∧
      kexBobKey P x y = 0 ∧ kexAliceKey P x y = 3 ∧
      kexBobKey P x y ≠ kexAliceKey P x y ∧
      kexBobKey P x y + 1 ≠ kexAliceKey P x y ∧
      kexAliceKey P x y + 1 ≠ kexBobKey P x y := by
  let P : KexParams :=
    { l := 6, m := 2, p := 6, q := 2, r := 0, Z := 43
      hp_le := by decide, hq := by decide, hp := by decide, hZ := by decide }
  refine ⟨P, 2, 3, ?_⟩
  decide

/-! ### Exact Disagreement Probability, Bit-Flip Halving Law, and Negligibility -/

/-- Exact disagreement predicate `kexBadZ m q r x y Z`, independent of `p` and `l` (provided
`m + q + r < p`). It holds iff the low `(m + r)` bits of `(x * y * Z) / 2 ^ q` fall strictly
between the two carry errors `e(y, x)` and `e(x, y)`. -/
@[expose] def kexBadZ (m q r x y Z : ℕ) : Prop :=
  let eX := y * (x * Z % 2 ^ q) / 2 ^ q
  let eY := x * (y * Z % 2 ^ q) / 2 ^ q
  let R := x * y * Z / 2 ^ q % 2 ^ (m + r)
  min eX eY ≤ R ∧ R < max eX eY

instance instDecidableKexBadZ (m q r x y Z : ℕ) : Decidable (kexBadZ m q r x y Z) := by
  unfold kexBadZ
  infer_instance

/-- On any `KexParams`, Bob and Alice disagree iff `kexBadZ P.m P.q P.r x y P.Z` holds. -/
theorem kex_disagree_iff_kexBadZ (P : KexParams) {x y : ℕ}
    (hx : x < 2 ^ P.m) (hy : y < 2 ^ P.m) :
    kexBobKey P x y ≠ kexAliceKey P x y ↔ kexBadZ P.m P.q P.r x y P.Z := by
  rw [ne_eq, kex_agree_iff P hx hy, kexJoint_mod_m_add_r, kexError_eq_div, kexError_eq_div]
  dsimp only [kexBadZ]
  omega

/-- Adding `2 ^ d` to a number whose `d`-th bit is `false` equals XOR with `2 ^ d`. -/
private theorem xor_two_pow_of_testBit_false {Z d : ℕ} (hf : Z.testBit d = false) :
    Z ^^^ 2 ^ d = Z + 2 ^ d := by
  have heven : (Z / 2 ^ d) % 2 = 0 := by
    rw [Nat.testBit_eq_decide_div_mod_eq] at hf
    have hlt : Z / 2 ^ d % 2 < 2 := Nat.mod_lt _ (by decide)
    simp only [decide_eq_false_iff_not] at hf
    omega
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_xor, Nat.testBit_two_pow]
  rcases lt_trichotomy k d with hlt | rfl | hgt
  · have hne : decide (d = k) = false := decide_eq_false (by omega)
    rw [hne, Bool.xor_false, Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
    have hpow : 2 ^ d = 2 ^ k * (2 * 2 ^ (d - k - 1)) := by
      have : d = k + (1 + (d - k - 1)) := by omega
      conv_lhs => rw [this, Nat.pow_add, Nat.pow_add, pow_one]
    rw [hpow, show 2 ^ k * (2 * 2 ^ (d - k - 1)) = (2 * 2 ^ (d - k - 1)) * 2 ^ k by ring,
      Nat.add_mul_div_right _ _ (Nat.two_pow_pos k)]
    have h2 : (Z / 2 ^ k + 2 * 2 ^ (d - k - 1)) % 2 = Z / 2 ^ k % 2 :=
      Nat.add_mul_mod_self_left _ _ _
    rw [h2]
  · simp only [decide_true, hf, Bool.false_xor]
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.add_div_right _ (Nat.two_pow_pos k)]
    simp [Nat.add_mod, heven]
  · have hne : decide (d = k) = false := decide_eq_false (by omega)
    rw [hne, Bool.xor_false, Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
    have hdiv_eq : (Z + 2 ^ d) / 2 ^ (d + 1) = Z / 2 ^ (d + 1) := by
      have hq := Nat.div_add_mod Z (2 ^ d)
      have hq2 := Nat.div_add_mod (Z / 2 ^ d) 2
      have hrem_lt : Z % 2 ^ d < 2 ^ d := Nat.mod_lt _ (Nat.two_pow_pos d)
      have hZ_repr : Z = 2 ^ (d + 1) * (Z / 2 ^ d / 2) + Z % 2 ^ d := by
        conv_lhs => rw [← hq, ← hq2, heven, add_zero]
        rw [Nat.pow_succ]
        ring
      have hZ_add : Z + 2 ^ d = 2 ^ (d + 1) * (Z / 2 ^ d / 2) + (Z % 2 ^ d + 2 ^ d) := by
        conv_lhs => rw [hZ_repr]
        ring
      have hlt1 : Z % 2 ^ d < 2 ^ (d + 1) := by rw [Nat.pow_succ]; omega
      have hlt2 : Z % 2 ^ d + 2 ^ d < 2 ^ (d + 1) := by rw [Nat.pow_succ]; omega
      rw [hZ_add, Nat.mul_add_div (Nat.two_pow_pos _), Nat.div_eq_of_lt hlt2, add_zero]
      conv_rhs => rw [hZ_repr]
      rw [Nat.mul_add_div (Nat.two_pow_pos _), Nat.div_eq_of_lt hlt1, add_zero]
    have hk : k = (d + 1) + (k - (d + 1)) := by omega
    rw [hk, Nat.pow_add, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hdiv_eq]

/-- Flipping bit `d` of `Z` adds or subtracts `2 ^ d`. -/
theorem xor_two_pow_eq_add_or_sub (Z d : ℕ) :
    (Z.testBit d = false ∧ Z ^^^ 2 ^ d = Z + 2 ^ d) ∨
      (Z.testBit d = true ∧ (Z ^^^ 2 ^ d) + 2 ^ d = Z) := by
  by_cases h : Z.testBit d = true
  · right
    refine ⟨h, ?_⟩
    have hge : 2 ^ d ≤ Z := Nat.ge_two_pow_of_testBit h
    have hf : (Z - 2 ^ d).testBit d = false := by
      have hodd : Z / 2 ^ d % 2 = 1 := by
        rw [Nat.testBit_eq_decide_div_mod_eq] at h
        simpa using h
      have hdiv : (Z - 2 ^ d) / 2 ^ d + 1 = Z / 2 ^ d := by
        rw [← Nat.add_div_right _ (Nat.two_pow_pos d), Nat.sub_add_cancel hge]
      rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_false_iff_not]
      omega
    have hadd : (Z - 2 ^ d) ^^^ 2 ^ d = Z := by
      rw [xor_two_pow_of_testBit_false hf, Nat.sub_add_cancel hge]
    have hsub : Z ^^^ 2 ^ d = Z - 2 ^ d := by
      conv_lhs => rw [← hadd]
      rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
    rw [hsub, Nat.sub_add_cancel hge]
  · left
    have hf : Z.testBit d = false := Bool.eq_false_iff.2 h
    exact ⟨hf, xor_two_pow_of_testBit_false hf⟩

/-- `Finset.range (2 ^ l)` is closed under flipping any bit `d < l`. -/
theorem mem_range_two_pow_xor {l Z d : ℕ} (hZ : Z < 2 ^ l) (hd : d < l) :
    Z ^^^ 2 ^ d < 2 ^ l := by
  have hlt : 2 ^ d < 2 ^ l := Nat.pow_lt_pow_right (by decide) hd
  exact Nat.xor_lt_two_pow hZ hlt

/-- `Finset.Ico (2 ^ (l - 1)) (2 ^ l)` (exact `l`-bit integers) is closed under flipping any bit
`d` strictly below the top bit (`d + 1 < l`). -/
theorem mem_ico_exact_bits_xor {l Z d : ℕ} (hlo : 2 ^ (l - 1) ≤ Z) (hhi : Z < 2 ^ l)
    (hd : d + 1 < l) :
    2 ^ (l - 1) ≤ Z ^^^ 2 ^ d ∧ Z ^^^ 2 ^ d < 2 ^ l := by
  refine ⟨?_, mem_range_two_pow_xor hhi (by omega)⟩
  have htop : Z.testBit (l - 1) = true := by
    rw [Nat.testBit_eq_decide_div_mod_eq]
    have h2l : 2 ^ l = 2 * 2 ^ (l - 1) := by
      cases l with
      | zero => omega
      | succ k => simp [Nat.pow_succ, Nat.mul_comm]
    have hpos : 0 < 2 ^ (l - 1) := Nat.two_pow_pos _
    have hdiv : Z / 2 ^ (l - 1) = 1 := by
      apply Nat.le_antisymm
      · exact Nat.lt_succ_iff.1 ((Nat.div_lt_iff_lt_mul hpos).2 (by rw [← h2l]; exact hhi))
      · exact (Nat.le_div_iff_mul_le hpos).2 (by simpa using hlo)
    simp [hdiv]
  have htop' : (Z ^^^ 2 ^ d).testBit (l - 1) = true := by
    rw [Nat.testBit_xor, Nat.testBit_two_pow, htop]
    have hne : decide (d = l - 1) = false := decide_eq_false (by omega)
    simp [hne]
  exact Nat.ge_two_pow_of_testBit htop'

/-- Key bit-flip involution theorem (exact formalization of Appendix A, `main.tex:373-374`):
for every finite set `S` of public integers `Z` closed under flipping bit `d` for all
`d ≤ m + q + r` (such as `Finset.range (2 ^ l)` with `m + q + r < l`, or exact `l`-bit integers
`Finset.Ico (2 ^ (l - 1)) (2 ^ l)` with `m + q + r + 1 < l`), and for ALL `m`-bit secrets
`x, y < 2 ^ m` (even or odd), incrementing `r` to `r + 1` divides the number of disagreeing `Z`
values by **exactly 2**. -/
theorem card_filter_kexBadZ_succ {S : Finset ℕ} {m q r x y : ℕ}
    (hx : x < 2 ^ m) (hy : y < 2 ^ m)
    (hS : ∀ Z ∈ S, ∀ d ≤ m + q + r, Z ^^^ 2 ^ d ∈ S) :
    2 * (S.filter (kexBadZ m q (r + 1) x y)).card =
      (S.filter (kexBadZ m q r x y)).card := by
  by_cases hxy0 : x = 0 ∨ y = 0
  · have hempty : ∀ r', S.filter (kexBadZ m q r' x y) = ∅ := by
      intro r'
      rw [Finset.filter_eq_empty_iff]
      intro Z _
      rcases hxy0 with rfl | rfl <;> simp [kexBadZ]
    rw [hempty (r + 1), hempty r]
    simp
  push Not at hxy0
  rcases hxy0 with ⟨hx0, hy0⟩
  set a := x.factorization 2
  set b := y.factorization 2
  set x' := x / 2 ^ a
  set y' := y / 2 ^ b
  have hx_eq : 2 ^ a * x' = x := Nat.mul_div_cancel' (Nat.ordProj_dvd x 2)
  have hy_eq : 2 ^ b * y' = y := Nat.mul_div_cancel' (Nat.ordProj_dvd y 2)
  have hx'_odd : x' % 2 = 1 := by
    have hndvd : ¬ 2 ∣ x' := Nat.not_dvd_ordCompl Nat.prime_two hx0
    omega
  have hy'_odd : y' % 2 = 1 := by
    have hndvd : ¬ 2 ∣ y' := Nat.not_dvd_ordCompl Nat.prime_two hy0
    omega
  have ha_lt : a < m := by
    have h1 : 2 ^ a ≤ x := Nat.le_of_dvd (Nat.pos_of_ne_zero hx0) (Nat.ordProj_dvd x 2)
    have h2 : 2 ^ a < 2 ^ m := lt_of_le_of_lt h1 hx
    exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).1 h2
  have hb_lt : b < m := by
    have h1 : 2 ^ b ≤ y := Nat.le_of_dvd (Nat.pos_of_ne_zero hy0) (Nat.ordProj_dvd y 2)
    have h2 : 2 ^ b < 2 ^ m := lt_of_le_of_lt h1 hy
    exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).1 h2
  by_cases hab : m + q + r < a + b
  · have hqa : q ≤ a := by omega
    have hqb : q ≤ b := by omega
    have hqx : 2 ^ q ∣ x := dvd_trans (Nat.pow_dvd_pow 2 hqa) (Nat.ordProj_dvd x 2)
    have hqy : 2 ^ q ∣ y := dvd_trans (Nat.pow_dvd_pow 2 hqb) (Nat.ordProj_dvd y 2)
    have hempty : ∀ r', S.filter (kexBadZ m q r' x y) = ∅ := by
      intro r'
      rw [Finset.filter_eq_empty_iff]
      intro Z _
      have h1 : x * Z % 2 ^ q = 0 := Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left hqx Z)
      have h2 : y * Z % 2 ^ q = 0 := Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left hqy Z)
      simp [kexBadZ, h1, h2]
    rw [hempty (r + 1), hempty r]
    simp
  have hab_le : a + b ≤ m + q + r := Nat.le_of_not_lt hab
  set d := m + q + r - (a + b)
  have hd_le : d ≤ m + q + r := Nat.sub_le _ _
  let f : ℕ → ℕ := fun Z => Z ^^^ 2 ^ d
  have hf_inv : ∀ Z, f (f Z) = Z := fun Z => by
    dsimp only [f]
    rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
  -- Adding/subtracting `2^d` preserves `x * Z % 2^q` and `y * Z % 2^q`.
  have hxdvd : 2 ^ q ∣ x * 2 ^ d := by
    have heq : x * 2 ^ d = x' * 2 ^ (a + d) := by
      rw [← hx_eq, Nat.pow_add]; ring
    rw [heq]
    exact dvd_mul_of_dvd_right (Nat.pow_dvd_pow 2 (by omega)) x'
  have hydvd : 2 ^ q ∣ y * 2 ^ d := by
    have heq : y * 2 ^ d = y' * 2 ^ (b + d) := by
      rw [← hy_eq, Nat.pow_add]; ring
    rw [heq]
    exact dvd_mul_of_dvd_right (Nat.pow_dvd_pow 2 (by omega)) y'
  have hmodx : ∀ Z, x * f Z % 2 ^ q = x * Z % 2 ^ q := by
    intro Z
    rcases xor_two_pow_eq_add_or_sub Z d with ⟨_, hadd⟩ | ⟨_, hsub⟩
    · dsimp only [f]
      rw [hadd, mul_add, Nat.add_mod, Nat.mod_eq_zero_of_dvd hxdvd, add_zero, Nat.mod_mod]
    · dsimp only [f]
      have h1 : x * Z = x * (Z ^^^ 2 ^ d) + x * 2 ^ d := by rw [← mul_add, hsub]
      rw [h1, Nat.add_mod, Nat.mod_eq_zero_of_dvd hxdvd, add_zero, Nat.mod_mod]
  have hmody : ∀ Z, y * f Z % 2 ^ q = y * Z % 2 ^ q := by
    intro Z
    rcases xor_two_pow_eq_add_or_sub Z d with ⟨_, hadd⟩ | ⟨_, hsub⟩
    · dsimp only [f]
      rw [hadd, mul_add, Nat.add_mod, Nat.mod_eq_zero_of_dvd hydvd, add_zero, Nat.mod_mod]
    · dsimp only [f]
      have h1 : y * Z = y * (Z ^^^ 2 ^ d) + y * 2 ^ d := by rw [← mul_add, hsub]
      rw [h1, Nat.add_mod, Nat.mod_eq_zero_of_dvd hydvd, add_zero, Nat.mod_mod]
  -- Relation between `R_{r+1}` and `R_r` via the `(m + r)`-th bit of `(x * y * Z) / 2 ^ q`.
  have hmod2 : ∀ a b : ℕ, 0 < b → a % (b * 2) = a % b + (a / b % 2) * b := by
    intro a b hb
    have h1 : a / b = 2 * (a / b / 2) + a / b % 2 := (Nat.div_add_mod (a / b) 2).symm
    have h2 : a = b * (a / b) + a % b := (Nat.div_add_mod a b).symm
    have h3 : a = (a % b + (a / b % 2) * b) + (b * 2) * (a / b / 2) := by
      conv_lhs => rw [h2, h1]
      ring
    have hlt : a % b + (a / b % 2) * b < b * 2 := by
      have hmb := Nat.mod_lt a hb
      have hm2 : a / b % 2 < 2 := Nat.mod_lt _ (by decide)
      nlinarith
    conv_lhs => rw [h3]
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
  have hbit_decomp : ∀ Z,
      x * y * Z / 2 ^ q % 2 ^ (m + (r + 1)) =
        x * y * Z / 2 ^ q % 2 ^ (m + r) +
          (x * y * Z / 2 ^ (m + q + r) % 2) * 2 ^ (m + r) := by
    intro Z
    have h1 : m + (r + 1) = (m + r) + 1 := by omega
    rw [h1, Nat.pow_succ, hmod2 _ _ (Nat.two_pow_pos _)]
    congr 2
    rw [Nat.div_div_eq_div_mul, ← Nat.pow_add]
    have h2 : q + (m + r) = m + q + r := by omega
    rw [h2]
  -- `kexBadZ` at `r + 1` holds iff it holds at `r` and bit `m + q + r` of `x * y * Z` is `0`.
  have hbad_succ : ∀ Z,
      kexBadZ m q (r + 1) x y Z ↔
        kexBadZ m q r x y Z ∧ x * y * Z / 2 ^ (m + q + r) % 2 = 0 := by
    intro Z
    set eX := y * (x * Z % 2 ^ q) / 2 ^ q
    set eY := x * (y * Z % 2 ^ q) / 2 ^ q
    have heX_lt : eX < 2 ^ m := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos q)]
      have hrem : x * Z % 2 ^ q < 2 ^ q := Nat.mod_lt _ (Nat.two_pow_pos q)
      calc
        y * (x * Z % 2 ^ q) ≤ y * 2 ^ q := Nat.mul_le_mul_left y (Nat.le_of_lt hrem)
        _ < 2 ^ m * 2 ^ q := Nat.mul_lt_mul_of_pos_right hy (Nat.two_pow_pos q)
    have heY_lt : eY < 2 ^ m := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos q)]
      have hrem : y * Z % 2 ^ q < 2 ^ q := Nat.mod_lt _ (Nat.two_pow_pos q)
      calc
        x * (y * Z % 2 ^ q) ≤ x * 2 ^ q := Nat.mul_le_mul_left x (Nat.le_of_lt hrem)
        _ < 2 ^ m * 2 ^ q := Nat.mul_lt_mul_of_pos_right hx (Nat.two_pow_pos q)
    have hmax_lt : max eX eY < 2 ^ (m + r) := by
      have hmle : 2 ^ m ≤ 2 ^ (m + r) := Nat.pow_le_pow_right (by decide) (Nat.le_add_right m r)
      omega
    have hR_lt : x * y * Z / 2 ^ q % 2 ^ (m + r) < 2 ^ (m + r) :=
      Nat.mod_lt _ (Nat.two_pow_pos _)
    have hbit_lt : x * y * Z / 2 ^ (m + q + r) % 2 < 2 := Nat.mod_lt _ (by decide)
    dsimp only [kexBadZ]
    rw [hbit_decomp Z]
    have hcases :
        x * y * Z / 2 ^ (m + q + r) % 2 = 0 ∨ x * y * Z / 2 ^ (m + q + r) % 2 = 1 := by omega
    rcases hcases with h0 | h1
    · simp only [h0, zero_mul, add_zero, and_true]
    · simp only [h1, one_mul, one_ne_zero, and_false, iff_false]
      omega
  -- Effect of `f` on `x * y * Z`: adds/subtracts `(x' * y') * 2 ^ (m + q + r)` with `x' * y'` odd.
  have hxy_shift : x * y * 2 ^ d = (x' * y') * 2 ^ (m + q + r) := by
    have h1 : a + b + d = m + q + r := by omega
    calc
      x * y * 2 ^ d = (2 ^ a * x') * (2 ^ b * y') * 2 ^ d := by rw [hx_eq, hy_eq]
      _ = (x' * y') * (2 ^ a * 2 ^ b * 2 ^ d) := by ring
      _ = (x' * y') * 2 ^ (a + b + d) := by rw [← Nat.pow_add, ← Nat.pow_add]
      _ = (x' * y') * 2 ^ (m + q + r) := by rw [h1]
  have hodd_prod : (x' * y') % 2 = 1 := by
    rw [Nat.mul_mod, hx'_odd, hy'_odd]
  have hf_pres_R : ∀ Z,
      x * y * f Z / 2 ^ q % 2 ^ (m + r) = x * y * Z / 2 ^ q % 2 ^ (m + r) := by
    intro Z
    have h2pow : 2 ^ (m + q + r) = 2 ^ q * 2 ^ (m + r) := by
      rw [← Nat.pow_add]; congr 1; omega
    rcases xor_two_pow_eq_add_or_sub Z d with ⟨_, hadd⟩ | ⟨_, hsub⟩
    · dsimp only [f]
      rw [hadd, mul_add, hxy_shift, h2pow]
      have hdiv2 :
          (x * y * Z + x' * y' * (2 ^ q * 2 ^ (m + r))) / 2 ^ q =
            x * y * Z / 2 ^ q + (x' * y') * 2 ^ (m + r) := by
        have : x' * y' * (2 ^ q * 2 ^ (m + r)) = (x' * y' * 2 ^ (m + r)) * 2 ^ q := by ring
        rw [this, Nat.add_mul_div_right _ _ (Nat.two_pow_pos q)]
      rw [hdiv2, Nat.add_mul_mod_self_right]
    · dsimp only [f]
      have hZ_eq : x * y * Z = x * y * (Z ^^^ 2 ^ d) + (x' * y') * 2 ^ (m + q + r) := by
        rw [← hxy_shift, ← mul_add, hsub]
      rw [hZ_eq, h2pow]
      have hdiv2 :
          (x * y * (Z ^^^ 2 ^ d) + x' * y' * (2 ^ q * 2 ^ (m + r))) / 2 ^ q =
            x * y * (Z ^^^ 2 ^ d) / 2 ^ q + (x' * y') * 2 ^ (m + r) := by
        have : x' * y' * (2 ^ q * 2 ^ (m + r)) = (x' * y' * 2 ^ (m + r)) * 2 ^ q := by ring
        rw [this, Nat.add_mul_div_right _ _ (Nat.two_pow_pos q)]
      rw [hdiv2, Nat.add_mul_mod_self_right]
  have hf_flip_bit : ∀ Z,
      x * y * f Z / 2 ^ (m + q + r) % 2 = 1 - x * y * Z / 2 ^ (m + q + r) % 2 := by
    intro Z
    rcases xor_two_pow_eq_add_or_sub Z d with ⟨_, hadd⟩ | ⟨_, hsub⟩
    · dsimp only [f]
      rw [hadd, mul_add, hxy_shift, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _),
        Nat.add_mod, hodd_prod]
      have : x * y * Z / 2 ^ (m + q + r) % 2 < 2 := Nat.mod_lt _ (by decide)
      omega
    · dsimp only [f]
      have hZ_eq : x * y * Z = x * y * (Z ^^^ 2 ^ d) + (x' * y') * 2 ^ (m + q + r) := by
        rw [← hxy_shift, ← mul_add, hsub]
      rw [hZ_eq, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.add_mod, hodd_prod]
      have : x * y * (Z ^^^ 2 ^ d) / 2 ^ (m + q + r) % 2 < 2 := Nat.mod_lt _ (by decide)
      omega
  have hf_pres_bad : ∀ Z, kexBadZ m q r x y (f Z) ↔ kexBadZ m q r x y Z := by
    intro Z
    dsimp only [kexBadZ]
    rw [hmodx Z, hmody Z, hf_pres_R Z]
  -- Partition `A := S.filter (kexBadZ r)` into `B := S.filter (kexBadZ (r + 1))` and `A \ B`.
  set A := S.filter (kexBadZ m q r x y)
  set B := S.filter (kexBadZ m q (r + 1) x y)
  have hBA : B ⊆ A := by
    intro Z hZ
    simp only [A, B, Finset.mem_filter] at hZ ⊢
    exact ⟨hZ.1, ((hbad_succ Z).1 hZ.2).1⟩
  have hbij : B.card = (A \ B).card := by
    refine Finset.card_bij (fun Z _ => f Z) ?_ ?_ ?_
    · intro Z hZ
      simp only [A, B, Finset.mem_sdiff, Finset.mem_filter] at hZ ⊢
      have hZS : f Z ∈ S := hS Z hZ.1 d hd_le
      have hZ_r : kexBadZ m q r x y Z := ((hbad_succ Z).1 hZ.2).1
      have hZ_bit : x * y * Z / 2 ^ (m + q + r) % 2 = 0 := ((hbad_succ Z).1 hZ.2).2
      refine ⟨⟨hZS, (hf_pres_bad Z).2 hZ_r⟩, ?_⟩
      intro hbad'
      have hbit' := ((hbad_succ (f Z)).1 hbad'.2).2
      rw [hf_flip_bit Z, hZ_bit] at hbit'
      omega
    · intro Z₁ _ Z₂ _ hEq
      have := congrArg f hEq
      simpa [hf_inv] using this
    · intro W hW
      simp only [A, B, Finset.mem_sdiff, Finset.mem_filter] at hW
      refine ⟨f W, ?_, hf_inv W⟩
      simp only [B, Finset.mem_filter]
      refine ⟨hS W hW.1.1 d hd_le, (hbad_succ (f W)).2 ⟨(hf_pres_bad W).2 hW.1.2, ?_⟩⟩
      have hW_bit_ne : x * y * W / 2 ^ (m + q + r) % 2 ≠ 0 := by
        intro h0
        exact hW.2 ⟨hW.1.1, (hbad_succ W).2 ⟨hW.1.2, h0⟩⟩
      have hW_bit_lt : x * y * W / 2 ^ (m + q + r) % 2 < 2 := Nat.mod_lt _ (by decide)
      rw [hf_flip_bit W]
      omega
  have hcard : (A \ B).card + B.card = A.card := Finset.card_sdiff_add_card_eq_card hBA
  omega

/-- Iterated exponential halving: over any XOR-closed set `S` (closed for bits `d < m + q + r`),
the number of disagreeing `Z ∈ S` at guard parameter `r` is `2 ^ (-r)` times the count at
`r = 0`. -/
theorem card_filter_kexBadZ_pow {S : Finset ℕ} {m q r x y : ℕ}
    (hx : x < 2 ^ m) (hy : y < 2 ^ m)
    (hS : ∀ Z ∈ S, ∀ d < m + q + r, Z ^^^ 2 ^ d ∈ S) :
    2 ^ r * (S.filter (kexBadZ m q r x y)).card =
      (S.filter (kexBadZ m q 0 x y)).card := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hSr : ∀ Z ∈ S, ∀ d < m + q + r, Z ^^^ 2 ^ d ∈ S :=
      fun Z hZ d hd => hS Z hZ d (by omega)
    have hSstep : ∀ Z ∈ S, ∀ d ≤ m + q + r, Z ^^^ 2 ^ d ∈ S :=
      fun Z hZ d hd => hS Z hZ d (by omega)
    calc
      2 ^ (r + 1) * (S.filter (kexBadZ m q (r + 1) x y)).card
          = 2 ^ r * (2 * (S.filter (kexBadZ m q (r + 1) x y)).card) := by
            rw [Nat.pow_succ]; ring
      _ = 2 ^ r * (S.filter (kexBadZ m q r x y)).card := by
            rw [card_filter_kexBadZ_succ hx hy hSstep]
      _ = (S.filter (kexBadZ m q 0 x y)).card := ih hSr

/-- Disagreement probability over uniform `Z ∈ S` for fixed secrets `x, y`. -/
@[expose] noncomputable def kexDisagreeProb (S : Finset ℕ) (m q r x y : ℕ) : ℝ≥0 :=
  ((S.filter (kexBadZ m q r x y)).card : ℝ≥0) / (S.card : ℝ≥0)

/-- Exact exponential decay of `kexDisagreeProb` in `r` (§2, `main.tex:65-67`; Appendix A,
`main.tex:373-374`). -/
theorem kexDisagreeProb_eq_half_pow_mul_zero {S : Finset ℕ} {m q r x y : ℕ}
    (hx : x < 2 ^ m) (hy : y < 2 ^ m)
    (hS : ∀ Z ∈ S, ∀ d < m + q + r, Z ^^^ 2 ^ d ∈ S) :
    kexDisagreeProb S m q r x y =
      ((2 : ℝ≥0) ^ r)⁻¹ * kexDisagreeProb S m q 0 x y := by
  unfold kexDisagreeProb
  have hcnt := card_filter_kexBadZ_pow hx hy hS
  have hcast :
      ((2 : ℝ≥0) ^ r) * ((S.filter (kexBadZ m q r x y)).card : ℝ≥0) =
        ((S.filter (kexBadZ m q 0 x y)).card : ℝ≥0) := by
    exact_mod_cast hcnt
  have h2ne : ((2 : ℝ≥0) ^ r) ≠ 0 := by positivity
  rw [← hcast, mul_div_assoc, ← mul_assoc, inv_mul_cancel₀ h2ne, one_mul]

/-- Universal upper bound `kexDisagreeProb S m q r x y ≤ 1 / 2 ^ r`. -/
theorem kexDisagreeProb_le_one_div_two_pow {S : Finset ℕ} {m q r x y : ℕ}
    (hx : x < 2 ^ m) (hy : y < 2 ^ m)
    (hS : ∀ Z ∈ S, ∀ d < m + q + r, Z ^^^ 2 ^ d ∈ S) :
    kexDisagreeProb S m q r x y ≤ (1 : ℝ≥0) / 2 ^ r := by
  rw [kexDisagreeProb_eq_half_pow_mul_zero hx hy hS, one_div]
  have hle1 : kexDisagreeProb S m q 0 x y ≤ 1 := by
    unfold kexDisagreeProb
    by_cases hS0 : S.card = 0
    · simp [hS0]
    · rw [div_le_one (by exact_mod_cast Nat.pos_of_ne_zero hS0)]
      exact_mod_cast Finset.card_filter_le S _
  calc
    ((2 : ℝ≥0) ^ r)⁻¹ * kexDisagreeProb S m q 0 x y ≤ ((2 : ℝ≥0) ^ r)⁻¹ * 1 :=
      mul_le_mul_of_nonneg_left hle1 (by positivity)
    _ = ((2 : ℝ≥0) ^ r)⁻¹ := mul_one _

/-- Negligibility of the key-exchange disagreement probability as a function of the guard
parameter `r` (§2, `main.tex:67`): for any family of valid XOR-closed domains `S r` and `m`-bit
secrets `x r, y r < 2 ^ (m r)`, the failure probability `r ↦ kexDisagreeProb (S r) ...` is
`Cslib.Crypto.Negligible`. -/
theorem kexDisagreeProb_negligible (S : ℕ → Finset ℕ) (m q x y : ℕ → ℕ)
    (hx : ∀ r, x r < 2 ^ m r) (hy : ∀ r, y r < 2 ^ m r)
    (hS : ∀ r, ∀ Z ∈ S r, ∀ d < m r + q r + r, Z ^^^ 2 ^ d ∈ S r) :
    Negligible (fun r => kexDisagreeProb (S r) (m r) (q r) r (x r) (y r)) :=
  negligible_of_le negligible_one_div_two_pow fun r =>
    kexDisagreeProb_le_one_div_two_pow (hx r) (hy r) (hS r)

/-- Joint disagreement probability averaged uniformly over `(X, Y, Z) ∈ Xs × Ys × Zs`. -/
@[expose] noncomputable def kexAvgDisagreeProb (Xs Ys Zs : Finset ℕ) (m q r : ℕ) : ℝ≥0 :=
  ((∑ x ∈ Xs, ∑ y ∈ Ys, (Zs.filter (kexBadZ m q r x y)).card : ℕ) : ℝ≥0) /
    ((Xs.card * Ys.card * Zs.card : ℕ) : ℝ≥0)

/-- Exact exponential halving of the joint disagreement probability averaged over all `(X, Y, Z)`
(both over `Finset.range (2 ^ m)` and over exact `m`-bit `Finset.Ico (2 ^ (m - 1)) (2 ^ m)`). -/
theorem kexAvgDisagreeProb_eq_half_pow_mul_zero {Xs Ys Zs : Finset ℕ} {m q r : ℕ}
    (hXs : ∀ x ∈ Xs, x < 2 ^ m) (hYs : ∀ y ∈ Ys, y < 2 ^ m)
    (hZs : ∀ Z ∈ Zs, ∀ d < m + q + r, Z ^^^ 2 ^ d ∈ Zs) :
    kexAvgDisagreeProb Xs Ys Zs m q r =
      ((2 : ℝ≥0) ^ r)⁻¹ * kexAvgDisagreeProb Xs Ys Zs m q 0 := by
  unfold kexAvgDisagreeProb
  have hsum :
      2 ^ r * (∑ x ∈ Xs, ∑ y ∈ Ys, (Zs.filter (kexBadZ m q r x y)).card) =
        ∑ x ∈ Xs, ∑ y ∈ Ys, (Zs.filter (kexBadZ m q 0 x y)).card := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y hy => ?_
    exact card_filter_kexBadZ_pow (hXs x hx) (hYs y hy) hZs
  have hcast :
      ((2 : ℝ≥0) ^ r) *
          ((∑ x ∈ Xs, ∑ y ∈ Ys, (Zs.filter (kexBadZ m q r x y)).card : ℕ) : ℝ≥0) =
        ((∑ x ∈ Xs, ∑ y ∈ Ys, (Zs.filter (kexBadZ m q 0 x y)).card : ℕ) : ℝ≥0) := by
    exact_mod_cast hsum
  have h2ne : ((2 : ℝ≥0) ^ r) ≠ 0 := by positivity
  rw [← hcast, mul_div_assoc, ← mul_assoc, inv_mul_cancel₀ h2ne, one_mul]

/-- Universal upper bound `kexAvgDisagreeProb Xs Ys Zs m q r ≤ 1 / 2 ^ r`. -/
theorem kexAvgDisagreeProb_le_one_div_two_pow {Xs Ys Zs : Finset ℕ} {m q r : ℕ}
    (hXs : ∀ x ∈ Xs, x < 2 ^ m) (hYs : ∀ y ∈ Ys, y < 2 ^ m)
    (hZs : ∀ Z ∈ Zs, ∀ d < m + q + r, Z ^^^ 2 ^ d ∈ Zs) :
    kexAvgDisagreeProb Xs Ys Zs m q r ≤ (1 : ℝ≥0) / 2 ^ r := by
  rw [kexAvgDisagreeProb_eq_half_pow_mul_zero hXs hYs hZs, one_div]
  have hle1 : kexAvgDisagreeProb Xs Ys Zs m q 0 ≤ 1 := by
    unfold kexAvgDisagreeProb
    by_cases hden : Xs.card * Ys.card * Zs.card = 0
    · simp [hden]
    · rw [div_le_one (by exact_mod_cast Nat.pos_of_ne_zero hden)]
      have hbound :
          ∑ x ∈ Xs, ∑ y ∈ Ys, (Zs.filter (kexBadZ m q 0 x y)).card ≤
            Xs.card * Ys.card * Zs.card := by
        calc
          ∑ x ∈ Xs, ∑ y ∈ Ys, (Zs.filter (kexBadZ m q 0 x y)).card
              ≤ ∑ _x ∈ Xs, ∑ _y ∈ Ys, Zs.card :=
                Finset.sum_le_sum fun x _ =>
                  Finset.sum_le_sum fun y _ => Finset.card_filter_le Zs _
          _ = Xs.card * Ys.card * Zs.card := by
                simp [Finset.sum_const, smul_eq_mul, mul_assoc]
      exact_mod_cast hbound
  calc
    ((2 : ℝ≥0) ^ r)⁻¹ * kexAvgDisagreeProb Xs Ys Zs m q 0 ≤ ((2 : ℝ≥0) ^ r)⁻¹ * 1 :=
      mul_le_mul_of_nonneg_left hle1 (by positivity)
    _ = ((2 : ℝ≥0) ^ r)⁻¹ := mul_one _

/-- Negligibility of the average key-exchange failure probability over exact `l`-bit `Z` and exact
`m`-bit `(X, Y)` as `r → ∞` (§2, `main.tex:67`). -/
theorem kexAvgDisagreeProb_exactBits_negligible (l m q : ℕ → ℕ)
    (hl : ∀ r, m r + q r + r + 1 < l r) :
    Negligible (fun r =>
      kexAvgDisagreeProb (Finset.Ico (2 ^ (m r - 1)) (2 ^ m r))
        (Finset.Ico (2 ^ (m r - 1)) (2 ^ m r))
        (Finset.Ico (2 ^ (l r - 1)) (2 ^ l r)) (m r) (q r) r) := by
  refine negligible_of_le negligible_one_div_two_pow fun r =>
    kexAvgDisagreeProb_le_one_div_two_pow
      (fun x hx => (Finset.mem_Ico.1 hx).2)
      (fun y hy => (Finset.mem_Ico.1 hy).2) ?_
  intro Z hZ d hd
  rcases Finset.mem_Ico.1 hZ with ⟨hlo, hhi⟩
  have hxr := mem_ico_exact_bits_xor hlo hhi (d := d) (by have := hl r; omega)
  exact Finset.mem_Ico.2 hxr

/-- Exact finite-domain witness showing that the empirical constant `0.3` in §2 (`main.tex:65`,
`Pr[W_a = W_b] = 1 - 0.3 * 2 ^ (-r)`) is an experimental approximation rather than a universal
exact constant: for exact-bit parameters `l = 7, m = 2, p = 6, q = 3, r = 0`, the exact
disagreement count is `24` out of `256` triples (`24 / 256 = 3 / 32 ≠ 3 / 10`), and incrementing
to `l = 8, p = 7, r = 1` halves the probability to `24 / 512 = 3 / 64`. -/
theorem kexAvgDisagreeCount_exact_small_benchmark :
    (∑ x ∈ Finset.Ico 2 4, ∑ y ∈ Finset.Ico 2 4,
      ((Finset.Ico 64 128).filter (kexBadZ 2 3 0 x y)).card) = 24 ∧
    (∑ x ∈ Finset.Ico 2 4, ∑ y ∈ Finset.Ico 2 4,
      ((Finset.Ico 128 256).filter (kexBadZ 2 3 1 x y)).card) = 24 ∧
    (24 : ℚ) / 256 ≠ 3 / 10 := by
  refine ⟨by decide, by decide, ?_⟩
  intro h
  have hmul : (24 : ℚ) * 10 = 3 * 256 := by
    have := (div_eq_div_iff (by decide : (256 : ℚ) ≠ 0) (by decide : (10 : ℚ) ≠ 0)).1 h
    exact this
  norm_num at hmul

/-! ### Canonical `Cslib.Crypto.KeyExchange` Protocol Bridge -/

/-- Honest randomized execution of Bouftass's Section 2 key exchange on fixed parameters `P`,
sampling `X` and `Y` independently and uniformly from `Fin (2 ^ P.m)`. -/
@[expose] noncomputable def kexExecution (P : KexParams) :
    PMF (KeyExchange.Outcome (ℕ × ℕ) (fun _ => ℕ)) :=
  (PMF.uniformOfFintype (Fin (2 ^ P.m))).bind fun x =>
    (PMF.uniformOfFintype (Fin (2 ^ P.m))).map fun y =>
      { transcript := (kexShare P x.val, kexShare P y.val)
        aliceKey := kexAliceKey P x.val y.val
        bobKey := kexBobKey P x.val y.val }

/-- Packaging a family of Bouftass `KexParams` as a canonical `Cslib.Crypto.KeyExchange` protocol
(`CslibFrontier.Crypto.Computational.KeyExchange`). -/
@[expose] noncomputable def kexProtocol (family : ℕ → KexParams) :
    KeyExchange (ℕ × ℕ) (fun _ => ℕ) where
  execute n := kexExecution (family n)

/-- Every outcome in the support of `kexExecution P` arises from some `m`-bit pair `(x, y)` and
satisfies the modular off-by-one relation in `ZMod (2 ^ P.keyBits)`. -/
theorem mem_support_kexExecution {P : KexParams}
    {outcome : KeyExchange.Outcome (ℕ × ℕ) (fun _ => ℕ)}
    (h : outcome ∈ (kexExecution P).support) :
    ∃ x y : Fin (2 ^ P.m),
      outcome =
        { transcript := (kexShare P x.val, kexShare P y.val)
          aliceKey := kexAliceKey P x.val y.val
          bobKey := kexBobKey P x.val y.val } ∧
      (((outcome.bobKey : ℕ) : ZMod (2 ^ P.keyBits)) = (outcome.aliceKey : ZMod (2 ^ P.keyBits)) ∨
        ((outcome.bobKey : ℕ) : ZMod (2 ^ P.keyBits)) =
          (outcome.aliceKey : ZMod (2 ^ P.keyBits)) + 1 ∨
        ((outcome.aliceKey : ℕ) : ZMod (2 ^ P.keyBits)) =
          (outcome.bobKey : ZMod (2 ^ P.keyBits)) + 1) := by
  simp only [kexExecution, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at h
  rcases h with ⟨x, _, y, _, rfl⟩
  exact ⟨x, y, rfl, kex_zmod_diff_le_one P x.isLt y.isLt⟩

/-! ### Section 3: Public-Key Encryption Correctness -/

/-- Generic Section 3 PKE round-trip correctness (`main.tex:80-104`): for any symmetric cipher
`(symEnc, symDec)` satisfying `symDec w (symEnc w msg) = msg`, decryption recovers `msg` whenever
Bob and Alice agree on the derived key `W`. -/
theorem pkeDecryptWith_pkeEncryptWith_eq_of_agree {α β : Type*}
    {symEnc : ℕ → α → β} {symDec : ℕ → β → α}
    (hsym : ∀ w msg, symDec w (symEnc w msg) = msg)
    (P : KexParams) (x y : ℕ) (msg : α)
    (hagree : kexBobKey P x y = kexAliceKey P x y) :
    pkeDecryptWith symDec P x (pkeEncryptWith symEnc (pkeKeyGen P x) y msg) = msg := by
  rw [pkeDecryptWith_pkeEncryptWith_eq, hagree]
  exact hsym _ msg

/-- Deterministic Section 3 PKE correctness under the non-zero guard-bits condition. -/
theorem pkeDecryptWith_pkeEncryptWith_eq_of_guard {α β : Type*}
    {symEnc : ℕ → α → β} {symDec : ℕ → β → α}
    (hsym : ∀ w msg, symDec w (symEnc w msg) = msg)
    (P : KexParams) {x y : ℕ} (hx : x < 2 ^ P.m) (hy : y < 2 ^ P.m) (msg : α)
    (hguard : (kexJoint P x y % 2 ^ (P.m + P.r)) / 2 ^ P.m ≠ 0) :
    pkeDecryptWith symDec P x (pkeEncryptWith symEnc (pkeKeyGen P x) y msg) = msg :=
  pkeDecryptWith_pkeEncryptWith_eq_of_agree hsym P x y msg
    (kex_agree_of_nonzero_guard_bits P hx hy hguard).1

/-- Exact round-trip characterization for the concrete XOR PKE scheme: decryption recovers `msg`
iff Bob and Alice derive the exact same key `W_a = W_b`. -/
theorem pkeDecryptXor_pkeEncryptXor_eq_iff (P : KexParams) (x y msg : ℕ) :
    pkeDecryptXor P x (pkeEncryptXor (pkeKeyGen P x) y msg) = msg ↔
      kexBobKey P x y = kexAliceKey P x y := by
  rw [pkeDecryptXor_pkeEncryptXor_eq]
  constructor
  · intro h
    have h1 : msg ^^^ ((msg ^^^ kexAliceKey P x y) ^^^ kexBobKey P x y) = msg ^^^ msg := by
      rw [h]
    have h2 : kexAliceKey P x y ^^^ kexBobKey P x y = 0 := by
      rw [← Nat.xor_assoc, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at h1
      exact h1
    apply Nat.eq_of_testBit_eq
    intro k
    have hk := congrArg (fun n => n.testBit k) h2
    simp only [Nat.testBit_xor, Nat.zero_testBit] at hk
    cases hA : (kexAliceKey P x y).testBit k <;> cases hB : (kexBobKey P x y).testBit k <;>
      simp_all
  · intro h
    rw [h, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

/-- Negligibility of the XOR PKE decryption failure probability as a function of the guard
parameter `r` (§3, `main.tex:80-104`). -/
theorem pkeXorFailureProb_negligible (l m q : ℕ → ℕ) (hl : ∀ r, m r + q r + r + 1 < l r) :
    Negligible (fun r =>
      kexAvgDisagreeProb (Finset.Ico (2 ^ (m r - 1)) (2 ^ m r))
        (Finset.Ico (2 ^ (m r - 1)) (2 ^ m r))
        (Finset.Ico (2 ^ (l r - 1)) (2 ^ l r)) (m r) (q r) r) :=
  kexAvgDisagreeProb_exactBits_negligible l m q hl

end Papers.arxiv_1508_07756
