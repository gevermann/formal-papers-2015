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
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_1508_07756.Defs
import CslibFrontier.Crypto.Negligible.Dyadic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_1508_07756.KeyExchange

/-!
# Digital Signature Algorithm Analysis (§4, Appendix B)

Exact algebraic verification characterization, carry-guard completeness, bit-flip halving and
negligibility over ephemeral nonces `Y`, universal existential forgery (without knowledge of the
private key `X`), and Appendix B parameter-check analysis for Section 4 and Appendix B of Samir
Bouftass, *On a new fast public key cryptosystem* (`arXiv:1508.07756`,
`main.tex:109-143,432-538`).

## Main definitions

- `Papers.arxiv_1508_07756.sigBadY`: exact verification-disagreement event on `(l, q, r, Z, x,
  h, y)`.
- `Papers.arxiv_1508_07756.sigDisagreeProb`: finite-sample verification failure probability over
  the ephemeral nonce `Y`.

## Main results

- `Papers.arxiv_1508_07756.sig_verify_iff`, `sig_verify_of_nonzero_guard_bits`: exact and
  guard-bit sufficient completeness conditions for §4 verification (`main.tex:114-140`).
- `Papers.arxiv_1508_07756.card_filter_sigBadY_succ`, `sigDisagreeProb_negligible`: exact
  halving of verification failure probability per increment of `r ≥ 1` and `Cslib.Crypto.Negligible`
  decay.
- `Papers.arxiv_1508_07756.sig_universal_forgery_zero`, `sig_universal_forgery_family`:
  unconditional universal existential forgery passing `sigVerify` for every public key and digest
  without knowing `X` (disproving authenticity claim at `main.tex:140`).
- `Papers.arxiv_1508_07756.sig_appendix_b_degenerate_witness`: concrete witness showing Appendix
  B's `m + q + r < p` guard (`main.tex:460`) allows `p - q ≤ l + r`, making `W_a = 0 = W_b`
  identically.
-/

public section

namespace Papers.arxiv_1508_07756

open Cslib.Crypto
open scoped NNReal

/-! ### Exact Verification Algebra (§4.1–§4.2) -/

/-- Upper bound on the first verification carry error: for `h < 2 ^ P.l`,
`sigErrorA P x y h < 2 ^ (P.l + 1)`. Note that this bound is `2 ^ (l + 1)` rather than `2 ^ l`
because `R_X + R_Y` can reach `2 * 2 ^ q - 2`. -/
theorem sigErrorA_lt (P : SigParams) (x y : ℕ) {h : ℕ} (hh : h < 2 ^ P.l) :
    sigErrorA P x y h < 2 ^ (P.l + 1) := by
  rw [sigErrorA_eq_div, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos P.q)]
  have hrx : x * P.Z % 2 ^ P.q < 2 ^ P.q := Nat.mod_lt _ (Nat.two_pow_pos P.q)
  have hry : y * P.Z % 2 ^ P.q < 2 ^ P.q := Nat.mod_lt _ (Nat.two_pow_pos P.q)
  have hpow : 2 ^ (P.l + 1) * 2 ^ P.q = 2 ^ P.l * (2 * 2 ^ P.q) := by
    rw [Nat.pow_succ]; ring
  rw [hpow]
  calc
    h * (x * P.Z % 2 ^ P.q + y * P.Z % 2 ^ P.q) ≤ h * (2 * 2 ^ P.q) :=
      Nat.mul_le_mul_left h (by omega)
    _ < 2 ^ P.l * (2 * 2 ^ P.q) :=
      Nat.mul_lt_mul_of_pos_right hh (by positivity)

/-- Upper bound on the second verification carry error: `sigErrorB P x y h < 2 ^ P.l`. -/
theorem sigErrorB_lt (P : SigParams) (x y h : ℕ) :
    sigErrorB P x y h < 2 ^ P.l := by
  rw [sigErrorB_eq_div, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos P.q)]
  have hrh : h * (x + y) % 2 ^ P.q < 2 ^ P.q := Nat.mod_lt _ (Nat.two_pow_pos P.q)
  calc
    P.Z * (h * (x + y) % 2 ^ P.q) ≤ P.Z * 2 ^ P.q :=
      Nat.mul_le_mul_left P.Z (Nat.le_of_lt hrh)
    _ < 2 ^ P.l * 2 ^ P.q := Nat.mul_lt_mul_of_pos_right P.hZ (Nat.two_pow_pos P.q)

/-- Verification congruence for `W_a`:
`(h * (S1 + U) + sigErrorA P x y h) % 2 ^ (p - q) = sigJoint P x y h`. -/
theorem sig_congruence_wa (P : SigParams) (x y h : ℕ) :
    (h * (modDiv P.Z P.p P.q y + sigPublicKey P x) + sigErrorA P x y h) % 2 ^ (P.p - P.q) =
      sigJoint P x y h := by
  have hq : P.q ≤ P.p := P.q_le_p
  have hrecX := sigPublicKey_mul_two_pow_add_mod P x
  have hrecY : modDiv P.Z P.p P.q y * 2 ^ P.q + y * P.Z % 2 ^ P.q = y * P.Z % 2 ^ P.p := by
    have h1 := modDiv_mul_two_pow_add_mod P.Z hq y
    simpa [mul_comm] using h1
  have hmul :
      h * (modDiv P.Z P.p P.q y + sigPublicKey P x) * 2 ^ P.q +
          h * (x * P.Z % 2 ^ P.q + y * P.Z % 2 ^ P.q) =
        h * (y * P.Z % 2 ^ P.p + x * P.Z % 2 ^ P.p) := by
    calc
      h * (modDiv P.Z P.p P.q y + sigPublicKey P x) * 2 ^ P.q +
          h * (x * P.Z % 2 ^ P.q + y * P.Z % 2 ^ P.q)
          = h * ((modDiv P.Z P.p P.q y * 2 ^ P.q + y * P.Z % 2 ^ P.q) +
              (sigPublicKey P x * 2 ^ P.q + x * P.Z % 2 ^ P.q)) := by ring
      _ = h * (y * P.Z % 2 ^ P.p + x * P.Z % 2 ^ P.p) := by rw [hrecY, hrecX]
  have hdiv :
      (h * (y * P.Z % 2 ^ P.p + x * P.Z % 2 ^ P.p)) / 2 ^ P.q =
        h * (modDiv P.Z P.p P.q y + sigPublicKey P x) + sigErrorA P x y h := by
    rw [← hmul, Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos P.q), Nat.add_comm,
      ← sigErrorA_eq_div]
  have hmodp :
      h * (y * P.Z % 2 ^ P.p + x * P.Z % 2 ^ P.p) % 2 ^ P.p =
        h * (x + y) * P.Z % 2 ^ P.p := by
    rw [Nat.mul_mod, Nat.add_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod, ← Nat.mul_mod]
    ring_nf
  have hmd := modDiv_eq_div_mod 1 hq (h * (y * P.Z % 2 ^ P.p + x * P.Z % 2 ^ P.p))
  rw [one_mul, modDiv_eq_mod_div, one_mul] at hmd
  rw [← hdiv, ← hmd, hmodp, ← sigJoint_eq_mod_div]

/-- Verification congruence for `W_b`:
`(Z * S2 + sigErrorB P x y h) % 2 ^ (p - q) = sigJoint P x y h`. -/
theorem sig_congruence_wb (P : SigParams) (x y h : ℕ) :
    (P.Z * modDiv h P.p P.q (x + y) + sigErrorB P x y h) % 2 ^ (P.p - P.q) =
      sigJoint P x y h := by
  have hq : P.q ≤ P.p := P.q_le_p
  have hrecH :
      modDiv h P.p P.q (x + y) * 2 ^ P.q + h * (x + y) % 2 ^ P.q = h * (x + y) % 2 ^ P.p :=
    modDiv_mul_two_pow_add_mod h hq (x + y)
  have hmul :
      P.Z * modDiv h P.p P.q (x + y) * 2 ^ P.q + P.Z * (h * (x + y) % 2 ^ P.q) =
        P.Z * (h * (x + y) % 2 ^ P.p) := by
    calc
      P.Z * modDiv h P.p P.q (x + y) * 2 ^ P.q + P.Z * (h * (x + y) % 2 ^ P.q)
          = P.Z * (modDiv h P.p P.q (x + y) * 2 ^ P.q + h * (x + y) % 2 ^ P.q) := by ring
      _ = P.Z * (h * (x + y) % 2 ^ P.p) := by rw [hrecH]
  have hdiv :
      (P.Z * (h * (x + y) % 2 ^ P.p)) / 2 ^ P.q =
        P.Z * modDiv h P.p P.q (x + y) + sigErrorB P x y h := by
    rw [← hmul, Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos P.q), Nat.add_comm,
      ← sigErrorB_eq_div]
  have hmodp : P.Z * (h * (x + y) % 2 ^ P.p) % 2 ^ P.p = h * (x + y) * P.Z % 2 ^ P.p := by
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    ring_nf
  have hmd := modDiv_eq_div_mod 1 hq (P.Z * (h * (x + y) % 2 ^ P.p))
  rw [one_mul, modDiv_eq_mod_div, one_mul] at hmd
  rw [← hdiv, ← hmd, hmodp, ← sigJoint_eq_mod_div]

/-- Shared modular setup facts for §4 signature verification (`r ≥ 1`). -/
private theorem sig_mod_setup (P : SigParams) (x y : ℕ) {h : ℕ}
    (hh : h < 2 ^ P.l) (hr : 1 ≤ P.r) :
    0 < 2 ^ (P.l + P.r) ∧
      2 ^ (P.l + P.r) ∣ 2 ^ (P.p - P.q) ∧
      2 ≤ 2 ^ (P.p - P.q) / 2 ^ (P.l + P.r) ∧
      sigErrorA P x y h < 2 ^ (P.l + P.r) ∧
      sigErrorB P x y h < 2 ^ (P.l + P.r) ∧
      sigJoint P x y h % 2 ^ (P.p - P.q) = sigJoint P x y h ∧
      (h * (modDiv P.Z P.p P.q y + sigPublicKey P x) + sigErrorA P x y h) % 2 ^ (P.p - P.q) =
        sigJoint P x y h % 2 ^ (P.p - P.q) ∧
      (P.Z * modDiv h P.p P.q (x + y) + sigErrorB P x y h) % 2 ^ (P.p - P.q) =
        sigJoint P x y h % 2 ^ (P.p - P.q) := by
  have hSmod : sigJoint P x y h % 2 ^ (P.p - P.q) = sigJoint P x y h :=
    Nat.mod_eq_of_lt (sigJoint_lt P x y h)
  refine ⟨Nat.two_pow_pos _, Nat.pow_dvd_pow 2 P.l_add_r_le_p_sub_q, ?_,
    lt_of_lt_of_le (sigErrorA_lt P x y hh) (Nat.pow_le_pow_right (by decide) (by omega)),
    lt_of_lt_of_le (sigErrorB_lt P x y h) (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _)),
    hSmod, ?_, ?_⟩
  · rw [P.two_pow_div_verifyBits]; exact P.two_le_two_pow_verifyBits
  · rw [hSmod]; exact sig_congruence_wa P x y h
  · rw [hSmod]; exact sig_congruence_wb P x y h

/-- Exact characterization of honest signature verification (§4, `main.tex:114-140`) for `r ≥ 1`
and `l`-bit digest `h < 2 ^ P.l`. -/
theorem sig_verify_iff (P : SigParams) (x y : ℕ) {h : ℕ} (hh : h < 2 ^ P.l) (hr : 1 ≤ P.r) :
    sigVerify P (sigPublicKey P x) h (sigSign P x y h) = true ↔
      (sigErrorA P x y h ≤ sigJoint P x y h % 2 ^ (P.l + P.r) ↔
        sigErrorB P x y h ≤ sigJoint P x y h % 2 ^ (P.l + P.r)) := by
  obtain ⟨hD, hDM, h2, heA, heB, hSmod, hA, hB⟩ := sig_mod_setup P x y hh hr
  have hagree := mod_div_agree_iff hD hDM h2 heA heB hA hB
  rw [hSmod] at hagree
  rw [sigVerify_eq_true_iff, sigSign_fst, sigSign_snd, sigVerifyWa_eq_mod_div,
    sigVerifyWb_eq_mod_div]
  exact hagree

/-- Deterministic completeness of §4 digital signature verification under non-zero guard bits:
whenever `r ≥ 2`, `h < 2 ^ P.l`, and `(sigJoint P x y h % 2 ^ (P.l + P.r)) / 2 ^ (P.l + 1) ≠ 0`,
honest signing always verifies (`sigVerify = true`). -/
theorem sig_verify_of_nonzero_guard_bits (P : SigParams) (x y : ℕ) {h : ℕ}
    (hh : h < 2 ^ P.l) (hr : 2 ≤ P.r)
    (hguard : (sigJoint P x y h % 2 ^ (P.l + P.r)) / 2 ^ (P.l + 1) ≠ 0) :
    sigVerify P (sigPublicKey P x) h (sigSign P x y h) = true := by
  have hge : 2 ^ (P.l + 1) ≤ sigJoint P x y h % 2 ^ (P.l + P.r) := by
    by_contra hlt
    exact hguard (Nat.div_eq_of_lt (Nat.lt_of_not_ge hlt))
  have heA : sigErrorA P x y h ≤ sigJoint P x y h % 2 ^ (P.l + P.r) :=
    le_trans (Nat.le_of_lt (sigErrorA_lt P x y hh)) hge
  have heB : sigErrorB P x y h ≤ sigJoint P x y h % 2 ^ (P.l + P.r) := by
    have h1 : 2 ^ P.l ≤ 2 ^ (P.l + 1) := Nat.pow_le_pow_right (by decide) (Nat.le_succ P.l)
    exact le_trans (Nat.le_of_lt (lt_of_lt_of_le (sigErrorB_lt P x y h) h1)) hge
  exact (sig_verify_iff P x y hh (by omega)).2 ⟨fun _ => heB, fun _ => heA⟩

example :
    let P := sampleSigParams
    let x := 32868
    let y := 32969
    let h := 11
    P.r = 2 ∧ h < 2 ^ P.l ∧ 2 ≤ P.r ∧
      (sigJoint P x y h % 2 ^ (P.l + P.r)) / 2 ^ (P.l + 1) ≠ 0 ∧
      sigVerify P (sigPublicKey P x) h (sigSign P x y h) = true := by
  decide

/-- Modular off-by-one property for §4 signature verification (`r ≥ 1`): `W_a` and `W_b` differ by
at most `± 1` in `ZMod (2 ^ P.verifyBits)`. -/
theorem sig_zmod_diff_le_one (P : SigParams) (x y : ℕ) {h : ℕ}
    (hh : h < 2 ^ P.l) (hr : 1 ≤ P.r) :
    ((sigVerifyWa P (sigPublicKey P x) (sigSign P x y h).1 h : ℕ) : ZMod (2 ^ P.verifyBits)) =
        (sigVerifyWb P (sigSign P x y h).2 : ZMod (2 ^ P.verifyBits)) ∨
      ((sigVerifyWa P (sigPublicKey P x) (sigSign P x y h).1 h : ℕ) : ZMod (2 ^ P.verifyBits)) =
        (sigVerifyWb P (sigSign P x y h).2 : ZMod (2 ^ P.verifyBits)) + 1 ∨
      ((sigVerifyWb P (sigSign P x y h).2 : ℕ) : ZMod (2 ^ P.verifyBits)) =
        (sigVerifyWa P (sigPublicKey P x) (sigSign P x y h).1 h : ZMod (2 ^ P.verifyBits)) + 1 := by
  obtain ⟨hD, hDM, h2, heA, heB, _, hA, hB⟩ := sig_mod_setup P x y hh hr
  have hd := mod_div_zmod_diff hD hDM h2 heA heB hA hB
  rw [P.two_pow_div_verifyBits] at hd
  rw [sigSign_fst, sigSign_snd, sigVerifyWa_eq_mod_div, sigVerifyWb_eq_mod_div]
  exact hd

/-! ### Exact Ephemeral-Nonce Halving Law & Negligibility for Digital Signatures -/

/-- Exact verification-failure event `sigBadY l q r Z x h y` on ephemeral nonce `y`. -/
@[expose] def sigBadY (l q r Z x h y : ℕ) : Prop :=
  let e1 := h * (x * Z % 2 ^ q + y * Z % 2 ^ q) / 2 ^ q
  let e2 := Z * (h * (x + y) % 2 ^ q) / 2 ^ q
  let R := h * (x + y) * Z / 2 ^ q % 2 ^ (l + r)
  min e1 e2 ≤ R ∧ R < max e1 e2

instance instDecidableSigBadY (l q r Z x h y : ℕ) : Decidable (sigBadY l q r Z x h y) := by
  unfold sigBadY
  infer_instance

/-- On any `SigParams` with `1 ≤ P.r` and `h < 2 ^ P.l`, honest verification fails iff
`sigBadY P.l P.q P.r P.Z x h y` holds. -/
theorem sig_verify_false_iff_sigBadY (P : SigParams) (x y : ℕ) {h : ℕ}
    (hh : h < 2 ^ P.l) (hr : 1 ≤ P.r) :
    sigVerify P (sigPublicKey P x) h (sigSign P x y h) = false ↔
      sigBadY P.l P.q P.r P.Z x h y := by
  rw [Bool.eq_false_iff, ne_eq, sig_verify_iff P x y hh hr, sigJoint_mod_l_add_r,
    sigErrorA_eq_div, sigErrorB_eq_div]
  dsimp only [sigBadY]
  omega

/-- Exact bit-flip halving theorem for §4 digital signature verification: for `1 ≤ r`, `h < 2 ^ l`,
`Z < 2 ^ l`, and any finite nonce set `S` closed under flipping bit `d ≤ l + q + r`, incrementing
`r` to `r + 1` divides the number of failing ephemeral nonces `y ∈ S` by **exactly 2**. -/
theorem card_filter_sigBadY_succ {S : Finset ℕ} {l q r Z x h : ℕ}
    (hh : h < 2 ^ l) (hZ : Z < 2 ^ l) (hr : 1 ≤ r)
    (hS : ∀ y ∈ S, ∀ d ≤ l + q + r, y ^^^ 2 ^ d ∈ S) :
    2 * (S.filter (sigBadY l q (r + 1) Z x h)).card =
      (S.filter (sigBadY l q r Z x h)).card := by
  by_cases hhZ0 : h = 0 ∨ Z = 0
  · have hempty : ∀ r', S.filter (sigBadY l q r' Z x h) = ∅ := by
      intro r'
      rw [Finset.filter_eq_empty_iff]
      intro y _
      rcases hhZ0 with rfl | rfl <;> simp [sigBadY]
    rw [hempty (r + 1), hempty r]
    simp
  push Not at hhZ0
  rcases hhZ0 with ⟨hh0, hZ0⟩
  set a := h.factorization 2
  set b := Z.factorization 2
  set h' := h / 2 ^ a
  set Z' := Z / 2 ^ b
  have hh_eq : 2 ^ a * h' = h := Nat.mul_div_cancel' (Nat.ordProj_dvd h 2)
  have hZ_eq : 2 ^ b * Z' = Z := Nat.mul_div_cancel' (Nat.ordProj_dvd Z 2)
  have hh'_odd : h' % 2 = 1 := by
    have hndvd : ¬ 2 ∣ h' := Nat.not_dvd_ordCompl Nat.prime_two hh0
    omega
  have hZ'_odd : Z' % 2 = 1 := by
    have hndvd : ¬ 2 ∣ Z' := Nat.not_dvd_ordCompl Nat.prime_two hZ0
    omega
  have ha_lt : a < l := by
    have h1 : 2 ^ a ≤ h := Nat.le_of_dvd (Nat.pos_of_ne_zero hh0) (Nat.ordProj_dvd h 2)
    exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).1 (lt_of_le_of_lt h1 hh)
  have hb_lt : b < l := by
    have h1 : 2 ^ b ≤ Z := Nat.le_of_dvd (Nat.pos_of_ne_zero hZ0) (Nat.ordProj_dvd Z 2)
    exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).1 (lt_of_le_of_lt h1 hZ)
  by_cases hab : l + q + r < a + b
  · have hqa : q ≤ a := by omega
    have hqb : q ≤ b := by omega
    have hqh : 2 ^ q ∣ h := dvd_trans (Nat.pow_dvd_pow 2 hqa) (Nat.ordProj_dvd h 2)
    have hqZ : 2 ^ q ∣ Z := dvd_trans (Nat.pow_dvd_pow 2 hqb) (Nat.ordProj_dvd Z 2)
    have hempty : ∀ r', S.filter (sigBadY l q r' Z x h) = ∅ := by
      intro r'
      rw [Finset.filter_eq_empty_iff]
      intro y _
      have h1 : x * Z % 2 ^ q = 0 := Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right hqZ x)
      have h2 : y * Z % 2 ^ q = 0 := Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right hqZ y)
      have h3 : h * (x + y) % 2 ^ q = 0 := Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left hqh _)
      simp [sigBadY, h1, h2, h3]
    rw [hempty (r + 1), hempty r]
    simp
  have hab_le : a + b ≤ l + q + r := Nat.le_of_not_lt hab
  set d := l + q + r - (a + b)
  have hd_le : d ≤ l + q + r := Nat.sub_le _ _
  let f : ℕ → ℕ := fun y => y ^^^ 2 ^ d
  have hf_inv : ∀ y, f (f y) = y := fun y => by
    dsimp only [f]
    rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
  have hhdvd : 2 ^ q ∣ h * 2 ^ d := by
    have heq : h * 2 ^ d = h' * 2 ^ (a + d) := by
      rw [← hh_eq, Nat.pow_add]; ring
    rw [heq]
    exact dvd_mul_of_dvd_right (Nat.pow_dvd_pow 2 (by omega)) h'
  have hZdvd : 2 ^ q ∣ 2 ^ d * Z := by
    have heq : 2 ^ d * Z = Z' * 2 ^ (b + d) := by
      rw [← hZ_eq, Nat.pow_add]; ring
    rw [heq]
    exact dvd_mul_of_dvd_right (Nat.pow_dvd_pow 2 (by omega)) Z'
  have hmodZ : ∀ y, f y * Z % 2 ^ q = y * Z % 2 ^ q := by
    intro y
    rcases xor_two_pow_eq_add_or_sub y d with ⟨_, hadd⟩ | ⟨_, hsub⟩
    · dsimp only [f]
      rw [hadd, add_mul, Nat.add_mod, Nat.mod_eq_zero_of_dvd hZdvd, add_zero, Nat.mod_mod]
    · dsimp only [f]
      have h1 : y * Z = (y ^^^ 2 ^ d) * Z + 2 ^ d * Z := by rw [← add_mul, hsub]
      rw [h1, Nat.add_mod, Nat.mod_eq_zero_of_dvd hZdvd, add_zero, Nat.mod_mod]
  have hmodH : ∀ y, h * (x + f y) % 2 ^ q = h * (x + y) % 2 ^ q := by
    intro y
    rcases xor_two_pow_eq_add_or_sub y d with ⟨_, hadd⟩ | ⟨_, hsub⟩
    · dsimp only [f]
      have h1 : h * (x + (y + 2 ^ d)) = h * (x + y) + h * 2 ^ d := by ring
      rw [hadd, h1, Nat.add_mod, Nat.mod_eq_zero_of_dvd hhdvd, add_zero, Nat.mod_mod]
    · dsimp only [f]
      have h1 : h * (x + y) = h * (x + (y ^^^ 2 ^ d)) + h * 2 ^ d := by
        calc
          h * (x + y) = h * (x + ((y ^^^ 2 ^ d) + 2 ^ d)) := by rw [hsub]
          _ = h * (x + (y ^^^ 2 ^ d)) + h * 2 ^ d := by ring
      rw [h1, Nat.add_mod, Nat.mod_eq_zero_of_dvd hhdvd, add_zero, Nat.mod_mod]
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
  have hbit_decomp : ∀ y,
      h * (x + y) * Z / 2 ^ q % 2 ^ (l + (r + 1)) =
        h * (x + y) * Z / 2 ^ q % 2 ^ (l + r) +
          (h * (x + y) * Z / 2 ^ (l + q + r) % 2) * 2 ^ (l + r) := by
    intro y
    have h1 : l + (r + 1) = (l + r) + 1 := by omega
    rw [h1, Nat.pow_succ, hmod2 _ _ (Nat.two_pow_pos _)]
    congr 2
    rw [Nat.div_div_eq_div_mul, ← Nat.pow_add]
    have h2 : q + (l + r) = l + q + r := by omega
    rw [h2]
  have hbad_succ : ∀ y,
      sigBadY l q (r + 1) Z x h y ↔
        sigBadY l q r Z x h y ∧ h * (x + y) * Z / 2 ^ (l + q + r) % 2 = 0 := by
    intro y
    set e1 := h * (x * Z % 2 ^ q + y * Z % 2 ^ q) / 2 ^ q
    set e2 := Z * (h * (x + y) % 2 ^ q) / 2 ^ q
    have he1_lt : e1 < 2 ^ (l + 1) := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos q)]
      have hrx : x * Z % 2 ^ q < 2 ^ q := Nat.mod_lt _ (Nat.two_pow_pos q)
      have hry : y * Z % 2 ^ q < 2 ^ q := Nat.mod_lt _ (Nat.two_pow_pos q)
      have hpow : 2 ^ (l + 1) * 2 ^ q = 2 ^ l * (2 * 2 ^ q) := by rw [Nat.pow_succ]; ring
      rw [hpow]
      calc
        h * (x * Z % 2 ^ q + y * Z % 2 ^ q) ≤ h * (2 * 2 ^ q) :=
          Nat.mul_le_mul_left h (by omega)
        _ < 2 ^ l * (2 * 2 ^ q) := Nat.mul_lt_mul_of_pos_right hh (by positivity)
    have he2_lt : e2 < 2 ^ l := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos q)]
      have hrh : h * (x + y) % 2 ^ q < 2 ^ q := Nat.mod_lt _ (Nat.two_pow_pos q)
      calc
        Z * (h * (x + y) % 2 ^ q) ≤ Z * 2 ^ q := Nat.mul_le_mul_left Z (Nat.le_of_lt hrh)
        _ < 2 ^ l * 2 ^ q := Nat.mul_lt_mul_of_pos_right hZ (Nat.two_pow_pos q)
    have hmax_lt : max e1 e2 < 2 ^ (l + r) := by
      have h1 : 2 ^ l ≤ 2 ^ (l + 1) := Nat.pow_le_pow_right (by decide) (Nat.le_succ l)
      have h2 : 2 ^ (l + 1) ≤ 2 ^ (l + r) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have hR_lt : h * (x + y) * Z / 2 ^ q % 2 ^ (l + r) < 2 ^ (l + r) :=
      Nat.mod_lt _ (Nat.two_pow_pos _)
    have hbit_lt : h * (x + y) * Z / 2 ^ (l + q + r) % 2 < 2 := Nat.mod_lt _ (by decide)
    dsimp only [sigBadY]
    rw [hbit_decomp y]
    have hcases :
        h * (x + y) * Z / 2 ^ (l + q + r) % 2 = 0 ∨ h * (x + y) * Z / 2 ^ (l + q + r) % 2 = 1 := by
      omega
    rcases hcases with h0 | h1
    · simp only [h0, zero_mul, add_zero, and_true]
    · simp only [h1, one_mul, one_ne_zero, and_false, iff_false]
      omega
  have hhZ_shift : h * 2 ^ d * Z = (h' * Z') * 2 ^ (l + q + r) := by
    have h1 : a + b + d = l + q + r := by omega
    calc
      h * 2 ^ d * Z = (2 ^ a * h') * 2 ^ d * (2 ^ b * Z') := by rw [hh_eq, hZ_eq]
      _ = (h' * Z') * (2 ^ a * 2 ^ b * 2 ^ d) := by ring
      _ = (h' * Z') * 2 ^ (a + b + d) := by rw [← Nat.pow_add, ← Nat.pow_add]
      _ = (h' * Z') * 2 ^ (l + q + r) := by rw [h1]
  have hodd_prod : (h' * Z') % 2 = 1 := by
    rw [Nat.mul_mod, hh'_odd, hZ'_odd]
  have hf_pres_R : ∀ y,
      h * (x + f y) * Z / 2 ^ q % 2 ^ (l + r) = h * (x + y) * Z / 2 ^ q % 2 ^ (l + r) := by
    intro y
    have h2pow : 2 ^ (l + q + r) = 2 ^ q * 2 ^ (l + r) := by
      rw [← Nat.pow_add]; congr 1; omega
    rcases xor_two_pow_eq_add_or_sub y d with ⟨_, hadd⟩ | ⟨_, hsub⟩
    · dsimp only [f]
      have heq : h * (x + (y + 2 ^ d)) * Z = h * (x + y) * Z + (h' * Z') * 2 ^ (l + q + r) := by
        rw [← hhZ_shift]; ring
      rw [hadd, heq, h2pow]
      have hdiv2 :
          (h * (x + y) * Z + h' * Z' * (2 ^ q * 2 ^ (l + r))) / 2 ^ q =
            h * (x + y) * Z / 2 ^ q + (h' * Z') * 2 ^ (l + r) := by
        have : h' * Z' * (2 ^ q * 2 ^ (l + r)) = (h' * Z' * 2 ^ (l + r)) * 2 ^ q := by ring
        rw [this, Nat.add_mul_div_right _ _ (Nat.two_pow_pos q)]
      rw [hdiv2, Nat.add_mul_mod_self_right]
    · dsimp only [f]
      have heq :
          h * (x + y) * Z = h * (x + (y ^^^ 2 ^ d)) * Z + (h' * Z') * 2 ^ (l + q + r) := by
        rw [← hhZ_shift]
        calc
          h * (x + y) * Z = h * (x + ((y ^^^ 2 ^ d) + 2 ^ d)) * Z := by rw [hsub]
          _ = h * (x + (y ^^^ 2 ^ d)) * Z + h * 2 ^ d * Z := by ring
      rw [heq, h2pow]
      have hdiv2 :
          (h * (x + (y ^^^ 2 ^ d)) * Z + h' * Z' * (2 ^ q * 2 ^ (l + r))) / 2 ^ q =
            h * (x + (y ^^^ 2 ^ d)) * Z / 2 ^ q + (h' * Z') * 2 ^ (l + r) := by
        have : h' * Z' * (2 ^ q * 2 ^ (l + r)) = (h' * Z' * 2 ^ (l + r)) * 2 ^ q := by ring
        rw [this, Nat.add_mul_div_right _ _ (Nat.two_pow_pos q)]
      rw [hdiv2, Nat.add_mul_mod_self_right]
  have hf_flip_bit : ∀ y,
      h * (x + f y) * Z / 2 ^ (l + q + r) % 2 = 1 - h * (x + y) * Z / 2 ^ (l + q + r) % 2 := by
    intro y
    rcases xor_two_pow_eq_add_or_sub y d with ⟨_, hadd⟩ | ⟨_, hsub⟩
    · dsimp only [f]
      have heq : h * (x + (y + 2 ^ d)) * Z = h * (x + y) * Z + (h' * Z') * 2 ^ (l + q + r) := by
        rw [← hhZ_shift]; ring
      rw [hadd, heq, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.add_mod, hodd_prod]
      have : h * (x + y) * Z / 2 ^ (l + q + r) % 2 < 2 := Nat.mod_lt _ (by decide)
      omega
    · dsimp only [f]
      have heq :
          h * (x + y) * Z = h * (x + (y ^^^ 2 ^ d)) * Z + (h' * Z') * 2 ^ (l + q + r) := by
        rw [← hhZ_shift]
        calc
          h * (x + y) * Z = h * (x + ((y ^^^ 2 ^ d) + 2 ^ d)) * Z := by rw [hsub]
          _ = h * (x + (y ^^^ 2 ^ d)) * Z + h * 2 ^ d * Z := by ring
      rw [heq, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.add_mod, hodd_prod]
      have : h * (x + (y ^^^ 2 ^ d)) * Z / 2 ^ (l + q + r) % 2 < 2 := Nat.mod_lt _ (by decide)
      omega
  have hf_pres_bad : ∀ y, sigBadY l q r Z x h (f y) ↔ sigBadY l q r Z x h y := by
    intro y
    dsimp only [sigBadY]
    rw [hmodZ y, hmodH y, hf_pres_R y]
  set A := S.filter (sigBadY l q r Z x h)
  set B := S.filter (sigBadY l q (r + 1) Z x h)
  have hBA : B ⊆ A := by
    intro y hy
    simp only [A, B, Finset.mem_filter] at hy ⊢
    exact ⟨hy.1, ((hbad_succ y).1 hy.2).1⟩
  have hbij : B.card = (A \ B).card := by
    refine Finset.card_bij (fun y _ => f y) ?_ ?_ ?_
    · intro y hy
      simp only [A, B, Finset.mem_sdiff, Finset.mem_filter] at hy ⊢
      have hyS : f y ∈ S := hS y hy.1 d hd_le
      have hy_r : sigBadY l q r Z x h y := ((hbad_succ y).1 hy.2).1
      have hy_bit : h * (x + y) * Z / 2 ^ (l + q + r) % 2 = 0 := ((hbad_succ y).1 hy.2).2
      refine ⟨⟨hyS, (hf_pres_bad y).2 hy_r⟩, ?_⟩
      intro hbad'
      have hbit' := ((hbad_succ (f y)).1 hbad'.2).2
      rw [hf_flip_bit y, hy_bit] at hbit'
      omega
    · intro y₁ _ y₂ _ hEq
      have := congrArg f hEq
      simpa [hf_inv] using this
    · intro w hw
      simp only [A, B, Finset.mem_sdiff, Finset.mem_filter] at hw
      refine ⟨f w, ?_, hf_inv w⟩
      simp only [B, Finset.mem_filter]
      refine ⟨hS w hw.1.1 d hd_le, (hbad_succ (f w)).2 ⟨(hf_pres_bad w).2 hw.1.2, ?_⟩⟩
      have hw_bit_ne : h * (x + w) * Z / 2 ^ (l + q + r) % 2 ≠ 0 := by
        intro h0
        exact hw.2 ⟨hw.1.1, (hbad_succ w).2 ⟨hw.1.2, h0⟩⟩
      have hw_bit_lt : h * (x + w) * Z / 2 ^ (l + q + r) % 2 < 2 := Nat.mod_lt _ (by decide)
      rw [hf_flip_bit w]
      omega
  have hcard : (A \ B).card + B.card = A.card := Finset.card_sdiff_add_card_eq_card hBA
  omega

/-- Verification failure probability over uniform ephemeral nonces `y ∈ S`. -/
@[expose] noncomputable def sigDisagreeProb (S : Finset ℕ) (l q r Z x h : ℕ) : ℝ≥0 :=
  ((S.filter (sigBadY l q r Z x h)).card : ℝ≥0) / (S.card : ℝ≥0)

/-- Iterated exponential halving of signature verification failures for `r ≥ 1`. -/
theorem card_filter_sigBadY_pow {S : Finset ℕ} {l q r Z x h : ℕ}
    (hh : h < 2 ^ l) (hZ : Z < 2 ^ l) (hr : 1 ≤ r)
    (hS : ∀ y ∈ S, ∀ d < l + q + r, y ^^^ 2 ^ d ∈ S) :
    2 ^ (r - 1) * (S.filter (sigBadY l q r Z x h)).card =
      (S.filter (sigBadY l q 1 Z x h)).card := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hr
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : 1 + (k + 1) = (1 + k) + 1 := by omega
    have hSk : ∀ y ∈ S, ∀ d < l + q + (1 + k), y ^^^ 2 ^ d ∈ S :=
      fun y hy d hd => hS y hy d (by omega)
    have hSstep : ∀ y ∈ S, ∀ d ≤ l + q + (1 + k), y ^^^ 2 ^ d ∈ S :=
      fun y hy d hd => hS y hy d (by omega)
    rw [h1]
    have hsub1 : (1 + k + 1) - 1 = k + 1 := by omega
    have hsub2 : (1 + k) - 1 = k := by omega
    rw [hsub1]
    calc
      2 ^ (k + 1) * (S.filter (sigBadY l q (1 + k + 1) Z x h)).card
          = 2 ^ k * (2 * (S.filter (sigBadY l q (1 + k + 1) Z x h)).card) := by
            rw [Nat.pow_succ]; ring
      _ = 2 ^ k * (S.filter (sigBadY l q (1 + k) Z x h)).card := by
            rw [card_filter_sigBadY_succ hh hZ (by omega) hSstep]
      _ = (S.filter (sigBadY l q 1 Z x h)).card := by
            simpa [hsub2] using ih (by omega) hSk

/-- Universal upper bound `sigDisagreeProb S l q r Z x h ≤ 2 / 2 ^ r` (equivalently
`≤ 1 / 2 ^ (r - 1)`) for all `r ≥ 1`. -/
theorem sigDisagreeProb_le_two_div_two_pow {S : Finset ℕ} {l q r Z x h : ℕ}
    (hh : h < 2 ^ l) (hZ : Z < 2 ^ l) (hr : 1 ≤ r)
    (hS : ∀ y ∈ S, ∀ d < l + q + r, y ^^^ 2 ^ d ∈ S) :
    sigDisagreeProb S l q r Z x h ≤ (2 : ℝ≥0) / 2 ^ r := by
  unfold sigDisagreeProb
  have hcnt := card_filter_sigBadY_pow (x := x) hh hZ hr hS
  have hle : (S.filter (sigBadY l q 1 Z x h)).card ≤ S.card := Finset.card_filter_le S _
  have hbound : 2 ^ (r - 1) * (S.filter (sigBadY l q r Z x h)).card ≤ S.card := by omega
  have h2pow : (2 : ℝ≥0) ^ r = 2 * (2 : ℝ≥0) ^ (r - 1) := by
    have : r = (r - 1) + 1 := by omega
    conv_lhs => rw [this, pow_succ, mul_comm]
  rw [h2pow]
  have h2ne : (2 : ℝ≥0) ≠ 0 := by positivity
  rw [div_mul_eq_div_div, div_self h2ne]
  by_cases hS0 : S.card = 0
  · simp [hS0]
  · rw [div_le_div_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero hS0) (by positivity)]
    simpa [mul_comm] using (by exact_mod_cast hbound :
      ((2 : ℝ≥0) ^ (r - 1)) * ((S.filter (sigBadY l q r Z x h)).card : ℝ≥0) ≤ (S.card : ℝ≥0))

/-- Negligibility of §4 digital signature verification failure probability in `r`. -/
theorem sigDisagreeProb_negligible (S : ℕ → Finset ℕ) (l q Z x h : ℕ → ℕ)
    (hh : ∀ r, h r < 2 ^ l r) (hZ : ∀ r, Z r < 2 ^ l r)
    (hS : ∀ r, ∀ y ∈ S r, ∀ d < l r + q r + r, y ^^^ 2 ^ d ∈ S r) :
    Negligible (fun r => sigDisagreeProb (S r) (l r) (q r) r (Z r) (x r) (h r)) := by
  refine negligible_of_eventually_le (negligible_const_div_two_pow 2) ?_
  exact Filter.eventually_atTop.2 ⟨1, fun r hr => by
    simpa using sigDisagreeProb_le_two_div_two_pow (hh r) (hZ r) hr (hS r)⟩

/-! ### Security Disproofs & Formalization Notes for §4 and Appendix B -/

/-- **Universal Existential Forgery (zero-component attack)** on the Section 4 digital signature
algorithm (`main.tex:138-140`): for ANY `SigParams` `P`, ANY public key `u < 2 ^ (P.p - P.q)`,
and ANY message digest `h`, the signature `(2 ^ (P.p - P.q) - u, 0)` (computed using only public
parameters, with zero knowledge of the private key `X`) passes verification `W_a = W_b = 0`. -/
theorem sig_universal_forgery_zero (P : SigParams) {u : ℕ} (hu : u < 2 ^ (P.p - P.q)) (h : ℕ) :
    sigVerifyWa P u (2 ^ (P.p - P.q) - u) h = 0 ∧
      sigVerifyWb P 0 = 0 ∧
      sigVerify P u h (2 ^ (P.p - P.q) - u, 0) = true := by
  have hsum : 2 ^ (P.p - P.q) - u + u = 2 ^ (P.p - P.q) := Nat.sub_add_cancel (Nat.le_of_lt hu)
  have hwa : sigVerifyWa P u (2 ^ (P.p - P.q) - u) h = 0 := by
    rw [sigVerifyWa_eq_mod_div, hsum, Nat.mul_mod_left, Nat.zero_div]
  have hwb : sigVerifyWb P 0 = 0 := sigVerifyWb_zero P
  exact ⟨hwa, hwb, (sigVerify_eq_true_iff P u h _).2 (by rw [hwa, hwb])⟩

/-- **Parametric Universal Existential Forgery Family** on the Section 4 digital signature
algorithm (`main.tex:138-140`): for ANY `SigParams` `P`, ANY public key `u < 2 ^ (P.p - P.q)`,
ANY message digest `h`, and ANY multiplier `k : ℕ`, the publicly computable pair
`S1 = (k * Z + (2 ^ (p - q) - u)) % 2 ^ (p - q)`, `S2 = (k * h) % 2 ^ (p - q)` satisfies
`W_a = W_b` unconditionally (with probability `1`, without knowing `X`). -/
theorem sig_universal_forgery_family (P : SigParams) {u : ℕ} (hu : u < 2 ^ (P.p - P.q))
    (h k : ℕ) :
    let M := 2 ^ (P.p - P.q)
    let s1 := (k * P.Z + (M - u)) % M
    let s2 := (k * h) % M
    sigVerify P u h (s1, s2) = true := by
  rw [sigVerify_eq_true_iff, sigVerifyWa_eq_mod_div, sigVerifyWb_eq_mod_div]
  congr 1
  set M := 2 ^ (P.p - P.q)
  have hsub : M - u + u = M := Nat.sub_add_cancel (Nat.le_of_lt hu)
  have h1 : (h * ((k * P.Z + (M - u)) % M + u)) % M = (h * (k * P.Z)) % M := by
    have hadd : ((k * P.Z + (M - u)) % M + u) % M = (k * P.Z) % M := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc, hsub, Nat.add_mod_right]
    rw [Nat.mul_mod, hadd, ← Nat.mul_mod]
  have h2 : (P.Z * ((k * h) % M)) % M = (h * (k * P.Z)) % M := by
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    congr 1
    ring
  rw [h1, h2]

/-- Concrete witness for the universal forgery on `sampleSigParams` (`l = 4, m = 16, p = 14, q = 6,
r = 2, Z = 13`) producing a non-zero forged signature `(S1, S2)` with `S1 ≠ 0` and `S2 ≠ 0` that
passes verification for digest `h = 11` without using Bob's private key `X`. -/
theorem sig_universal_forgery_concrete_witness :
    let P := sampleSigParams
    let u := sigPublicKey P 41235
    let M := 2 ^ (P.p - P.q)
    let s1 := (3 * P.Z + (M - u)) % M
    let s2 := (3 * 11) % M
    0 < s1 ∧ 0 < s2 ∧ sigVerify P u 11 (s1, s2) = true := by
  decide

/-- Discrepancy witness for Appendix B (`main.tex:460` vs §4 `main.tex:112`): Appendix B's Python
script checks `m + q + r < p` instead of `l + q + r < p`. When `m + q + r < p` holds while
`p - q ≤ l + r` (e.g. `l = 6, m = 2, p = 6, q = 2, r = 0`), every verification quantity
`modDiv _ (p - q) (l + r) _` collapses identically to `0`, so `W_a = 0 = W_b` for every pair
`(s1, s2)` and every digest `h`. -/
theorem sig_appendix_b_degenerate_witness :
    ∃ (l m p q r Z : ℕ),
      q = l + m - p ∧ p ≤ l + m ∧ m + q + r < p ∧ Z < 2 ^ l ∧
      ¬ (l + q + r < p) ∧
      ∀ u s1 s2 h : ℕ,
        modDiv h (p - q) (l + r) (s1 + u) = 0 ∧
          modDiv Z (p - q) (l + r) s2 = 0 := by
  refine ⟨6, 2, 6, 2, 0, 43, by decide, by decide, by decide, by decide, by decide, ?_⟩
  intro u s1 s2 h
  constructor
  · rw [modDiv_eq_mod_div]
    have hlt : h * (s1 + u) % 2 ^ (6 - 2) < 2 ^ (6 + 0) :=
      lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (by decide)
    exact Nat.div_eq_of_lt hlt
  · rw [modDiv_eq_mod_div]
    have hlt : 43 * s2 % 2 ^ (6 - 2) < 2 ^ (6 + 0) :=
      lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (by decide)
    exact Nat.div_eq_of_lt hlt

end Papers.arxiv_1508_07756
