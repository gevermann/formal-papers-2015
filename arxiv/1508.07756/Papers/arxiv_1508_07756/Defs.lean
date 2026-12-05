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

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Bits
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.ModEq

/-!
# Core Definitions for the ModDiv Public-Key Cryptosystem

Core definitions and foundational arithmetic properties for Samir Bouftass,
*On a new fast public key cryptosystem* (`arXiv:1508.07756`, `main.tex`).

## Main definitions

- `Papers.arxiv_1508_07756.modDiv`: the bit-window multiplication map
  `F(x) = ((a * x) % 2 ^ p) / 2 ^ q` (Abstract, `main.tex:25`; §1, `main.tex:38`; §6,
  `main.tex:165`).
- `Papers.arxiv_1508_07756.KexParams`, `kexShare`, `kexDerive`, `kexJoint`, `kexError`:
  parameters and parties' computations for the secret key exchange protocol (§2, `main.tex:46-70`)
  and public-key encryption scheme (§3, `main.tex:78-104`).
- `Papers.arxiv_1508_07756.PkePublicKey`, `pkeEncryptWith`, `pkeDecryptWith`, `pkeEncryptXor`,
  `pkeDecryptXor`: public-key encryption and decryption (§3, `main.tex:80-104`).
- `Papers.arxiv_1508_07756.SigParams`, `sigPublicKey`, `sigSign`, `sigVerifyWa`, `sigVerifyWb`,
  `sigVerify`: parameters, signing, and verification for the digital signature algorithm (§4,
  `main.tex:109-142`).
- `Papers.arxiv_1508_07756.ModDivInstance`, `ModDivInstance.HasSolution`, `RawModDivInstance`,
  `encRawModDiv`, `modDivLanguage`: the `ModDiv` inversion problem and its Turing-machine language
  encoding (§6, `main.tex:165-168`).

## Main results

- `Papers.arxiv_1508_07756.modDiv_lt`: range bound `modDiv a p q x < 2 ^ (p - q)`.
- `Papers.arxiv_1508_07756.testBit_modDiv`: bit-slice characterization of `modDiv`.
- `Papers.arxiv_1508_07756.kexParams_nonempty_witness`,
  `Papers.arxiv_1508_07756.sigParams_nonempty_witness`,
  `Papers.arxiv_1508_07756.modDivInstance_nonempty_witness`: non-degenerate intended-domain
  witnesses inhabiting all parameter structures.
-/

public section

namespace Papers.arxiv_1508_07756

open Turing.MultiTapeTM

/-! ### Core `ModDiv` Function -/

/-- The core bit-window multiplication function
`F(x) = ((a * x) % 2 ^ p) / 2 ^ q` from Abstract (`main.tex:25`), §1 (`main.tex:38`), and §6
(`main.tex:165`). -/
@[expose] def modDiv (a p q x : ℕ) : ℕ :=
  (a * x % 2 ^ p) / 2 ^ q

/-- Exact formula for `modDiv` as modular multiplication followed by shift division. -/
theorem modDiv_eq_mod_div (a p q x : ℕ) : modDiv a p q x = (a * x % 2 ^ p) / 2 ^ q := rfl

/-- `modDiv a p q x` depends on `a` and `x` only modulo `2 ^ p`. -/
theorem modDiv_mod_left_right (a p q x : ℕ) :
    modDiv (a % 2 ^ p) p q (x % 2 ^ p) = modDiv a p q x := by
  simp only [modDiv]
  rw [Nat.mul_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.mul_mod]

/-- Range bound for `modDiv`: for `q ≤ p`, `modDiv a p q x < 2 ^ (p - q)`. -/
theorem modDiv_lt (a : ℕ) {p q : ℕ} (hq : q ≤ p) (x : ℕ) :
    modDiv a p q x < 2 ^ (p - q) := by
  rw [modDiv, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos q), ← Nat.pow_add, Nat.sub_add_cancel hq]
  exact Nat.mod_lt _ (Nat.two_pow_pos p)

/-- Evaluating `modDiv` at `0` returns `0`. -/
@[simp] theorem modDiv_zero_right (a p q : ℕ) : modDiv a p q 0 = 0 := by
  simp [modDiv]

/-- Evaluating `modDiv` with multiplier `0` returns `0`. -/
@[simp] theorem modDiv_zero_left (p q x : ℕ) : modDiv 0 p q x = 0 := by
  simp [modDiv]

/-- `modDiv` depends on `a * x` only modulo `2 ^ p`, equivalently shifting right by `q` then
reducing modulo `2 ^ (p - q)`. -/
theorem modDiv_eq_div_mod (a : ℕ) {p q : ℕ} (hq : q ≤ p) (x : ℕ) :
    modDiv a p q x = (a * x / 2 ^ q) % 2 ^ (p - q) := by
  have hp : p = q + (p - q) := (Nat.add_sub_of_le hq).symm
  rw [modDiv, hp, Nat.pow_add, Nat.mod_mul_right_div_self, Nat.add_sub_cancel_left]

/-- Bit-slice characterization of `modDiv`: bit `k` of `modDiv a p q x` equals bit `q + k` of
`a * x` for `k < p - q`, and `false` otherwise. -/
theorem testBit_modDiv (a : ℕ) {p q : ℕ} (hq : q ≤ p) (x k : ℕ) :
    (modDiv a p q x).testBit k = (decide (k < p - q) && (a * x).testBit (q + k)) := by
  rw [modDiv_eq_div_mod a hq x, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, Nat.add_comm]

/-- Exact reconstruction of `(a * x) % 2 ^ p` from `modDiv a p q x` and the discarded low `q`
bits `(a * x) % 2 ^ q`. -/
theorem modDiv_mul_two_pow_add_mod (a : ℕ) {p q : ℕ} (hq : q ≤ p) (x : ℕ) :
    modDiv a p q x * 2 ^ q + a * x % 2 ^ q = a * x % 2 ^ p := by
  have hdvd : 2 ^ q ∣ 2 ^ p := Nat.pow_dvd_pow 2 hq
  have hmod : (a * x % 2 ^ p) % 2 ^ q = a * x % 2 ^ q := Nat.mod_mod_of_dvd _ hdvd
  have hdiv := Nat.div_add_mod (a * x % 2 ^ p) (2 ^ q)
  rw [hmod, mul_comm] at hdiv
  simpa [modDiv] using hdiv

/-- `modDiv a p q x` equals `y` iff `y < 2 ^ (p - q)` and bits `q .. p - 1` of `a * x` match the
bits of `y`. -/
theorem modDiv_eq_iff_testBit {a p q x y : ℕ} (hq : q ≤ p) (hy : y < 2 ^ (p - q)) :
    modDiv a p q x = y ↔
      ∀ j, q ≤ j → j < p → (a * x).testBit j = y.testBit (j - q) := by
  constructor
  · intro h j hqj hjp
    subst h
    have hlt : j - q < p - q := by omega
    have htb := testBit_modDiv a hq x (j - q)
    simp only [hlt, decide_true, Bool.true_and, Nat.add_sub_of_le hqj] at htb
    exact htb.symm
  · intro h
    apply Nat.eq_of_testBit_eq
    intro k
    rw [testBit_modDiv a hq x k]
    by_cases hk : k < p - q
    · simp only [hk, decide_true, Bool.true_and]
      have h1 := h (q + k) (Nat.le_add_right q k) (by omega)
      simpa [Nat.add_sub_cancel_left] using h1
    · simp only [hk, decide_false, Bool.false_and]
      symm
      exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hy (Nat.pow_le_pow_right (by decide) (by omega)))

/-! ### Section 2 & 3: Secret Key Exchange and Public-Key Encryption Parameters -/

/-- Public parameters `[l, m, p, q, r, Z]` for the secret key exchange algorithm (§2,
`main.tex:52-54`) and public-key encryption scheme (§3, `main.tex:84-86`).

The paper specifies `q = l + m - p`, `p > m + q + r`, and that `Z` is `l` bits long
(`Z < 2 ^ l`). We include `p ≤ l + m` so that `q = l + m - p` holds in exact arithmetic
(`p + q = l + m`) without truncated natural subtraction. -/
@[ext] structure KexParams where
  /-- Bit length `l` of the public integer `Z`. -/
  l : ℕ
  /-- Bit length `m` of the private integers `X` and `Y`. -/
  m : ℕ
  /-- Upper truncation exponent `p`. -/
  p : ℕ
  /-- Lower truncation exponent `q = l + m - p`. -/
  q : ℕ
  /-- Redundancy / carry-guard parameter `r`. -/
  r : ℕ
  /-- Public `l`-bit integer `Z`. -/
  Z : ℕ
  /-- Exact sum relation `p ≤ l + m` ensuring `q = l + m - p` is non-truncated. -/
  hp_le : p ≤ l + m
  /-- Paper parameter identity `q = l + m - p` (`main.tex:53`). -/
  hq : q = l + m - p
  /-- Paper carry-guard inequality `m + q + r < p` (`main.tex:53`). -/
  hp : m + q + r < p
  /-- Bit-length bound `Z < 2 ^ l` (`main.tex:53-54`). -/
  hZ : Z < 2 ^ l

namespace KexParams

/-- Exact additive identity `p + q = l + m` (`main.tex:157`). -/
theorem p_add_q (P : KexParams) : P.p + P.q = P.l + P.m := by
  have := P.hp_le; have := P.hq; omega

/-- Strict inequality `q < p` following from `m + q + r < p`. -/
theorem q_lt_p (P : KexParams) : P.q < P.p := by
  have := P.hp; omega

/-- Non-strict inequality `q ≤ p`. -/
theorem q_le_p (P : KexParams) : P.q ≤ P.p :=
  Nat.le_of_lt P.q_lt_p

/-- Strict inequality `m + r < p - q` ensuring the derived shared key has at least one bit. -/
theorem m_add_r_lt_p_sub_q (P : KexParams) : P.m + P.r < P.p - P.q := by
  have := P.hp; omega

/-- Non-strict inequality `m + r ≤ p - q`. -/
theorem m_add_r_le_p_sub_q (P : KexParams) : P.m + P.r ≤ P.p - P.q :=
  Nat.le_of_lt P.m_add_r_lt_p_sub_q

/-- Bit length `p - q - (m + r)` of the exchanged shared key `W`. -/
@[expose] def keyBits (P : KexParams) : ℕ :=
  P.p - P.q - (P.m + P.r)

/-- The exchanged key bit length is strictly positive (`keyBits ≥ 1`). -/
theorem keyBits_pos (P : KexParams) : 0 < P.keyBits := by
  have := P.hp
  rw [keyBits]
  omega

/-- Key-space modulus `2 ^ keyBits ≥ 2`. -/
theorem two_le_two_pow_keyBits (P : KexParams) : 2 ≤ 2 ^ P.keyBits := by
  have h := P.keyBits_pos
  calc
    2 = 2 ^ 1 := by decide
    _ ≤ 2 ^ P.keyBits := Nat.pow_le_pow_right (by decide) h

/-- Exact quotient of truncation moduli `2 ^ (p - q) / 2 ^ (m + r) = 2 ^ keyBits`. -/
theorem two_pow_div_keyBits (P : KexParams) :
    2 ^ (P.p - P.q) / 2 ^ (P.m + P.r) = 2 ^ P.keyBits := by
  rw [Nat.pow_div P.m_add_r_le_p_sub_q (by decide), keyBits]

end KexParams

/-- Public share `U = ((X * Z) % 2 ^ p) / 2 ^ q` (for Bob) or `V = ((Y * Z) % 2 ^ p) / 2 ^ q`
(for Alice) in §2 (`main.tex:59,61`). -/
@[expose] def kexShare (P : KexParams) (secret : ℕ) : ℕ :=
  modDiv P.Z P.p P.q secret

/-- Shared key derivation `W = ((secret * peerShare) % 2 ^ (p - q)) / 2 ^ (m + r)` in §2
(`main.tex:62-63`) and §3 (`main.tex:92,101`). -/
@[expose] def kexDerive (P : KexParams) (secret peerShare : ℕ) : ℕ :=
  modDiv peerShare (P.p - P.q) (P.m + P.r) secret

/-- Bob's derived key `W_a = ((X * V) % 2 ^ (p - q)) / 2 ^ (m + r)` (§2, `main.tex:62`). -/
@[expose] def kexBobKey (P : KexParams) (x y : ℕ) : ℕ :=
  kexDerive P x (kexShare P y)

/-- Alice's derived key `W_b = ((Y * U) % 2 ^ (p - q)) / 2 ^ (m + r)` (§2, `main.tex:63`). -/
@[expose] def kexAliceKey (P : KexParams) (x y : ℕ) : ℕ :=
  kexDerive P y (kexShare P x)

/-- Ideal joint middle window `S = ((X * Y * Z) % 2 ^ p) / 2 ^ q` underlying both `W_a` and
`W_b`. -/
@[expose] def kexJoint (P : KexParams) (x y : ℕ) : ℕ :=
  modDiv (x * y) P.p P.q P.Z

/-- Carry error `e(x, y) = (y * ((x * Z) % 2 ^ q)) / 2 ^ q` introduced when replacing `x * Z` by
its truncated share `U * 2 ^ q` and multiplying by `y`. -/
@[expose] def kexError (P : KexParams) (x y : ℕ) : ℕ :=
  y * (x * P.Z % 2 ^ P.q) / 2 ^ P.q

/-- Reconstruction identity for `kexShare P x`. -/
theorem kexShare_mul_two_pow_add_mod (P : KexParams) (x : ℕ) :
    kexShare P x * 2 ^ P.q + x * P.Z % 2 ^ P.q = x * P.Z % 2 ^ P.p := by
  have h := modDiv_mul_two_pow_add_mod P.Z P.q_le_p x
  simpa [kexShare, mul_comm] using h

/-- Explicit modular-division form of `kexBobKey`. -/
theorem kexBobKey_eq_mod_div (P : KexParams) (x y : ℕ) :
    kexBobKey P x y = kexShare P y * x % 2 ^ (P.p - P.q) / 2 ^ (P.m + P.r) := rfl

/-- Explicit modular-division form of `kexAliceKey`. -/
theorem kexAliceKey_eq_mod_div (P : KexParams) (x y : ℕ) :
    kexAliceKey P x y = kexShare P x * y % 2 ^ (P.p - P.q) / 2 ^ (P.m + P.r) := rfl

/-- Explicit modular-division form of `kexJoint`. -/
theorem kexJoint_eq_mod_div (P : KexParams) (x y : ℕ) :
    kexJoint P x y = x * y * P.Z % 2 ^ P.p / 2 ^ P.q := rfl

/-- Symmetry of `kexJoint` in Bob's and Alice's secrets. -/
theorem kexJoint_comm (P : KexParams) (x y : ℕ) : kexJoint P x y = kexJoint P y x := by
  simp only [kexJoint, mul_comm]

/-- Range bound on `kexJoint`: `kexJoint P x y < 2 ^ (P.p - P.q)`. -/
theorem kexJoint_lt (P : KexParams) (x y : ℕ) : kexJoint P x y < 2 ^ (P.p - P.q) :=
  modDiv_lt (x * y) P.q_le_p P.Z

/-- Reduction of `kexJoint P x y` modulo `2 ^ (P.m + P.r)`. -/
theorem kexJoint_mod_m_add_r (P : KexParams) (x y : ℕ) :
    kexJoint P x y % 2 ^ (P.m + P.r) = x * y * P.Z / 2 ^ P.q % 2 ^ (P.m + P.r) := by
  rw [kexJoint, modDiv_eq_div_mod _ P.q_le_p,
    Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 P.m_add_r_le_p_sub_q)]

/-- Explicit division form of `kexError`. -/
theorem kexError_eq_div (P : KexParams) (x y : ℕ) :
    kexError P x y = y * (x * P.Z % 2 ^ P.q) / 2 ^ P.q := rfl

/-- Range bound on public shares: `kexShare P x < 2 ^ (P.p - P.q)`. -/
theorem kexShare_lt (P : KexParams) (x : ℕ) : kexShare P x < 2 ^ (P.p - P.q) :=
  modDiv_lt P.Z P.q_le_p x

/-- Range bound on derived keys: `kexDerive P secret share < 2 ^ P.keyBits`. -/
theorem kexDerive_lt (P : KexParams) (secret share : ℕ) :
    kexDerive P secret share < 2 ^ P.keyBits :=
  modDiv_lt share P.m_add_r_le_p_sub_q secret

/-- Public key `(P, U)` for the Section 3 public-key encryption scheme (`main.tex:84-87`). -/
@[ext] structure PkePublicKey where
  /-- Shared public parameters `[l, m, p, q, r, Z]`. -/
  params : KexParams
  /-- Bob's public share `U = ((X * Z) % 2 ^ p) / 2 ^ q`. -/
  u : ℕ
  /-- Range invariant `U < 2 ^ (p - q)`. -/
  hu : u < 2 ^ (params.p - params.q)

/-- Key generation for §3 PKE (`main.tex:84-87`): from parameters `P` and private key `x`, form
Bob's public key `(P, U)`. -/
@[expose] def pkeKeyGen (P : KexParams) (x : ℕ) : PkePublicKey where
  params := P
  u := kexShare P x
  hu := kexShare_lt P x

/-- Section 3 encryption (`main.tex:80-94`) parameterized by an arbitrary symmetric encryption map
`symEnc : ℕ → α → β`: given Bob's public key `pk`, Alice's ephemeral `m`-bit randomness `y`, and
plaintext `msg`, outputs `(V, C)`. -/
@[expose] def pkeEncryptWith {α β : Type*} (symEnc : ℕ → α → β)
    (pk : PkePublicKey) (y : ℕ) (msg : α) : ℕ × β :=
  let v := kexShare pk.params y
  let w := kexDerive pk.params y pk.u
  (v, symEnc w msg)

/-- Section 3 decryption (`main.tex:96-104`) parameterized by a symmetric decryption map
`symDec : ℕ → β → α`: given Bob's private key `x` and ciphertext `(V, C)`, computes `W` and
decrypts `C`. -/
@[expose] def pkeDecryptWith {α β : Type*} (symDec : ℕ → β → α)
    (P : KexParams) (x : ℕ) (ct : ℕ × β) : α :=
  let w := kexDerive P x ct.1
  symDec w ct.2

/-- Concrete Section 3 encryption using bitwise XOR (`Nat.xor`) as the symmetric one-time pad on
`keyBits`-bit plaintexts. -/
@[expose] def pkeEncryptXor (pk : PkePublicKey) (y msg : ℕ) : ℕ × ℕ :=
  pkeEncryptWith (fun w m => m ^^^ w) pk y msg

/-- Concrete Section 3 decryption using bitwise XOR (`Nat.xor`). -/
@[expose] def pkeDecryptXor (P : KexParams) (x : ℕ) (ct : ℕ × ℕ) : ℕ :=
  pkeDecryptWith (fun w c => c ^^^ w) P x ct

/-- Reduction of decrypt-after-encrypt for generic symmetric `(symEnc, symDec)`. -/
theorem pkeDecryptWith_pkeEncryptWith_eq {α β : Type*} (symEnc : ℕ → α → β) (symDec : ℕ → β → α)
    (P : KexParams) (x y : ℕ) (msg : α) :
    pkeDecryptWith symDec P x (pkeEncryptWith symEnc (pkeKeyGen P x) y msg) =
      symDec (kexBobKey P x y) (symEnc (kexAliceKey P x y) msg) := rfl

/-- Reduction of decrypt-after-encrypt for XOR PKE. -/
theorem pkeDecryptXor_pkeEncryptXor_eq (P : KexParams) (x y msg : ℕ) :
    pkeDecryptXor P x (pkeEncryptXor (pkeKeyGen P x) y msg) =
      (msg ^^^ kexAliceKey P x y) ^^^ kexBobKey P x y := rfl

/-! ### Section 4: Digital Signature Algorithm Parameters -/

/-- Public parameters `[l, m, p, q, r, Z]` for the digital signature algorithm (§4,
`main.tex:111-112`). Notice that §4 requires `l + q + r < p` (instead of `m + q + r < p` in §2),
because verification divides by `2 ^ (l + r)`. -/
@[ext] structure SigParams where
  /-- Bit length `l` of `Z` and of message digests `H`. -/
  l : ℕ
  /-- Bit length `m` of the private key `X` and ephemeral nonce `Y`. -/
  m : ℕ
  /-- Upper truncation exponent `p`. -/
  p : ℕ
  /-- Lower truncation exponent `q = l + m - p`. -/
  q : ℕ
  /-- Redundancy / carry-guard parameter `r`. -/
  r : ℕ
  /-- Public `l`-bit integer `Z`. -/
  Z : ℕ
  /-- Exact sum relation `p ≤ l + m`. -/
  hp_le : p ≤ l + m
  /-- Paper parameter identity `q = l + m - p` (`main.tex:112`). -/
  hq : q = l + m - p
  /-- Paper verification-window inequality `l + q + r < p` (`main.tex:112`). -/
  hp : l + q + r < p
  /-- Bit-length bound `Z < 2 ^ l` (`main.tex:112`). -/
  hZ : Z < 2 ^ l

namespace SigParams

/-- Exact additive identity `p + q = l + m`. -/
theorem p_add_q (P : SigParams) : P.p + P.q = P.l + P.m := by
  have := P.hp_le; have := P.hq; omega

/-- Strict inequality `q < p`. -/
theorem q_lt_p (P : SigParams) : P.q < P.p := by
  have := P.hp; omega

/-- Non-strict inequality `q ≤ p`. -/
theorem q_le_p (P : SigParams) : P.q ≤ P.p :=
  Nat.le_of_lt P.q_lt_p

/-- Strict inequality `l + r < p - q`. -/
theorem l_add_r_lt_p_sub_q (P : SigParams) : P.l + P.r < P.p - P.q := by
  have := P.hp; omega

/-- Non-strict inequality `l + r ≤ p - q`. -/
theorem l_add_r_le_p_sub_q (P : SigParams) : P.l + P.r ≤ P.p - P.q :=
  Nat.le_of_lt P.l_add_r_lt_p_sub_q

/-- Bit length `p - q - (l + r)` of the verification comparison values `W_a`, `W_b`. -/
@[expose] def verifyBits (P : SigParams) : ℕ :=
  P.p - P.q - (P.l + P.r)

/-- The verification comparison bit length is strictly positive. -/
theorem verifyBits_pos (P : SigParams) : 0 < P.verifyBits := by
  have := P.hp
  rw [verifyBits]
  omega

/-- Verification modulus `2 ^ verifyBits ≥ 2`. -/
theorem two_le_two_pow_verifyBits (P : SigParams) : 2 ≤ 2 ^ P.verifyBits := by
  calc
    2 = 2 ^ 1 := by decide
    _ ≤ 2 ^ P.verifyBits := Nat.pow_le_pow_right (by decide) P.verifyBits_pos

/-- Exact quotient of verification moduli `2 ^ (p - q) / 2 ^ (l + r) = 2 ^ verifyBits`. -/
theorem two_pow_div_verifyBits (P : SigParams) :
    2 ^ (P.p - P.q) / 2 ^ (P.l + P.r) = 2 ^ P.verifyBits := by
  rw [Nat.pow_div P.l_add_r_le_p_sub_q (by decide), verifyBits]

end SigParams

/-- Bob's public key component `U = ((X * Z) % 2 ^ p) / 2 ^ q` in §4 (`main.tex:112`). -/
@[expose] def sigPublicKey (P : SigParams) (x : ℕ) : ℕ :=
  modDiv P.Z P.p P.q x

/-- Signing algorithm (§4.1, `main.tex:114-126`): given private key `x`, ephemeral `m`-bit integer
`y`, and `l`-bit digest `h`, returns `(S1, S2)` where
`S1 = ((y * Z) % 2 ^ p) / 2 ^ q` and `S2 = ((h * (x + y)) % 2 ^ p) / 2 ^ q`. -/
@[expose] def sigSign (P : SigParams) (x y h : ℕ) : ℕ × ℕ :=
  (modDiv P.Z P.p P.q y, modDiv h P.p P.q (x + y))

/-- Left verification quantity `W_a = ((H * (S1 + U)) % 2 ^ (p - q)) / 2 ^ (l + r)` (§4.2,
`main.tex:138`). -/
@[expose] def sigVerifyWa (P : SigParams) (u s1 h : ℕ) : ℕ :=
  modDiv h (P.p - P.q) (P.l + P.r) (s1 + u)

/-- Right verification quantity `W_b = ((Z * S2) % 2 ^ (p - q)) / 2 ^ (l + r)` (§4.2,
`main.tex:138`). -/
@[expose] def sigVerifyWb (P : SigParams) (s2 : ℕ) : ℕ :=
  modDiv P.Z (P.p - P.q) (P.l + P.r) s2

/-- Signature verification predicate `W_a = W_b` (§4.2, `main.tex:140`). -/
@[expose] def sigVerify (P : SigParams) (u h : ℕ) (sig : ℕ × ℕ) : Bool :=
  decide (sigVerifyWa P u sig.1 h = sigVerifyWb P sig.2)

/-- Ideal joint middle window `S = ((h * (x + y) * Z) % 2 ^ p) / 2 ^ q` for signature
verification. -/
@[expose] def sigJoint (P : SigParams) (x y h : ℕ) : ℕ :=
  modDiv (h * (x + y)) P.p P.q P.Z

/-- First carry error `e₁ = (h * ((x * Z) % 2 ^ q + (y * Z) % 2 ^ q)) / 2 ^ q` in §4.2. -/
@[expose] def sigErrorA (P : SigParams) (x y h : ℕ) : ℕ :=
  h * (x * P.Z % 2 ^ P.q + y * P.Z % 2 ^ P.q) / 2 ^ P.q

/-- Second carry error `e₂ = (Z * ((h * (x + y)) % 2 ^ q)) / 2 ^ q` in §4.2. -/
@[expose] def sigErrorB (P : SigParams) (x y h : ℕ) : ℕ :=
  P.Z * (h * (x + y) % 2 ^ P.q) / 2 ^ P.q

/-- Reconstruction identity for `sigPublicKey P x`. -/
theorem sigPublicKey_mul_two_pow_add_mod (P : SigParams) (x : ℕ) :
    sigPublicKey P x * 2 ^ P.q + x * P.Z % 2 ^ P.q = x * P.Z % 2 ^ P.p := by
  have h := modDiv_mul_two_pow_add_mod P.Z P.q_le_p x
  simpa [sigPublicKey, mul_comm] using h

/-- First component of `sigSign`. -/
@[simp] theorem sigSign_fst (P : SigParams) (x y h : ℕ) :
    (sigSign P x y h).1 = modDiv P.Z P.p P.q y := rfl

/-- Second component of `sigSign`. -/
@[simp] theorem sigSign_snd (P : SigParams) (x y h : ℕ) :
    (sigSign P x y h).2 = modDiv h P.p P.q (x + y) := rfl

/-- Explicit modular-division form of `sigVerifyWa`. -/
theorem sigVerifyWa_eq_mod_div (P : SigParams) (u s1 h : ℕ) :
    sigVerifyWa P u s1 h = h * (s1 + u) % 2 ^ (P.p - P.q) / 2 ^ (P.l + P.r) := rfl

/-- Explicit modular-division form of `sigVerifyWb`. -/
theorem sigVerifyWb_eq_mod_div (P : SigParams) (s2 : ℕ) :
    sigVerifyWb P s2 = P.Z * s2 % 2 ^ (P.p - P.q) / 2 ^ (P.l + P.r) := rfl

/-- Evaluation of `sigVerifyWb` at `0`. -/
@[simp] theorem sigVerifyWb_zero (P : SigParams) : sigVerifyWb P 0 = 0 := by
  simp [sigVerifyWb]

/-- Characterization of `sigVerify = true` as `W_a = W_b`. -/
theorem sigVerify_eq_true_iff (P : SigParams) (u h : ℕ) (sig : ℕ × ℕ) :
    sigVerify P u h sig = true ↔ sigVerifyWa P u sig.1 h = sigVerifyWb P sig.2 := by
  simp [sigVerify]

/-- Explicit modular-division form of `sigJoint`. -/
theorem sigJoint_eq_mod_div (P : SigParams) (x y h : ℕ) :
    sigJoint P x y h = h * (x + y) * P.Z % 2 ^ P.p / 2 ^ P.q := rfl

/-- Range bound on `sigJoint`: `sigJoint P x y h < 2 ^ (P.p - P.q)`. -/
theorem sigJoint_lt (P : SigParams) (x y h : ℕ) : sigJoint P x y h < 2 ^ (P.p - P.q) :=
  modDiv_lt (h * (x + y)) P.q_le_p P.Z

/-- Reduction of `sigJoint P x y h` modulo `2 ^ (P.l + P.r)`. -/
theorem sigJoint_mod_l_add_r (P : SigParams) (x y h : ℕ) :
    sigJoint P x y h % 2 ^ (P.l + P.r) = h * (x + y) * P.Z / 2 ^ P.q % 2 ^ (P.l + P.r) := by
  rw [sigJoint, modDiv_eq_div_mod _ P.q_le_p,
    Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 P.l_add_r_le_p_sub_q)]

/-- Explicit division form of `sigErrorA`. -/
theorem sigErrorA_eq_div (P : SigParams) (x y h : ℕ) :
    sigErrorA P x y h = h * (x * P.Z % 2 ^ P.q + y * P.Z % 2 ^ P.q) / 2 ^ P.q := rfl

/-- Explicit division form of `sigErrorB`. -/
theorem sigErrorB_eq_div (P : SigParams) (x y h : ℕ) :
    sigErrorB P x y h = P.Z * (h * (x + y) % 2 ^ P.q) / 2 ^ P.q := rfl

/-! ### Section 6: ModDiv Inversion Problem and Language Encoding -/

/-- Well-formed instance of the `ModDiv` inversion problem (§6, `main.tex:165-168`): given known
`n`-bit integer `a`, exponents `p > q`, witness bit-length `m ≤ n`, and target `y < 2 ^ (p - q)`,
decide whether there exists an `m`-bit integer `x < 2 ^ m` with `modDiv a p q x = y`. -/
@[ext] structure ModDivInstance where
  /-- Known multiplier `a`. -/
  a : ℕ
  /-- Target output `y`. -/
  y : ℕ
  /-- Bit length `n` of `a`. -/
  n : ℕ
  /-- Bit length `m` of the unknown `x`. -/
  m : ℕ
  /-- Upper truncation exponent `p`. -/
  p : ℕ
  /-- Lower truncation exponent `q`. -/
  q : ℕ
  /-- Paper length relation `m ≤ n` (`main.tex:177`; `main.tex:165` uses `n > m`). -/
  hm : m ≤ n
  /-- Strict exponent relation `q < p` (`main.tex:165`). -/
  hq : q < p
  /-- Bit-length bound `a < 2 ^ n`. -/
  ha : a < 2 ^ n
  /-- Target range bound `y < 2 ^ (p - q)`. -/
  hy : y < 2 ^ (p - q)

/-- Satisfiability predicate for a `ModDivInstance`: there exists `x < 2 ^ m` such that
`((a * x) % 2 ^ p) / 2 ^ q = y`. -/
@[expose] def ModDivInstance.HasSolution (I : ModDivInstance) : Prop :=
  ∃ x < 2 ^ I.m, modDiv I.a I.p I.q x = I.y

/-- Unconstrained raw tuple `(a, y, n, m, p, q)` for the Turing-machine encoding of the `ModDiv`
inversion language (`Cslib.Complexity.NP`), where `a, y` are encoded in binary (`encNat`) and the
bit-length parameters `n, m, p, q` are encoded in unary (`encUnary`). -/
abbrev RawModDivInstance : Type :=
  (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ)

/-- Canonical bit-string encoding of `RawModDivInstance`: `(a, y)` in binary (`encNat`) and
`(n, m, p, q)` in unary (`encUnary`), matching the bit-size `Θ(n + m + p)` representation of
`A` (`n` bits), `X` (`m` bits), and `Y` (`p - q` bits) in §6 (`main.tex:165,177-182`). -/
@[expose] def encRawModDiv : RawModDivInstance ↪ List Bool :=
  encPair (encPair encNat encNat)
    (encPair (encPair encUnary encUnary) (encPair encUnary encUnary))

/-- The `ModDiv` inversion decision language over `RawModDivInstance` (§6, `main.tex:165-168`):
an instance `((a, y), (n, m), (p, q))` is in `modDivLanguage` iff the parameter inequalities hold
and there exists an `m`-bit integer `x < 2 ^ m` with `modDiv a p q x = y`. -/
@[expose] def modDivLanguage : Set RawModDivInstance :=
  {inst |
    let a := inst.1.1
    let y := inst.1.2
    let n := inst.2.1.1
    let m := inst.2.1.2
    let p := inst.2.2.1
    let q := inst.2.2.2
    m ≤ n ∧ q < p ∧ a < 2 ^ n ∧ y < 2 ^ (p - q) ∧ ∃ x < 2 ^ m, modDiv a p q x = y}

/-- Embedding a well-formed `ModDivInstance` into `RawModDivInstance`. -/
@[expose] def ModDivInstance.toRaw (I : ModDivInstance) : RawModDivInstance :=
  ((I.a, I.y), (I.n, I.m), (I.p, I.q))

/-- Exact equivalence between `I.HasSolution` and membership of `I.toRaw` in `modDivLanguage`. -/
theorem ModDivInstance.toRaw_mem_modDivLanguage_iff (I : ModDivInstance) :
    I.toRaw ∈ modDivLanguage ↔ I.HasSolution := by
  simp only [modDivLanguage, Set.mem_ofPred_eq, ModDivInstance.toRaw, ModDivInstance.HasSolution]
  exact ⟨fun h => h.2.2.2.2, fun h => ⟨I.hm, I.hq, I.ha, I.hy, h⟩⟩

/-! ### Non-Degenerate Intended-Domain Witnesses -/

/-- Non-degenerate concrete `KexParams` witness (`l = 16, m = 4, p = 14, q = 6, r = 2, Z = 43691`,
`2 ^ 15 ≤ Z < 2 ^ 16`, `keyBits = 2`, `m + q + r = 12 < 14`). -/
@[expose] def sampleKexParams : KexParams where
  l := 16
  m := 4
  p := 14
  q := 6
  r := 2
  Z := 43691
  hp_le := by decide
  hq := by decide
  hp := by decide
  hZ := by decide

/-- Joint non-vacuity witness for `KexParams`: `sampleKexParams` has exact `16`-bit odd `Z`,
positive `r = 2`, and `keyBits = 2` with matching Bob/Alice keys on `X = 11`, `Y = 13`. -/
theorem kexParams_nonempty_witness :
    ∃ (P : KexParams) (x y : ℕ),
      2 ^ (P.l - 1) ≤ P.Z ∧ 0 < P.r ∧ 1 < P.keyBits ∧
      2 ^ (P.m - 1) ≤ x ∧ x < 2 ^ P.m ∧
      2 ^ (P.m - 1) ≤ y ∧ y < 2 ^ P.m ∧
      x ≠ y ∧ kexBobKey P x y = kexAliceKey P x y := by
  refine ⟨sampleKexParams, 11, 13, ?_⟩
  decide

/-- Non-degenerate concrete `SigParams` witness (`l = 4, m = 16, p = 14, q = 6, r = 2, Z = 13`,
`2 ^ 3 ≤ Z < 2 ^ 4`, `verifyBits = 2`, `l + q + r = 12 < 14`). -/
@[expose] def sampleSigParams : SigParams where
  l := 4
  m := 16
  p := 14
  q := 6
  r := 2
  Z := 13
  hp_le := by decide
  hq := by decide
  hp := by decide
  hZ := by decide

/-- Joint non-vacuity witness for `SigParams`: `sampleSigParams` has exact `4`-bit odd `Z`,
positive `r = 2`, `verifyBits =
  2`, and honest signing passes verification on exact-bit `X, Y, H`. -/
theorem sigParams_nonempty_witness :
    ∃ (P : SigParams) (x y h : ℕ),
      2 ^ (P.l - 1) ≤ P.Z ∧ 1 ≤ P.r ∧ 1 < P.verifyBits ∧
      2 ^ (P.m - 1) ≤ x ∧ x < 2 ^ P.m ∧
      2 ^ (P.m - 1) ≤ y ∧ y < 2 ^ P.m ∧
      2 ^ (P.l - 1) ≤ h ∧ h < 2 ^ P.l ∧
      sigVerify P (sigPublicKey P x) h (sigSign P x y h) = true := by
  refine ⟨sampleSigParams, 41235, 52117, 11, ?_⟩
  decide

/-- Non-degenerate concrete `ModDivInstance` witness (`n = 8, m = 4, p = 10, q = 3, a = 179,
x = 11, y = modDiv 179 10 3 11 = 118`). -/
@[expose] def sampleModDivInstance : ModDivInstance where
  a := 179
  y := modDiv 179 10 3 11
  n := 8
  m := 4
  p := 10
  q := 3
  hm := by decide
  hq := by decide
  ha := by decide
  hy := modDiv_lt 179 (by decide) 11

/-- Joint non-vacuity witness for `ModDivInstance` and `modDivLanguage`. -/
theorem modDivInstance_nonempty_witness :
    ∃ I : ModDivInstance,
      2 ^ (I.n - 1) ≤ I.a ∧ 1 < I.m ∧ 1 < I.q ∧ I.q + 2 < I.p ∧
      I.HasSolution ∧ I.toRaw ∈ modDivLanguage := by
  refine ⟨sampleModDivInstance, by decide, by decide, by decide, by decide, ?_, ?_⟩
  · exact ⟨11, by decide, rfl⟩
  · rw [ModDivInstance.toRaw_mem_modDivLanguage_iff]
    exact ⟨11, by decide, rfl⟩

end Papers.arxiv_1508_07756
