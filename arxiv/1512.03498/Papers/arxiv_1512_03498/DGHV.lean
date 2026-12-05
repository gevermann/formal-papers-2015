module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Youssef Gahi, Mouhcine Guennoun, Khalil
   El-Khatib, "A Secure Database System using Homomorphic Encryption Schemes", arXiv:1512.03498,
   https://arxiv.org/abs/1512.03498. Original paper copyright (c) 2015 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Round
public import Mathlib.Data.Rat.Floor
public import Papers.arxiv_1512_03498.SqlAlgebra

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Integer Somewhat Homomorphic Encryption and Direct Encrypted SQL Evaluation (Sections IV–V)

Formalizes the Dijk–Gentry–Halevi–Vaikuntanathan / Gentry integer somewhat homomorphic
encryption scheme presented in Section IV of Gahi, Guennoun, and El-Khatib, *A Secure Database
System using Homomorphic Encryption Schemes* (`arXiv:1512.03498`,
`paper.md`, lines 110–170, 192), including squashed decryption,
exact noise-threshold soundness and sharpness (`< p / 2`), homomorphic arithmetic, and direct
non-bootstrapped evaluation of the Section III SQL `SELECT`, `UPDATE`, and `DELETE` circuits on
integer ciphertexts.

## Main definitions

* `Papers.arxiv_1512_03498.dghvN`, `dghvP`, `dghvQ`: security parameters `N = λ`, `P = λ ^ 2`,
  `Q = λ ^ 5` (`paper.md:114`).
* `Papers.arxiv_1512_03498.centeredMod`, `baseDecrypt`: symmetric remainder modulo `p` and
  base integer decryption (`paper.md:158`).
* `Papers.arxiv_1512_03498.SquashedKey`, `postProcess`, `squashedDecrypt`: sparse subset-sum
  hint `y_i ∈ [0, 2)`, Hamming-weight-`α` secret vector `s`, ciphertext post-processing
  `z_i = c · y_i mod 2`, and squashed decryption `LSB(c) ⊕ LSB(round (∑ s_i z_i))`
  (`paper.md:119–144`).
* `Papers.arxiv_1512_03498.IsValidCiphertext`: integer ciphertext `c = e + p * q` encrypting
  bit `m` with noise `|e| ≤ B`.
* `Papers.arxiv_1512_03498.encMatchIndicator`, `encDeleteTable`, `encUpdateTable`,
  `encSelectRecord`: direct evaluation of Section III SQL circuits over integer ciphertexts.

## Main results

* `fresh_noise_lt_half_secret`: for `λ ≥ 2`, fresh `N`-bit noise is strictly below `p / 2` for
  any `P`-bit secret key `p`.
* `baseDecrypt_of_isValidCiphertext`, `emod_eq_of_nonneg_noise`: correctness of base decryption
  below the `p / 2` noise threshold.
* `squashedDecrypt_correct`, `squashedDecrypt_of_isValidCiphertext_exact`, `squashedKey_exists`:
  correctness and universal existence of the squashed decryption procedure.
* `noise_threshold_sharp`: for every odd `p ≥ 3`, noise `(p + 1) / 2` causes both base and
  exact squashed decryption to fail (`paper.md:158`).
* `isValidCiphertext_add`, `isValidCiphertext_mul`, `baseDecrypt_add`, `baseDecrypt_mul`,
  `squashedDecrypt_add`, `squashedDecrypt_mul`: homomorphic addition (XOR) and multiplication
  (AND) with exact noise bounds (`paper.md:145–155`).
* `encDeleteTable_baseDecrypt_correct`, `encUpdateTable_baseDecrypt_correct`,
  `encSelectRecord_baseDecrypt_correct` (and `squashedDecrypt` counterparts): end-to-end
  correctness of executing Section III SQL operations directly on DGHV ciphertexts without
  bootstrapping whenever the explicit noise bound is strictly below `p / 2` (`paper.md:192`).
-/

public section

namespace Papers.arxiv_1512_03498

/-! ### Security Parameters (Section IV, `paper.md:114`) -/

/-- Noise bit-length parameter `N = λ` (`paper.md:114`). -/
@[expose] def dghvN (lam : ℕ) : ℕ := lam

/-- Secret-key bit-length parameter `P = λ ^ 2` (`paper.md:114`). -/
@[expose] def dghvP (lam : ℕ) : ℕ := lam ^ 2

/-- Quotient bit-length parameter `Q = λ ^ 5` (`paper.md:114`). -/
@[expose] def dghvQ (lam : ℕ) : ℕ := lam ^ 5

/-- For any security parameter `λ ≥ 2`, an `N`-bit nonnegative noise `m' < 2 ^ N` is strictly
smaller than `p / 2` for every `P`-bit secret key `p ≥ 2 ^ (P - 1)`. -/
theorem fresh_noise_lt_half_secret {lam m' p : ℕ} (hlam : 2 ≤ lam) (hm' : m' < 2 ^ dghvN lam)
    (hp : 2 ^ (dghvP lam - 1) ≤ p) : 2 * m' < p := by
  have hexp : dghvN lam + 1 ≤ dghvP lam - 1 := by
    simp only [dghvN, dghvP, sq]
    have hsq : lam + 2 ≤ lam * lam := by nlinarith
    omega
  have hpow : 2 ^ (dghvN lam + 1) ≤ 2 ^ (dghvP lam - 1) :=
    Nat.pow_le_pow_right (by omega) hexp
  have hmul : 2 * m' < 2 ^ (dghvN lam + 1) := by
    rw [pow_succ']
    omega
  exact lt_of_lt_of_le hmul (le_trans hpow hp)

/-! ### Integer Ciphertexts, Centered Remainder, and Base Decryption -/

/-- Centered (symmetric) remainder of `c` modulo `p`: `c - p * round (c / p)`. -/
@[expose] def centeredMod (p c : ℤ) : ℤ :=
  c - p * round ((c : ℚ) / (p : ℚ))

/-- Base integer decryption: parity of the centered remainder modulo `p`. -/
@[expose] def baseDecrypt (p c : ℤ) : ZMod 2 :=
  (centeredMod p c : ZMod 2)

/-- Validity predicate for a DGHV integer ciphertext (`paper.md:126–134`, `158`): `c = e + p * q`
with `e ≡ m (mod 2)` and noise magnitude `|e| ≤ B`. -/
@[expose] def IsValidCiphertext (p : ℤ) (m : ZMod 2) (B : ℕ) (c : ℤ) : Prop :=
  ∃ e q : ℤ, c = e + p * q ∧ (e : ZMod 2) = m ∧ |e| ≤ (B : ℤ)

/-- Weakening the noise bound of a valid ciphertext. -/
theorem IsValidCiphertext.mono {p : ℤ} {m : ZMod 2} {B₁ B₂ : ℕ} {c : ℤ}
    (h : IsValidCiphertext p m B₁ c) (hle : B₁ ≤ B₂) : IsValidCiphertext p m B₂ c := by
  rcases h with ⟨e, q, hceq, hem, heB⟩
  exact ⟨e, q, hceq, hem, le_trans heB (by exact_mod_cast hle)⟩

/-- When `0 < p` and `2 * |e| < p`, rounding `(e + p * q) / p` recovers `q` exactly. -/
theorem round_add_mul_div_eq {p e q : ℤ} (hp : 0 < p) (he : 2 * |e| < p) :
    round (((e + p * q : ℤ) : ℚ) / (p : ℚ)) = q := by
  have hpq : (0 : ℚ) < (p : ℚ) := by exact_mod_cast hp
  have hpne : (p : ℚ) ≠ 0 := ne_of_gt hpq
  have hsplit : ((e + p * q : ℤ) : ℚ) / (p : ℚ) = (e : ℚ) / (p : ℚ) + (q : ℚ) := by
    push_cast
    field_simp [hpne]
  rw [hsplit, round_add_intCast]
  have habs : |(e : ℚ)| < (p : ℚ) / 2 := by
    have heq : 2 * |(e : ℚ)| < (p : ℚ) := by exact_mod_cast he
    linarith
  have hbounds := abs_lt.mp habs
  have hdiv_lt : (e : ℚ) / (p : ℚ) < 1 / 2 := by
    rw [div_lt_iff₀ hpq]
    linarith
  have hdiv_gt : -(1 / 2 : ℚ) < (e : ℚ) / (p : ℚ) := by
    rw [lt_div_iff₀ hpq]
    linarith
  have hzero : round ((e : ℚ) / (p : ℚ)) = 0 :=
    round_eq_zero_iff.mpr ⟨le_of_lt hdiv_gt, hdiv_lt⟩
  rw [hzero, zero_add]

/-- Centered remainder recovers the exact noise `e` whenever `2 * |e| < p`. -/
theorem centeredMod_add_mul {p e q : ℤ} (hp : 0 < p) (he : 2 * |e| < p) :
    centeredMod p (e + p * q) = e := by
  simp only [centeredMod, round_add_mul_div_eq hp he]
  ring

/-- **Base decryption soundness (`paper.md:158`)**: any valid ciphertext with noise bound
`2 * B < p` decrypts to its plaintext bit `m`. -/
theorem baseDecrypt_of_isValidCiphertext {p : ℤ} {m : ZMod 2} {B : ℕ} {c : ℤ}
    (hp : 0 < p) (hc : IsValidCiphertext p m B c) (hB : 2 * (B : ℤ) < p) :
    baseDecrypt p c = m := by
  rcases hc with ⟨e, q, rfl, hem, heB⟩
  have he : 2 * |e| < p := by linarith
  simp only [baseDecrypt, centeredMod_add_mul hp he, hem]

/-- For nonnegative noise `0 ≤ e < p / 2`, standard Euclidean remainder `c % p` equals `e` and
its parity equals `(e : ZMod 2)` (`paper.md:158`). -/
theorem emod_eq_of_nonneg_noise {p e q : ℤ} (hp : 0 < p) (he0 : 0 ≤ e) (he : 2 * e < p) :
    (e + p * q) % p = e ∧ (((e + p * q) % p : ℤ) : ZMod 2) = (e : ZMod 2) := by
  have hlt : e < p := by linarith
  have hmod : (e + p * q) % p = e := by
    rw [Int.add_mul_emod_self_left, Int.emod_eq_of_lt he0 hlt]
  exact ⟨hmod, by rw [hmod]⟩

/-! ### Squashed Key Generation, Post-Processing, and Decryption (Section IV.A–C) -/

/-- Squashed decryption hint (`paper.md:119–123`): a vector `y : Fin β → ℚ` of rationals in
`[0, 2)` and a sparse binary secret vector `s : Fin β → Bool` of Hamming weight `α` whose
subset sum approximates `1 / p (mod 2)` with approximation error `approxErr`. -/
@[ext] structure SquashedKey (p : ℤ) (α β : ℕ) where
  /-- Public rational hint vector `y_1, …, y_β ∈ [0, 2)`. -/
  y : Fin β → ℚ
  /-- Lower bound `0 ≤ y_i`. -/
  y_nonneg : ∀ i, 0 ≤ y i
  /-- Upper bound `y_i < 2`. -/
  y_lt_two : ∀ i, y i < 2
  /-- Secret sparse subset encoded as a binary vector `s ∈ {0, 1}^β`. -/
  s : Fin β → Bool
  /-- Hamming weight of `s` equals `α`. -/
  s_weight : (Finset.univ.filter fun i ↦ s i = true).card = α
  /-- Even-integer shift `2 * shift` in the congruence `∑_{i ∈ S} y_i ≈ 1 / p (mod 2)`. -/
  shift : ℤ
  /-- Rational approximation error `δ` in `∑_{i ∈ S} y_i = 1 / p + 2 * shift + δ`. -/
  approxErr : ℚ
  /-- Subset-sum equation `∑_{i ∈ S} y_i = 1 / p + 2 * shift + approxErr`. -/
  subset_sum_eq :
    (∑ i : Fin β, if s i then y i else 0) = (1 : ℚ) / (p : ℚ) + 2 * (shift : ℚ) + approxErr

/-- Ciphertext post-processing (`paper.md:137`): `z_i = c · y_i mod 2 ∈ [0, 2)`. -/
@[expose] def postProcess {β : ℕ} (y : Fin β → ℚ) (c : ℤ) : Fin β → ℚ :=
  fun i ↦ (c : ℚ) * y i - 2 * (⌊((c : ℚ) * y i) / 2⌋ : ℤ)

/-- Every post-processed entry `z_i` is nonnegative. -/
theorem postProcess_nonneg {β : ℕ} (y : Fin β → ℚ) (c : ℤ) (i : Fin β) :
    0 ≤ postProcess y c i := by
  simp only [postProcess]
  have hle : (⌊((c : ℚ) * y i) / 2⌋ : ℚ) ≤ ((c : ℚ) * y i) / 2 := Int.floor_le _
  linarith

/-- Every post-processed entry `z_i` is strictly less than `2`. -/
theorem postProcess_lt_two {β : ℕ} (y : Fin β → ℚ) (c : ℤ) (i : Fin β) :
    postProcess y c i < 2 := by
  simp only [postProcess]
  have hlt : ((c : ℚ) * y i) / 2 < (⌊((c : ℚ) * y i) / 2⌋ : ℚ) + 1 := Int.lt_floor_add_one _
  linarith

/-- Squashed decryption (`paper.md:143`, with nearest-integer rounding of the rational sum):
`m ← LSB(c) ⊕ LSB(round (∑_i s_i · z_i))`. -/
@[expose] def squashedDecrypt {β : ℕ} (s : Fin β → Bool) (c : ℤ) (z : Fin β → ℚ) : ZMod 2 :=
  (c : ZMod 2) + (round (∑ i : Fin β, if s i then z i else 0) : ZMod 2)

private theorem sum_postProcess_eq {p : ℤ} {α β : ℕ} (sk : SquashedKey p α β)
    (hp : 0 < p) (e q : ℤ) :
    let c := e + p * q
    (∑ i : Fin β, if sk.s i then postProcess sk.y c i else 0) =
      ((q + 2 * (c * sk.shift -
        ∑ i : Fin β, if sk.s i then ⌊((c : ℚ) * sk.y i) / 2⌋ else 0) : ℤ) : ℚ) +
      ((e : ℚ) / (p : ℚ) + (c : ℚ) * sk.approxErr) := by
  intro c
  have hpne : (p : ℚ) ≠ 0 := by exact_mod_cast ne_of_gt hp
  have hterm : ∀ i : Fin β,
      (if sk.s i then postProcess sk.y c i else 0) =
        (c : ℚ) * (if sk.s i then sk.y i else 0) -
          2 * ((if sk.s i then ⌊((c : ℚ) * sk.y i) / 2⌋ else (0 : ℤ)) : ℚ) := by
    intro i
    cases sk.s i <;> simp [postProcess]
  simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [sk.subset_sum_eq]
  have hc_cast : (c : ℚ) = (e : ℚ) + (p : ℚ) * (q : ℚ) := by
    simp only [c]
    push_cast
    rfl
  push_cast
  rw [hc_cast]
  field_simp [hpne]
  ring

/-- **Squashed decryption correctness theorem (Section IV.C, `paper.md:141–144`)**:
for an odd positive secret key `p`, squashed key `sk`, and ciphertext `c = e + p * q` with
`e ≡ m (mod 2)`, squashed decryption recovers `m` whenever `|e / p + c · approxErr| < 1 / 2`. -/
theorem squashedDecrypt_correct {p : ℤ} {α β : ℕ} (sk : SquashedKey p α β)
    (hp : 0 < p) (hp_odd : (p : ZMod 2) = 1) {e q : ℤ} {m : ZMod 2}
    (hem : (e : ZMod 2) = m)
    (herr : |(e : ℚ) / (p : ℚ) + ((e + p * q : ℤ) : ℚ) * sk.approxErr| < 1 / 2) :
    squashedDecrypt sk.s (e + p * q) (postProcess sk.y (e + p * q)) = m := by
  set c : ℤ := e + p * q
  set K : ℤ := q + 2 * (c * sk.shift -
    ∑ i : Fin β, if sk.s i then ⌊((c : ℚ) * sk.y i) / 2⌋ else 0)
  set err : ℚ := (e : ℚ) / (p : ℚ) + (c : ℚ) * sk.approxErr
  have hsum : (∑ i : Fin β, if sk.s i then postProcess sk.y c i else 0) = (K : ℚ) + err :=
    sum_postProcess_eq sk hp e q
  have hbounds := abs_lt.mp herr
  have hround_err : round err = 0 :=
    round_eq_zero_iff.mpr ⟨le_of_lt (by linarith), hbounds.2⟩
  have hround_sum : round (∑ i : Fin β, if sk.s i then postProcess sk.y c i else 0) = K := by
    rw [hsum, round_intCast_add, hround_err, add_zero]
  have hK_mod : (K : ZMod 2) = (q : ZMod 2) := by
    simp only [K]
    push_cast
    have h2 : (2 : ZMod 2) = 0 := by decide
    simp [h2]
  have hc_mod : (c : ZMod 2) = m + (q : ZMod 2) := by
    simp only [c]
    push_cast
    rw [hem, hp_odd, one_mul]
  have hqq : (q : ZMod 2) + (q : ZMod 2) = 0 := by
    have h2 : (2 : ZMod 2) = 0 := by decide
    calc
      (q : ZMod 2) + (q : ZMod 2) = (2 : ZMod 2) * (q : ZMod 2) := by ring
      _ = 0 := by rw [h2, zero_mul]
  simp only [squashedDecrypt, hround_sum, hK_mod, hc_mod]
  calc
    m + (q : ZMod 2) + (q : ZMod 2) = m + ((q : ZMod 2) + (q : ZMod 2)) := add_assoc _ _ _
    _ = m := by rw [hqq, add_zero]

/-- **Exact squashed decryption soundness**: when `sk.approxErr = 0`, any valid ciphertext with
noise bound `2 * B < p` decrypts correctly via `squashedDecrypt`. -/
theorem squashedDecrypt_of_isValidCiphertext_exact {p : ℤ} {α β : ℕ} (sk : SquashedKey p α β)
    (hp : 0 < p) (hp_odd : (p : ZMod 2) = 1) (hexact : sk.approxErr = 0)
    {m : ZMod 2} {B : ℕ} {c : ℤ} (hc : IsValidCiphertext p m B c) (hB : 2 * (B : ℤ) < p) :
    squashedDecrypt sk.s c (postProcess sk.y c) = m := by
  rcases hc with ⟨e, q, rfl, hem, heB⟩
  apply squashedDecrypt_correct sk hp hp_odd hem
  rw [hexact, mul_zero, add_zero]
  have hpq : (0 : ℚ) < (p : ℚ) := by exact_mod_cast hp
  have he : 2 * |e| < p := by linarith
  have heq : 2 * |(e : ℚ)| < (p : ℚ) := by exact_mod_cast he
  rw [abs_div, abs_of_pos hpq, div_lt_iff₀ hpq]
  linarith

/-- **Existence of exact squashed keys**: for every positive integer `p` and every `1 ≤ α ≤ β`,
there exists an exact (`approxErr = 0`) `SquashedKey p α β`. -/
theorem squashedKey_exists {p : ℤ} (hp : 0 < p) {α β : ℕ} (hα : 1 ≤ α) (hαβ : α ≤ β) :
    ∃ sk : SquashedKey p α β, sk.approxErr = 0 := by
  have hpq : (0 : ℚ) < (p : ℚ) := by exact_mod_cast hp
  have hαq : (0 : ℚ) < (α : ℚ) := by exact_mod_cast (show 0 < α by omega)
  have hprod_pos : (0 : ℚ) < (α : ℚ) * (p : ℚ) := mul_pos hαq hpq
  have hprod_ge_one : (1 : ℚ) ≤ (α : ℚ) * (p : ℚ) := by
    have h1 : (1 : ℚ) ≤ (α : ℚ) := by exact_mod_cast hα
    have h2 : (1 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp
    nlinarith
  let y : Fin β → ℚ := fun i ↦ if i.val < α then 1 / ((α : ℚ) * (p : ℚ)) else 0
  let s : Fin β → Bool := fun i ↦ decide (i.val < α)
  have hcard : (Finset.univ.filter fun i : Fin β ↦ s i = true).card = α := by
    have hfilt : (Finset.univ.filter fun i : Fin β ↦ s i = true) =
        Finset.image (fun j : Fin α ↦ (⟨j.val, lt_of_lt_of_le j.isLt hαβ⟩ : Fin β))
          Finset.univ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, s,
        decide_eq_true_eq]
      constructor
      · intro hi
        exact ⟨⟨i.val, hi⟩, Fin.ext rfl⟩
      · rintro ⟨j, rfl⟩
        exact j.isLt
    rw [hfilt, Finset.card_image_of_injective]
    · simp
    · intro a b hab
      exact Fin.ext (congrArg (Fin.val (n := β)) hab)
  refine ⟨{
    y := y
    y_nonneg := fun i ↦ by
      simp only [y]
      split_ifs
      · exact div_nonneg zero_le_one (le_of_lt hprod_pos)
      · exact le_rfl
    y_lt_two := fun i ↦ by
      simp only [y]
      split_ifs
      · rw [div_lt_iff₀ hprod_pos]
        linarith
      · norm_num
    s := s
    s_weight := hcard
    shift := 0
    approxErr := 0
    subset_sum_eq := ?_
  }, rfl⟩
  have hsum : (∑ i : Fin β, if s i then y i else 0) =
      ∑ _i ∈ Finset.univ.filter (fun i : Fin β ↦ s i = true),
        (1 / ((α : ℚ) * (p : ℚ))) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [y, s]
    by_cases hi : i.val < α <;> simp [hi]
  rw [hsum, Finset.sum_const, hcard, nsmul_eq_mul]
  have hαne : (α : ℚ) ≠ 0 := ne_of_gt hαq
  have hpne : (p : ℚ) ≠ 0 := ne_of_gt hpq
  field_simp [hαne, hpne]
  ring

/-- **Sharpness of the `p / 2` noise threshold (Section IV.E, `paper.md:158`)**: for every odd
`p ≥ 3`, setting noise `e = (p + 1) / 2` (so `2 * |e| = p + 1 > p`) and `c = e` causes both
base decryption and exact squashed decryption to fail (flipping the plaintext bit). -/
theorem noise_threshold_sharp {p : ℤ} {α β : ℕ} (hp3 : 3 ≤ p) (hp_odd : (p : ZMod 2) = 1)
    (sk : SquashedKey p α β) (hexact : sk.approxErr = 0) :
    let e : ℤ := (p + 1) / 2
    2 * |e| = p + 1 ∧
    baseDecrypt p e ≠ (e : ZMod 2) ∧
    squashedDecrypt sk.s e (postProcess sk.y e) ≠ (e : ZMod 2) := by
  intro e
  have hp_pos : 0 < p := by omega
  have hp_dvd : (2 : ℤ) ∣ (p + 1) := by
    have h0 : ((p + 1 : ℤ) : ZMod 2) = 0 := by
      push_cast
      rw [hp_odd]
      decide
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd (p + 1) 2).mp h0
  have he2 : 2 * e = p + 1 := Int.mul_ediv_cancel' hp_dvd
  have he_nonneg : 0 ≤ e := by omega
  have habs_eq : 2 * |e| = p + 1 := by rw [abs_of_nonneg he_nonneg, he2]
  have hpq : (0 : ℚ) < (p : ℚ) := by exact_mod_cast hp_pos
  have heq_rat : 2 * (e : ℚ) = (p : ℚ) + 1 := by exact_mod_cast he2
  have hdiv_ge : (1 : ℚ) - 1 / 2 ≤ (e : ℚ) / (p : ℚ) := by
    rw [le_div_iff₀ hpq]
    linarith
  have hdiv_lt : (e : ℚ) / (p : ℚ) < (1 : ℚ) + 1 / 2 := by
    have hp3q : (3 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp3
    rw [div_lt_iff₀ hpq]
    linarith
  have hround_one : round ((e : ℚ) / (p : ℚ)) = 1 :=
    round_eq_iff.mpr ⟨hdiv_ge, hdiv_lt⟩
  have hbase : baseDecrypt p e ≠ (e : ZMod 2) := by
    simp only [baseDecrypt, centeredMod, hround_one, mul_one]
    push_cast
    rw [hp_odd]
    intro h
    have : (-1 : ZMod 2) = 0 := by
      have h' := congrArg (fun x : ZMod 2 ↦ x - (e : ZMod 2)) h
      simp at h'
    exact absurd this (by decide)
  have hsquash : squashedDecrypt sk.s e (postProcess sk.y e) ≠ (e : ZMod 2) := by
    have hsum := sum_postProcess_eq sk hp_pos e 0
    simp only [mul_zero, add_zero, hexact] at hsum
    set A : ℤ := 2 * (e * sk.shift -
      ∑ i : Fin β, if sk.s i then ⌊((e : ℚ) * sk.y i) / 2⌋ else 0)
    have hround_sum : round (∑ i : Fin β, if sk.s i then postProcess sk.y e i else 0) = A + 1 := by
      rw [hsum, zero_add, round_intCast_add, hround_one]
    have hA_mod : (A : ZMod 2) = 0 := by
      simp only [A]
      push_cast
      have h2 : (2 : ZMod 2) = 0 := by decide
      simp [h2]
    simp only [squashedDecrypt, hround_sum]
    push_cast
    rw [hA_mod, zero_add]
    intro h
    have : (1 : ZMod 2) = 0 := by
      have h' := congrArg (fun x : ZMod 2 ↦ x - (e : ZMod 2)) h
      simp at h'
    exact absurd this (by decide)
  exact ⟨habs_eq, hbase, hsquash⟩

/-! ### Homomorphic Arithmetic Operations (Section IV.D, `paper.md:145–155`) -/

/-- The constant `0` is a valid ciphertext of `0` with noise bound `0`. -/
theorem isValidCiphertext_zero (p : ℤ) : IsValidCiphertext p 0 0 0 :=
  ⟨0, 0, by ring, rfl, by simp⟩

/-- The constant `1` is a valid ciphertext of `1` with noise bound `1`. -/
theorem isValidCiphertext_one (p : ℤ) : IsValidCiphertext p 1 1 1 :=
  ⟨1, 0, by ring, rfl, by simp⟩

/-- **Homomorphic addition (`paper.md:151`)**: adding two ciphertexts adds their plaintexts
modulo `2` (XOR) and adds their noise bounds. -/
theorem isValidCiphertext_add {p : ℤ} {m₁ m₂ : ZMod 2} {B₁ B₂ : ℕ} {c₁ c₂ : ℤ}
    (h₁ : IsValidCiphertext p m₁ B₁ c₁) (h₂ : IsValidCiphertext p m₂ B₂ c₂) :
    IsValidCiphertext p (m₁ + m₂) (B₁ + B₂) (c₁ + c₂) := by
  rcases h₁ with ⟨e₁, q₁, rfl, hm₁, hB₁⟩
  rcases h₂ with ⟨e₂, q₂, rfl, hm₂, hB₂⟩
  refine ⟨e₁ + e₂, q₁ + q₂, by ring, ?_, ?_⟩
  · push_cast
    rw [hm₁, hm₂]
  · calc
      |e₁ + e₂| ≤ |e₁| + |e₂| := abs_add_le e₁ e₂
      _ ≤ (B₁ : ℤ) + (B₂ : ℤ) := add_le_add hB₁ hB₂
      _ = ((B₁ + B₂ : ℕ) : ℤ) := by push_cast; rfl

/-- **Homomorphic multiplication (`paper.md:150`)**: multiplying two ciphertexts multiplies their
plaintexts modulo `2` (AND) and multiplies their noise bounds. -/
theorem isValidCiphertext_mul {p : ℤ} {m₁ m₂ : ZMod 2} {B₁ B₂ : ℕ} {c₁ c₂ : ℤ}
    (h₁ : IsValidCiphertext p m₁ B₁ c₁) (h₂ : IsValidCiphertext p m₂ B₂ c₂) :
    IsValidCiphertext p (m₁ * m₂) (B₁ * B₂) (c₁ * c₂) := by
  rcases h₁ with ⟨e₁, q₁, rfl, hm₁, hB₁⟩
  rcases h₂ with ⟨e₂, q₂, rfl, hm₂, hB₂⟩
  refine ⟨e₁ * e₂, e₁ * q₂ + e₂ * q₁ + p * q₁ * q₂, by ring, ?_, ?_⟩
  · push_cast
    rw [hm₁, hm₂]
  · calc
      |e₁ * e₂| = |e₁| * |e₂| := abs_mul e₁ e₂
      _ ≤ (B₁ : ℤ) * (B₂ : ℤ) :=
        mul_le_mul hB₁ hB₂ (abs_nonneg e₂) (Nat.cast_nonneg B₁)
      _ = ((B₁ * B₂ : ℕ) : ℤ) := by push_cast; rfl

/-- Homomorphic negation `1 + c` encrypts `1 + m` with noise bound `B + 1`. -/
theorem isValidCiphertext_one_add {p : ℤ} {m : ZMod 2} {B : ℕ} {c : ℤ}
    (h : IsValidCiphertext p m B c) :
    IsValidCiphertext p (1 + m) (B + 1) (1 + c) := by
  rw [Nat.add_comm]
  exact isValidCiphertext_add (isValidCiphertext_one p) h

/-- Homomorphic finite sum over a `Finset`. -/
theorem isValidCiphertext_sum {ι : Type*} {p : ℤ} (s : Finset ι)
    (m : ι → ZMod 2) (B : ι → ℕ) (c : ι → ℤ)
    (h : ∀ i ∈ s, IsValidCiphertext p (m i) (B i) (c i)) :
    IsValidCiphertext p (∑ i ∈ s, m i) (∑ i ∈ s, B i) (∑ i ∈ s, c i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using isValidCiphertext_zero p
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.sum_insert ha]
    exact isValidCiphertext_add (h a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

/-- Homomorphic finite product over a `Finset`. -/
theorem isValidCiphertext_prod {ι : Type*} {p : ℤ} (s : Finset ι)
    (m : ι → ZMod 2) (B : ι → ℕ) (c : ι → ℤ)
    (h : ∀ i ∈ s, IsValidCiphertext p (m i) (B i) (c i)) :
    IsValidCiphertext p (∏ i ∈ s, m i) (∏ i ∈ s, B i) (∏ i ∈ s, c i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using isValidCiphertext_one p
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.prod_insert ha]
    exact isValidCiphertext_mul (h a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

/-- Base decryption of a homomorphic sum (`paper.md:151`). -/
theorem baseDecrypt_add {p : ℤ} {m₁ m₂ : ZMod 2} {B₁ B₂ : ℕ} {c₁ c₂ : ℤ}
    (hp : 0 < p) (h₁ : IsValidCiphertext p m₁ B₁ c₁) (h₂ : IsValidCiphertext p m₂ B₂ c₂)
    (hB : 2 * ((B₁ + B₂ : ℕ) : ℤ) < p) :
    baseDecrypt p (c₁ + c₂) = m₁ + m₂ :=
  baseDecrypt_of_isValidCiphertext hp (isValidCiphertext_add h₁ h₂) hB

/-- Base decryption of a homomorphic product (`paper.md:150`). -/
theorem baseDecrypt_mul {p : ℤ} {m₁ m₂ : ZMod 2} {B₁ B₂ : ℕ} {c₁ c₂ : ℤ}
    (hp : 0 < p) (h₁ : IsValidCiphertext p m₁ B₁ c₁) (h₂ : IsValidCiphertext p m₂ B₂ c₂)
    (hB : 2 * ((B₁ * B₂ : ℕ) : ℤ) < p) :
    baseDecrypt p (c₁ * c₂) = m₁ * m₂ :=
  baseDecrypt_of_isValidCiphertext hp (isValidCiphertext_mul h₁ h₂) hB

/-- Exact squashed decryption of a homomorphic sum (`paper.md:151`). -/
theorem squashedDecrypt_add {p : ℤ} {α β : ℕ} (sk : SquashedKey p α β)
    (hp : 0 < p) (hp_odd : (p : ZMod 2) = 1) (hexact : sk.approxErr = 0)
    {m₁ m₂ : ZMod 2} {B₁ B₂ : ℕ} {c₁ c₂ : ℤ}
    (h₁ : IsValidCiphertext p m₁ B₁ c₁) (h₂ : IsValidCiphertext p m₂ B₂ c₂)
    (hB : 2 * ((B₁ + B₂ : ℕ) : ℤ) < p) :
    squashedDecrypt sk.s (c₁ + c₂) (postProcess sk.y (c₁ + c₂)) = m₁ + m₂ :=
  squashedDecrypt_of_isValidCiphertext_exact sk hp hp_odd hexact
    (isValidCiphertext_add h₁ h₂) hB

/-- Exact squashed decryption of a homomorphic product (`paper.md:150`). -/
theorem squashedDecrypt_mul {p : ℤ} {α β : ℕ} (sk : SquashedKey p α β)
    (hp : 0 < p) (hp_odd : (p : ZMod 2) = 1) (hexact : sk.approxErr = 0)
    {m₁ m₂ : ZMod 2} {B₁ B₂ : ℕ} {c₁ c₂ : ℤ}
    (h₁ : IsValidCiphertext p m₁ B₁ c₁) (h₂ : IsValidCiphertext p m₂ B₂ c₂)
    (hB : 2 * ((B₁ * B₂ : ℕ) : ℤ) < p) :
    squashedDecrypt sk.s (c₁ * c₂) (postProcess sk.y (c₁ * c₂)) = m₁ * m₂ :=
  squashedDecrypt_of_isValidCiphertext_exact sk hp hp_odd hexact
    (isValidCiphertext_mul h₁ h₂) hB

/-! ### Direct Homomorphic SQL Operations on DGHV Ciphertexts (Sections III–V) -/

/-- Encrypted column projection of an integer-ciphertext table `T`. -/
@[expose] def encColBits {m w colWidth : ℕ} (T : Fin m → Fin w → ℤ)
    (col : Fin colWidth → Fin w) (r : Fin m) : Fin colWidth → ℤ :=
  fun i ↦ T r (col i)

/-- Encrypted match indicator (`paper.md:60`) evaluated directly on DGHV integer ciphertexts:
`∏ i, (1 + c i + v i)`. -/
@[expose] def encMatchIndicator {colWidth : ℕ} (c v : Fin colWidth → ℤ) : ℤ :=
  ∏ i : Fin colWidth, (1 + c i + v i)

/-- Noise upper bound for `encMatchIndicator` with per-bit noise bounds `B₁` and `B₂`. -/
@[expose] def matchNoise (colWidth B₁ B₂ : ℕ) : ℕ :=
  (1 + B₁ + B₂) ^ colWidth

/-- `encMatchIndicator` is a valid ciphertext of `matchIndicator` with noise bound
`(1 + B₁ + B₂) ^ colWidth`. -/
theorem encMatchIndicator_valid {p : ℤ} {colWidth B₁ B₂ : ℕ}
    {c_plain v_plain : Fin colWidth → ZMod 2} {c_enc v_enc : Fin colWidth → ℤ}
    (hc : ∀ i, IsValidCiphertext p (c_plain i) B₁ (c_enc i))
    (hv : ∀ i, IsValidCiphertext p (v_plain i) B₂ (v_enc i)) :
    IsValidCiphertext p (matchIndicator c_plain v_plain) (matchNoise colWidth B₁ B₂)
      (encMatchIndicator c_enc v_enc) := by
  have hprod := isValidCiphertext_prod (Finset.univ : Finset (Fin colWidth))
    (fun i ↦ 1 + c_plain i + v_plain i)
    (fun _ ↦ 1 + B₁ + B₂)
    (fun i ↦ 1 + c_enc i + v_enc i)
    (fun i _ ↦ isValidCiphertext_add
      (isValidCiphertext_add (isValidCiphertext_one p) (hc i)) (hv i))
  rw [matchIndicator_eq_prod]
  simpa [encMatchIndicator, matchNoise] using hprod

/-- Encrypted `DELETE` (`paper.md:107`) evaluated directly on DGHV integer ciphertexts. -/
@[expose] def encDeleteTable {m w colWidth : ℕ} (T : Fin m → Fin w → ℤ)
    (col : Fin colWidth → Fin w) (v : Fin colWidth → ℤ) : Fin m → Fin w → ℤ :=
  fun r j ↦ (1 + encMatchIndicator (encColBits T col r) v) * T r j

/-- Noise bound for `encDeleteTable` when every input ciphertext has noise `≤ B`. -/
@[expose] def deleteNoise (colWidth B : ℕ) : ℕ :=
  (matchNoise colWidth B B + 1) * B

/-- Every bit of `encDeleteTable` is a valid ciphertext of `deleteTable` with noise bound
`deleteNoise colWidth B`. -/
theorem encDeleteTable_valid {p : ℤ} {m w colWidth B : ℕ}
    {T_plain : Fin m → Fin w → ZMod 2} {T_enc : Fin m → Fin w → ℤ}
    (col : Fin colWidth → Fin w)
    {v_plain : Fin colWidth → ZMod 2} {v_enc : Fin colWidth → ℤ}
    (hT : ∀ r j, IsValidCiphertext p (T_plain r j) B (T_enc r j))
    (hv : ∀ i, IsValidCiphertext p (v_plain i) B (v_enc i)) (r : Fin m) (j : Fin w) :
    IsValidCiphertext p (deleteTable T_plain col v_plain r j) (deleteNoise colWidth B)
      (encDeleteTable T_enc col v_enc r j) :=
  isValidCiphertext_mul
    (isValidCiphertext_one_add (encMatchIndicator_valid (fun i ↦ hT r (col i)) hv))
    (hT r j)

/-- **End-to-end encrypted `DELETE` correctness (base decryption)** without bootstrapping. -/
theorem encDeleteTable_baseDecrypt_correct {p : ℤ} {m w colWidth B : ℕ}
    (hp : 0 < p) {T_plain : Fin m → Fin w → ZMod 2} {T_enc : Fin m → Fin w → ℤ}
    (col : Fin colWidth → Fin w)
    {v_plain : Fin colWidth → ZMod 2} {v_enc : Fin colWidth → ℤ}
    (hT : ∀ r j, IsValidCiphertext p (T_plain r j) B (T_enc r j))
    (hv : ∀ i, IsValidCiphertext p (v_plain i) B (v_enc i))
    (hB : 2 * (deleteNoise colWidth B : ℤ) < p) (r : Fin m) :
    (fun j ↦ baseDecrypt p (encDeleteTable T_enc col v_enc r j)) =
      deleteTable T_plain col v_plain r := by
  funext j
  exact baseDecrypt_of_isValidCiphertext hp (encDeleteTable_valid col hT hv r j) hB

/-- **End-to-end encrypted `DELETE` correctness (exact squashed decryption)**. -/
theorem encDeleteTable_squashedDecrypt_correct {p : ℤ} {α β m w colWidth B : ℕ}
    (sk : SquashedKey p α β) (hp : 0 < p) (hp_odd : (p : ZMod 2) = 1)
    (hexact : sk.approxErr = 0)
    {T_plain : Fin m → Fin w → ZMod 2} {T_enc : Fin m → Fin w → ℤ}
    (col : Fin colWidth → Fin w)
    {v_plain : Fin colWidth → ZMod 2} {v_enc : Fin colWidth → ℤ}
    (hT : ∀ r j, IsValidCiphertext p (T_plain r j) B (T_enc r j))
    (hv : ∀ i, IsValidCiphertext p (v_plain i) B (v_enc i))
    (hB : 2 * (deleteNoise colWidth B : ℤ) < p) (r : Fin m) :
    (fun j ↦ squashedDecrypt sk.s (encDeleteTable T_enc col v_enc r j)
      (postProcess sk.y (encDeleteTable T_enc col v_enc r j))) =
      deleteTable T_plain col v_plain r := by
  funext j
  exact squashedDecrypt_of_isValidCiphertext_exact sk hp hp_odd hexact
    (encDeleteTable_valid col hT hv r j) hB

/-- Encrypted `UPDATE` (`paper.md:101`) evaluated directly on DGHV integer ciphertexts. -/
@[expose] def encUpdateTable {m w colWidth : ℕ} (T : Fin m → Fin w → ℤ)
    (col : Fin colWidth → Fin w) (v : Fin colWidth → ℤ) (U : Fin w → ℤ) : Fin m → Fin w → ℤ :=
  fun r j ↦
    (1 + encMatchIndicator (encColBits T col r) v) * T r j +
      encMatchIndicator (encColBits T col r) v * U j

/-- Noise bound for `encUpdateTable` when every input ciphertext has noise `≤ B`. -/
@[expose] def updateNoise (colWidth B : ℕ) : ℕ :=
  (matchNoise colWidth B B + 1) * B + matchNoise colWidth B B * B

/-- Every bit of `encUpdateTable` is a valid ciphertext of `updateTable` with noise bound
`updateNoise colWidth B`. -/
theorem encUpdateTable_valid {p : ℤ} {m w colWidth B : ℕ}
    {T_plain : Fin m → Fin w → ZMod 2} {T_enc : Fin m → Fin w → ℤ}
    (col : Fin colWidth → Fin w)
    {v_plain : Fin colWidth → ZMod 2} {v_enc : Fin colWidth → ℤ}
    {U_plain : Fin w → ZMod 2} {U_enc : Fin w → ℤ}
    (hT : ∀ r j, IsValidCiphertext p (T_plain r j) B (T_enc r j))
    (hv : ∀ i, IsValidCiphertext p (v_plain i) B (v_enc i))
    (hU : ∀ j, IsValidCiphertext p (U_plain j) B (U_enc j)) (r : Fin m) (j : Fin w) :
    IsValidCiphertext p (updateTable T_plain col v_plain U_plain r j) (updateNoise colWidth B)
      (encUpdateTable T_enc col v_enc U_enc r j) :=
  isValidCiphertext_add
    (isValidCiphertext_mul
      (isValidCiphertext_one_add (encMatchIndicator_valid (fun i ↦ hT r (col i)) hv))
      (hT r j))
    (isValidCiphertext_mul (encMatchIndicator_valid (fun i ↦ hT r (col i)) hv) (hU j))

/-- **End-to-end encrypted `UPDATE` correctness (base decryption)** without bootstrapping. -/
theorem encUpdateTable_baseDecrypt_correct {p : ℤ} {m w colWidth B : ℕ}
    (hp : 0 < p) {T_plain : Fin m → Fin w → ZMod 2} {T_enc : Fin m → Fin w → ℤ}
    (col : Fin colWidth → Fin w)
    {v_plain : Fin colWidth → ZMod 2} {v_enc : Fin colWidth → ℤ}
    {U_plain : Fin w → ZMod 2} {U_enc : Fin w → ℤ}
    (hT : ∀ r j, IsValidCiphertext p (T_plain r j) B (T_enc r j))
    (hv : ∀ i, IsValidCiphertext p (v_plain i) B (v_enc i))
    (hU : ∀ j, IsValidCiphertext p (U_plain j) B (U_enc j))
    (hB : 2 * (updateNoise colWidth B : ℤ) < p) (r : Fin m) :
    (fun j ↦ baseDecrypt p (encUpdateTable T_enc col v_enc U_enc r j)) =
      updateTable T_plain col v_plain U_plain r := by
  funext j
  exact baseDecrypt_of_isValidCiphertext hp (encUpdateTable_valid col hT hv hU r j) hB

/-- **End-to-end encrypted `UPDATE` correctness (exact squashed decryption)**. -/
theorem encUpdateTable_squashedDecrypt_correct {p : ℤ} {α β m w colWidth B : ℕ}
    (sk : SquashedKey p α β) (hp : 0 < p) (hp_odd : (p : ZMod 2) = 1)
    (hexact : sk.approxErr = 0)
    {T_plain : Fin m → Fin w → ZMod 2} {T_enc : Fin m → Fin w → ℤ}
    (col : Fin colWidth → Fin w)
    {v_plain : Fin colWidth → ZMod 2} {v_enc : Fin colWidth → ℤ}
    {U_plain : Fin w → ZMod 2} {U_enc : Fin w → ℤ}
    (hT : ∀ r j, IsValidCiphertext p (T_plain r j) B (T_enc r j))
    (hv : ∀ i, IsValidCiphertext p (v_plain i) B (v_enc i))
    (hU : ∀ j, IsValidCiphertext p (U_plain j) B (U_enc j))
    (hB : 2 * (updateNoise colWidth B : ℤ) < p) (r : Fin m) :
    (fun j ↦ squashedDecrypt sk.s (encUpdateTable T_enc col v_enc U_enc r j)
      (postProcess sk.y (encUpdateTable T_enc col v_enc U_enc r j))) =
      updateTable T_plain col v_plain U_plain r := by
  funext j
  exact squashedDecrypt_of_isValidCiphertext_exact sk hp hp_odd hexact
    (encUpdateTable_valid col hT hv hU r j) hB

/-! ### Encrypted Ripple-Carry Counter and Blind `SELECT` over DGHV Ciphertexts -/

/-- Carry bits for encrypted ripple-carry increment over `ℤ` ciphertexts. -/
@[expose] def encIncCarry {k : ℕ} (a : Fin k → ℤ) (b : ℤ) : Fin (k + 1) → ℤ :=
  Fin.induction b (fun i c ↦ a i * c)

/-- Encrypted `k`-bit ripple-carry increment over `ℤ` ciphertexts. -/
@[expose] def encInc {k : ℕ} (a : Fin k → ℤ) (b : ℤ) : Fin k → ℤ :=
  fun i ↦ a i + encIncCarry a b i.castSucc

/-- Noise bound for one encrypted ripple-carry increment step. -/
@[expose] def incNoise (k A B : ℕ) : ℕ :=
  A + max A 1 ^ k * B

private theorem encIncCarry_valid {p : ℤ} {k A B : ℕ}
    {a_plain : Fin k → ZMod 2} {a_enc : Fin k → ℤ}
    {b_plain : ZMod 2} {b_enc : ℤ}
    (ha : ∀ i, IsValidCiphertext p (a_plain i) A (a_enc i))
    (hb : IsValidCiphertext p b_plain B b_enc) (i : Fin (k + 1)) :
    IsValidCiphertext p (incCarryZMod2 a_plain b_plain i) (A ^ i.val * B)
      (encIncCarry a_enc b_enc i) := by
  induction i using Fin.induction with
  | zero =>
    simpa [encIncCarry, incCarryZMod2_zero] using hb
  | succ j ih =>
    have hmul := isValidCiphertext_mul (ha j) ih
    have hpow : A * (A ^ j.val * B) = A ^ (j.val + 1) * B := by ring
    simpa [encIncCarry, incCarryZMod2_succ, hpow] using hmul

/-- `encInc` produces valid ciphertexts of `incZMod2` with noise bound `incNoise k A B`. -/
theorem encInc_valid {p : ℤ} {k A B : ℕ}
    {a_plain : Fin k → ZMod 2} {a_enc : Fin k → ℤ}
    {b_plain : ZMod 2} {b_enc : ℤ}
    (ha : ∀ i, IsValidCiphertext p (a_plain i) A (a_enc i))
    (hb : IsValidCiphertext p b_plain B b_enc) (i : Fin k) :
    IsValidCiphertext p (incZMod2 a_plain b_plain i) (incNoise k A B)
      (encInc a_enc b_enc i) := by
  have hstep := isValidCiphertext_add (ha i) (encIncCarry_valid ha hb i.castSucc)
  apply hstep.mono
  simp only [incNoise, Fin.val_castSucc]
  have h1 : A ^ i.val ≤ max A 1 ^ i.val := Nat.pow_le_pow_left (le_max_left A 1) i.val
  have h2 : max A 1 ^ i.val ≤ max A 1 ^ k :=
    Nat.pow_le_pow_right (le_max_right A 1) (le_of_lt i.isLt)
  exact Nat.add_le_add_left (Nat.mul_le_mul_right B (le_trans h1 h2)) A

/-- Encrypted running binary prefix match sum `S_R` over DGHV integer ciphertexts. -/
@[expose] def encPrefixSum {m w colWidth : ℕ} (countBits : ℕ) (T : Fin m → Fin w → ℤ)
    (col : Fin colWidth → Fin w) (v : Fin colWidth → ℤ) :
    (t : ℕ) → t ≤ m → (Fin countBits → ℤ)
  | 0, _ => fun _ ↦ 0
  | t + 1, ht =>
    encInc (encPrefixSum countBits T col v t (Nat.le_of_succ_le ht))
      (encMatchIndicator (encColBits T col ⟨t, ht⟩) v)

/-- Recursive noise bound after `t` rows of `encPrefixSum`. -/
@[expose] def prefixNoise (countBits indNoise : ℕ) : ℕ → ℕ
  | 0 => 0
  | t + 1 => incNoise countBits (prefixNoise countBits indNoise t) indNoise

private theorem prefixNoise_mono (countBits indNoise : ℕ) {t₁ t₂ : ℕ} (h : t₁ ≤ t₂) :
    prefixNoise countBits indNoise t₁ ≤ prefixNoise countBits indNoise t₂ := by
  induction h with
  | refl => exact le_rfl
  | @step k _ ih =>
    exact le_trans ih (Nat.le_add_right _ _)

/-- `encPrefixSum` produces valid ciphertexts of `prefixSumZMod2` with noise bound
`prefixNoise countBits (matchNoise colWidth B B) t`. -/
theorem encPrefixSum_valid {p : ℤ} {m w colWidth B : ℕ} (countBits : ℕ)
    {T_plain : Fin m → Fin w → ZMod 2} {T_enc : Fin m → Fin w → ℤ}
    (col : Fin colWidth → Fin w)
    {v_plain : Fin colWidth → ZMod 2} {v_enc : Fin colWidth → ℤ}
    (hT : ∀ r j, IsValidCiphertext p (T_plain r j) B (T_enc r j))
    (hv : ∀ i, IsValidCiphertext p (v_plain i) B (v_enc i))
    (t : ℕ) (ht : t ≤ m) (i : Fin countBits) :
    IsValidCiphertext p (prefixSumZMod2 countBits T_plain col v_plain t ht i)
      (prefixNoise countBits (matchNoise colWidth B B) t)
      (encPrefixSum countBits T_enc col v_enc t ht i) := by
  induction t generalizing i with
  | zero =>
    exact isValidCiphertext_zero p
  | succ t ih =>
    exact encInc_valid
      (fun j ↦ ih (Nat.le_of_succ_le ht) j)
      (encMatchIndicator_valid (fun j ↦ hT ⟨t, ht⟩ (col j)) hv)
      i

/-- Encrypted `n`-th match indicator `I'_R` (`paper.md:73`) over DGHV integer ciphertexts. -/
@[expose] def encNthMatchIndicator {m w colWidth countBits : ℕ} (T : Fin m → Fin w → ℤ)
    (col : Fin colWidth → Fin w) (v : Fin colWidth → ℤ) (η : Fin countBits → ℤ) (r : Fin m) : ℤ :=
  encMatchIndicator (encColBits T col r) v *
    encMatchIndicator η (encPrefixSum countBits T col v (r.val + 1) r.isLt)

/-- Encrypted `SELECT` record `R_S = ∑_r I'_r · R_r` (`paper.md:79–92`) over DGHV ciphertexts. -/
@[expose] def encSelectRecord {m w colWidth countBits : ℕ} (T : Fin m → Fin w → ℤ)
    (col : Fin colWidth → Fin w) (v : Fin colWidth → ℤ) (η : Fin countBits → ℤ) : Fin w → ℤ :=
  fun j ↦ ∑ r : Fin m, encNthMatchIndicator T col v η r * T r j

/-- Explicit noise bound for `encSelectRecord` when all inputs have noise `≤ B`. -/
@[expose] def selectNoise (colWidth countBits m B : ℕ) : ℕ :=
  m * (matchNoise colWidth B B *
    matchNoise countBits B (prefixNoise countBits (matchNoise colWidth B B) m) * B)

/-- Every bit of `encSelectRecord` is a valid ciphertext of `selectRecord` with noise bound
`selectNoise colWidth countBits m B`. -/
theorem encSelectRecord_valid {p : ℤ} {m w colWidth countBits B : ℕ}
    {T_plain : Fin m → Fin w → ZMod 2} {T_enc : Fin m → Fin w → ℤ}
    (col : Fin colWidth → Fin w)
    {v_plain : Fin colWidth → ZMod 2} {v_enc : Fin colWidth → ℤ}
    (n : ℕ) {η_enc : Fin countBits → ℤ}
    (hT : ∀ r j, IsValidCiphertext p (T_plain r j) B (T_enc r j))
    (hv : ∀ i, IsValidCiphertext p (v_plain i) B (v_enc i))
    (hη : ∀ i, IsValidCiphertext p (natToBits countBits n i) B (η_enc i)) (j : Fin w) :
    IsValidCiphertext p (selectRecord countBits T_plain col v_plain n j)
      (selectNoise colWidth countBits m B)
      (encSelectRecord T_enc col v_enc η_enc j) := by
  let P_B := prefixNoise countBits (matchNoise colWidth B B) m
  let rowB := matchNoise colWidth B B * matchNoise countBits B P_B * B
  have hrow : ∀ r : Fin m,
      IsValidCiphertext p (maskedRecord countBits T_plain col v_plain n r j) rowB
        (encNthMatchIndicator T_enc col v_enc η_enc r * T_enc r j) := by
    intro r
    have hpref : ∀ i : Fin countBits,
        IsValidCiphertext p (natToBits countBits (prefixMatchCount T_plain col v_plain r) i) P_B
          (encPrefixSum countBits T_enc col v_enc (r.val + 1) r.isLt i) := by
      intro i
      rw [← prefixSumZMod2_eq_natToBits countBits T_plain col v_plain r]
      exact (encPrefixSum_valid countBits col hT hv (r.val + 1) r.isLt i).mono
        (prefixNoise_mono countBits (matchNoise colWidth B B) r.isLt)
    have hI' : IsValidCiphertext p (nthMatchIndicator countBits T_plain col v_plain n r)
        (matchNoise colWidth B B * matchNoise countBits B P_B)
        (encNthMatchIndicator T_enc col v_enc η_enc r) :=
      isValidCiphertext_mul
        (encMatchIndicator_valid (fun i ↦ hT r (col i)) hv)
        (encMatchIndicator_valid hη hpref)
    exact isValidCiphertext_mul hI' (hT r j)
  have hsum := isValidCiphertext_sum (Finset.univ : Finset (Fin m))
    (fun r ↦ maskedRecord countBits T_plain col v_plain n r j)
    (fun _ ↦ rowB)
    (fun r ↦ encNthMatchIndicator T_enc col v_enc η_enc r * T_enc r j)
    (fun r _ ↦ hrow r)
  rw [selectRecord_coord]
  simpa [encSelectRecord, selectNoise, P_B, rowB] using hsum

/-- **End-to-end encrypted `SELECT` correctness (base decryption)** without bootstrapping
(`paper.md:52–96, 192`). -/
theorem encSelectRecord_baseDecrypt_correct {p : ℤ} {m w colWidth countBits B : ℕ}
    (hp : 0 < p) {T_plain : Fin m → Fin w → ZMod 2} {T_enc : Fin m → Fin w → ℤ}
    (col : Fin colWidth → Fin w)
    {v_plain : Fin colWidth → ZMod 2} {v_enc : Fin colWidth → ℤ}
    (n : ℕ) {η_enc : Fin countBits → ℤ}
    (hT : ∀ r j, IsValidCiphertext p (T_plain r j) B (T_enc r j))
    (hv : ∀ i, IsValidCiphertext p (v_plain i) B (v_enc i))
    (hη : ∀ i, IsValidCiphertext p (natToBits countBits n i) B (η_enc i))
    (hB : 2 * (selectNoise colWidth countBits m B : ℤ) < p) :
    (fun j ↦ baseDecrypt p (encSelectRecord T_enc col v_enc η_enc j)) =
      selectRecord countBits T_plain col v_plain n := by
  funext j
  exact baseDecrypt_of_isValidCiphertext hp (encSelectRecord_valid col n hT hv hη j) hB

/-- **End-to-end encrypted `SELECT` correctness (exact squashed decryption)** without
bootstrapping (`paper.md:52–96, 141–158, 192`). -/
theorem encSelectRecord_squashedDecrypt_correct {p : ℤ} {α β m w colWidth countBits B : ℕ}
    (sk : SquashedKey p α β) (hp : 0 < p) (hp_odd : (p : ZMod 2) = 1)
    (hexact : sk.approxErr = 0)
    {T_plain : Fin m → Fin w → ZMod 2} {T_enc : Fin m → Fin w → ℤ}
    (col : Fin colWidth → Fin w)
    {v_plain : Fin colWidth → ZMod 2} {v_enc : Fin colWidth → ℤ}
    (n : ℕ) {η_enc : Fin countBits → ℤ}
    (hT : ∀ r j, IsValidCiphertext p (T_plain r j) B (T_enc r j))
    (hv : ∀ i, IsValidCiphertext p (v_plain i) B (v_enc i))
    (hη : ∀ i, IsValidCiphertext p (natToBits countBits n i) B (η_enc i))
    (hB : 2 * (selectNoise colWidth countBits m B : ℤ) < p) :
    (fun j ↦ squashedDecrypt sk.s (encSelectRecord T_enc col v_enc η_enc j)
      (postProcess sk.y (encSelectRecord T_enc col v_enc η_enc j))) =
      selectRecord countBits T_plain col v_plain n := by
  funext j
  exact squashedDecrypt_of_isValidCiphertext_exact sk hp hp_odd hexact
    (encSelectRecord_valid col n hT hv hη j) hB

end Papers.arxiv_1512_03498
