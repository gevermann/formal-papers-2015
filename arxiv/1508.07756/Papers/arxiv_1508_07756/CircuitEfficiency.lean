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

public import Cslib.Computability.Circuit.Basic
public import Cslib.Computability.Circuit.Boolean.Basic
public import Cslib.Computability.Circuit.Composition
public import CslibFrontier.Computability.Circuit.Boolean.CarryLookahead
public import CslibFrontier.Computability.Circuit.Boolean.Formula
public import CslibFrontier.Computability.Circuit.Boolean.Modular.Multiply
public import CslibFrontier.Foundations.Data.BitString.Basic
public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_1508_07756.Defs
import Cslib.Computability.Circuit.Depth
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Boolean Circuit Realization and Efficiency Analysis (§5)

Explicit Boolean circuit constructions and size, depth, and asymptotic complexity bounds for
Section 5 of Samir Bouftass, *On a new fast public key cryptosystem* (`arXiv:1508.07756`,
`main.tex:146-151`).

## Main definitions

- `Papers.arxiv_1508_07756.modDivCircuit`: Boolean circuit computing
  `F(a, x) = ((a * x) % 2 ^ p) / 2 ^ q` directly from `Cslib.Circuits.Boolean.Modular.multiply p`
  by discarding the `q` least-significant output bits (and bits `≥ p`), matching `main.tex:148`.
- `Papers.arxiv_1508_07756.kexEndToEndCircuit`: two-stage Boolean circuit computing a party's
  derived key `W` from `(Z, X, Y)` via two `modDivCircuit` evaluations.
- `Papers.arxiv_1508_07756.sigSignCircuit`, `sigVerifyCircuit`: Boolean circuits for §4 signing
  and verification using `modDivCircuit` and `Cslib.Circuits.Boolean.carryLookaheadAdd`.
- `Papers.arxiv_1508_07756.modDivCheckCircuit`: single-output De Morgan circuit checking
  `modDiv a p q x = y` for an `m`-bit input `x` (used for the explicit 3-CNF Tseitin reduction in
  `HardnessNP.lean`).

## Main results

- `Papers.arxiv_1508_07756.val_eval_modDivCircuit`: exact functional correctness of
  `modDivCircuit`.
- `Papers.arxiv_1508_07756.size_modDivCircuit_le`, `depth_modDivCircuit_le`: quadratic gate
  count `≤ 63 * (p + 1) ^ 2` (`O(p ^ 2)`) and logarithmic depth `≤ 9 + 14 * clog 2 (p + 1)`.
- `Papers.arxiv_1508_07756.size_kexEndToEndCircuit_le`, `size_sigSignCircuit_le`,
  `size_sigVerifyCircuit_le`: `O(p ^ 2)` gate bounds for key exchange, encryption, and digital
  signatures (`main.tex:148-150`).
- `Papers.arxiv_1508_07756.modDivCircuit_size_isBigO`, `kex_linear_speedup_over_cubic`:
  asymptotic `O(n ^ 2)` circuit complexity and `O(n)` speedup relative to `O(n ^ 3)` modular
  exponentiation (`main.tex:148-149`).
- `Papers.arxiv_1508_07756.eval_modDivCheckCircuit_eq_true_iff`,
  `size_modDivCheckCircuit_le`: exact soundness and quadratic size of the `ModDiv` checker circuit.
-/

public section

namespace Papers.arxiv_1508_07756

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Asymptotics Filter

/-! ### Bit-Slice Semantics and Core `ModDiv` Circuit -/

/-- Discarding the `q` least-significant bits of a `p`-bit string computes integer division by
`2 ^ q`. -/
theorem val_equivFin_dropLowBits {p q : ℕ} (hq : q ≤ p) (x : BitString p) :
    (BitString.equivFin (p - q) (fun i : Fin (p - q) => x ⟨q + i.val, by omega⟩) : ℕ) =
      (BitString.equivFin p x : ℕ) / 2 ^ q := by
  have hp : p = q + (p - q) := (Nat.add_sub_of_le hq).symm
  let lo : BitString q := fun i => x ⟨i.val, by omega⟩
  let hi : BitString (p - q) := fun i => x ⟨q + i.val, by omega⟩
  have hsum :
      (BitString.equivFin p x : ℕ) =
        (BitString.equivFin q lo : ℕ) + (BitString.equivFin (p - q) hi : ℕ) * 2 ^ q := by
    rw [BitString.val_equivFin_eq_sum, BitString.val_equivFin_eq_sum,
      BitString.val_equivFin_eq_sum, Finset.sum_mul]
    have hsplit :
        (∑ i : Fin p, (x i).toNat * 2 ^ i.val) =
          (∑ i : Fin (q + (p - q)),
            (x ⟨i.val, by omega⟩).toNat * 2 ^ i.val) := by
      refine Finset.sum_equiv (finCongr hp) (by simp) (fun i _ => ?_)
      simp [finCongr]
    rw [hsplit, Fin.sum_univ_add]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hi, Fin.val_natAdd]
    rw [Nat.pow_add]
    ring
  have hlo : (BitString.equivFin q lo : ℕ) < 2 ^ q := (BitString.equivFin q lo).isLt
  rw [hsum, Nat.add_mul_div_right _ _ (Nat.two_pow_pos q), Nat.div_eq_of_lt hlo, zero_add]

/-- Discarding output wires never increases circuit depth. -/
theorem depth_comapOutputs_le {σ : Signature} {n m m' : ℕ}
    (c : Circuit σ n m) (f : Fin m' → Fin m) :
    (c.comapOutputs f).depth ≤ c.depth := by
  rw [Circuit.depth_le_iff]
  intro j
  exact c.outputDepths_le_depth (f j)

/-- Boolean circuit computing `modDiv a p q b = ((a * b) % 2 ^ p) / 2 ^ q` (§5, `main.tex:148`):
built directly from `Cslib.Circuits.Boolean.Modular.multiply p` (which already discards leftmost
bits `≥ p`) by discarding the `q` rightmost output wires via `Circuit.comapOutputs`. -/
@[expose] def modDivCircuit (p q : ℕ) (hq : q ≤ p) : Circuit signature (p + p) (p - q) :=
  (Modular.multiply p).comapOutputs (fun i : Fin (p - q) => ⟨q + i.val, by omega⟩)

/-- Exact functional correctness of `modDivCircuit`: evaluating on `Fin.append a b` computes
`modDiv (val a) p q (val b)`. -/
theorem val_eval_modDivCircuit {p q : ℕ} (hq : q ≤ p) (a b : BitString p) :
    (BitString.equivFin (p - q)
        ((modDivCircuit p q hq).eval interpretation (Fin.append a b)) : ℕ) =
      modDiv (BitString.equivFin p a : ℕ) p q (BitString.equivFin p b : ℕ) := by
  simp only [modDivCircuit, Circuit.eval_comapOutputs, Function.comp_def]
  rw [val_equivFin_dropLowBits hq, Modular.val_eval_multiply, ← modDiv_eq_mod_div]

/-- Quadratic gate-count bound for `modDivCircuit` (§5, `main.tex:148`):
`(modDivCircuit p q hq).size ≤ 63 * (p + 1) ^ 2`. -/
theorem size_modDivCircuit_le {p q : ℕ} (hq : q ≤ p) :
    (modDivCircuit p q hq).size ≤ 63 * (p + 1) ^ 2 := by
  simpa [modDivCircuit] using Modular.size_multiply_le p

/-- Logarithmic depth bound for `modDivCircuit`. -/
theorem depth_modDivCircuit_le {p q : ℕ} (hq : q ≤ p) :
    (modDivCircuit p q hq).depth ≤ 9 + 14 * Nat.clog 2 (p + 1) :=
  le_trans (depth_comapOutputs_le (Modular.multiply p) _) (Modular.depth_multiply_le p)

/-! ### Key-Exchange and Digital-Signature Circuit Constructions (§5, `main.tex:148-150`) -/

/-- Helper circuit zero-extending a `k`-bit word to a `w`-bit word (`k ≤ w`) using a single
constant-`false` gate. -/
@[expose] def zeroExtendCircuit (k w : ℕ) (_hkw : k ≤ w) : Circuit signature k w where
  size := 1
  program := Program.empty.gate ⟨Op.const false, Fin.elim0⟩
  outputs := fun i =>
    if hi : i.val < k then Wire.input ⟨i.val, hi⟩ else Wire.gate ⟨0, by decide⟩

/-- `zeroExtendCircuit` uses exactly `1` gate. -/
@[simp] theorem size_zeroExtendCircuit (k w : ℕ) (hkw : k ≤ w) :
    (zeroExtendCircuit k w hkw).size = 1 := rfl

/-- Evaluating `zeroExtendCircuit` preserves the unsigned numerical value. -/
theorem eval_zeroExtendCircuit {k w : ℕ} (hkw : k ≤ w) (x : BitString k) (i : Fin w) :
    (zeroExtendCircuit k w hkw).eval interpretation x i =
      if hi : i.val < k then x ⟨i.val, hi⟩ else false := by
  by_cases hi : i.val < k
  · simp only [hi, ↓reduceDIte]
    change (Program.empty.gate ⟨Op.const false, Fin.elim0⟩ : Program signature k 1).trace
      interpretation x
      (if hi' : i.val < k then Wire.input ⟨i.val, hi'⟩ else Wire.gate ⟨0, by decide⟩) =
      x ⟨i.val, hi⟩
    simp only [hi, ↓reduceDIte]
    rfl
  · simp only [hi, ↓reduceDIte]
    change (Program.empty.gate ⟨Op.const false, Fin.elim0⟩ : Program signature k 1).trace
      interpretation x
      (if hi' : i.val < k then Wire.input ⟨i.val, hi'⟩ else Wire.gate ⟨0, by decide⟩) =
      false
    simp only [hi, ↓reduceDIte]
    rfl

/-- Numerical value of `zeroExtendCircuit` equals the numerical value of its `k`-bit input. -/
theorem val_eval_zeroExtendCircuit {k w : ℕ} (hkw : k ≤ w) (x : BitString k) :
    (BitString.equivFin w ((zeroExtendCircuit k w hkw).eval interpretation x) : ℕ) =
      (BitString.equivFin k x : ℕ) := by
  rw [BitString.val_equivFin_eq_sum, BitString.val_equivFin_eq_sum]
  have hw : w = k + (w - k) := (Nat.add_sub_of_le hkw).symm
  have h1 :
      (∑ i : Fin w, ((zeroExtendCircuit k w hkw).eval interpretation x i).toNat * 2 ^ i.val) =
        ∑ i : Fin (k + (w - k)),
          ((zeroExtendCircuit k w hkw).eval interpretation x ⟨i.val, by omega⟩).toNat *
            2 ^ i.val := by
    refine Finset.sum_equiv (finCongr hw) (by simp) (fun i _ => ?_)
    simp [finCongr]
  rw [h1, Fin.sum_univ_add]
  have hright :
      (∑ i : Fin (w - k),
          ((zeroExtendCircuit k w hkw).eval interpretation x
            ⟨(Fin.natAdd k i).val, by omega⟩).toNat * 2 ^ (Fin.natAdd k i).val) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [eval_zeroExtendCircuit]
    simp
  rw [hright, add_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [eval_zeroExtendCircuit]
  simp

/-- Two-stage Boolean circuit computing Bob's derived key `W_a = kexDerive (X, V)` from inputs
`Z` (`p` bits), `X` (`p - q` bits), and `Y` (`p` bits):
Stage 1 computes `V = modDiv Z p q Y` (`p - q` bits); Stage 2 computes
`W_a = modDiv V (p - q) (m + r) X` (`p - q - (m + r)` bits). -/
@[expose] def kexEndToEndCircuit (p q m r : ℕ) (hq : q ≤ p) (hmr : m + r ≤ p - q) :
    Circuit signature (p + ((p - q) + p)) (p - q - (m + r)) :=
  let stage1V : Circuit signature (p + ((p - q) + p)) (p - q) :=
    (modDivCircuit p q hq).mapInputs (fun i : Fin (p + p) =>
      i.addCases (fun iZ => Fin.castAdd ((p - q) + p) iZ)
        (fun iY => Fin.natAdd p (Fin.natAdd (p - q) iY)))
  let passX : Circuit signature (p + ((p - q) + p)) (p - q) :=
    Circuit.wiring signature (fun iX => Fin.natAdd p (Fin.castAdd p iX))
  let stage1Out : Circuit signature (p + ((p - q) + p)) ((p - q) + (p - q)) :=
    stage1V.append passX
  (modDivCircuit (p - q) (m + r) hmr).comp stage1Out

/-- Exact functional correctness of `kexEndToEndCircuit`: on inputs `(Z, X, Y)`, it computes
`modDiv (modDiv Z p q Y) (p - q) (m + r) X`. -/
theorem val_eval_kexEndToEndCircuit {p q m r : ℕ} (hq : q ≤ p) (hmr : m + r ≤ p - q)
    (z y : BitString p) (x : BitString (p - q)) :
    (BitString.equivFin (p - q - (m + r))
        ((kexEndToEndCircuit p q m r hq hmr).eval interpretation
          (Fin.append z (Fin.append x y))) : ℕ) =
      modDiv (modDiv (BitString.equivFin p z : ℕ) p q (BitString.equivFin p y : ℕ))
        (p - q) (m + r) (BitString.equivFin (p - q) x : ℕ) := by
  simp only [kexEndToEndCircuit, Circuit.eval_comp, Circuit.eval_append, Circuit.eval_mapInputs,
    Circuit.eval_wiring]
  rw [val_eval_modDivCircuit hmr]
  have hin1 :
      (Fin.append z (Fin.append x y) ∘
        fun i : Fin (p + p) =>
          i.addCases (fun iZ => Fin.castAdd ((p - q) + p) iZ)
            (fun iY => Fin.natAdd p (Fin.natAdd (p - q) iY))) =
        Fin.append z y := by
    funext i
    induction i using Fin.addCases with
    | left iZ => simp only [Function.comp_apply, Fin.addCases_left, Fin.append_left]
    | right iY => simp only [Function.comp_apply, Fin.addCases_right, Fin.append_right]
  have hin2 :
      (Fin.append z (Fin.append x y) ∘
        fun iX : Fin (p - q) => Fin.natAdd p (Fin.castAdd p iX)) = x := by
    funext iX
    simp only [Function.comp_apply, Fin.append_right, Fin.append_left]
  rw [hin1, hin2, val_eval_modDivCircuit hq]

/-- Quadratic gate-count bound for the two-stage key-exchange circuit (§5, `main.tex:148`):
at most `126 * (p + 1) ^ 2` gates. -/
theorem size_kexEndToEndCircuit_le {p q m r : ℕ} (hq : q ≤ p) (hmr : m + r ≤ p - q) :
    (kexEndToEndCircuit p q m r hq hmr).size ≤ 126 * (p + 1) ^ 2 := by
  have h1 := size_modDivCircuit_le hq
  have h2 := size_modDivCircuit_le hmr
  have hle : (p - q + 1) ^ 2 ≤ (p + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  change (modDivCircuit p q hq).size + 0 + (modDivCircuit (p - q) (m + r) hmr).size ≤ _
  nlinarith

/-- Boolean circuit computing a §4 digital signature `(S1, S2)` from `(Z, H, X, Y)` (`p`-bit words):
computes `S1 = modDiv Z p q Y` and `S2 = modDiv H p q ((X + Y) % 2 ^ p) = modDiv H p q (X + Y)`. -/
@[expose] def sigSignCircuit (p q : ℕ) (hq : q ≤ p) :
    Circuit signature ((p + p) + (p + p)) ((p - q) + (p - q)) :=
  let s1 : Circuit signature ((p + p) + (p + p)) (p - q) :=
    (modDivCircuit p q hq).mapInputs (fun i : Fin (p + p) =>
      i.addCases (fun iZ => Fin.castAdd (p + p) (Fin.castAdd p iZ))
        (fun iY => Fin.natAdd (p + p) (Fin.natAdd p iY)))
  let addXY : Circuit signature ((p + p) + (p + p)) p :=
    (carryLookaheadAdd p).mapInputs (fun i : Fin (p + p) => Fin.natAdd (p + p) i)
  let passH : Circuit signature ((p + p) + (p + p)) p :=
    Circuit.wiring signature (fun iH => Fin.castAdd (p + p) (Fin.natAdd p iH))
  let s2 : Circuit signature ((p + p) + (p + p)) (p - q) :=
    (modDivCircuit p q hq).comp (passH.append addXY)
  s1.append s2

/-- Exact functional correctness of `sigSignCircuit` for all `p`-bit inputs `z, h, x, y`
(even when `val x + val y ≥ 2 ^ p`, since `modDiv` depends on `x + y` only modulo `2 ^ p`). -/
theorem val_eval_sigSignCircuit {p q : ℕ} (hq : q ≤ p) (z h x y : BitString p) :
    let out := (sigSignCircuit p q hq).eval interpretation
      (Fin.append (Fin.append z h) (Fin.append x y))
    (BitString.equivFin (p - q) (BitString.fstBits out) : ℕ) =
        modDiv (BitString.equivFin p z : ℕ) p q (BitString.equivFin p y : ℕ) ∧
      (BitString.equivFin (p - q) (BitString.sndBits out) : ℕ) =
        modDiv (BitString.equivFin p h : ℕ) p q
          ((BitString.equivFin p x : ℕ) + (BitString.equivFin p y : ℕ)) := by
  dsimp only [sigSignCircuit]
  simp only [Circuit.eval_append, Circuit.eval_comp, Circuit.eval_mapInputs, Circuit.eval_wiring,
    BitString.fstBits_append, BitString.sndBits_append]
  have hin1 :
      (Fin.append (Fin.append z h) (Fin.append x y) ∘
        fun i : Fin (p + p) =>
          i.addCases (fun iZ => Fin.castAdd (p + p) (Fin.castAdd p iZ))
            (fun iY => Fin.natAdd (p + p) (Fin.natAdd p iY))) = Fin.append z y := by
    funext i
    induction i using Fin.addCases with
    | left iZ => simp only [Function.comp_apply, Fin.addCases_left, Fin.append_left]
    | right iY => simp only [Function.comp_apply, Fin.addCases_right, Fin.append_right]
  have hin2 :
      (Fin.append (Fin.append z h) (Fin.append x y) ∘
        fun iH : Fin p => Fin.castAdd (p + p) (Fin.natAdd p iH)) = h := by
    funext iH
    simp only [Function.comp_apply, Fin.append_left, Fin.append_right]
  have hin3 :
      (Fin.append (Fin.append z h) (Fin.append x y) ∘
        fun i : Fin (p + p) => Fin.natAdd (p + p) i) = Fin.append x y := by
    funext i
    simp only [Function.comp_apply, Fin.append_right]
  rw [hin1, hin2, hin3, val_eval_modDivCircuit hq, val_eval_modDivCircuit hq,
    val_eval_carryLookaheadAdd]
  refine ⟨rfl, ?_⟩
  have hh : (BitString.equivFin p h : ℕ) < 2 ^ p := (BitString.equivFin p h).isLt
  rw [← Nat.mod_eq_of_lt hh, modDiv_mod_left_right, Nat.mod_eq_of_lt hh]

/-- Quadratic gate-count bound for `sigSignCircuit` (§5, `main.tex:150`):
at most `147 * (p + 1) ^ 2` gates. -/
theorem size_sigSignCircuit_le {p q : ℕ} (hq : q ≤ p) :
    (sigSignCircuit p q hq).size ≤ 147 * (p + 1) ^ 2 := by
  have h1 := size_modDivCircuit_le hq
  have h2 := size_carryLookaheadAdd_le p
  change (modDivCircuit p q hq).size + (0 + (carryLookaheadAdd p).size +
    (modDivCircuit p q hq).size) ≤ _
  nlinarith

/-! ### Asymptotic Complexity and `O(n)` Speedup over `O(n ^ 3)` (§5, `main.tex:148-150`) -/

/-- `modDivCircuit` has `O(n ^ 2)` gate complexity (§5, `main.tex:148`). -/
theorem modDivCircuit_size_isBigO (q : ℕ → ℕ) (hq : ∀ n, q n ≤ n) :
    (fun n : ℕ => ((modDivCircuit n (q n) (hq n)).size : ℝ)) =O[atTop]
      (fun n : ℕ => (n : ℝ) ^ 2) := by
  rw [isBigO_iff]
  refine ⟨252, eventually_atTop.2 ⟨1, fun n hn => ?_⟩⟩
  have hsz : ((modDivCircuit n (q n) (hq n)).size : ℝ) ≤ 63 * ((n : ℝ) + 1) ^ 2 := by
    exact_mod_cast size_modDivCircuit_le (hq n)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hsq : ((n : ℝ) + 1) ^ 2 ≤ 4 * (n : ℝ) ^ 2 := by nlinarith
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (sq_nonneg _)]
  nlinarith

/-- Two-stage key exchange has `O(n ^ 2)` gate complexity (§5, `main.tex:148`). -/
theorem kexEndToEndCircuit_size_isBigO (q m r : ℕ → ℕ)
    (hq : ∀ n, q n ≤ n) (hmr : ∀ n, m n + r n ≤ n - q n) :
    (fun n : ℕ => ((kexEndToEndCircuit n (q n) (m n) (r n) (hq n) (hmr n)).size : ℝ)) =O[atTop]
      (fun n : ℕ => (n : ℝ) ^ 2) := by
  rw [isBigO_iff]
  refine ⟨504, eventually_atTop.2 ⟨1, fun n hn => ?_⟩⟩
  have hsz :
      ((kexEndToEndCircuit n (q n) (m n) (r n) (hq n) (hmr n)).size : ℝ) ≤
        126 * ((n : ℝ) + 1) ^ 2 := by
    exact_mod_cast size_kexEndToEndCircuit_le (hq n) (hmr n)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hsq : ((n : ℝ) + 1) ^ 2 ≤ 4 * (n : ℝ) ^ 2 := by nlinarith
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (sq_nonneg _)]
  nlinarith

/-- Factor-`O(n)` speedup relative to `O(n ^ 3)` modular exponentiation (Diffie–Hellman / RSA,
§5, `main.tex:149`): the ratio of the `O(n ^ 2)` key-exchange circuit size to `n ^ 3` is
`O(1 / n)`. -/
theorem kex_linear_speedup_over_cubic (q m r : ℕ → ℕ)
    (hq : ∀ n, q n ≤ n) (hmr : ∀ n, m n + r n ≤ n - q n) :
    (fun n : ℕ =>
      ((kexEndToEndCircuit n (q n) (m n) (r n) (hq n) (hmr n)).size : ℝ) / (n : ℝ) ^ 3) =O[atTop]
      (fun n : ℕ => (1 : ℝ) / (n : ℝ)) := by
  rw [isBigO_iff]
  refine ⟨504, eventually_atTop.2 ⟨1, fun n hn => ?_⟩⟩
  have hsz :
      ((kexEndToEndCircuit n (q n) (m n) (r n) (hq n) (hmr n)).size : ℝ) ≤
        126 * ((n : ℝ) + 1) ^ 2 := by
    exact_mod_cast size_kexEndToEndCircuit_le (hq n) (hmr n)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
  have hsq : ((n : ℝ) + 1) ^ 2 ≤ 4 * (n : ℝ) ^ 2 := by nlinarith
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  rw [div_le_iff₀ (by positivity)]
  have hcalc : (504 : ℝ) * (1 / (n : ℝ)) * (n : ℝ) ^ 3 = 504 * (n : ℝ) ^ 2 := by
    field_simp
  rw [hcalc]
  nlinarith

/-! ### Single-Output Equality-Checker Circuit for Constructive 3-CNF SAT Reduction -/

/-- Formula comparing two `w`-bit strings for bit-by-bit equality using `XNOR` and `andList`. -/
@[expose] def eqBitStringFormula (w : ℕ) : Formula signature (w + w) :=
  Formula.andList (List.ofFn fun i : Fin w =>
    Formula.or
      (Formula.and (Formula.input (Fin.castAdd w i)) (Formula.input (Fin.natAdd w i)))
      (Formula.and (Formula.not (Formula.input (Fin.castAdd w i)))
        (Formula.not (Formula.input (Fin.natAdd w i)))))

/-- `eqBitStringFormula w` evaluates to `true` iff the two `w`-bit halves are equal. -/
theorem eval_eqBitStringFormula {w : ℕ} (u v : BitString w) :
    (eqBitStringFormula w).eval interpretation (Fin.append u v) = decide (u = v) := by
  simp only [eqBitStringFormula, Formula.eval_andList]
  cases h : decide (u = v)
  · simp only [decide_eq_false_iff_not] at h
    rw [Bool.eq_false_iff]
    intro hall
    apply h
    funext i
    have hmem :
        Formula.or
          (Formula.and (Formula.input (Fin.castAdd w i)) (Formula.input (Fin.natAdd w i)))
          (Formula.and (Formula.not (Formula.input (Fin.castAdd w i)))
            (Formula.not (Formula.input (Fin.natAdd w i)))) ∈
          List.ofFn (fun j : Fin w =>
            Formula.or
              (Formula.and (Formula.input (Fin.castAdd w j)) (Formula.input (Fin.natAdd w j)))
              (Formula.and (Formula.not (Formula.input (Fin.castAdd w j)))
                (Formula.not (Formula.input (Fin.natAdd w j))))) :=
      List.mem_ofFn.2 ⟨i, rfl⟩
    have hi := List.all_eq_true.1 hall _ hmem
    simp only [Formula.eval_or, Formula.eval_and, Formula.eval_not, Formula.eval_input,
      Fin.append_left, Fin.append_right] at hi
    cases hu : u i <;> cases hv : v i <;> simp [hu, hv] at hi ⊢
  · simp only [decide_eq_true_eq] at h
    subst h
    rw [List.all_eq_true]
    intro F hF
    rcases List.mem_ofFn.1 hF with ⟨i, rfl⟩
    simp only [Formula.eval_or, Formula.eval_and, Formula.eval_not, Formula.eval_input,
      Fin.append_left, Fin.append_right]
    cases u i <;> rfl

/-- Linear size bound for `eqBitStringFormula w`: at most `6 * w + 1` gates. -/
theorem size_eqBitStringFormula_le (w : ℕ) :
    (eqBitStringFormula w).size ≤ 6 * w + 1 := by
  let l : List (Formula signature (w + w)) :=
    List.ofFn fun i : Fin w =>
      Formula.or
        (Formula.and (Formula.input (Fin.castAdd w i)) (Formula.input (Fin.natAdd w i)))
        (Formula.and (Formula.not (Formula.input (Fin.castAdd w i)))
          (Formula.not (Formula.input (Fin.natAdd w i))))
  change (Formula.andList l).size ≤ 6 * w + 1
  by_cases hl : l = []
  · rw [hl, Formula.andList_nil, Formula.size_const]
    omega
  · have hsz := Formula.size_andList_add_one hl
    have hsum : (l.map Formula.size).sum = 5 * w := by
      have hmap : l.map Formula.size = List.replicate w 5 := by
        apply List.ext_getElem
        · simp [l]
        · intro i hi1 hi2
          simp only [l, List.getElem_map, List.getElem_ofFn, List.getElem_replicate,
            Formula.size_or, Formula.size_and, Formula.size_not]
          rfl
      rw [hmap, List.sum_replicate, smul_eq_mul, mul_comm]
    have hlen : l.length = w := by simp [l]
    omega

/-- Single-output Boolean checker circuit for `ModDiv` inversion:
inputs are `(a : BitString p, y : BitString (p - q))` (prefix of length `p + (p - q)`) followed
by the unknown `k`-bit integer `x : BitString k` (`k ≤ p`). It outputs `true` iff
`modDiv (val a) p q (val x) = val y`. -/
@[expose] def modDivCheckCircuit (p q k : ℕ) (hq : q ≤ p) (hk : k ≤ p) :
    Circuit signature ((p + (p - q)) + k) 1 :=
  let passA : Circuit signature ((p + (p - q)) + k) p :=
    Circuit.wiring signature (fun iA => Fin.castAdd k (Fin.castAdd (p - q) iA))
  let extX : Circuit signature ((p + (p - q)) + k) p :=
    (zeroExtendCircuit k p hk).mapInputs (fun iX => Fin.natAdd (p + (p - q)) iX)
  let compY : Circuit signature ((p + (p - q)) + k) (p - q) :=
    (modDivCircuit p q hq).comp (passA.append extX)
  let passY : Circuit signature ((p + (p - q)) + k) (p - q) :=
    Circuit.wiring signature (fun iY => Fin.castAdd k (Fin.natAdd p iY))
  (eqBitStringFormula (p - q)).toCircuit.comp (compY.append passY)

/-- Exact functional correctness of `modDivCheckCircuit`: on input
`Fin.append (Fin.append a y) x`, output wire `0` is `true` iff
`modDiv (val a) p q (val x) = val y`. -/
theorem eval_modDivCheckCircuit_eq_true_iff {p q k : ℕ} (hq : q ≤ p) (hk : k ≤ p)
    (a : BitString p) (y : BitString (p - q)) (x : BitString k) :
    (modDivCheckCircuit p q k hq hk).eval interpretation
        (Fin.append (Fin.append a y) x) 0 = true ↔
      modDiv (BitString.equivFin p a : ℕ) p q (BitString.equivFin k x : ℕ) =
        (BitString.equivFin (p - q) y : ℕ) := by
  simp only [modDivCheckCircuit, Circuit.eval_comp, Circuit.eval_append, Circuit.eval_mapInputs,
    Circuit.eval_wiring, Formula.eval_toCircuit]
  have hinA :
      (Fin.append (Fin.append a y) x ∘
        fun iA : Fin p => Fin.castAdd k (Fin.castAdd (p - q) iA)) = a := by
    funext i; simp
  have hinX :
      (Fin.append (Fin.append a y) x ∘
        fun iX : Fin k => Fin.natAdd (p + (p - q)) iX) = x := by
    funext i; simp
  have hinY :
      (Fin.append (Fin.append a y) x ∘
        fun iY : Fin (p - q) => Fin.castAdd k (Fin.natAdd p iY)) = y := by
    funext i; simp
  rw [hinA, hinX, hinY, eval_eqBitStringFormula, decide_eq_true_eq]
  constructor
  · intro heq
    have hval := congrArg (fun b : BitString (p - q) => (BitString.equivFin (p - q) b : ℕ)) heq
    rw [val_eval_modDivCircuit hq, val_eval_zeroExtendCircuit hk] at hval
    exact hval
  · intro hval
    apply (BitString.equivFin (p - q)).injective
    apply Fin.ext
    rw [val_eval_modDivCircuit hq, val_eval_zeroExtendCircuit hk]
    exact hval

/-- Quadratic gate-count bound for `modDivCheckCircuit`: at most `63 * (p + 1) ^ 2 + 6 * p + 2`. -/
theorem size_modDivCheckCircuit_le {p q k : ℕ} (hq : q ≤ p) (hk : k ≤ p) :
    (modDivCheckCircuit p q k hq hk).size ≤ 63 * (p + 1) ^ 2 + 6 * p + 2 := by
  have h1 := size_modDivCircuit_le hq
  have h2 := size_eqBitStringFormula_le (p - q)
  simp only [modDivCheckCircuit, Circuit.size_comp, Circuit.size_append, Circuit.size_wiring,
    Circuit.mapInputs_size, size_zeroExtendCircuit, Formula.size_toCircuit]
  omega

/-- Single-output Boolean circuit for §4 digital signature verification (`main.tex:138-140,150`):
given `(w := p - q)`-bit inputs `(z, h)` and `(s1, u, s2)` and shift `d := l + r ≤ w`,
computes `W_a = modDiv h w d (s1 + u)` and `W_b = modDiv z w d s2` and outputs `true` iff
`W_a = W_b`. -/
@[expose] def sigVerifyCircuit (w d : ℕ) (hd : d ≤ w) :
    Circuit signature ((w + w) + ((w + w) + w)) 1 :=
  let passZ : Circuit signature ((w + w) + ((w + w) + w)) w :=
    Circuit.wiring signature (fun iZ => Fin.castAdd ((w + w) + w) (Fin.castAdd w iZ))
  let passH : Circuit signature ((w + w) + ((w + w) + w)) w :=
    Circuit.wiring signature (fun iH => Fin.castAdd ((w + w) + w) (Fin.natAdd w iH))
  let addS1U : Circuit signature ((w + w) + ((w + w) + w)) w :=
    (carryLookaheadAdd w).mapInputs (fun i : Fin (w + w) => Fin.natAdd (w + w) (Fin.castAdd w i))
  let passS2 : Circuit signature ((w + w) + ((w + w) + w)) w :=
    Circuit.wiring signature (fun iS2 => Fin.natAdd (w + w) (Fin.natAdd (w + w) iS2))
  let wa : Circuit signature ((w + w) + ((w + w) + w)) (w - d) :=
    (modDivCircuit w d hd).comp (passH.append addS1U)
  let wb : Circuit signature ((w + w) + ((w + w) + w)) (w - d) :=
    (modDivCircuit w d hd).comp (passZ.append passS2)
  (eqBitStringFormula (w - d)).toCircuit.comp (wa.append wb)

/-- Exact functional correctness of `sigVerifyCircuit`: output wire `0` is `true` iff
`modDiv (val h) w d (val s1 + val u) = modDiv (val z) w d (val s2)`. -/
theorem eval_sigVerifyCircuit_eq_true_iff {w d : ℕ} (hd : d ≤ w)
    (z h s1 u s2 : BitString w) :
    (sigVerifyCircuit w d hd).eval interpretation
        (Fin.append (Fin.append z h) (Fin.append (Fin.append s1 u) s2)) 0 = true ↔
      modDiv (BitString.equivFin w h : ℕ) w d
          ((BitString.equivFin w s1 : ℕ) + (BitString.equivFin w u : ℕ)) =
        modDiv (BitString.equivFin w z : ℕ) w d (BitString.equivFin w s2 : ℕ) := by
  simp only [sigVerifyCircuit, Circuit.eval_comp, Circuit.eval_append, Circuit.eval_mapInputs,
    Circuit.eval_wiring, Formula.eval_toCircuit]
  have hinZ :
      (Fin.append (Fin.append z h) (Fin.append (Fin.append s1 u) s2) ∘
        fun iZ : Fin w => Fin.castAdd ((w + w) + w) (Fin.castAdd w iZ)) = z := by
    funext i; simp
  have hinH :
      (Fin.append (Fin.append z h) (Fin.append (Fin.append s1 u) s2) ∘
        fun iH : Fin w => Fin.castAdd ((w + w) + w) (Fin.natAdd w iH)) = h := by
    funext i; simp only [Function.comp_apply, Fin.append_left, Fin.append_right]
  have hinS1U :
      (Fin.append (Fin.append z h) (Fin.append (Fin.append s1 u) s2) ∘
        fun i : Fin (w + w) => Fin.natAdd (w + w) (Fin.castAdd w i)) = Fin.append s1 u := by
    funext i; simp only [Function.comp_apply, Fin.append_right, Fin.append_left]
  have hinS2 :
      (Fin.append (Fin.append z h) (Fin.append (Fin.append s1 u) s2) ∘
        fun iS2 : Fin w => Fin.natAdd (w + w) (Fin.natAdd (w + w) iS2)) = s2 := by
    funext i; simp only [Function.comp_apply, Fin.append_right]
  rw [hinZ, hinH, hinS1U, hinS2, eval_eqBitStringFormula, decide_eq_true_eq]
  have hh : (BitString.equivFin w h : ℕ) < 2 ^ w := (BitString.equivFin w h).isLt
  constructor
  · intro heq
    have hval := congrArg (fun b : BitString (w - d) => (BitString.equivFin (w - d) b : ℕ)) heq
    rw [val_eval_modDivCircuit hd, val_eval_modDivCircuit hd, val_eval_carryLookaheadAdd,
      ← Nat.mod_eq_of_lt hh, modDiv_mod_left_right] at hval
    exact hval
  · intro hval
    apply (BitString.equivFin (w - d)).injective
    apply Fin.ext
    rw [val_eval_modDivCircuit hd, val_eval_modDivCircuit hd, val_eval_carryLookaheadAdd,
      ← Nat.mod_eq_of_lt hh, modDiv_mod_left_right]
    exact hval

/-- Quadratic gate-count bound for `sigVerifyCircuit` (§5, `main.tex:150`):
at most `153 * (w + 1) ^ 2` gates. -/
theorem size_sigVerifyCircuit_le {w d : ℕ} (hd : d ≤ w) :
    (sigVerifyCircuit w d hd).size ≤ 153 * (w + 1) ^ 2 := by
  have h1 := size_modDivCircuit_le hd
  have h2 := size_carryLookaheadAdd_le w
  have h3 := size_eqBitStringFormula_le (w - d)
  have hwd : w - d ≤ w := Nat.sub_le w d
  simp only [sigVerifyCircuit, Circuit.size_comp, Circuit.size_append, Circuit.size_wiring,
    Circuit.mapInputs_size, Formula.size_toCircuit]
  nlinarith

end Papers.arxiv_1508_07756
