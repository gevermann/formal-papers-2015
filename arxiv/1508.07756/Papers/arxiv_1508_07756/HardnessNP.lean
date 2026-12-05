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

public import CslibFrontier.Computability.Circuit.Boolean.Tseitin
public import CslibFrontier.Computability.Complexity.Classes.NP
public import CslibFrontier.Computability.Complexity.Problems.SAT
public import CslibFrontier.Computability.Complexity.Reduction
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Words
public import CslibFrontier.Logics.Propositional.CNF
public import Papers.arxiv_1508_07756.CircuitEfficiency
public import Papers.arxiv_1508_07756.Defs
import CslibFrontier.Computability.Complexity.CookLevin.Completeness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.OfBits
import CslibFrontier.Foundations.Data.BitString.Binary
import Mathlib.Tactic.Linarith

/-!
# NP Membership and SAT Reductions for `ModDiv` Inversion (§6)

Formal Turing-machine `NP` membership, polynomial-time many-one reduction to `SAT` (via
Cook–Levin), and explicit quadratic-size 3-CNF Tseitin circuit reduction for the `ModDiv`
inversion problem in Section 6 of Samir Bouftass, *On a new fast public key cryptosystem*
(`arXiv:1508.07756`, `main.tex:155-172`).

## Main definitions

- `Papers.arxiv_1508_07756.modDivVerifier`: polynomial-time verifier checking witness `x` for
  `ModDiv` inversion.
- `Papers.arxiv_1508_07756.modDivToCNF`: explicit constructive 3-CNF Tseitin encoding of a
  `ModDivInstance` built directly from `modDivCheckCircuit`.

## Main results

- `Papers.arxiv_1508_07756.modDivVerifier_computableInPolyTime`,
  `modDivLanguage_mem_NP`: `modDivLanguage ∈ Cslib.Complexity.NP encRawModDiv`
  (§6, `main.tex:167-168`).
- `Papers.arxiv_1508_07756.modDivLanguage_polyTimeReducible_SAT`:
  `Cslib.Complexity.PolyTimeReducible encRawModDiv encCNF modDivLanguage Cslib.Complexity.SAT`
  (§6, `main.tex:170`).
- `Papers.arxiv_1508_07756.modDivToCNF_satisfiable_iff`, `modDivToCNF_is_threeCNF`,
  `length_modDivToCNF_le`: exact satisfiability equivalence, 3-CNF clause width, and quadratic
  `O(p ^ 2)` clause count for the explicit Tseitin reduction.
-/

public section

namespace Papers.arxiv_1508_07756

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity Cslib.Logic.PL
open Turing.MultiTapeTM

/-! ### Polynomial-Time Verifier and `NP` Membership (§6, `main.tex:167-168`) -/

/-- Explicit polynomial-time verifier for `modDivLanguage` on `(inst, w)`: decodes `x = ofBits w`
and checks parameter well-formedness (`m ≤ n`, `q < p`, `a < 2 ^ n`, `y < 2 ^ (p - q)`), witness
bit-length (`x < 2 ^ m`), and `modDiv a p q x = y` (written via `≤` in both directions). -/
@[expose] def modDivVerifier (input : RawModDivInstance × List Bool) : Bool :=
  let a := input.1.1.1
  let y := input.1.1.2
  let n := input.1.2.1.1
  let m := input.1.2.1.2
  let p := input.1.2.2.1
  let q := input.1.2.2.2
  let x := ofBits input.2
  let lhs := modDiv a p q x
  decide (m ≤ n) && decide (q < p) &&
    decide (a < 2 ^ n) && decide (y < 2 ^ (p - q)) &&
    decide (x < 2 ^ m) &&
    decide (lhs ≤ y) && decide (y ≤ lhs)

/-- Conjunction of two polynomial-time Boolean predicates is polynomial-time. -/
private theorem polyTime_bool_and {α : Type} {enc : α ↪ List Bool} {f g : α → Bool}
    (hf : ComputableInPolyTime f enc encBool) (hg : ComputableInPolyTime g enc encBool) :
    ComputableInPolyTime (fun a => f a && g a) enc encBool :=
  (ComputableInPolyTime.of_finite (fun p : Bool × Bool => p.1 && p.2)).comp (hf.prod hg)

/-- `modDivVerifier` is computable in deterministic polynomial time on a multi-tape Turing machine
with encoding `encPair encRawModDiv encBits`. -/
theorem modDivVerifier_computableInPolyTime :
    ComputableInPolyTime modDivVerifier (encPair encRawModDiv encBits) encBool := by
  let encInst := encRawModDiv
  let encIn := encPair encInst encBits
  have hInst : ComputableInPolyTime (fun p : RawModDivInstance × List Bool => p.1)
      encIn encInst := ComputableInPolyTime.fst encInst encBits
  have hW : ComputableInPolyTime (fun p : RawModDivInstance × List Bool => p.2)
      encIn encBits := ComputableInPolyTime.snd encInst encBits
  have hAY : ComputableInPolyTime (fun p : RawModDivInstance × List Bool => p.1.1)
      encIn (encPair encNat encNat) :=
    (ComputableInPolyTime.fst (encPair encNat encNat) _).comp hInst
  have hParams : ComputableInPolyTime (fun p : RawModDivInstance × List Bool => p.1.2)
      encIn (encPair (encPair encUnary encUnary) (encPair encUnary encUnary)) :=
    (ComputableInPolyTime.snd (encPair encNat encNat) _).comp hInst
  have hNM : ComputableInPolyTime (fun p : RawModDivInstance × List Bool => p.1.2.1)
      encIn (encPair encUnary encUnary) :=
    (ComputableInPolyTime.fst (encPair encUnary encUnary) _).comp hParams
  have hPQ : ComputableInPolyTime (fun p : RawModDivInstance × List Bool => p.1.2.2)
      encIn (encPair encUnary encUnary) :=
    (ComputableInPolyTime.snd (encPair encUnary encUnary) _).comp hParams
  have ha : ComputableInPolyTime (fun p : RawModDivInstance × List Bool => p.1.1.1)
      encIn encNat := (ComputableInPolyTime.fst encNat encNat).comp hAY
  have hy : ComputableInPolyTime (fun p : RawModDivInstance × List Bool => p.1.1.2)
      encIn encNat := (ComputableInPolyTime.snd encNat encNat).comp hAY
  have hn : ComputableInPolyTime (fun p : RawModDivInstance × List Bool => p.1.2.1.1)
      encIn encUnary := (ComputableInPolyTime.fst encUnary encUnary).comp hNM
  have hm : ComputableInPolyTime (fun p : RawModDivInstance × List Bool => p.1.2.1.2)
      encIn encUnary := (ComputableInPolyTime.snd encUnary encUnary).comp hNM
  have hp : ComputableInPolyTime (fun p : RawModDivInstance × List Bool => p.1.2.2.1)
      encIn encUnary := (ComputableInPolyTime.fst encUnary encUnary).comp hPQ
  have hq : ComputableInPolyTime (fun p : RawModDivInstance × List Bool => p.1.2.2.2)
      encIn encUnary := (ComputableInPolyTime.snd encUnary encUnary).comp hPQ
  have hx : ComputableInPolyTime (fun p : RawModDivInstance × List Bool => ofBits p.2)
      encIn encNat :=
    (ComputableInO.bitsToNat.computableInPolyTime
      (PolyBounded.of_forall_le 1 1 (fun _ => by simp))
      (PolyBounded.of_forall_le 1 1 (fun _ => by simp))).comp hW
  have hpqSub : ComputableInPolyTime (fun p : RawModDivInstance × List Bool => p.1.2.2.1 -
    p.1.2.2.2)
      encIn encUnary := ComputableInPolyTime.unary_sub.comp (hp.prod hq)
  have h2n : ComputableInPolyTime (fun p : RawModDivInstance × List Bool => 2 ^ p.1.2.1.1)
      encIn encNat := ComputableInPolyTime.binary_two_pow.comp hn
  have h2m : ComputableInPolyTime (fun p : RawModDivInstance × List Bool => 2 ^ p.1.2.1.2)
      encIn encNat := ComputableInPolyTime.binary_two_pow.comp hm
  have h2p : ComputableInPolyTime (fun p : RawModDivInstance × List Bool => 2 ^ p.1.2.2.1)
      encIn encNat := ComputableInPolyTime.binary_two_pow.comp hp
  have h2q : ComputableInPolyTime (fun p : RawModDivInstance × List Bool => 2 ^ p.1.2.2.2)
      encIn encNat := ComputableInPolyTime.binary_two_pow.comp hq
  have h2pq : ComputableInPolyTime
      (fun p : RawModDivInstance × List Bool => 2 ^ (p.1.2.2.1 - p.1.2.2.2)) encIn encNat :=
    ComputableInPolyTime.binary_two_pow.comp hpqSub
  have hmul : ComputableInPolyTime (fun p : RawModDivInstance × List Bool => p.1.1.1 * ofBits p.2)
      encIn encNat := ComputableInPolyTime.binary_mul' ha hx
  have hmod : ComputableInPolyTime
      (fun p : RawModDivInstance × List Bool => p.1.1.1 * ofBits p.2 % 2 ^ p.1.2.2.1)
      encIn encNat := ComputableInPolyTime.binary_mod' hmul h2p
  have hlhs : ComputableInPolyTime
      (fun p : RawModDivInstance × List Bool =>
        modDiv p.1.1.1 p.1.2.2.1 p.1.2.2.2 (ofBits p.2))
      encIn encNat := ComputableInPolyTime.binary_div' hmod h2q
  have hc1 := ComputableInPolyTime.unary_le' hm hn
  have hc2 := ComputableInPolyTime.unary_lt' hq hp
  have hc3 := ComputableInPolyTime.binary_lt' ha h2n
  have hc4 := ComputableInPolyTime.binary_lt' hy h2pq
  have hc5 := ComputableInPolyTime.binary_lt' hx h2m
  have hc6 := ComputableInPolyTime.binary_le' hlhs hy
  have hc7 := ComputableInPolyTime.binary_le' hy hlhs
  exact polyTime_bool_and
    (polyTime_bool_and
      (polyTime_bool_and
        (polyTime_bool_and
          (polyTime_bool_and (polyTime_bool_and hc1 hc2) hc3) hc4) hc5) hc6) hc7

/-- Witness bit length `m` is bounded by the encoded length of `RawModDivInstance`. -/
private theorem m_le_length_encRawModDiv (inst : RawModDivInstance) :
    inst.2.1.2 ≤ (encRawModDiv inst).length := by
  have h1 : (encUnary inst.2.1.2).length ≤ (encPair encUnary encUnary inst.2.1).length :=
    length_le_encPair_right encUnary encUnary inst.2.1
  have h2 : (encPair encUnary encUnary inst.2.1).length ≤
      (encPair (encPair encUnary encUnary) (encPair encUnary encUnary) inst.2).length :=
    length_le_encPair_left _ _ inst.2
  have h3 : (encPair (encPair encUnary encUnary) (encPair encUnary encUnary) inst.2).length ≤
      (encRawModDiv inst).length :=
    length_le_encPair_right _ _ inst
  have hlen : (encUnary inst.2.1.2).length = inst.2.1.2 := by
    simp [encUnary_apply]
  omega

/-- `modDivVerifier` is a sound and complete verifier for `modDivLanguage` with linear certificate
length `p(N) = N` (`Polynomial.X`). -/
theorem modDivVerifier_isVerifier :
    IsVerifier encRawModDiv Polynomial.X modDivVerifier modDivLanguage := by
  refine IsVerifier.of_padding ?_ ?_
  · intro inst w _ hV
    simp only [modDivVerifier, Bool.and_eq_true, decide_eq_true_eq] at hV
    rcases hV with ⟨⟨⟨⟨⟨⟨hmn, hqp⟩, ha⟩, hy⟩, hx⟩, hle1⟩, hle2⟩
    exact ⟨hmn, hqp, ha, hy, ofBits w, hx, le_antisymm hle1 hle2⟩
  · intro inst hmem
    rcases hmem with ⟨hmn, hqp, ha, hy, x, hx, hmod⟩
    let u : List Bool := Cslib.BitString.lowBits inst.2.1.2 x
    have hu_len : u.length = inst.2.1.2 := by
      simp [u, Cslib.BitString.lowBits]
    refine ⟨u, ?_, ?_⟩
    · simp only [Polynomial.eval_X, hu_len]
      exact m_le_length_encRawModDiv inst
    · intro k
      have hof : ofBits (u ++ List.replicate k false) = x := by
        rw [ofBits_append, ofBits_replicate_false, mul_zero, add_zero]
        exact ofBits_lowBits hx
      simp only [modDivVerifier, hof, hmod, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨⟨⟨⟨⟨hmn, hqp⟩, ha⟩, hy⟩, hx⟩, le_rfl⟩, le_rfl⟩

/-- **Main Theorem (§6, `main.tex:167-168`)**: The `ModDiv` inversion decision problem belongs to
`Cslib.Complexity.NP`. -/
theorem modDivLanguage_mem_NP :
    modDivLanguage ∈ NP encRawModDiv :=
  ⟨Polynomial.X, modDivVerifier, modDivVerifier_computableInPolyTime, modDivVerifier_isVerifier⟩

/-- **Main Theorem (§6, `main.tex:170`)**: The `ModDiv` inversion decision problem is
polynomial-time many-one reducible to `Cslib.Complexity.SAT`. -/
theorem modDivLanguage_polyTimeReducible_SAT :
    PolyTimeReducible encRawModDiv encCNF modDivLanguage SAT :=
  CookLevin.SAT_npHard encRawModDiv modDivLanguage modDivLanguage_mem_NP

/-! ### Explicit Constructive Quadratic-Size 3-CNF Reduction via Tseitin Transformation -/

/-- Little-endian `w`-bit string of `n % 2 ^ w`. -/
@[expose] def natToBitString (w n : ℕ) : BitString w :=
  fun i => n.testBit i.val

/-- Numerical value of `natToBitString w n` is `n % 2 ^ w`. -/
theorem val_equivFin_natToBitString (w n : ℕ) :
    (BitString.equivFin w (natToBitString w n) : ℕ) = n % 2 ^ w := by
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < w
  · have h := BitString.testBit_equivFin (natToBitString w n) ⟨k, hk⟩
    rw [Nat.testBit_mod_two_pow]
    simp only [hk, decide_true, Bool.true_and]
    simpa [natToBitString] using h
  · rw [Nat.testBit_mod_two_pow]
    simp only [hk, decide_false, Bool.false_and]
    exact Nat.testBit_lt_two_pow
      (lt_of_lt_of_le (BitString.equivFin w _).isLt (Nat.pow_le_pow_right (by decide) (by omega)))

/-- Reducing a `ModDivInstance` to an explicit 3-CNF Boolean formula via `modDivCheckCircuit` and
`Cslib.Circuits.Boolean.tseitinSatCNF` (§6, `main.tex:170`). -/
@[expose] def modDivToCNF (I : ModDivInstance) : CNF ℕ :=
  let k := min I.m I.p
  let c := modDivCheckCircuit I.p I.q k (Nat.le_of_lt I.hq) (Nat.min_le_right _ _)
  let prefixBits : List Bool :=
    List.ofFn (natToBitString I.p I.a) ++ List.ofFn (natToBitString (I.p - I.q) I.y)
  tseitinSatCNF prefixBits ((I.p + (I.p - I.q)) + k) c.code.1 (c.outputs 0).toNat

/-- **Exact Satisfiability Equivalence**: `modDivToCNF I` is satisfiable iff `I` has an `m`-bit
solution `x < 2 ^ I.m` with `modDiv I.a I.p I.q x = I.y` (§6, `main.tex:170`). -/
theorem modDivToCNF_satisfiable_iff (I : ModDivInstance) :
    (modDivToCNF I).Satisfiable ↔ I.HasSolution := by
  set k := min I.m I.p
  have hq : I.q ≤ I.p := Nat.le_of_lt I.hq
  have hk : k ≤ I.p := Nat.min_le_right I.m I.p
  have hkm : k ≤ I.m := Nat.min_le_left I.m I.p
  set c := modDivCheckCircuit I.p I.q k hq hk
  let aBits : BitString I.p := natToBitString I.p I.a
  let yBits : BitString (I.p - I.q) := natToBitString (I.p - I.q) I.y
  let pref : List Bool := List.ofFn aBits ++ List.ofFn yBits
  have hpref_len : pref.length = I.p + (I.p - I.q) := by
    simp [pref]
  have hpref_le : pref.length ≤ (I.p + (I.p - I.q)) + k := by omega
  have hsat := satisfiable_tseitinSatCNF_circuit_iff c hpref_le
  have hpref_eq : List.ofFn (Fin.append aBits yBits) = pref := by
    apply List.ext_getElem
    · simp [pref]
    · intro i hi1 hi2
      simp only [List.getElem_ofFn]
      by_cases hip : i < I.p
      · have h1 : (Fin.append aBits yBits) ⟨i, by simpa using hi1⟩ = aBits ⟨i, hip⟩ := by
          have : (⟨i, by simpa using hi1⟩ : Fin (I.p + (I.p - I.q))) =
              Fin.castAdd (I.p - I.q) ⟨i, hip⟩ := rfl
          rw [this, Fin.append_left]
        rw [h1]
        simp [pref, List.getElem_append_left, hip]
      · have h2 : (Fin.append aBits yBits) ⟨i, by simpa using hi1⟩ =
            yBits ⟨i - I.p, by simp at hi1; omega⟩ := by
          have : (⟨i, by simpa using hi1⟩ : Fin (I.p + (I.p - I.q))) =
              Fin.natAdd I.p ⟨i - I.p, by simp at hi1; omega⟩ := by
            ext; simp; omega
          rw [this, Fin.append_right]
        rw [h2]
        have hge : (List.ofFn aBits).length ≤ i := by simp; omega
        simp [pref, List.getElem_append_right hge]
  change (tseitinSatCNF pref ((I.p + (I.p - I.q)) + k) c.code.1 (c.outputs 0).toNat).Satisfiable ↔ _
  rw [hsat]
  constructor
  · rintro ⟨w, hpref_w, heval⟩
    let xBits : BitString k := BitString.sndBits w
    have hfst : BitString.fstBits w = Fin.append aBits yBits := by
      funext i
      have hi : i.val < pref.length := by rw [hpref_len]; exact i.isLt
      have hget := hpref_w.getElem hi
      have hget' : pref[i.val] = (Fin.append aBits yBits) i := by
        simp only [← hpref_eq, List.getElem_ofFn]
      rw [hget'] at hget
      simpa [BitString.fstBits_apply, Fin.castAdd, Fin.castLE] using hget.symm
    have hw_eq : w = Fin.append (Fin.append aBits yBits) xBits := by
      rw [← hfst, BitString.append_fstBits_sndBits]
    rw [hw_eq, eval_modDivCheckCircuit_eq_true_iff hq hk] at heval
    rw [val_equivFin_natToBitString, val_equivFin_natToBitString, Nat.mod_eq_of_lt I.hy] at heval
    let x := (BitString.equivFin k xBits : ℕ)
    have hx_lt_k : x < 2 ^ k := (BitString.equivFin k xBits).isLt
    have hx_lt_m : x < 2 ^ I.m :=
      lt_of_lt_of_le hx_lt_k (Nat.pow_le_pow_right (by decide) hkm)
    have hx_lt_p : x < 2 ^ I.p :=
      lt_of_lt_of_le hx_lt_k (Nat.pow_le_pow_right (by decide) hk)
    refine ⟨x, hx_lt_m, ?_⟩
    rw [← modDiv_mod_left_right I.a I.p I.q x, Nat.mod_eq_of_lt hx_lt_p]
    exact heval
  · rintro ⟨x, hxm, hmod⟩
    let x' := x % 2 ^ I.p
    have hx'_lt : x' < 2 ^ k := by
      by_cases hmp : I.m ≤ I.p
      · have hk_eq : k = I.m := Nat.min_eq_left hmp
        have hxp : x < 2 ^ I.p := lt_of_lt_of_le hxm (Nat.pow_le_pow_right (by decide) hmp)
        rw [hk_eq]
        simpa [x', Nat.mod_eq_of_lt hxp] using hxm
      · have hk_eq : k = I.p := Nat.min_eq_right (Nat.le_of_not_ge hmp)
        rw [hk_eq]
        exact Nat.mod_lt x (Nat.two_pow_pos I.p)
    let xBits : BitString k := natToBitString k x'
    let w : BitString ((I.p + (I.p - I.q)) + k) := Fin.append (Fin.append aBits yBits) xBits
    refine ⟨w, ?_, ?_⟩
    · rw [List.prefix_iff_eq_take]
      apply List.ext_getElem
      · simp [hpref_len, w]
      · intro i hi1 hi2
        have hip : i < I.p + (I.p - I.q) := by omega
        have h1 : pref[i] = (Fin.append aBits yBits) ⟨i, hip⟩ := by
          simp only [← hpref_eq, List.getElem_ofFn]
        rw [h1]
        simp only [List.getElem_take, List.getElem_ofFn, w]
        have : (⟨i, by omega⟩ : Fin ((I.p + (I.p - I.q)) + k)) =
            Fin.castAdd k ⟨i, hip⟩ := rfl
        rw [this, Fin.append_left]
    · rw [eval_modDivCheckCircuit_eq_true_iff hq hk]
      rw [val_equivFin_natToBitString, val_equivFin_natToBitString, val_equivFin_natToBitString,
        Nat.mod_eq_of_lt I.hy, Nat.mod_eq_of_lt hx'_lt]
      rw [modDiv_mod_left_right]
      exact hmod

/-- `modDivToCNF I` belongs to `Cslib.Complexity.SAT` iff `I.HasSolution`. -/
theorem modDivToCNF_mem_SAT_iff (I : ModDivInstance) :
    modDivToCNF I ∈ SAT ↔ I.HasSolution :=
  modDivToCNF_satisfiable_iff I

/-- Every clause of `modDivToCNF I` has width exactly `3` (strict 3-CNF). -/
theorem modDivToCNF_is_threeCNF (I : ModDivInstance) {C : Clause ℕ} (hC : C ∈ modDivToCNF I) :
    C.length = 3 :=
  length_of_mem_tseitinSatCNF hC

/-- Explicit quadratic `O(p ^ 2)` bound on the number of clauses of `modDivToCNF I`. -/
theorem length_modDivToCNF_le (I : ModDivInstance) :
    (modDivToCNF I).length ≤ 1 + 2 * I.p + 3 * (63 * (I.p + 1) ^ 2 + 6 * I.p + 2) := by
  dsimp only [modDivToCNF]
  rw [length_tseitinSatCNF]
  have hcode_len :
      (modDivCheckCircuit I.p I.q (min I.m I.p) (Nat.le_of_lt I.hq)
        (Nat.min_le_right _ _)).code.1.length =
      (modDivCheckCircuit I.p I.q (min I.m I.p) (Nat.le_of_lt I.hq)
        (Nat.min_le_right _ _)).size :=
    Circuit.length_code_fst _
  have hsz := size_modDivCheckCircuit_le (Nat.le_of_lt I.hq) (Nat.min_le_right I.m I.p)
  have hpref : (List.ofFn (natToBitString I.p I.a) ++
      List.ofFn (natToBitString (I.p - I.q) I.y)).length ≤ 2 * I.p := by
    simp; omega
  omega

end Papers.arxiv_1508_07756
