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

public import Papers.arxiv_1512_03498.DGHV
public import Papers.arxiv_1512_03498.SecureDatabase

import Mathlib.Tactic.FinCases

/-!
# Unconditional Non-Degenerate Joint-Hypothesis Witnesses (`arXiv:1512.03498`)

Provides concrete, unconditional, non-degenerate intended-domain witnesses jointly inhabiting
every custom predicate, structure, and hypothesis bundle of the formalization:

1. `nonvacuity_sql_table_operations`: a 4-row, 5-bit relational table with 2 matching rows
   (at indices `1` and `3`), verifying `SELECT` (`n = 1, 2, 3`), `COUNT`, `UPDATE`, and
   `DELETE`.
2. `nonvacuity_dghv_sql_system`: a concrete `λ = 4` (`N = 4, P = 16, Q = 1024`), 16-bit odd
   secret key `p = 32771`, exact `(α = 3, β = 8)` `SquashedKey`, and encrypted 2-row table
   satisfying all DGHV noise bounds without bootstrapping for `SELECT`, `UPDATE`, and `DELETE`.
3. `nonvacuity_bootstrapped_homomorphic_sql_system`: an unconditional 2-bit-key,
   2-bit-ciphertext bootstrappable `Cslib.Crypto.Homomorphic.Scheme` together with an explicit
   `DecryptionCircuits` realization jointly satisfying `Correct`, `FixedWidth`,
   `Bootstrappable`, and fixed-key bootstrapped SQL execution (`FixedKey.correct`).
-/

public section

namespace Papers.arxiv_1512_03498

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Crypto Cslib.Crypto.Homomorphic

/-- Unconditional non-degenerate 4-row, 5-bit relational table witness verifying `SELECT`
(1st match, 2nd match, and out-of-range 3rd match returning `0`), `COUNT`, `UPDATE`, and
`DELETE`. -/
theorem nonvacuity_sql_table_operations :
    ∃ (T : Fin 4 → Fin 5 → ZMod 2) (col : Fin 2 → Fin 5) (v : Fin 2 → ZMod 2)
      (U : Fin 5 → ZMod 2),
      T 0 ≠ T 1 ∧ T 1 ≠ T 3 ∧ T 1 ≠ 0 ∧ T 3 ≠ 0 ∧
      countMatches T col v = 2 ∧
      IsNthMatch T col v 1 1 ∧
      IsNthMatch T col v 2 3 ∧
      selectRecord 3 T col v 1 = T 1 ∧
      selectRecord 3 T col v 2 = T 3 ∧
      selectRecord 3 T col v 3 = 0 ∧
      updateTable T col v U 0 = T 0 ∧
      updateTable T col v U 1 = U ∧
      updateTable T col v U 2 = T 2 ∧
      updateTable T col v U 3 = U ∧
      deleteTable T col v 0 = T 0 ∧
      deleteTable T col v 1 = 0 ∧
      deleteTable T col v 2 = T 2 ∧
      deleteTable T col v 3 = 0 := by
  let T : Fin 4 → Fin 5 → ZMod 2
    | 0 => ![0, 0, 1, 0, 1]
    | 1 => ![1, 0, 0, 1, 1]
    | 2 => ![1, 1, 0, 1, 0]
    | 3 => ![1, 0, 1, 1, 0]
  let col : Fin 2 → Fin 5 := ![0, 1]
  let v : Fin 2 → ZMod 2 := ![1, 0]
  let U : Fin 5 → ZMod 2 := ![0, 1, 1, 1, 1]
  have hm : (4 : ℕ) < 2 ^ 3 := by decide
  have hcol0 : colBits T col 0 ≠ v := by
    intro h
    have h0 := congrFun h 0
    revert h0
    decide
  have hcol1 : colBits T col 1 = v := by
    funext i
    fin_cases i <;> rfl
  have hcol2 : colBits T col 2 ≠ v := by
    intro h
    have h1 := congrFun h 1
    revert h1
    decide
  have hcol3 : colBits T col 3 = v := by
    funext i
    fin_cases i <;> rfl
  have hcount : countMatches T col v = 2 := by decide
  have hm1 : IsNthMatch T col v 1 1 := ⟨hcol1, by decide⟩
  have hm2 : IsNthMatch T col v 2 3 := ⟨hcol3, by decide⟩
  have hno3 : ∀ r : Fin 4, ¬ IsNthMatch T col v 3 r := by
    intro r ⟨_, hcnt⟩
    have hle : prefixMatchCount T col v r ≤ countMatches T col v :=
      prefixMatchCount_le_countMatches T col v r
    omega
  refine ⟨T, col, v, U, ?_, ?_, ?_, ?_, hcount, hm1, hm2,
    selectRecord_eq_nthMatch 3 T col v hm (by decide) hm1,
    selectRecord_eq_nthMatch 3 T col v hm (by decide) hm2,
    selectRecord_eq_zero_of_no_nthMatch 3 T col v hm (by decide) hno3,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; exact absurd (congrFun h 0) (by decide)
  · intro h; exact absurd (congrFun h 2) (by decide)
  · intro h; exact absurd (congrFun h 0) (by decide)
  · intro h; exact absurd (congrFun h 0) (by decide)
  · rw [updateTable_eq]; simp [hcol0]
  · rw [updateTable_eq]; simp [hcol1]
  · rw [updateTable_eq]; simp [hcol2]
  · rw [updateTable_eq]; simp [hcol3]
  · rw [deleteTable_eq]; simp [hcol0]
  · rw [deleteTable_eq]; simp [hcol1]
  · rw [deleteTable_eq]; simp [hcol2]
  · rw [deleteTable_eq]; simp [hcol3]

/-- Unconditional non-degenerate DGHV witness (`λ = 4`, odd 16-bit key `p = 32771`, exact
`(α = 3, β = 8)` squashed key, nontrivial nonzero quotients and noise `≤ 1`) jointly
satisfying all hypotheses of the non-bootstrapped encrypted `SELECT`, `UPDATE`, and `DELETE`
theorems. -/
theorem nonvacuity_dghv_sql_system :
    ∃ (p : ℤ) (sk : SquashedKey p 3 8)
      (T_plain : Fin 2 → Fin 3 → ZMod 2) (T_enc : Fin 2 → Fin 3 → ℤ)
      (col : Fin 1 → Fin 3) (v_plain : Fin 1 → ZMod 2) (v_enc : Fin 1 → ℤ)
      (U_plain : Fin 3 → ZMod 2) (U_enc : Fin 3 → ℤ)
      (η_enc : Fin 2 → ℤ),
      2 ^ (dghvP 4 - 1) ≤ p.toNat ∧ p.toNat < 2 ^ dghvP 4 ∧
      0 < p ∧ (p : ZMod 2) = 1 ∧ sk.approxErr = 0 ∧
      T_plain 1 ≠ 0 ∧ T_plain 0 ≠ T_plain 1 ∧
      2 * (selectNoise 1 2 2 1 : ℤ) < p ∧
      2 * (updateNoise 1 1 : ℤ) < p ∧
      2 * (deleteNoise 1 1 : ℤ) < p ∧
      (∀ r j, IsValidCiphertext p (T_plain r j) 1 (T_enc r j)) ∧
      (∀ i, IsValidCiphertext p (v_plain i) 1 (v_enc i)) ∧
      (∀ j, IsValidCiphertext p (U_plain j) 1 (U_enc j)) ∧
      (∀ i, IsValidCiphertext p (natToBits 2 1 i) 1 (η_enc i)) ∧
      (fun j ↦ baseDecrypt p (encSelectRecord T_enc col v_enc η_enc j)) = T_plain 1 ∧
      (fun j ↦ squashedDecrypt sk.s (encSelectRecord T_enc col v_enc η_enc j)
        (postProcess sk.y (encSelectRecord T_enc col v_enc η_enc j))) = T_plain 1 ∧
      (fun j ↦ baseDecrypt p (encUpdateTable T_enc col v_enc U_enc 1 j)) = U_plain ∧
      (fun j ↦ baseDecrypt p (encDeleteTable T_enc col v_enc 1 j)) = 0 := by
  let p : ℤ := 32771
  have hp_pos : (0 : ℤ) < p := by decide
  have hp_odd : (p : ZMod 2) = 1 := by decide
  obtain ⟨sk, hexact⟩ :=
    squashedKey_exists (p := p) hp_pos (α := 3) (β := 8) (by decide) (by decide)
  let T_plain : Fin 2 → Fin 3 → ZMod 2
    | 0 => ![0, 1, 0]
    | 1 => ![1, 1, 1]
  let col : Fin 1 → Fin 3 := ![0]
  let v_plain : Fin 1 → ZMod 2 := ![1]
  let U_plain : Fin 3 → ZMod 2 := ![0, 0, 1]
  let encBit (q : ℤ) (b : ZMod 2) : ℤ := (ZMod.val b : ℤ) + p * q
  have hencValid (q : ℤ) (b : ZMod 2) : IsValidCiphertext p b 1 (encBit q b) := by
    refine ⟨(ZMod.val b : ℤ), q, rfl, ?_, ?_⟩
    · simp
    · fin_cases b <;> decide
  let T_enc : Fin 2 → Fin 3 → ℤ := fun r j ↦ encBit ((r.val : ℤ) + (j.val : ℤ) + 5) (T_plain r j)
  let v_enc : Fin 1 → ℤ := fun i ↦ encBit 11 (v_plain i)
  let U_enc : Fin 3 → ℤ := fun j ↦ encBit ((j.val : ℤ) + 17) (U_plain j)
  let η_enc : Fin 2 → ℤ := fun i ↦ encBit ((i.val : ℤ) + 23) (natToBits 2 1 i)
  have hT : ∀ r j, IsValidCiphertext p (T_plain r j) 1 (T_enc r j) :=
    fun r j ↦ hencValid _ _
  have hv : ∀ i, IsValidCiphertext p (v_plain i) 1 (v_enc i) :=
    fun i ↦ hencValid _ _
  have hU : ∀ j, IsValidCiphertext p (U_plain j) 1 (U_enc j) :=
    fun j ↦ hencValid _ _
  have hη : ∀ i, IsValidCiphertext p (natToBits 2 1 i) 1 (η_enc i) :=
    fun i ↦ hencValid _ _
  have hBsel : 2 * (selectNoise 1 2 2 1 : ℤ) < p := by decide
  have hBupd : 2 * (updateNoise 1 1 : ℤ) < p := by decide
  have hBdel : 2 * (deleteNoise 1 1 : ℤ) < p := by decide
  have hmatch1 : IsNthMatch T_plain col v_plain 1 1 := by
    refine ⟨?_, by decide⟩
    funext i
    fin_cases i
    rfl
  have hsel_plain : selectRecord 2 T_plain col v_plain 1 = T_plain 1 :=
    selectRecord_eq_nthMatch 2 T_plain col v_plain (by decide) (by decide) hmatch1
  have hcol1 : colBits T_plain col 1 = v_plain := hmatch1.1
  refine ⟨p, sk, T_plain, T_enc, col, v_plain, v_enc, U_plain, U_enc, η_enc,
    by decide, by decide, hp_pos, hp_odd, hexact, ?_, ?_, hBsel, hBupd, hBdel,
    hT, hv, hU, hη, ?_, ?_, ?_, ?_⟩
  · intro h; exact absurd (congrFun h 0) (by decide)
  · intro h; exact absurd (congrFun h 0) (by decide)
  · rw [encSelectRecord_baseDecrypt_correct hp_pos col 1 hT hv hη hBsel, hsel_plain]
  · rw [encSelectRecord_squashedDecrypt_correct sk hp_pos hp_odd hexact col 1 hT hv hη hBsel,
      hsel_plain]
  · rw [encUpdateTable_baseDecrypt_correct hp_pos col hT hv hU hBupd 1,
      updateTable_eq]; simp [hcol1]
  · rw [encDeleteTable_baseDecrypt_correct hp_pos col hT hv hBdel 1,
      deleteTable_eq]; simp [hcol1]

private def maskDecrypt (sk c : List Bool) : Bool :=
  c.getD 0 false ^^ sk.getD 0 false ^^ sk.getD 1 false

private def maskDecryptCircuit : Circuit signature (2 + 2) 1 :=
  let xorSk : Circuit signature 4 1 :=
    xorCircuit.mapInputs fun b : Fin 2 ↦ if b = 0 then 0 else 1
  let c0Wire : Circuit signature 4 1 :=
    Circuit.wiring signature fun _ ↦ (2 : Fin 4)
  xorCircuit.comp (c0Wire.append xorSk)

private theorem eval_maskDecryptCircuit (x : BitString 4) (o : Fin 1) :
    maskDecryptCircuit.eval interpretation x o = (x 2 ^^ x 0 ^^ x 1) := by
  simp only [maskDecryptCircuit, Circuit.eval_comp, Circuit.eval_append, Circuit.eval_mapInputs,
    Circuit.eval_wiring, eval_xorCircuit]
  have h0 : Fin.append (x ∘ fun _ : Fin 1 ↦ (2 : Fin 4))
      (xorCircuit.eval interpretation (x ∘ fun b : Fin 2 ↦ if b = 0 then 0 else 1)) 0 =
      x 2 := rfl
  have h1 : Fin.append (x ∘ fun _ : Fin 1 ↦ (2 : Fin 4))
      (xorCircuit.eval interpretation (x ∘ fun b : Fin 2 ↦ if b = 0 then 0 else 1)) 1 =
      (x 0 ^^ x 1) := by
    change xorCircuit.eval interpretation (x ∘ fun b : Fin 2 ↦ if b = 0 then 0 else 1) 0 = _
    simp
  rw [h0, h1]
  cases x 0 <;> cases x 1 <;> cases x 2 <;> rfl

private theorem list_map_eq_of_forall₂ {α β : Type*} (f : β → α) {xs : List α} {ys : List β}
    (h : List.Forall₂ (fun a b ↦ f b = a) xs ys) : ys.map f = xs := by
  induction h with
  | nil => rfl
  | cons head _ ih => simp only [List.map_cons, head, ih]

/-- Unconditional non-degenerate witness showing that the Gentry bootstrapping hypotheses
(`Correct`, `FixedWidth`, `Bootstrappable`) and fixed-key bootstrapped SQL execution are
jointly inhabited on a concrete 2-bit-key, 2-bit-ciphertext `Cslib.Crypto.Homomorphic.Scheme`
with explicit `DecryptionCircuits`. -/
theorem nonvacuity_bootstrapped_homomorphic_sql_system :
    ∃ (E : Scheme) (D : DecryptionCircuits E (fun _ ↦ 2) (fun _ ↦ 2)),
      E.Correct ∧
      E.FixedWidth (fun _ ↦ 2) (fun _ ↦ 2) ∧
      Scheme.Bootstrappable D ∧
      (FixedKey.scheme D).Correct ∧
      (∀ n c, (FixedKey.scheme D).permitted n c) ∧
      (FixedKey.scheme D).FixedWidth (fun _ ↦ 2) (fun _ ↦ 2) := by
  let E : Scheme := {
    keyGen := fun _ ↦ pure ([true, false], [true, false])
    encrypt := fun _ pk b ↦
      pure [b ^^ pk.getD 0 false ^^ pk.getD 1 false, pk.getD 0 false]
    decrypt := fun _ sk c ↦ maskDecrypt sk c
    evaluate := fun _ pk C inputs ↦
      let b := C.2.eval interpretation (BitString.ofList C.1 (inputs.map (maskDecrypt pk))) 0
      pure [b ^^ pk.getD 0 false ^^ pk.getD 1 false, pk.getD 0 false]
    permitted := fun _ _ ↦ True
  }
  let D : DecryptionCircuits E (fun _ ↦ 2) (fun _ ↦ 2) := {
    circuit := fun _ ↦ maskDecryptCircuit
    correct := fun _ sk c hsk hc ↦ by
      rw [eval_maskDecryptCircuit]
      cases sk with
      | nil => simp at hsk
      | cons s0 sk1 =>
        cases sk1 with
        | nil => simp at hsk
        | cons s1 sk2 =>
          cases sk2 with
          | cons _ _ => simp at hsk
          | nil =>
            cases c with
            | nil => simp at hc
            | cons c0 c1 =>
              cases c1 with
              | nil => simp at hc
              | cons c1' c2 =>
                cases c2 with
                | cons _ _ => simp at hc
                | nil => rfl
  }
  have hE : E.Correct := {
    decrypt_encrypt := fun n keys hkeys b c hc ↦ by
      simp only [E, ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hkeys hc
      subst hkeys; subst hc
      cases b <;> rfl
    decrypt_evaluate := fun n keys hkeys C _ bits inputs _ hinputs c hc ↦ by
      simp only [E, ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hkeys hc
      subst hkeys; subst hc
      have hmap : inputs.map (maskDecrypt [true, false]) = bits := by
        apply list_map_eq_of_forall₂
        exact hinputs.imp fun b ct hct ↦ by
          simp only [E, ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hct
          subst hct
          cases b <;> rfl
      simp only [hmap]
      cases C.2.eval interpretation (BitString.ofList C.1 bits) 0 <;> rfl
  }
  have hwidth : E.FixedWidth (fun _ ↦ 2) (fun _ ↦ 2) := {
    secret_length := fun n keys hkeys ↦ by
      simp only [E, ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hkeys
      subst hkeys; rfl
    encrypt_length := fun n keys hkeys b c hc ↦ by
      simp only [E, ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hkeys hc
      subst hkeys; subst hc; rfl
    evaluate_length := fun n keys hkeys C _ bits inputs _ _ c hc ↦ by
      simp only [E, ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hkeys hc
      subst hkeys; subst hc; rfl
  }
  have hboot : Scheme.Bootstrappable D := ⟨fun _ ↦ trivial, fun _ ↦ trivial⟩
  exact ⟨E, D, hE, hwidth, hboot,
    FixedKey.correct D hE hwidth hboot,
    fun _ _ ↦ trivial,
    FixedKey.fixedWidth D hE hwidth hboot⟩

end Papers.arxiv_1512_03498
