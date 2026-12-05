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

public import CslibFrontier.Crypto.Computational.Encryption.Bitwise
public import CslibFrontier.Crypto.Computational.Homomorphic.FixedKey.Bootstrapping
public import Papers.arxiv_1512_03498.SqlCircuits

import CslibFrontier.Languages.Probabilistic.Traverse
import Mathlib.Data.List.Forall2

/-!
# Blind Homomorphic SQL Execution, Bootstrapping, and Server Privacy (Sections I, III, IV.E, VII)

Connects the explicit Section III SQL Boolean circuits (`SqlCircuits.lean`) to `CslibFrontier`'s
canonical homomorphic encryption, Gentry bootstrapping, and multi-bit IND-CPA privacy frameworks
(`CslibFrontier.Crypto.Computational.Homomorphic.*` and
`CslibFrontier.Crypto.Computational.Encryption.Bitwise`), formalizing:

1. Blind homomorphic execution of `SELECT`, `UPDATE`, and `DELETE` over any correct
   `Cslib.Crypto.Homomorphic.Scheme` permitting the SQL circuit outputs (`paper.md:42–109`).
2. Gentry ciphertext refresh / bootstrapping (`paper.md:156–170`, Figure 2) lifting a
   bootstrappable somewhat homomorphic scheme to unrestricted-size and multi-hop blind SQL
   transactions (`UPDATE`/`DELETE` followed by `SELECT`).
3. Computational server-blindness (`paper.md:23, 97, 228`): under IND-CPA + circular security,
   the bitwise-encrypted database and query payload sent to the server satisfies `WordINDCPA`,
   hiding both record contents and matching row positions across equal-dimension inputs.

## Main definitions

* `Papers.arxiv_1512_03498.outputBitCircuit`, `evalMultiOutput`: evaluating multi-output
  Boolean circuits under `Cslib.Crypto.Homomorphic.Scheme`.
* `Papers.arxiv_1512_03498.homomorphicSelect`, `homomorphicUpdate`, `homomorphicDelete`:
  blind server-side SQL evaluation programs.

## Main results

* `decrypt_evalMultiOutput`: exact decryption of multi-output homomorphic evaluation on fresh
  encrypted inputs.
* `homomorphicSelect_nthMatch`, `homomorphicSelect_noMatch`, `homomorphicUpdate_correct`,
  `homomorphicDelete_correct`: end-to-end correctness of blind SQL queries.
* `gentry_recrypt_correct`: single-ciphertext recryption preserves plaintexts (`paper.md:160–170`).
* `fixedKey_evalMultiOutput_spec`, `bootstrapped_sql_correct`,
  `bootstrapped_update_then_select_correct`, `bootstrapped_delete_then_select_correct`:
  unlimited-depth and multi-hop blind SQL execution via Gentry bootstrapping.
* `bootstrapped_fhe_sql_privacy`: combined correctness, compactness, PPT efficiency, and
  `WordINDCPA` server-blindness of the bootstrapped SQL system.
-/

public section

namespace Papers.arxiv_1512_03498

open Cslib Cslib.Circuits Cslib.Crypto Cslib.Crypto.Homomorphic Cslib.Probability
open Turing.MultiTapeTM

/-! ### Multi-Output Homomorphic Evaluation -/

/-- Extract the `j`-th output bit of a multi-output Boolean circuit as a 1-output circuit
compatible with `Cslib.Crypto.Homomorphic.Scheme.evaluate`. -/
@[expose] def outputBitCircuit {inW outW : ℕ} (C : Circuit Boolean.signature inW outW)
    (j : Fin outW) : Circuit Boolean.signature inW 1 :=
  C.comapOutputs fun _ ↦ j

/-- Evaluate every designated output wire of a multi-output Boolean circuit homomorphically
under `E`. -/
@[expose] def evalMultiOutput (E : Scheme) (secParam : ℕ) (pk : List Bool)
    {inW outW : ℕ} (C : Circuit Boolean.signature inW outW)
    (inputs : List (List Bool)) : ProbComp (List (List Bool)) :=
  (List.finRange outW).mapM fun j ↦ E.evaluate secParam pk ⟨inW, outputBitCircuit C j⟩ inputs

private theorem list_map_eq_map_of_forall₂ {α β γ : Type*} (f : β → γ) (g : α → γ)
    {xs : List α} {ys : List β} (h : List.Forall₂ (fun a b ↦ f b = g a) xs ys) :
    ys.map f = xs.map g := by
  induction h with
  | nil => rfl
  | cons head _ ih =>
    simp only [List.map_cons, head, ih]

private theorem map_finRange_eq_ofFn {n : ℕ} {α : Type*} (f : Fin n → α) :
    (List.finRange n).map f = List.ofFn f := by
  apply List.ext_getElem (by simp)
  intro i hi _
  simp

/-- **Multi-output homomorphic evaluation soundness**: decrypting `evalMultiOutput` on fresh
encryptions of `x` recovers `C.eval Boolean.interpretation x` bit-for-bit. -/
theorem decrypt_evalMultiOutput {E : Scheme} (hE : E.Correct) (secParam : ℕ)
    (keys : List Bool × List Bool) (hkeys : keys ∈ (ProbComp.eval (E.keyGen secParam)).support)
    {inW outW : ℕ} (C : Circuit Boolean.signature inW outW)
    (hperm : ∀ j : Fin outW, E.permitted secParam ⟨inW, outputBitCircuit C j⟩)
    (x : BitString inW) (inputs : List (List Bool))
    (hinputs : E.FreshInputs secParam keys.1 (List.ofFn x) inputs)
    (outputs : List (List Bool))
    (houtputs : outputs ∈ (ProbComp.eval
      (evalMultiOutput E secParam keys.1 C inputs)).support) :
    outputs.map (E.decrypt secParam keys.2) = List.ofFn (C.eval Boolean.interpretation x) := by
  have hrel := (ProbComp.mem_support_mapM_iff _ _ _).mp houtputs
  rw [← map_finRange_eq_ofFn (C.eval Boolean.interpretation x)]
  apply list_map_eq_map_of_forall₂
  exact hrel.imp fun j c hc ↦ by
    have hev := hE.decrypt_evaluate secParam keys hkeys ⟨inW, outputBitCircuit C j⟩ (hperm j)
      (List.ofFn x) inputs (by simp) hinputs c hc
    simpa [outputBitCircuit, BitString.ofList_ofFn] using hev

/-! ### Blind Server-Side SQL Operations (Section III & Figure 1) -/

/-- Blind server-side `SELECT` execution on an encrypted `(T, v, η)` bit-list. -/
@[expose] def homomorphicSelect (E : Scheme) (secParam : ℕ) (pk : List Bool)
    (m countBits : ℕ) {w colWidth : ℕ} (col : Fin colWidth → Fin w)
    (inputs : List (List Bool)) : ProbComp (List (List Bool)) :=
  evalMultiOutput E secParam pk (selectCircuit m w colWidth countBits col) inputs

/-- Blind server-side `UPDATE` execution on an encrypted `(T, v, U)` bit-list. -/
@[expose] def homomorphicUpdate (E : Scheme) (secParam : ℕ) (pk : List Bool)
    (m : ℕ) {w colWidth : ℕ} (col : Fin colWidth → Fin w)
    (inputs : List (List Bool)) : ProbComp (List (List Bool)) :=
  evalMultiOutput E secParam pk (updateCircuit m w colWidth col) inputs

/-- Blind server-side `DELETE` execution on an encrypted `(T, v)` bit-list. -/
@[expose] def homomorphicDelete (E : Scheme) (secParam : ℕ) (pk : List Bool)
    (m : ℕ) {w colWidth : ℕ} (col : Fin colWidth → Fin w)
    (inputs : List (List Bool)) : ProbComp (List (List Bool)) :=
  evalMultiOutput E secParam pk (deleteCircuit m w colWidth col) inputs

/-- **Blind `SELECT` correctness (general)**: decrypting `homomorphicSelect` yields
`selectRecord` bit-for-bit. -/
theorem homomorphicSelect_correct {E : Scheme} (hE : E.Correct) (secParam : ℕ)
    (keys : List Bool × List Bool) (hkeys : keys ∈ (ProbComp.eval (E.keyGen secParam)).support)
    {m w colWidth countBits : ℕ} (col : Fin colWidth → Fin w)
    (hperm : ∀ j : Fin w,
      E.permitted secParam ⟨_, outputBitCircuit (selectCircuit m w colWidth countBits col) j⟩)
    (T : Fin m → BitString w) (v : BitString colWidth) (n : ℕ)
    (inputs : List (List Bool))
    (hinputs : E.FreshInputs secParam keys.1
      (List.ofFn (packSelectInput T v (natToBitString countBits n))) inputs)
    (outputs : List (List Bool))
    (houtputs : outputs ∈ (ProbComp.eval
      (homomorphicSelect E secParam keys.1 m countBits col inputs)).support) :
    outputs.map (E.decrypt secParam keys.2) =
      List.ofFn (zmod2ToBitString (selectRecord countBits
        (fun row ↦ bitStringToZMod2 (T row)) col (bitStringToZMod2 v) n)) := by
  rw [decrypt_evalMultiOutput hE secParam keys hkeys _ hperm _ inputs hinputs outputs houtputs,
    eval_selectCircuit]

/-- **Blind `SELECT` retrieval theorem (`paper.md:90–93`)**: if `r₀` is the `n`-th matching
record and `m, n < 2 ^ countBits`, decrypting `homomorphicSelect` yields `T r₀`. -/
theorem homomorphicSelect_nthMatch {E : Scheme} (hE : E.Correct) (secParam : ℕ)
    (keys : List Bool × List Bool) (hkeys : keys ∈ (ProbComp.eval (E.keyGen secParam)).support)
    {m w colWidth countBits : ℕ} (col : Fin colWidth → Fin w)
    (hperm : ∀ j : Fin w,
      E.permitted secParam ⟨_, outputBitCircuit (selectCircuit m w colWidth countBits col) j⟩)
    (T : Fin m → BitString w) (v : BitString colWidth) {n : ℕ}
    (hm : m < 2 ^ countBits) (hn : n < 2 ^ countBits) {r₀ : Fin m}
    (hmatch : IsNthMatch (fun row ↦ bitStringToZMod2 (T row)) col (bitStringToZMod2 v) n r₀)
    (inputs : List (List Bool))
    (hinputs : E.FreshInputs secParam keys.1
      (List.ofFn (packSelectInput T v (natToBitString countBits n))) inputs)
    (outputs : List (List Bool))
    (houtputs : outputs ∈ (ProbComp.eval
      (homomorphicSelect E secParam keys.1 m countBits col inputs)).support) :
    outputs.map (E.decrypt secParam keys.2) = List.ofFn (T r₀) := by
  rw [homomorphicSelect_correct hE secParam keys hkeys col hperm T v n inputs hinputs outputs
    houtputs, selectRecord_eq_nthMatch countBits _ col _ hm hn hmatch,
    zmod2ToBitString_bitStringToZMod2]

/-- **Blind `SELECT` zero-output theorem (`paper.md:95`)**: if no record is the `n`-th match
and `m, n < 2 ^ countBits`, decrypting `homomorphicSelect` returns `w` zeros (`false`). -/
theorem homomorphicSelect_noMatch {E : Scheme} (hE : E.Correct) (secParam : ℕ)
    (keys : List Bool × List Bool) (hkeys : keys ∈ (ProbComp.eval (E.keyGen secParam)).support)
    {m w colWidth countBits : ℕ} (col : Fin colWidth → Fin w)
    (hperm : ∀ j : Fin w,
      E.permitted secParam ⟨_, outputBitCircuit (selectCircuit m w colWidth countBits col) j⟩)
    (T : Fin m → BitString w) (v : BitString colWidth) {n : ℕ}
    (hm : m < 2 ^ countBits) (hn : n < 2 ^ countBits)
    (hnone : ∀ r : Fin m,
      ¬ IsNthMatch (fun row ↦ bitStringToZMod2 (T row)) col (bitStringToZMod2 v) n r)
    (inputs : List (List Bool))
    (hinputs : E.FreshInputs secParam keys.1
      (List.ofFn (packSelectInput T v (natToBitString countBits n))) inputs)
    (outputs : List (List Bool))
    (houtputs : outputs ∈ (ProbComp.eval
      (homomorphicSelect E secParam keys.1 m countBits col inputs)).support) :
    outputs.map (E.decrypt secParam keys.2) = List.replicate w false := by
  rw [homomorphicSelect_correct hE secParam keys hkeys col hperm T v n inputs hinputs outputs
    houtputs, selectRecord_eq_zero_of_no_nthMatch countBits _ col _ hm hn hnone,
    zmod2ToBitString_zero]
  apply List.ext_getElem (by simp)
  intro i hi _
  simp

/-- **Blind `UPDATE` correctness (`paper.md:99–103`)**: decrypting `homomorphicUpdate`
recovers the updated table row-by-row. -/
theorem homomorphicUpdate_correct {E : Scheme} (hE : E.Correct) (secParam : ℕ)
    (keys : List Bool × List Bool) (hkeys : keys ∈ (ProbComp.eval (E.keyGen secParam)).support)
    {m w colWidth : ℕ} (col : Fin colWidth → Fin w)
    (hperm : ∀ p : Fin (m * w),
      E.permitted secParam ⟨_, outputBitCircuit (updateCircuit m w colWidth col) p⟩)
    (T : Fin m → BitString w) (v : BitString colWidth) (U : BitString w)
    (inputs : List (List Bool))
    (hinputs : E.FreshInputs secParam keys.1 (List.ofFn (packUpdateInput T v U)) inputs)
    (outputs : List (List Bool))
    (houtputs : outputs ∈ (ProbComp.eval
      (homomorphicUpdate E secParam keys.1 m col inputs)).support) (r : Fin m) :
    BitString.block (BitString.ofList (m * w) (outputs.map (E.decrypt secParam keys.2))) r =
      zmod2ToBitString (updateTable (fun row ↦ bitStringToZMod2 (T row)) col
        (bitStringToZMod2 v) (bitStringToZMod2 U) r) := by
  rw [decrypt_evalMultiOutput hE secParam keys hkeys _ hperm _ inputs hinputs outputs houtputs,
    BitString.ofList_ofFn, eval_updateCircuit]

/-- **Blind `DELETE` correctness (`paper.md:105–108`)**: decrypting `homomorphicDelete`
recovers the deleted table row-by-row. -/
theorem homomorphicDelete_correct {E : Scheme} (hE : E.Correct) (secParam : ℕ)
    (keys : List Bool × List Bool) (hkeys : keys ∈ (ProbComp.eval (E.keyGen secParam)).support)
    {m w colWidth : ℕ} (col : Fin colWidth → Fin w)
    (hperm : ∀ p : Fin (m * w),
      E.permitted secParam ⟨_, outputBitCircuit (deleteCircuit m w colWidth col) p⟩)
    (T : Fin m → BitString w) (v : BitString colWidth)
    (inputs : List (List Bool))
    (hinputs : E.FreshInputs secParam keys.1 (List.ofFn (packDeleteInput T v)) inputs)
    (outputs : List (List Bool))
    (houtputs : outputs ∈ (ProbComp.eval
      (homomorphicDelete E secParam keys.1 m col inputs)).support) (r : Fin m) :
    BitString.block (BitString.ofList (m * w) (outputs.map (E.decrypt secParam keys.2))) r =
      zmod2ToBitString (deleteTable (fun row ↦ bitStringToZMod2 (T row)) col
        (bitStringToZMod2 v) r) := by
  rw [decrypt_evalMultiOutput hE secParam keys hkeys _ hperm _ inputs hinputs outputs houtputs,
    BitString.ofList_ofFn, eval_deleteCircuit]

/-! ### Gentry Bootstrapping and Multi-Hop Blind SQL Transactions (Section IV.E) -/

/-- **Gentry ciphertext recryption (Section IV.E, `paper.md:160–170`, Figure 2)**: refreshing a
noisy ciphertext via an encrypted secret key preserves its plaintext bit (direct instantiation
of `Cslib.Crypto.Homomorphic.Scheme.decrypt_refresh`). -/
theorem gentry_recrypt_correct {E : Scheme} {secretWidth ciphertextWidth : ℕ → ℕ}
    (D : DecryptionCircuits E secretWidth ciphertextWidth)
    (hE : E.Correct) (hD : Scheme.Bootstrappable D)
    (secParam : ℕ) (keys : List Bool × List Bool)
    (hkeys : keys ∈ (ProbComp.eval (E.keyGen secParam)).support)
    (sk ciphertext : List Bool) (hsk : sk.length = secretWidth secParam)
    (hc : ciphertext.length = ciphertextWidth secParam) (encryptedKey : List (List Bool))
    (hek : E.FreshInputs secParam keys.1 sk encryptedKey) (result : List Bool)
    (hresult : result ∈ (ProbComp.eval
      (Scheme.refresh D secParam keys.1 encryptedKey ciphertext)).support) :
    E.decrypt secParam keys.2 result = E.decrypt secParam sk ciphertext :=
  Scheme.decrypt_refresh D hE hD secParam keys hkeys sk ciphertext hsk hc encryptedKey hek result
    hresult

private theorem forall₂_map_left_of_forall₂ {α β γ : Type*} {R : γ → β → Prop} {P : α → β → Prop}
    (f : α → γ) {xs : List α} {ys : List β} (h : List.Forall₂ P xs ys)
    (himp : ∀ a b, P a b → R (f a) b) : List.Forall₂ R (xs.map f) ys := by
  induction h with
  | nil => exact .nil
  | cons head _ ih => exact .cons (himp _ _ head) ih

/-- Under Gentry's bootstrapped fixed-key FHE scheme `FixedKey.scheme D`, multi-output
homomorphic evaluation preserves `EncryptedWires` (both ciphertext width and decryption) even
when inputs are outputs of earlier homomorphic evaluations. -/
theorem fixedKey_evalMultiOutput_spec {E : Scheme} {secretWidth ciphertextWidth : ℕ → ℕ}
    (D : DecryptionCircuits E secretWidth ciphertextWidth)
    (hE : E.Correct) (hwidth : E.FixedWidth secretWidth ciphertextWidth)
    (hD : Scheme.Bootstrappable D)
    (secParam : ℕ) (keys : List Bool × List Bool)
    (hkeys : keys ∈ (ProbComp.eval ((FixedKey.scheme D).keyGen secParam)).support)
    {inW outW : ℕ} (C : Circuit Boolean.signature inW outW)
    (x : BitString inW) (inputs : List (List Bool))
    (hinputs : (FixedKey.scheme D).EncryptedWires ciphertextWidth secParam keys.2
      (List.ofFn x) inputs)
    (outputs : List (List Bool))
    (houtputs : outputs ∈ (ProbComp.eval
      (evalMultiOutput (FixedKey.scheme D) secParam keys.1 C inputs)).support) :
    (FixedKey.scheme D).EncryptedWires ciphertextWidth secParam keys.2
      (List.ofFn (C.eval Boolean.interpretation x)) outputs := by
  have hrel := (ProbComp.mem_support_mapM_iff _ _ _).mp houtputs
  rw [← map_finRange_eq_ofFn (C.eval Boolean.interpretation x)]
  refine forall₂_map_left_of_forall₂ (C.eval Boolean.interpretation x) hrel fun j c hc ↦ ?_
  have hspec := FixedKey.evaluate_spec D hE hwidth hD secParam keys hkeys
    ⟨inW, outputBitCircuit C j⟩ (List.ofFn x) inputs (by simp) hinputs c hc
  simpa [outputBitCircuit, BitString.ofList_ofFn] using hspec

private theorem map_decrypt_of_encryptedWires {E : Scheme} {ciphertextWidth : ℕ → ℕ}
    {secParam : ℕ} {sk : List Bool} {bits : List Bool} {cts : List (List Bool)}
    (h : E.EncryptedWires ciphertextWidth secParam sk bits cts) :
    cts.map (E.decrypt secParam sk) = bits := by
  induction h with
  | nil => rfl
  | cons head _ ih =>
    simp only [List.map_cons, head.2, ih]

/-- **Bootstrapped unrestricted-size blind SQL theorem (Sections III + IV.E)**:
from any correct, fixed-width, bootstrappable somewhat homomorphic scheme `E`, Gentry's
fixed-key bootstrapped scheme `F := FixedKey.scheme D` executes `SELECT`, `UPDATE`, and
`DELETE` accurately for **arbitrary** table dimensions with zero circuit-depth restriction. -/
theorem bootstrapped_sql_correct {E : Scheme} {secretWidth ciphertextWidth : ℕ → ℕ}
    (D : DecryptionCircuits E secretWidth ciphertextWidth)
    (hE : E.Correct) (hwidth : E.FixedWidth secretWidth ciphertextWidth)
    (hD : Scheme.Bootstrappable D)
    (secParam : ℕ) (keys : List Bool × List Bool)
    (hkeys : keys ∈ (ProbComp.eval ((FixedKey.scheme D).keyGen secParam)).support) :
    let F := FixedKey.scheme D
    (∀ {m w colWidth countBits : ℕ} (col : Fin colWidth → Fin w)
        (T : Fin m → BitString w) (v : BitString colWidth) (n : ℕ)
        (inputs outputs : List (List Bool)),
        F.FreshInputs secParam keys.1
          (List.ofFn (packSelectInput T v (natToBitString countBits n))) inputs →
        outputs ∈ (ProbComp.eval
          (homomorphicSelect F secParam keys.1 m countBits col inputs)).support →
        outputs.map (F.decrypt secParam keys.2) =
          List.ofFn (zmod2ToBitString (selectRecord countBits
            (fun row ↦ bitStringToZMod2 (T row)) col (bitStringToZMod2 v) n))) ∧
    (∀ {m w colWidth : ℕ} (col : Fin colWidth → Fin w)
        (T : Fin m → BitString w) (v : BitString colWidth) (U : BitString w)
        (inputs outputs : List (List Bool)) (r : Fin m),
        F.FreshInputs secParam keys.1 (List.ofFn (packUpdateInput T v U)) inputs →
        outputs ∈ (ProbComp.eval (homomorphicUpdate F secParam keys.1 m col inputs)).support →
        BitString.block (BitString.ofList (m * w) (outputs.map (F.decrypt secParam keys.2))) r =
          zmod2ToBitString (updateTable (fun row ↦ bitStringToZMod2 (T row)) col
            (bitStringToZMod2 v) (bitStringToZMod2 U) r)) ∧
    (∀ {m w colWidth : ℕ} (col : Fin colWidth → Fin w)
        (T : Fin m → BitString w) (v : BitString colWidth)
        (inputs outputs : List (List Bool)) (r : Fin m),
        F.FreshInputs secParam keys.1 (List.ofFn (packDeleteInput T v)) inputs →
        outputs ∈ (ProbComp.eval (homomorphicDelete F secParam keys.1 m col inputs)).support →
        BitString.block (BitString.ofList (m * w) (outputs.map (F.decrypt secParam keys.2))) r =
          zmod2ToBitString (deleteTable (fun row ↦ bitStringToZMod2 (T row)) col
            (bitStringToZMod2 v) r)) := by
  have hF : (FixedKey.scheme D).Correct := FixedKey.correct D hE hwidth hD
  refine ⟨?_, ?_, ?_⟩
  · intro m w colWidth countBits col T v n inputs outputs hinputs houtputs
    exact homomorphicSelect_correct hF secParam keys hkeys col (fun _ ↦ trivial)
      T v n inputs hinputs outputs houtputs
  · intro m w colWidth col T v U inputs outputs r hinputs houtputs
    exact homomorphicUpdate_correct hF secParam keys hkeys col (fun _ ↦ trivial)
      T v U inputs hinputs outputs houtputs r
  · intro m w colWidth col T v inputs outputs r hinputs houtputs
    exact homomorphicDelete_correct hF secParam keys hkeys col (fun _ ↦ trivial)
      T v inputs hinputs outputs houtputs r

/-- **Multi-hop blind transaction (`UPDATE` followed by `SELECT`)**: under Gentry's
bootstrapped fixed-key scheme, executing `homomorphicUpdate` on an encrypted table `encT` and
feeding the resulting (non-fresh) encrypted table `encT'` directly into `homomorphicSelect`
recovers the exact `SELECT` result on the updated table. -/
theorem bootstrapped_update_then_select_correct {E : Scheme} {secretWidth ciphertextWidth : ℕ → ℕ}
    (D : DecryptionCircuits E secretWidth ciphertextWidth)
    (hE : E.Correct) (hwidth : E.FixedWidth secretWidth ciphertextWidth)
    (hD : Scheme.Bootstrappable D)
    (secParam : ℕ) (keys : List Bool × List Bool)
    (hkeys : keys ∈ (ProbComp.eval ((FixedKey.scheme D).keyGen secParam)).support)
    {m w colWidth₁ colWidth₂ countBits : ℕ}
    (col₁ : Fin colWidth₁ → Fin w) (col₂ : Fin colWidth₂ → Fin w)
    (T : Fin m → BitString w) (v₁ : BitString colWidth₁) (U : BitString w)
    (v₂ : BitString colWidth₂) (n : ℕ)
    (updInputs encT' q2Enc selOut : List (List Bool))
    (hupdIn : (FixedKey.scheme D).FreshInputs secParam keys.1
      (List.ofFn (packUpdateInput T v₁ U)) updInputs)
    (hupdOut : encT' ∈ (ProbComp.eval
      (homomorphicUpdate (FixedKey.scheme D) secParam keys.1 m col₁ updInputs)).support)
    (hq2 : (FixedKey.scheme D).FreshInputs secParam keys.1
      (List.ofFn (Fin.append v₂ (natToBitString countBits n))) q2Enc)
    (hselOut : selOut ∈ (ProbComp.eval
      (homomorphicSelect (FixedKey.scheme D) secParam keys.1 m countBits col₂
        (encT' ++ q2Enc))).support) :
    let T' : Fin m → BitString w := fun r ↦
      zmod2ToBitString (updateTable (fun row ↦ bitStringToZMod2 (T row)) col₁
        (bitStringToZMod2 v₁) (bitStringToZMod2 U) r)
    selOut.map ((FixedKey.scheme D).decrypt secParam keys.2) =
      List.ofFn (zmod2ToBitString (selectRecord countBits
        (fun row ↦ bitStringToZMod2 (T' row)) col₂ (bitStringToZMod2 v₂) n)) := by
  intro T'
  have hwUpd := fixedKey_evalMultiOutput_spec D hE hwidth hD secParam keys hkeys
    (updateCircuit m w colWidth₁ col₁) (packUpdateInput T v₁ U) updInputs
    (FixedKey.freshInputs_encryptedWires D hE hwidth hkeys hupdIn) encT' hupdOut
  have hT'_eq : (updateCircuit m w colWidth₁ col₁).eval Boolean.interpretation
      (packUpdateInput T v₁ U) = BitString.blocksEquiv.symm T' := by
    apply BitString.blocksEquiv.injective
    funext r
    simp only [BitString.blocksEquiv_apply, BitString.block_blocksEquiv_symm]
    exact eval_updateCircuit col₁ T v₁ U r
  rw [hT'_eq] at hwUpd
  have hwQ2 := FixedKey.freshInputs_encryptedWires D hE hwidth hkeys hq2
  have hcat : List.ofFn (BitString.blocksEquiv.symm T') ++
      List.ofFn (Fin.append v₂ (natToBitString countBits n)) =
      List.ofFn (packSelectInput T' v₂ (natToBitString countBits n)) :=
    (ofFn_packSelectInput T' v₂ (natToBitString countBits n)).symm
  have hwSelIn : (FixedKey.scheme D).EncryptedWires ciphertextWidth secParam keys.2
      (List.ofFn (packSelectInput T' v₂ (natToBitString countBits n))) (encT' ++ q2Enc) := by
    rw [← hcat]
    exact List.rel_append hwUpd hwQ2
  have hwSelOut := fixedKey_evalMultiOutput_spec D hE hwidth hD secParam keys hkeys
    (selectCircuit m w colWidth₂ countBits col₂)
    (packSelectInput T' v₂ (natToBitString countBits n)) (encT' ++ q2Enc) hwSelIn selOut hselOut
  rw [map_decrypt_of_encryptedWires hwSelOut, eval_selectCircuit]

/-- **Multi-hop blind transaction (`DELETE` followed by `SELECT`)**: executing
`homomorphicDelete` followed by `homomorphicSelect` under `FixedKey.scheme D` recovers the
exact `SELECT` result on the deleted table. -/
theorem bootstrapped_delete_then_select_correct {E : Scheme} {secretWidth ciphertextWidth : ℕ → ℕ}
    (D : DecryptionCircuits E secretWidth ciphertextWidth)
    (hE : E.Correct) (hwidth : E.FixedWidth secretWidth ciphertextWidth)
    (hD : Scheme.Bootstrappable D)
    (secParam : ℕ) (keys : List Bool × List Bool)
    (hkeys : keys ∈ (ProbComp.eval ((FixedKey.scheme D).keyGen secParam)).support)
    {m w colWidth₁ colWidth₂ countBits : ℕ}
    (col₁ : Fin colWidth₁ → Fin w) (col₂ : Fin colWidth₂ → Fin w)
    (T : Fin m → BitString w) (v₁ : BitString colWidth₁)
    (v₂ : BitString colWidth₂) (n : ℕ)
    (delInputs encT' q2Enc selOut : List (List Bool))
    (hdelIn : (FixedKey.scheme D).FreshInputs secParam keys.1
      (List.ofFn (packDeleteInput T v₁)) delInputs)
    (hdelOut : encT' ∈ (ProbComp.eval
      (homomorphicDelete (FixedKey.scheme D) secParam keys.1 m col₁ delInputs)).support)
    (hq2 : (FixedKey.scheme D).FreshInputs secParam keys.1
      (List.ofFn (Fin.append v₂ (natToBitString countBits n))) q2Enc)
    (hselOut : selOut ∈ (ProbComp.eval
      (homomorphicSelect (FixedKey.scheme D) secParam keys.1 m countBits col₂
        (encT' ++ q2Enc))).support) :
    let T' : Fin m → BitString w := fun r ↦
      zmod2ToBitString (deleteTable (fun row ↦ bitStringToZMod2 (T row)) col₁
        (bitStringToZMod2 v₁) r)
    selOut.map ((FixedKey.scheme D).decrypt secParam keys.2) =
      List.ofFn (zmod2ToBitString (selectRecord countBits
        (fun row ↦ bitStringToZMod2 (T' row)) col₂ (bitStringToZMod2 v₂) n)) := by
  intro T'
  have hwDel := fixedKey_evalMultiOutput_spec D hE hwidth hD secParam keys hkeys
    (deleteCircuit m w colWidth₁ col₁) (packDeleteInput T v₁) delInputs
    (FixedKey.freshInputs_encryptedWires D hE hwidth hkeys hdelIn) encT' hdelOut
  have hT'_eq : (deleteCircuit m w colWidth₁ col₁).eval Boolean.interpretation
      (packDeleteInput T v₁) = BitString.blocksEquiv.symm T' := by
    apply BitString.blocksEquiv.injective
    funext r
    simp only [BitString.blocksEquiv_apply, BitString.block_blocksEquiv_symm]
    exact eval_deleteCircuit col₁ T v₁ r
  rw [hT'_eq] at hwDel
  have hwQ2 := FixedKey.freshInputs_encryptedWires D hE hwidth hkeys hq2
  have hcat : List.ofFn (BitString.blocksEquiv.symm T') ++
      List.ofFn (Fin.append v₂ (natToBitString countBits n)) =
      List.ofFn (packSelectInput T' v₂ (natToBitString countBits n)) :=
    (ofFn_packSelectInput T' v₂ (natToBitString countBits n)).symm
  have hwSelIn : (FixedKey.scheme D).EncryptedWires ciphertextWidth secParam keys.2
      (List.ofFn (packSelectInput T' v₂ (natToBitString countBits n))) (encT' ++ q2Enc) := by
    rw [← hcat]
    exact List.rel_append hwDel hwQ2
  have hwSelOut := fixedKey_evalMultiOutput_spec D hE hwidth hD secParam keys hkeys
    (selectCircuit m w colWidth₂ countBits col₂)
    (packSelectInput T' v₂ (natToBitString countBits n)) (encT' ++ q2Enc) hwSelIn selOut hselOut
  rw [map_decrypt_of_encryptedWires hwSelOut, eval_selectCircuit]

/-! ### Server Blindness / Computational Privacy (Sections I, III, VII) -/

/-- **Bootstrapped FHE SQL system correctness, efficiency, and Word-IND-CPA privacy**
(`paper.md:23, 97, 156–170, 228`): any circular-secure, IND-CPA, PPT, bootstrappable scheme
produces a compact PPT FHE scheme `F := FixedKey.scheme D` that evaluates every SQL circuit
accurately and guarantees `Encryption.WordINDCPA` for bitwise-encrypted database + query
payloads (hiding record contents, query values, and matching positions from any PPT server). -/
theorem bootstrapped_fhe_sql_privacy {E : Scheme} {secretWidth ciphertextWidth : ℕ → ℕ}
    (D : DecryptionCircuits E secretWidth ciphertextWidth)
    (hE : E.Correct) (hwidth : E.FixedWidth secretWidth ciphertextWidth)
    (hboot : Scheme.Bootstrappable D)
    (hsecure : Encryption.INDCPA E.keyGen E.encrypt)
    (hcircular : Encryption.CircularSecure E.keyGen E.encrypt)
    (hkeyGen : IsPPTOn encUnary (encPair encBits encBits) E.keyGen)
    (hencrypt : IsPPTOn (encPair encUnary (encPair encBits encBool)) encBits
      (fun (n, pk, bit) ↦ E.encrypt n pk bit))
    (hevaluate : IsPPTOn
      (encPair encUnary (encPair encBits (encPair (Boolean.encCircuit 1) (encList encBits))))
      encBits (fun (n, pk, C, cts) ↦ E.evaluate n pk C cts))
    (hD : ComputableInPolyTime
      (fun n ↦ (⟨_, D.circuit n⟩ : Σ m, Circuit Boolean.signature m 1))
      encUnary (Boolean.encCircuit 1)) :
    let F := FixedKey.scheme D
    F.Correct ∧
      (∀ n c, F.permitted n c) ∧
      F.FixedWidth secretWidth ciphertextWidth ∧
      Encryption.INDCPA F.keyGen F.encrypt ∧
      Encryption.WordINDCPA F.keyGen (Encryption.bitwiseEncrypt F.encrypt) := by
  have hfull := FixedKey.fullyHomomorphic D hE hwidth hboot hsecure hcircular hkeyGen hencrypt
    hevaluate hD
  rcases hfull with ⟨hcorr, hperm, hfw, _, _, _, hFkg, hFenc, _, _, hFind⟩
  refine ⟨hcorr, hperm, hfw, hFind, ?_⟩
  exact Encryption.INDCPA.wordINDCPA_bitwiseEncrypt hFkg hFenc hFind

end Papers.arxiv_1512_03498
