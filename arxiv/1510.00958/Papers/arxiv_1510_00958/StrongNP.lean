module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akshar Varma, "Existence of k-ary Trees:
   Subtree Sizes, Heights and Depths", arXiv:1510.00958, https://arxiv.org/abs/1510.00958.
   Original paper copyright (c) 2015 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Reduction
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Papers.arxiv_1510_00958.Defs
import CslibFrontier.Computability.Complexity.Classes.NP.Witness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryOrder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.ConditionalMachine
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.NormalForm
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimePrimitives
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Tactic.Linarith

/-!
# Strong NP-Completeness and Pseudo-Polynomial Transformations (`arXiv:1510.00958`)

This module formalizes Definitions 2.8–2.11 and Remark 2.12 of `arXiv:1510.00958` (following
Garey and Johnson, *Computers and Intractability*, Section 4.2) on top of
`Cslib.Complexity`:

* `boundedSubproblem`: the restricted subproblem `A_p` of instances with `Max[I] ≤ p(Length[I])`
  (Definition 2.10).
* `StronglyNPComplete`: `A ∈ NP` and `∃ p, NPComplete enc (boundedSubproblem enc maxVal A p)`
  (Definition 2.10).
* `encWithUnaryMax`: pairs an instance with its `maxVal` in unary so polynomial time in
  `encWithUnaryMax` is polynomial time in `Length[I]` and `Max[I]`.
* `PseudoPolyTransformation`: pseudo-polynomial transformation (Definition 2.11).
* `StronglyNPComplete.of_pseudoPolyTransformation`: Garey–Johnson Lemma 4.1 (Remark 2.12).
* `StronglyNPComplete.npComplete`: every strongly NP-complete problem with polynomial-time
  `maxVal` and a NO-instance is NP-complete.
-/

public section

namespace Papers.arxiv_1510_00958

open Cslib Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-! ### Polynomial monotonicity helpers -/

/-- Every `Polynomial ℕ` is monotone on `ℕ`. -/
theorem polynomial_eval_mono (p : Polynomial ℕ) {a b : ℕ} (hab : a ≤ b) :
    p.eval a ≤ p.eval b := by
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hab i)

/-- Every polynomial function `ℕ → ℕ` is `PolynomiallyBounded`. -/
theorem polynomiallyBounded_polynomial_eval (p : Polynomial ℕ) :
    PolynomiallyBounded (fun n => p.eval n) := by
  rw [polynomiallyBounded_iff_le]
  refine ⟨∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i, p.natDegree, fun n => ?_⟩
  rw [Polynomial.eval_eq_sum_range, Finset.sum_mul]
  exact Finset.sum_le_sum fun i hi => by
    have hil : i ≤ p.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    exact Nat.mul_le_mul_left _
      ((Nat.pow_le_pow_left (Nat.le_succ n) i).trans
        (Nat.pow_le_pow_right (Nat.succ_pos n) hil))

/-! ### Definitions 2.10–2.11: Strong NP-Completeness & Pseudo-Polynomial Transformations -/

/-- The subproblem `A_p` obtained by restricting `A` to instances satisfying
`Max[I] ≤ p(Length[I])` (Definition 2.10). -/
@[expose] def boundedSubproblem {α : Type} (enc : α ↪ List Bool) (maxVal : α → ℕ)
    (A : Set α) (p : Polynomial ℕ) : Set α :=
  { I | I ∈ A ∧ maxVal I ≤ p.eval (enc I).length }

/-- Membership characterization for `boundedSubproblem`. -/
theorem mem_boundedSubproblem {α : Type} {enc : α ↪ List Bool} {maxVal : α → ℕ}
    {A : Set α} {p : Polynomial ℕ} {I : α} :
    I ∈ boundedSubproblem enc maxVal A p ↔ I ∈ A ∧ maxVal I ≤ p.eval (enc I).length := Iff.rfl

/-- A decision problem `A` is Strongly NP-Complete (SNPC) if `A ∈ NP` and there exists a
polynomial `p` such that `A_p` is NP-complete (Definition 2.10). -/
@[expose] def StronglyNPComplete {α : Type} (enc : α ↪ List Bool) (maxVal : α → ℕ)
    (A : Set α) : Prop :=
  A ∈ NP enc ∧ ∃ p : Polynomial ℕ, NPComplete enc (boundedSubproblem enc maxVal A p)

/-- Encoding of an instance `I` paired with its maximum number `maxVal I` in unary;
`(encWithUnaryMax enc maxVal I).length = 2 * (enc I).length + 1 + maxVal I`. -/
@[expose] def encWithUnaryMax {α : Type} (enc : α ↪ List Bool) (maxVal : α → ℕ) :
    α ↪ List Bool :=
  ⟨fun a => encPair enc encUnary (a, maxVal a), fun _ _ h =>
    (Prod.mk.inj ((encPair enc encUnary).injective h)).1⟩

/-- Exact length formula for `encWithUnaryMax`. -/
theorem length_encWithUnaryMax {α : Type} (enc : α ↪ List Bool) (maxVal : α → ℕ) (a : α) :
    (encWithUnaryMax enc maxVal a).length = 2 * (enc a).length + 1 + maxVal a := by
  change (encPair enc encUnary (a, maxVal a)).length = 2 * (enc a).length + 1 + maxVal a
  rw [length_encPair]
  have hu : (encUnary (maxVal a)).length = maxVal a := List.length_replicate
  rw [hu]

/-- Any function computable in ordinary polynomial time on `encA` is computable in time
polynomial in `Length[I]` and `Max[I]`. -/
theorem computableInPolyTime_to_unaryMax {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {maxA : α → ℕ} {f : α → β} (hf : ComputableInPolyTime f encA encB) :
    ComputableInPolyTime f (encWithUnaryMax encA maxA) encB :=
  hf.comp ((ComputableInPolyTime.fst encA encUnary).comp
    (ComputableInPolyTime.of_eq (f := fun a => (a, maxA a)) fun _ => rfl))

/-- A pseudo-polynomial transformation from `(A, encA, maxA)` to `(B, encB, maxB)`
(Definition 2.11): preserves membership, is computable in time polynomial in `Length[I]` and
`Max[I]`, preserves length up to a polynomial, and bounds `Max[f(I)]` polynomially in
`Max[I]` and `Length[I]`. -/
@[expose] def PseudoPolyTransformation {α β : Type}
    (encA : α ↪ List Bool) (maxA : α → ℕ) (A : Set α)
    (encB : β ↪ List Bool) (maxB : β → ℕ) (B : Set β) : Prop :=
  ∃ f : α → β,
    (∀ a, a ∈ A ↔ f a ∈ B) ∧
    ComputableInPolyTime f (encWithUnaryMax encA maxA) encB ∧
    (∃ p : Polynomial ℕ, ∀ a, (encA a).length ≤ p.eval (encB (f a)).length) ∧
    (∃ p' : Polynomial ℕ, ∀ a, maxB (f a) ≤ p'.eval (maxA a + (encA a).length))

/-! ### Core Lemmas for Remark 2.12 (Garey–Johnson Lemma 4.1) -/

/-- Checking `maxVal a ≤ q(Length[a])` is computable in polynomial time when `maxVal` is. -/
theorem computableInPolyTime_maxLePoly {α : Type} {enc : α ↪ List Bool} {maxVal : α → ℕ}
    (hmax : ComputableInPolyTime maxVal enc encNat) (q : Polynomial ℕ) :
    ComputableInPolyTime (fun a => decide (maxVal a ≤ q.eval (enc a).length)) enc encBool := by
  have hlen : ComputableInPolyTime (fun a => (enc a).length) enc encUnary :=
    ComputableInPolyTime.encoding_length enc
  have hq : ComputableInPolyTime (fun a => q.eval (enc a).length) enc encUnary :=
    (ComputableInPolyTime.unary_eval q).comp hlen
  have hqbin : ComputableInPolyTime (fun a => q.eval (enc a).length) enc encNat :=
    ComputableInPolyTime.unary_to_binary.comp hq
  exact ComputableInPolyTime.binary_le' hmax hqbin

/-- If `A ∈ NP enc` and `maxVal` is polynomial-time computable, then `boundedSubproblem` is in
`NP enc`. -/
theorem boundedSubproblem_mem_NP {α : Type} {enc : α ↪ List Bool} {maxVal : α → ℕ}
    {A : Set α} (hA : A ∈ NP enc) (hmax : ComputableInPolyTime maxVal enc encNat)
    (q : Polynomial ℕ) : boundedSubproblem enc maxVal A q ∈ NP enc := by
  obtain ⟨r, V, hV, hVer⟩ := hA
  refine ⟨r, fun x => V x && decide (maxVal x.1 ≤ q.eval (enc x.1).length), ?_, ?_⟩
  · have hcond : ComputableInPolyTime
        (fun x : α × List Bool => decide (maxVal x.1 ≤ q.eval (enc x.1).length))
        (encPair enc encBits) encBool :=
      (computableInPolyTime_maxLePoly hmax q).comp (ComputableInPolyTime.fst enc encBits)
    exact ComputableInPolyTime.bool_and.comp (hV.prod hcond)
  · intro a
    simp only [boundedSubproblem, Set.mem_ofPred_eq, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨ha, hle⟩
      obtain ⟨w, hwlen, hw⟩ := (hVer a).mp ha
      exact ⟨w, hwlen, hw, hle⟩
    · rintro ⟨w, hwlen, hw, hle⟩
      exact ⟨(hVer a).mpr ⟨w, hwlen, hw⟩, hle⟩

/-- Restricting a pseudo-polynomial function to instances with `maxA a ≤ q(Length[a])` (returning
a fixed fallback `y₀` otherwise) yields an ordinary polynomial-time function on `encA`. -/
theorem computableInPolyTime_guarded_of_unaryMax {α β : Type}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool} {maxA : α → ℕ} {f : α → β}
    (hf : ComputableInPolyTime f (encWithUnaryMax encA maxA) encB)
    (hmaxA : ComputableInPolyTime maxA encA encNat)
    (q : Polynomial ℕ) (y₀ : β) :
    ComputableInPolyTime
      (fun a => if decide (maxA a ≤ q.eval (encA a).length) then f a else y₀) encA encB := by
  let c : α → Bool := fun a => decide (maxA a ≤ q.eval (encA a).length)
  have hc : ComputableInPolyTime c encA encBool := computableInPolyTime_maxLePoly hmaxA q
  let pad : α → α × ℕ := fun a => (a, min (q.eval (encA a).length) (maxA a))
  have hlen : ComputableInPolyTime (fun a => (encA a).length) encA encUnary :=
    ComputableInPolyTime.encoding_length encA
  have hq : ComputableInPolyTime (fun a => q.eval (encA a).length) encA encUnary :=
    (ComputableInPolyTime.unary_eval q).comp hlen
  have hmin : ComputableInPolyTime (fun a => min (q.eval (encA a).length) (maxA a))
      encA encUnary :=
    ComputableInPolyTime.binary_min_unary' hq hmaxA
  have hpad : ComputableInPolyTime pad encA (encPair encA encUnary) :=
    ComputableInPolyTime.id'.prod hmin
  have hconst : ComputableInPolyTime (fun _ : α => y₀) encA encB :=
    ComputableInPolyTime.const y₀
  obtain ⟨cc, dc, kc, Qc, _, tmc, htmc⟩ := Internal.NormalForm.polyTime hc
  obtain ⟨cp, dp, kp, Qp, _, tmp, htmp⟩ := Internal.NormalForm.polyTime hpad
  obtain ⟨cf, df, kf, Qf, _, tmf, htmf⟩ := Internal.NormalForm.polyTime hf
  obtain ⟨cg, dg, kg, Qg, _, tmg, htmg⟩ := Internal.NormalForm.polyTime hconst
  let tComp : α → ℕ := fun a =>
    cp * ((encA a).length + 1) ^ dp +
    cf * (2 * (encA a).length + 1 + q.eval (encA a).length + 1) ^ df +
    4 * (2 * (encA a).length + 1 + q.eval (encA a).length) + 9
  let sComp : α → ℕ := fun a =>
    cp * ((encA a).length + 1) ^ dp +
    cf * (2 * (encA a).length + 1 + q.eval (encA a).length + 1) ^ df +
    5 * (2 * (encA a).length + 1 + q.eval (encA a).length) + (10 * (kp + kf) + 100)
  have hbranch : ∀ a : {a // c a = true},
      (tmf.comp tmp true).ComputesTidilyInTimeAndSpace (encA a.1) (encB (f a.1))
        (tComp a.1) (sComp a.1) := by
    rintro ⟨a, ha⟩
    have hle : maxA a ≤ q.eval (encA a).length := of_decide_eq_true ha
    have hpad_eq : encPair encA encUnary (pad a) = encWithUnaryMax encA maxA a := by
      simp only [pad, min_eq_right hle]
      rfl
    have h1 := htmp a
    rw [hpad_eq] at h1
    have h2 := htmf a
    have hcomp := h1.comp h2 true
    have hlen_u : (encWithUnaryMax encA maxA a).length ≤
        2 * (encA a).length + 1 + q.eval (encA a).length := by
      rw [length_encWithUnaryMax]; omega
    have hpow_le : ((encWithUnaryMax encA maxA a).length + 1) ^ df ≤
        (2 * (encA a).length + 1 + q.eval (encA a).length + 1) ^ df :=
      Nat.pow_le_pow_left (by omega) df
    have hmul_le : cf * ((encWithUnaryMax encA maxA a).length + 1) ^ df ≤
        cf * (2 * (encA a).length + 1 + q.eval (encA a).length + 1) ^ df :=
      Nat.mul_le_mul_left cf hpow_le
    refine hcomp.mono ?_ ?_
    · dsimp only [tComp]; omega
    · dsimp only [sComp]; omega
  obtain ⟨C, k, Q, _, tm, htm⟩ := Internal.conditional
    (encIn := encA) (encOut := encB) (encC := encBool) (c := c) (f := f) (g := fun _ => y₀)
    (tc := fun a => cc * ((encA a).length + 1) ^ dc)
    (sc := fun a => cc * ((encA a).length + 1) ^ dc)
    (tf := tComp) (sf := sComp)
    (tg := fun a => cg * ((encA a).length + 1) ^ dg)
    (sg := fun a => cg * ((encA a).length + 1) ^ dg)
    htmc hbranch (fun x => htmg x.1)
  let T : ℕ → ℕ := fun n =>
    cc * (n + 1) ^ dc +
    (cp * (n + 1) ^ dp + cf * (2 * n + 1 + q.eval n + 1) ^ df +
      5 * (2 * n + 1 + q.eval n) + (10 * (kp + kf) + 100)) +
    cg * (n + 1) ^ dg + C
  have hT_pb : PolynomiallyBounded T := by
    have hqpb : PolynomiallyBounded (fun n => q.eval n) := polynomiallyBounded_polynomial_eval q
    dsimp only [T]
    fun_prop
  refine ⟨T, T, hT_pb, hT_pb, k, Q, inferInstance, tm, fun a => ?_⟩
  have hstep := htm a
  refine (hstep.mono ?_ ?_).computesInTimeAndSpace <;>
  · dsimp only [T, tComp, sComp]
    split_ifs <;> omega

/-- **Remark 2.12 (Garey–Johnson Lemma 4.1)**: If `A` is Strongly NP-Complete, `B ∈ NP`,
`B` has a NO-instance, `maxA` and `maxB` are polynomial-time computable, and there is a
pseudo-polynomial transformation from `A` to `B`, then `B` is Strongly NP-Complete. -/
theorem StronglyNPComplete.of_pseudoPolyTransformation {α β : Type}
    {encA : α ↪ List Bool} {maxA : α → ℕ} {A : Set α}
    {encB : β ↪ List Bool} {maxB : β → ℕ} {B : Set β}
    (h1 : StronglyNPComplete encA maxA A)
    (h2_NP : B ∈ NP encB)
    (hmaxA : ComputableInPolyTime maxA encA encNat)
    (hmaxB : ComputableInPolyTime maxB encB encNat)
    (hno : ∃ y₀, y₀ ∉ B)
    (htrans : PseudoPolyTransformation encA maxA A encB maxB B) :
    StronglyNPComplete encB maxB B := by
  obtain ⟨_, q₁, hq₁_npc⟩ := h1
  obtain ⟨y₀, hy₀⟩ := hno
  obtain ⟨f, hmem, hf_comp, ⟨p, hlen⟩, ⟨p', hmax⟩⟩ := htrans
  let q₂ : Polynomial ℕ := p'.comp (q₁.comp p + p)
  refine ⟨h2_NP, q₂, boundedSubproblem_mem_NP h2_NP hmaxB q₂, ?_⟩
  refine hq₁_npc.2.trans ?_
  refine ⟨fun a => if decide (maxA a ≤ q₁.eval (encA a).length) then f a else y₀,
    computableInPolyTime_guarded_of_unaryMax hf_comp hmaxA q₁ y₀, fun a => ?_⟩
  simp only [boundedSubproblem, Set.mem_ofPred_eq]
  by_cases hcond : maxA a ≤ q₁.eval (encA a).length
  · simp only [decide_eq_true hcond, ↓reduceIte]
    have hq₂ : maxB (f a) ≤ q₂.eval (encB (f a)).length := by
      have h1' : (encA a).length ≤ p.eval (encB (f a)).length := hlen a
      have h2' : maxA a ≤ q₁.eval (p.eval (encB (f a)).length) :=
        hcond.trans (polynomial_eval_mono q₁ h1')
      have h3' : maxA a + (encA a).length ≤ (q₁.comp p + p).eval (encB (f a)).length := by
        simp only [Polynomial.eval_add, Polynomial.eval_comp]
        omega
      exact (hmax a).trans (by
        simpa only [q₂, Polynomial.eval_comp] using polynomial_eval_mono p' h3')
    exact ⟨fun ⟨ha, _⟩ => ⟨(hmem a).mp ha, hq₂⟩, fun ⟨hfa, _⟩ => ⟨(hmem a).mpr hfa, hcond⟩⟩
  · simp only [decide_eq_false hcond, Bool.false_eq_true, ↓reduceIte]
    exact ⟨fun ⟨_, hle⟩ => absurd hle hcond, fun ⟨hy, _⟩ => absurd hy hy₀⟩

/-- Every Strongly NP-Complete problem with polynomial-time `maxVal` and a NO-instance is
NP-Complete. -/
theorem StronglyNPComplete.npComplete {α : Type} {enc : α ↪ List Bool} {maxVal : α → ℕ}
    {A : Set α} (h : StronglyNPComplete enc maxVal A)
    (hmax : ComputableInPolyTime maxVal enc encNat) (hno : ∃ y₀, y₀ ∉ A) :
    NPComplete enc A := by
  obtain ⟨hNP, q, hq_npc⟩ := h
  obtain ⟨y₀, hy₀⟩ := hno
  refine ⟨hNP, hq_npc.2.trans ?_⟩
  refine ⟨fun a => if decide (maxVal a ≤ q.eval (enc a).length) then a else y₀, ?_, fun a => ?_⟩
  · exact ComputableInPolyTime.ite' (computableInPolyTime_maxLePoly hmax q)
      ComputableInPolyTime.id' (ComputableInPolyTime.const y₀)
  · simp only [boundedSubproblem, Set.mem_ofPred_eq]
    by_cases hcond : maxVal a ≤ q.eval (enc a).length
    · simp [hcond]
    · simp [hcond, hy₀]

/-! ### Polynomial-time computability of `listMax`, `pairListMax`, and `tripleListMax` -/

/-- `listMax` is computable in polynomial time on binary lists (`encList encNat`). -/
@[fun_prop]
theorem computableInPolyTime_listMax :
    ComputableInPolyTime listMax encNatList encNat := by
  have hstep : ComputableInPolyTime (fun p : ℕ × ℕ => max p.1 p.2) (encPair encNat encNat) encNat :=
    ComputableInPolyTime.binary_max' (ComputableInPolyTime.fst encNat encNat)
      (ComputableInPolyTime.snd encNat encNat)
  have hlen_nat : ∀ a b : ℕ, a ≤ b → (encNat a).length ≤ (encNat b).length := by
    intro a b hab
    change a.bits.length ≤ b.bits.length
    have ha := Nat.size_eq_bits_len a
    have hb := Nat.size_eq_bits_len b
    have hsz := Nat.size_le_size hab
    omega
  have hfold_le : ∀ (l : List ℕ) (i : ℕ), ((l.take i).foldl max 0) ≤ listMax l := by
    intro l i
    rw [show ((l.take i).foldl max 0) = listMax (l.take i) from rfl, listMax_le_iff]
    exact fun a ha => le_listMax_of_mem (List.mem_of_mem_take ha)
  have hmax_enc : ∀ (l : List ℕ) (a : ℕ), a ∈ l →
      (encNat a).length ≤ (encList encNat l).length := by
    intro l a ha
    have hsum := sum_length_le_length_encList (enc := encNat) l
    have hmem : (encNat a).length ≤ (l.map fun x => (encNat x).length).sum :=
      List.le_sum_of_mem (List.mem_map_of_mem ha)
    exact hmem.trans hsum
  have hacc_enc : ∀ (l : List ℕ) (i : ℕ),
      (encNat ((l.take i).foldl max 0)).length ≤ (encList encNat l).length := by
    intro l i
    by_cases hl : l = []
    · subst hl
      simp only [List.take_nil, List.foldl_nil]
      change (0 : ℕ).bits.length ≤ _
      simp
    · exact (hlen_nat _ _ (hfold_le l i)).trans (hmax_enc l _ (listMax_mem_of_ne_nil hl))
  exact ComputableInPolyTime.foldl (encA := encNat) (encB := encNat)
    (encL := encList encNat) (encBA := encPair encNat encNat)
    (encS := encPair (encList encNat) encNat)
    (encO := encOption (encPair (encList encNat) encNat))
    ComputableInPolyTime.id' (ComputableInPolyTime.const 0) hstep
    (L := fun n => 3 * n + 2) (by fun_prop)
    (fun l => (length_le_length_encList encNat l).trans (by rw [length_encNatList_eq]; omega))
    (fun l i hi => by
      rw [length_encPair]
      have h1 := hacc_enc l i
      have h2 := hmax_enc l l[i] (List.getElem_mem hi)
      dsimp only []
      rw [length_encNatList_eq] at h1 h2 ⊢
      omega)
    (fun l i _ => by
      rw [length_encPair]
      have hdrop : (encList encNat (l.drop i)).length ≤ (encList encNat l).length :=
        length_encList_sublist encNat (List.drop_sublist i l)
      have hacc := hacc_enc l i
      have hlen := length_encNatList_eq l
      dsimp only []
      omega)

/-- `pairListMax` is computable in polynomial time on `encPairList`. -/
@[fun_prop]
theorem computableInPolyTime_pairListMax :
    ComputableInPolyTime pairListMax encPairList encNat := by
  rw [show pairListMax = fun l => max (listMax (l.map Prod.fst)) (listMax (l.map Prod.snd)) from
    funext pairListMax_eq_max]
  exact ComputableInPolyTime.binary_max'
    (computableInPolyTime_listMax.comp
      (ComputableInPolyTime.map (ComputableInPolyTime.fst encNat encNat)))
    (computableInPolyTime_listMax.comp
      (ComputableInPolyTime.map (ComputableInPolyTime.snd encNat encNat)))

/-- `tripleListMax` is computable in polynomial time on `encTripleList`. -/
@[fun_prop]
theorem computableInPolyTime_tripleListMax :
    ComputableInPolyTime tripleListMax encTripleList encNat := by
  rw [show tripleListMax = fun l => max (listMax (l.map Prod.fst)) (pairListMax (l.map Prod.snd))
    from funext tripleListMax_eq_max]
  exact ComputableInPolyTime.binary_max'
    (computableInPolyTime_listMax.comp
      (ComputableInPolyTime.map (ComputableInPolyTime.fst encNat (encPair encNat encNat))))
    (computableInPolyTime_pairListMax.comp
      (ComputableInPolyTime.map (ComputableInPolyTime.snd encNat (encPair encNat encNat))))

end Papers.arxiv_1510_00958
