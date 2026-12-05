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

public import Cslib.Computability.Circuit.Boolean.Basic
public import Cslib.Computability.Circuit.Composition
public import CslibFrontier.Foundations.Data.BitString.Block
public import Papers.arxiv_1512_03498.SqlAlgebra

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

/-!
# Explicit Boolean Circuits for Secured SQL Operations (Section III & Section VI)

Constructs concrete fan-in-2 De Morgan Boolean circuits (`Cslib.Circuits.Circuit
Cslib.Circuits.Boolean.signature`) implementing the Section III SQL `SELECT`, `UPDATE`, and
`DELETE` sub-circuits of Gahi, Guennoun, and El-Khatib, *A Secure Database System using
Homomorphic Encryption Schemes* (`arXiv:1512.03498`,
`paper.md`, lines 52–109), proves exact functional equivalence
with the algebraic Section III semantics (`SqlAlgebra.lean`), and establishes explicit
polynomial gate-count bounds mirroring Section VI.

## Main definitions

* `Papers.arxiv_1512_03498.matchIndicatorCircuit`: Boolean circuit for `I_R` (`paper.md:60`).
* `Papers.arxiv_1512_03498.incCircuit`, `scanIncCircuit`: linear-size ripple-carry increment
  and prefix-sum circuits for `S_R` (`paper.md:68`).
* `Papers.arxiv_1512_03498.selectCircuit`: full `SELECT` circuit outputting `R_S`
  (`paper.md:60–95`).
* `Papers.arxiv_1512_03498.updateCircuit`: full `UPDATE` circuit outputting `T'`
  (`paper.md:101`).
* `Papers.arxiv_1512_03498.deleteCircuit`: full `DELETE` circuit outputting `T'`
  (`paper.md:107`).
* `Papers.arxiv_1512_03498.packSelectInput`, `packUpdateInput`, `packDeleteInput`:
  canonical bit-string input packings using `Cslib.BitString.blocksEquiv`.

## Main results

* `eval_matchIndicatorCircuit`: `matchIndicatorCircuit` computes `matchIndicator`.
* `eval_incCircuit`, `eval_scanIncCircuit`: `incCircuit` and `scanIncCircuit` compute `incBits`
  and `natToBitString countBits (prefixMatchCount ...)`.
* `eval_selectCircuit`, `eval_selectCircuit_eq_nthMatch`,
  `eval_selectCircuit_eq_zero_of_no_nthMatch`: exact correctness of `selectCircuit`.
* `eval_updateCircuit`, `eval_deleteCircuit`: exact correctness of `updateCircuit` and
  `deleteCircuit`.
* `size_deleteCircuit`, `size_updateCircuit`, `size_selectCircuit_le`: explicit polynomial
  gate-count formulas showing `deleteCircuit.size ≤ updateCircuit.size`.
-/

public section

namespace Papers.arxiv_1512_03498

open Cslib Cslib.Circuits Cslib.Circuits.Boolean

private theorem append_one_zero {α : Type*} (u v : Fin 1 → α) :
    Fin.append u v (0 : Fin 2) = u 0 := rfl

private theorem append_one_one {α : Type*} (u v : Fin 1 → α) :
    Fin.append u v (1 : Fin 2) = v 0 := rfl

private theorem zmod2ToBool_bitStringToZMod2_coord {w : ℕ} (x : BitString w) (j : Fin w) :
    zmod2ToBool (bitStringToZMod2 x j) = x j := by
  rw [← zmod2ToBitString_coord, zmod2ToBitString_bitStringToZMod2]

/-! ### Primitive De Morgan Gate Circuits and Combinators -/

/-- Single-gate constant Boolean circuit (`size = 1`). -/
@[expose] def constCircuit (b : Bool) : Circuit signature 0 1 :=
  ⟨Program.empty.gate ⟨.const b, Fin.elim0⟩, fun _ ↦ .gate 0⟩

/-- Single-gate Boolean NOT circuit (`size = 1`). -/
@[expose] def notCircuit : Circuit signature 1 1 :=
  ⟨Program.empty.gate ⟨.not, fun _ ↦ .input 0⟩, fun _ ↦ .gate 0⟩

/-- Single-gate Boolean AND circuit (`size = 1`). -/
@[expose] def andCircuit : Circuit signature 2 1 :=
  ⟨Program.empty.gate ⟨.and, fun i ↦ .input i⟩, fun _ ↦ .gate 0⟩

/-- Single-gate Boolean OR circuit (`size = 1`). -/
@[expose] def orCircuit : Circuit signature 2 1 :=
  ⟨Program.empty.gate ⟨.or, fun i ↦ .input i⟩, fun _ ↦ .gate 0⟩

@[simp] theorem size_constCircuit (b : Bool) : (constCircuit b).size = 1 := rfl
@[simp] theorem size_notCircuit : notCircuit.size = 1 := rfl
@[simp] theorem size_andCircuit : andCircuit.size = 1 := rfl
@[simp] theorem size_orCircuit : orCircuit.size = 1 := rfl

@[simp] theorem eval_constCircuit (b : Bool) (x : BitString 0) (o : Fin 1) :
    (constCircuit b).eval interpretation x o = b := rfl

@[simp] theorem eval_notCircuit (x : BitString 1) (o : Fin 1) :
    notCircuit.eval interpretation x o = !x 0 := rfl

@[simp] theorem eval_andCircuit (x : BitString 2) (o : Fin 1) :
    andCircuit.eval interpretation x o = (x 0 && x 1) := rfl

@[simp] theorem eval_orCircuit (x : BitString 2) (o : Fin 1) :
    orCircuit.eval interpretation x o = (x 0 || x 1) := rfl

/-- 4-gate Boolean XOR circuit `(a ∨ b) ∧ ¬(a ∧ b)`. -/
@[expose] def xorCircuit : Circuit signature 2 1 :=
  andCircuit.comp (orCircuit.append (notCircuit.comp andCircuit))

/-- 5-gate Boolean XNOR (bit-equality) circuit `¬(a ⊕ b)`. -/
@[expose] def xnorCircuit : Circuit signature 2 1 :=
  notCircuit.comp xorCircuit

/-- 4-gate 2-to-1 multiplexer circuit `(!s ∧ r) ∨ (s ∧ u)` (`UPDATE` bit formula). -/
@[expose] def muxCircuit : Circuit signature 3 1 :=
  let notS := notCircuit.mapInputs (fun _ ↦ (0 : Fin 3))
  let rWire := Circuit.wiring signature (fun _ : Fin 1 ↦ (1 : Fin 3))
  let sWire := Circuit.wiring signature (fun _ : Fin 1 ↦ (0 : Fin 3))
  let uWire := Circuit.wiring signature (fun _ : Fin 1 ↦ (2 : Fin 3))
  orCircuit.comp
    ((andCircuit.comp (notS.append rWire)).append (andCircuit.comp (sWire.append uWire)))

/-- 2-gate conditional-zero circuit `!s ∧ r` (`DELETE` bit formula). -/
@[expose] def delBitCircuit : Circuit signature 2 1 :=
  andCircuit.comp
    ((notCircuit.mapInputs (fun _ ↦ (0 : Fin 2))).append
      (Circuit.wiring signature (fun _ : Fin 1 ↦ (1 : Fin 2))))

@[simp] theorem size_xorCircuit : xorCircuit.size = 4 := rfl
@[simp] theorem size_xnorCircuit : xnorCircuit.size = 5 := rfl
@[simp] theorem size_muxCircuit : muxCircuit.size = 4 := rfl
@[simp] theorem size_delBitCircuit : delBitCircuit.size = 2 := rfl

@[simp] theorem eval_xorCircuit (x : BitString 2) (o : Fin 1) :
    xorCircuit.eval interpretation x o = (x 0 ^^ x 1) := by
  simp only [xorCircuit, Circuit.eval_comp, Circuit.eval_append, eval_andCircuit,
    append_one_zero, append_one_one, eval_orCircuit, eval_notCircuit]
  cases hx0 : x 0 <;> cases hx1 : x 1 <;> rfl

@[simp] theorem eval_xnorCircuit (x : BitString 2) (o : Fin 1) :
    xnorCircuit.eval interpretation x o = decide (x 0 = x 1) := by
  simp only [xnorCircuit, Circuit.eval_comp, eval_notCircuit, eval_xorCircuit]
  cases hx0 : x 0 <;> cases hx1 : x 1 <;> rfl

@[simp] theorem eval_muxCircuit (x : BitString 3) (o : Fin 1) :
    muxCircuit.eval interpretation x o = if x 0 then x 2 else x 1 := by
  simp only [muxCircuit, Circuit.eval_comp, Circuit.eval_append, Circuit.eval_mapInputs,
    Circuit.eval_wiring, eval_orCircuit, append_one_zero, append_one_one, eval_andCircuit,
    eval_notCircuit, Function.comp_apply]
  cases hx0 : x 0 <;> cases hx1 : x 1 <;> cases hx2 : x 2 <;> rfl

@[simp] theorem eval_delBitCircuit (x : BitString 2) (o : Fin 1) :
    delBitCircuit.eval interpretation x o = (!x 0 && x 1) := by
  simp only [delBitCircuit, Circuit.eval_comp, Circuit.eval_append, Circuit.eval_mapInputs,
    Circuit.eval_wiring, eval_andCircuit, append_one_zero, append_one_one, eval_notCircuit,
    Function.comp_apply]

/-- Combine `k` single-output circuits sharing `inW` inputs into one `k`-output circuit. -/
@[expose] def combineCircuits {inW : ℕ} :
    {k : ℕ} → (Fin k → Circuit signature inW 1) → Circuit signature inW k
  | 0, _ => Circuit.wiring signature Fin.elim0
  | _ + 1, f => (combineCircuits fun i ↦ f i.castSucc).append (f (Fin.last _))

/-- Gate count of `combineCircuits` is the sum of the component gate counts. -/
theorem size_combineCircuits {inW : ℕ} :
    {k : ℕ} → (f : Fin k → Circuit signature inW 1) →
      (combineCircuits f).size = ∑ i : Fin k, (f i).size
  | 0, _ => rfl
  | k + 1, f => by
    simp only [combineCircuits, Circuit.size_append, Fin.sum_univ_castSucc]
    rw [size_combineCircuits (fun i : Fin k ↦ f i.castSucc)]

/-- Evaluating `combineCircuits f` at output `i` equals evaluating `f i` at output `0`. -/
@[simp] theorem eval_combineCircuits {inW : ℕ} :
    {k : ℕ} → (f : Fin k → Circuit signature inW 1) → (x : BitString inW) → (i : Fin k) →
      (combineCircuits f).eval interpretation x i = (f i).eval interpretation x 0
  | 0, _, _, i => i.elim0
  | k + 1, f, x, i => by
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · change ((combineCircuits fun t : Fin k ↦ f t.castSucc).append (f (Fin.last k))).eval
        interpretation x (Fin.natAdd k 0) = (f (Fin.last k)).eval interpretation x 0
      rw [Circuit.eval_append, Fin.append_right]
    · change ((combineCircuits fun t : Fin k ↦ f t.castSucc).append (f (Fin.last k))).eval
        interpretation x (Fin.castAdd 1 j) = (f j.castSucc).eval interpretation x 0
      rw [Circuit.eval_append, Fin.append_left]
      exact eval_combineCircuits (fun t : Fin k ↦ f t.castSucc) x j

/-- `k`-input conjunction fold circuit (`size = k + 1`). -/
@[expose] def andAllCircuit : (k : ℕ) → Circuit signature k 1
  | 0 => constCircuit true
  | k + 1 =>
    andCircuit.comp
      (((andAllCircuit k).mapInputs Fin.castSucc).append
        (Circuit.wiring signature fun _ : Fin 1 ↦ Fin.last k))

theorem size_andAllCircuit : (k : ℕ) → (andAllCircuit k).size = k + 1
  | 0 => rfl
  | k + 1 => by
    simp only [andAllCircuit, Circuit.size_comp, Circuit.size_append, Circuit.mapInputs_size,
      Circuit.size_wiring, size_andCircuit, size_andAllCircuit k]

/-- `andAllCircuit k` returns `true` iff all `k` input bits are `true`. -/
@[simp] theorem eval_andAllCircuit :
    (k : ℕ) → (x : BitString k) → (o : Fin 1) →
      (andAllCircuit k).eval interpretation x o = decide (∀ i : Fin k, x i = true)
  | 0, x, o => by simp [andAllCircuit]
  | k + 1, x, o => by
    simp only [andAllCircuit, Circuit.eval_comp, Circuit.eval_append, Circuit.eval_mapInputs,
      Circuit.eval_wiring, eval_andCircuit, append_one_zero, append_one_one, Function.comp_apply,
      eval_andAllCircuit k (x ∘ Fin.castSucc) 0]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · intro ⟨hinit, hlast⟩ i
      exact Fin.lastCases hlast hinit i
    · intro hall
      exact ⟨fun j ↦ hall j.castSucc, hall (Fin.last k)⟩

/-- `k`-input XOR-sum fold circuit (`size = 4 * k + 1`). -/
@[expose] def xorAllCircuit : (k : ℕ) → Circuit signature k 1
  | 0 => constCircuit false
  | k + 1 =>
    xorCircuit.comp
      (((xorAllCircuit k).mapInputs Fin.castSucc).append
        (Circuit.wiring signature fun _ : Fin 1 ↦ Fin.last k))

theorem size_xorAllCircuit : (k : ℕ) → (xorAllCircuit k).size = 4 * k + 1
  | 0 => rfl
  | k + 1 => by
    simp only [xorAllCircuit, Circuit.size_comp, Circuit.size_append, Circuit.mapInputs_size,
      Circuit.size_wiring, size_xorCircuit, size_xorAllCircuit k]
    omega

/-- `xorAllCircuit k` computes the `ZMod 2` sum of its `k` input bits. -/
@[simp] theorem eval_xorAllCircuit :
    (k : ℕ) → (x : BitString k) → (o : Fin 1) →
      (xorAllCircuit k).eval interpretation x o =
        zmod2ToBool (∑ i : Fin k, boolToZMod2 (x i))
  | 0, x, o => by simp [xorAllCircuit]
  | k + 1, x, o => by
    simp only [xorAllCircuit, Circuit.eval_comp, Circuit.eval_append, Circuit.eval_mapInputs,
      Circuit.eval_wiring, eval_xorCircuit, append_one_zero, append_one_one, Function.comp_apply,
      Fin.sum_univ_castSucc, eval_xorAllCircuit k (x ∘ Fin.castSucc) 0, zmod2ToBool_add,
      zmod2ToBool_boolToZMod2]

/-! ### Sub-Circuit 1: Match Indicator Circuit (`paper.md:60`) -/

/-- Sub-circuit 1 (`paper.md:60`): equality indicator comparing two `colWidth`-bit strings
`(c, v)` (`size = 6 * colWidth + 1`). -/
@[expose] def matchIndicatorCircuit (colWidth : ℕ) : Circuit signature (colWidth + colWidth) 1 :=
  (andAllCircuit colWidth).comp <|
    combineCircuits fun i : Fin colWidth ↦
      xnorCircuit.mapInputs fun b : Fin 2 ↦
        if b = 0 then Fin.castAdd colWidth i else Fin.natAdd colWidth i

/-- Exact gate count of `matchIndicatorCircuit colWidth`. -/
theorem size_matchIndicatorCircuit (colWidth : ℕ) :
    (matchIndicatorCircuit colWidth).size = 6 * colWidth + 1 := by
  simp only [matchIndicatorCircuit, Circuit.size_comp, size_andAllCircuit, size_combineCircuits,
    Circuit.mapInputs_size, size_xnorCircuit, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul]
  omega

/-- `matchIndicatorCircuit` computes exact bit-string equality and agrees with `matchIndicator`. -/
theorem eval_matchIndicatorCircuit (colWidth : ℕ) (c v : BitString colWidth) (o : Fin 1) :
    (matchIndicatorCircuit colWidth).eval interpretation (Fin.append c v) o =
      zmod2ToBool (matchIndicator (bitStringToZMod2 c) (bitStringToZMod2 v)) := by
  simp only [matchIndicatorCircuit, Circuit.eval_comp, eval_andAllCircuit, eval_combineCircuits,
    Circuit.eval_mapInputs, eval_xnorCircuit, Function.comp_apply, ↓reduceIte, Fin.one_eq_zero_iff,
    Nat.reduceEqDiff, Fin.append_left, Fin.append_right, matchIndicator_eq_ite,
    bitStringToZMod2_injective.eq_iff]
  apply Bool.eq_iff_iff.mpr
  by_cases h : c = v
  · simp [h]
  · simp only [h, ↓reduceIte, zmod2ToBool_zero, Bool.false_eq_true, iff_false, decide_eq_true_eq,
      not_forall]
    exact Function.ne_iff.mp h

/-! ### Sub-Circuit 2: Ripple-Carry Increment and Prefix Match Counter (`paper.md:68`) -/

/-- Linear-size `k`-bit ripple-carry increment circuit taking `(a, b)` of width `k + 1` and
returning `incBits a b` of width `k` (`size = 5 * k`). -/
@[expose] def incCircuit : (k : ℕ) → Circuit signature (k + 1) k
  | 0 => Circuit.wiring signature Fin.elim0
  | k + 1 =>
    let bit0 : Circuit signature (k + 1 + 1) 1 :=
      xorCircuit.mapInputs fun b : Fin 2 ↦ if b = 0 then 0 else Fin.last (k + 1)
    let carry1 : Circuit signature (k + 1 + 1) 1 :=
      andCircuit.mapInputs fun b : Fin 2 ↦ if b = 0 then 0 else Fin.last (k + 1)
    let restInputs : Circuit signature (k + 1 + 1) k :=
      Circuit.wiring signature fun i : Fin k ↦ i.succ.castSucc
    let hiBits : Circuit signature (k + 1 + 1) k :=
      (incCircuit k).comp (restInputs.append carry1)
    (bit0.append hiBits).comapOutputs fun i : Fin (k + 1) ↦
      Fin.cases (Fin.castAdd k 0) (fun j ↦ Fin.natAdd 1 j) i

/-- Exact gate count of `incCircuit k`. -/
theorem size_incCircuit : (k : ℕ) → (incCircuit k).size = 5 * k
  | 0 => rfl
  | k + 1 => by
    simp only [incCircuit, Circuit.comapOutputs_size, Circuit.size_append, Circuit.size_comp,
      Circuit.mapInputs_size, Circuit.size_wiring, size_xorCircuit, size_andCircuit,
      size_incCircuit k]
    omega

private theorem incCarry_step_succ {k : ℕ} (a : BitString (k + 1)) (b : Bool) (i : Fin (k + 1)) :
    incCarry a b i.succ = incCarry (fun j : Fin k ↦ a j.succ) (a 0 && b) i := by
  induction i using Fin.induction with
  | zero => rfl
  | succ j ih =>
    rw [incCarry_succ, incCarry_succ, show j.succ.castSucc = j.castSucc.succ from rfl, ih]

/-- `incCircuit k` computes `incBits a b` on input `Fin.append a (fun _ ↦ b)`. -/
theorem eval_incCircuit :
    (k : ℕ) → (a : BitString k) → (b : Bool) →
      (incCircuit k).eval interpretation (Fin.append a fun _ : Fin 1 ↦ b) = incBits a b
  | 0, _, _ => funext fun i ↦ i.elim0
  | k + 1, a, b => by
    funext i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · rw [incCircuit, Circuit.eval_comapOutputs, Function.comp_apply, Fin.cases_zero,
        Circuit.eval_append, Fin.append_left, Circuit.eval_mapInputs, eval_xorCircuit,
        incBits_coord]
      have h0 : (Fin.append a fun _ : Fin 1 ↦ b) (0 : Fin (k + 1 + 1)) = a 0 :=
        Fin.append_left a _ 0
      have h1 : (Fin.append a fun _ : Fin 1 ↦ b) (Fin.last (k + 1)) = b :=
        Fin.append_right a _ 0
      simp only [Function.comp_apply, ↓reduceIte, Fin.one_eq_zero_iff, Nat.reduceEqDiff,
        h0, h1, Fin.castSucc_zero, incCarry_zero]
    · rw [incCircuit, Circuit.eval_comapOutputs, Function.comp_apply, Fin.cases_succ,
        Circuit.eval_append, Fin.append_right, Circuit.eval_comp]
      have harg : ((Circuit.wiring signature fun t : Fin k ↦ t.succ.castSucc).append
          (andCircuit.mapInputs fun c : Fin 2 ↦ if c = 0 then 0 else Fin.last (k + 1))).eval
            interpretation (Fin.append a fun _ : Fin 1 ↦ b) =
          Fin.append (fun t : Fin k ↦ a t.succ) (fun _ : Fin 1 ↦ a 0 && b) := by
        funext p
        refine Fin.addCases (fun t ↦ ?_) (fun u ↦ ?_) p
        · rw [Circuit.eval_append, Fin.append_left, Fin.append_left, Circuit.eval_wiring]
          exact Fin.append_left a _ t.succ
        · rw [Circuit.eval_append, Fin.append_right, Fin.append_right, Circuit.eval_mapInputs,
            eval_andCircuit]
          have h0 : (Fin.append a fun _ : Fin 1 ↦ b) (0 : Fin (k + 1 + 1)) = a 0 :=
            Fin.append_left a _ 0
          have h1 : (Fin.append a fun _ : Fin 1 ↦ b) (Fin.last (k + 1)) = b :=
            Fin.append_right a _ 0
          simp [Function.comp_apply, h0, h1]
      rw [harg, eval_incCircuit k (fun t : Fin k ↦ a t.succ) (a 0 && b),
        incBits_coord, incBits_coord, show j.succ.castSucc = j.castSucc.succ from rfl,
        incCarry_step_succ]

/-- Reindex `(t + 1) * k` into `t * k + k` preserving `.val`. -/
@[expose] def blockAppendIdx (t k : ℕ) (p : Fin ((t + 1) * k)) : Fin (t * k + k) :=
  ⟨p.val, by simpa only [Nat.add_mul, Nat.one_mul] using p.isLt⟩

private theorem blockAppendIdx_castSucc {t k : ℕ} (r : Fin t) (j : Fin k) :
    blockAppendIdx t k (finProdFinEquiv (r.castSucc, j)) =
      Fin.castAdd k (finProdFinEquiv (r, j)) := by
  ext
  simp [blockAppendIdx, finProdFinEquiv]

private theorem blockAppendIdx_last {t k : ℕ} (j : Fin k) :
    blockAppendIdx t k (finProdFinEquiv (Fin.last t, j)) =
      Fin.natAdd (t * k) j := by
  ext
  simp only [blockAppendIdx, finProdFinEquiv, Equiv.coe_fn_mk, Fin.val_last, Fin.val_natAdd]
  ring

/-- Linear-size prefix-sum scan circuit taking `t` indicator bits `I_0, …, I_{t-1}` and
outputting `t` consecutive `countBits`-bit binary counters `S_0, …, S_{t-1}` (`paper.md:68`). -/
@[expose] def scanIncCircuit (countBits : ℕ) : (t : ℕ) → Circuit signature t (t * countBits)
  | 0 => Circuit.wiring signature fun p ↦ Fin.elim0 ⟨p.val, by simpa using p.isLt⟩
  | 1 =>
    let zeros : Circuit signature 1 countBits :=
      combineCircuits fun _ : Fin countBits ↦ (constCircuit false).mapInputs Fin.elim0
    let bit0 : Circuit signature 1 1 := Circuit.wiring signature fun _ ↦ 0
    ((incCircuit countBits).comp (zeros.append bit0)).comapOutputs fun p ↦
      ⟨p.val, by simpa using p.isLt⟩
  | t + 2 =>
    let prev : Circuit signature (t + 2) ((t + 1) * countBits) :=
      (scanIncCircuit countBits (t + 1)).mapInputs Fin.castSucc
    let lastBit : Circuit signature (t + 2) 1 :=
      Circuit.wiring signature fun _ ↦ Fin.last (t + 1)
    let keepPrev : Circuit signature ((t + 1) * countBits + 1) ((t + 1) * countBits) :=
      Circuit.wiring signature (Fin.castAdd 1)
    let lastCounterAndBit : Circuit signature ((t + 1) * countBits + 1) (countBits + 1) :=
      Circuit.wiring signature fun p : Fin (countBits + 1) ↦
        Fin.addCases
          (fun j ↦ Fin.castAdd 1 (finProdFinEquiv (Fin.last t, j)))
          (fun _ ↦ Fin.last ((t + 1) * countBits)) p
    let nextCounter : Circuit signature ((t + 1) * countBits + 1) countBits :=
      (incCircuit countBits).comp lastCounterAndBit
    let step : Circuit signature ((t + 1) * countBits + 1) ((t + 2) * countBits) :=
      (keepPrev.append nextCounter).comapOutputs (blockAppendIdx (t + 1) countBits)
    step.comp (prev.append lastBit)

/-- Linear gate-count bound for `scanIncCircuit`: at most `6 * t * countBits` gates. -/
theorem size_scanIncCircuit_le (countBits : ℕ) :
    (t : ℕ) → (scanIncCircuit countBits t).size ≤ 6 * t * countBits
  | 0 => by simp [scanIncCircuit]
  | 1 => by
    simp only [scanIncCircuit, Circuit.comapOutputs_size, Circuit.size_comp, Circuit.size_append,
      size_incCircuit, size_combineCircuits, Circuit.mapInputs_size, size_constCircuit,
      Circuit.size_wiring, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      mul_one]
    omega
  | t + 2 => by
    have ih := size_scanIncCircuit_le countBits (t + 1)
    simp only [scanIncCircuit, Circuit.size_comp, Circuit.size_append, Circuit.mapInputs_size,
      Circuit.size_wiring, Circuit.comapOutputs_size, size_incCircuit]
    have hmul : 6 * (t + 2) * countBits = 6 * (t + 1) * countBits + 6 * countBits := by ring
    omega

/-- Prefix bit count of `x : BitString t` up to and including row `r : Fin t`. -/
@[expose] def boolPrefixCount {t : ℕ} (x : BitString t) (r : Fin t) : ℕ :=
  ∑ j ∈ Finset.univ.filter (· ≤ r), if x j then 1 else 0

private theorem boolPrefixCount_zero {t : ℕ} (ht : 0 < t) (x : BitString t) :
    boolPrefixCount x ⟨0, ht⟩ = if x ⟨0, ht⟩ then 1 else 0 := by
  have h : Finset.univ.filter (· ≤ (⟨0, ht⟩ : Fin t)) = {⟨0, ht⟩} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff,
      Fin.le_iff_val_le_val]
    omega
  rw [boolPrefixCount, h, Finset.sum_singleton]

private theorem boolPrefixCount_castSucc {t : ℕ} (x : BitString (t + 1)) (r : Fin t) :
    boolPrefixCount x r.castSucc = boolPrefixCount (x ∘ Fin.castSucc) r := by
  simp only [boolPrefixCount]
  refine Finset.sum_bij (fun j hj ↦ ⟨j.val, ?_⟩) ?_ ?_ ?_ ?_
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_iff_val_le_val,
      Fin.val_castSucc] at hj
    exact lt_of_le_of_lt hj r.isLt
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_iff_val_le_val,
      Fin.val_castSucc] at hj ⊢
    exact hj
  · intro a _ b _ hab
    exact Fin.ext (congrArg (Fin.val (n := t)) hab)
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_iff_val_le_val] at hj
    refine ⟨j.castSucc, ?_, Fin.ext rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_iff_val_le_val,
      Fin.val_castSucc]
    exact hj
  · intro j _
    rfl

private theorem boolPrefixCount_last_succ {t : ℕ} (x : BitString (t + 2)) :
    boolPrefixCount x (Fin.last (t + 1)) =
      boolPrefixCount (x ∘ Fin.castSucc) (Fin.last t) + if x (Fin.last (t + 1)) then 1 else 0 := by
  have hmem : Fin.last (t + 1) ∈ Finset.univ.filter (· ≤ Fin.last (t + 1)) := by simp
  have herase : (Finset.univ.filter (· ≤ Fin.last (t + 1))).erase (Fin.last (t + 1)) =
      Finset.univ.filter (· ≤ (Fin.last t).castSucc) := by
    ext j
    simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq,
      Fin.ext_iff, Fin.le_iff_val_le_val, Fin.val_last, Fin.val_castSucc]
    omega
  rw [boolPrefixCount, ← Finset.sum_erase_add _ _ hmem, herase]
  exact congrArg (· + if x (Fin.last (t + 1)) then 1 else 0)
    (boolPrefixCount_castSucc x (Fin.last t))

/-- `scanIncCircuit countBits t` computes, in block `r`, the `countBits`-bit binary
representation of `boolPrefixCount x r`. -/
theorem eval_scanIncCircuit (countBits : ℕ) :
    (t : ℕ) → (x : BitString t) → (r : Fin t) →
      BitString.block ((scanIncCircuit countBits t).eval interpretation x) r =
        natToBitString countBits (boolPrefixCount x r)
  | 0, _, r => r.elim0
  | 1, x, r => by
    have hr : r = 0 := Subsingleton.elim r 0
    subst hr
    funext j
    simp only [BitString.block_apply, scanIncCircuit, Circuit.eval_comapOutputs, Circuit.eval_comp,
      Function.comp_apply]
    have harg : ((combineCircuits fun _ : Fin countBits ↦ (constCircuit false).mapInputs Fin.elim0)
        |>.append (Circuit.wiring signature fun _ : Fin 1 ↦ 0)).eval interpretation x =
        Fin.append (natToBitString countBits 0) (fun _ : Fin 1 ↦ x 0) := by
      funext p
      refine Fin.addCases (fun i ↦ ?_) (fun u ↦ ?_) p
      · simp [natToBitString_zero]
      · simp
    rw [harg, eval_incCircuit, incBits_natToBitString, Nat.zero_add,
      show (0 : Fin 1) = ⟨0, Nat.zero_lt_one⟩ from rfl, boolPrefixCount_zero Nat.zero_lt_one x]
    congr 1
  | t + 2, x, r => by
    have ih := eval_scanIncCircuit countBits (t + 1) (x ∘ Fin.castSucc)
    funext j
    simp only [BitString.block_apply, scanIncCircuit, Circuit.eval_comp, Circuit.eval_comapOutputs,
      Function.comp_apply]
    refine Fin.lastCases ?_ (fun r' ↦ ?_) r
    · rw [blockAppendIdx_last, Circuit.eval_append, Fin.append_right, Circuit.eval_comp]
      have harg : (Circuit.wiring signature fun p : Fin (countBits + 1) ↦
          Fin.addCases (fun i ↦ Fin.castAdd 1 (finProdFinEquiv (Fin.last t, i)))
            (fun _ ↦ Fin.last ((t + 1) * countBits)) p).eval interpretation
            (((scanIncCircuit countBits (t + 1)).mapInputs Fin.castSucc |>.append
              (Circuit.wiring signature fun _ : Fin 1 ↦ Fin.last (t + 1))).eval interpretation x) =
          Fin.append (natToBitString countBits (boolPrefixCount (x ∘ Fin.castSucc) (Fin.last t)))
            (fun _ : Fin 1 ↦ x (Fin.last (t + 1))) := by
        funext p
        refine Fin.addCases (fun i ↦ ?_) (fun u ↦ ?_) p
        · simp only [Circuit.eval_wiring, Circuit.eval_append, Circuit.eval_mapInputs,
            Function.comp_apply, Fin.addCases_left, Fin.append_left]
          exact congrFun (ih (Fin.last t)) i
        · simp only [Circuit.eval_wiring, Function.comp_apply, Fin.addCases_right,
            Fin.append_right]
          rw [show Fin.last ((t + 1) * countBits) = Fin.natAdd ((t + 1) * countBits) 0 from
              Fin.ext (by simp),
            Circuit.eval_append, Fin.append_right, Circuit.eval_wiring]
          rfl
      rw [harg, eval_incCircuit, incBits_natToBitString, boolPrefixCount_last_succ]
    · rw [blockAppendIdx_castSucc, Circuit.eval_append, Fin.append_left, Circuit.eval_wiring,
        Function.comp_apply, Circuit.eval_append, Fin.append_left, Circuit.eval_mapInputs]
      rw [boolPrefixCount_castSucc]
      exact congrFun (ih r') j

/-! ### Full Section III SQL Circuits: `DELETE`, `UPDATE`, and `SELECT` -/

/-- Pack a table `T : Fin m → BitString w` and search value `v : BitString colWidth` into one
input bit-string of length `m * w + colWidth`. -/
@[expose] def packDeleteInput {m w colWidth : ℕ} (T : Fin m → BitString w)
    (v : BitString colWidth) : BitString (m * w + colWidth) :=
  Fin.append (BitString.blocksEquiv.symm T) v

/-- Pack a table `T`, search value `v`, and replacement record `U` into one input bit-string
of length `m * w + colWidth + w`. -/
@[expose] def packUpdateInput {m w colWidth : ℕ} (T : Fin m → BitString w)
    (v : BitString colWidth) (U : BitString w) : BitString (m * w + colWidth + w) :=
  Fin.append (packDeleteInput T v) U

/-- Pack a table `T`, search value `v`, and binary match-index `η` into one input bit-string
of length `m * w + colWidth + countBits`. -/
@[expose] def packSelectInput {m w colWidth countBits : ℕ} (T : Fin m → BitString w)
    (v : BitString colWidth) (η : BitString countBits) : BitString (m * w + colWidth + countBits) :=
  Fin.append (packDeleteInput T v) η

/-- List view of `packSelectInput` splits into the flattened table followed by the query
parameters `(v, η)`. -/
theorem ofFn_packSelectInput {m w colWidth countBits : ℕ} (T : Fin m → BitString w)
    (v : BitString colWidth) (η : BitString countBits) :
    List.ofFn (packSelectInput T v η) =
      List.ofFn (BitString.blocksEquiv.symm T) ++ List.ofFn (Fin.append v η) := by
  simp only [packSelectInput, packDeleteInput, List.ofFn_fin_append, List.append_assoc]

/-- Per-table indicator circuit computing all `m` match bits `I_0, …, I_{m-1}` from
`(T, v)` (`size = m * (6 * colWidth + 1)`). -/
@[expose] def allMatchIndicatorsCircuit (m w colWidth : ℕ) (col : Fin colWidth → Fin w) :
    Circuit signature (m * w + colWidth) m :=
  combineCircuits fun r : Fin m ↦
    (matchIndicatorCircuit colWidth).mapInputs fun p : Fin (colWidth + colWidth) ↦
      Fin.addCases
        (fun i ↦ Fin.castAdd colWidth (finProdFinEquiv (r, col i)))
        (fun i ↦ Fin.natAdd (m * w) i) p

theorem size_allMatchIndicatorsCircuit (m w colWidth : ℕ) (col : Fin colWidth → Fin w) :
    (allMatchIndicatorsCircuit m w colWidth col).size = m * (6 * colWidth + 1) := by
  simp [allMatchIndicatorsCircuit, size_combineCircuits, size_matchIndicatorCircuit]

theorem eval_allMatchIndicatorsCircuit {m w colWidth : ℕ} (col : Fin colWidth → Fin w)
    (T : Fin m → BitString w) (v : BitString colWidth) (r : Fin m) :
    (allMatchIndicatorsCircuit m w colWidth col).eval interpretation (packDeleteInput T v) r =
      zmod2ToBool (matchIndicator (colBits (fun row ↦ bitStringToZMod2 (T row)) col r)
        (bitStringToZMod2 v)) := by
  simp only [allMatchIndicatorsCircuit, eval_combineCircuits, Circuit.eval_mapInputs]
  have harg : (packDeleteInput T v) ∘ (fun p : Fin (colWidth + colWidth) ↦
      Fin.addCases (fun i ↦ Fin.castAdd colWidth (finProdFinEquiv (r, col i)))
        (fun i ↦ Fin.natAdd (m * w) i) p) =
      Fin.append (fun i ↦ T r (col i)) v := by
    funext p
    refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) p
    · simp only [Function.comp_apply, Fin.addCases_left, Fin.append_left, packDeleteInput,
        BitString.blocksEquiv_symm_apply, Equiv.symm_apply_apply]
    · simp only [Function.comp_apply, Fin.addCases_right, Fin.append_right, packDeleteInput]
  rw [harg, eval_matchIndicatorCircuit]
  rfl

/-- **Full `DELETE` Boolean circuit (`paper.md:107`)**: outputs `T'` with `R' = ¬I_R ∧ R`. -/
@[expose] def deleteCircuit (m w colWidth : ℕ) (col : Fin colWidth → Fin w) :
    Circuit signature (m * w + colWidth) (m * w) :=
  let stage1 : Circuit signature (m * w + colWidth) (m * w + m) :=
    (Circuit.wiring signature (Fin.castAdd colWidth)).append
      (allMatchIndicatorsCircuit m w colWidth col)
  let stage2 : Circuit signature (m * w + m) (m * w) :=
    combineCircuits fun p : Fin (m * w) ↦
      let r := (finProdFinEquiv.symm p).1
      delBitCircuit.mapInputs fun b : Fin 2 ↦
        if b = 0 then Fin.natAdd (m * w) r else Fin.castAdd m p
  stage2.comp stage1

/-- Exact gate count of `deleteCircuit`. -/
theorem size_deleteCircuit (m w colWidth : ℕ) (col : Fin colWidth → Fin w) :
    (deleteCircuit m w colWidth col).size = m * (6 * colWidth + 1) + 2 * (m * w) := by
  simp only [deleteCircuit, Circuit.size_comp, Circuit.size_append, Circuit.size_wiring,
    size_allMatchIndicatorsCircuit, size_combineCircuits, Circuit.mapInputs_size,
    size_delBitCircuit, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    zero_add]
  ring

/-- **`deleteCircuit` correctness**: block `r` of `deleteCircuit` agrees bit-for-bit with
`deleteTable`. -/
theorem eval_deleteCircuit {m w colWidth : ℕ} (col : Fin colWidth → Fin w)
    (T : Fin m → BitString w) (v : BitString colWidth) (r : Fin m) :
    BitString.block ((deleteCircuit m w colWidth col).eval interpretation (packDeleteInput T v)) r =
      zmod2ToBitString (deleteTable (fun row ↦ bitStringToZMod2 (T row)) col
        (bitStringToZMod2 v) r) := by
  funext j
  simp only [BitString.block_apply, deleteCircuit, Circuit.eval_comp, eval_combineCircuits,
    Circuit.eval_mapInputs, eval_delBitCircuit, Function.comp_apply, Equiv.symm_apply_apply]
  have hI : ((Circuit.wiring signature (Fin.castAdd colWidth)).append
      (allMatchIndicatorsCircuit m w colWidth col)).eval interpretation (packDeleteInput T v)
        (Fin.natAdd (m * w) r) =
      zmod2ToBool (matchIndicator (colBits (fun row ↦ bitStringToZMod2 (T row)) col r)
        (bitStringToZMod2 v)) := by
    rw [Circuit.eval_append, Fin.append_right]
    exact eval_allMatchIndicatorsCircuit col T v r
  have hR : ((Circuit.wiring signature (Fin.castAdd colWidth)).append
      (allMatchIndicatorsCircuit m w colWidth col)).eval interpretation (packDeleteInput T v)
        (Fin.castAdd m (finProdFinEquiv (r, j))) = T r j := by
    rw [Circuit.eval_append, Fin.append_left, Circuit.eval_wiring]
    simp [packDeleteInput]
  simp only [↓reduceIte, Fin.one_eq_zero_iff, Nat.reduceEqDiff, hI, hR]
  rw [zmod2ToBitString_coord, deleteTable_coord, zmod2ToBool_mul, zmod2ToBool_add,
    zmod2ToBool_one, zmod2ToBool_bitStringToZMod2_coord]
  cases zmod2ToBool (matchIndicator (colBits (fun row ↦ bitStringToZMod2 (T row)) col r)
    (bitStringToZMod2 v)) <;> cases T r j <;> rfl

/-- **Full `UPDATE` Boolean circuit (`paper.md:101`)**: outputs `T'` with
`R' = (¬I_R ∧ R) ∨ (I_R ∧ U)`. -/
@[expose] def updateCircuit (m w colWidth : ℕ) (col : Fin colWidth → Fin w) :
    Circuit signature (m * w + colWidth + w) (m * w) :=
  let tableWires : Circuit signature (m * w + colWidth + w) (m * w) :=
    Circuit.wiring signature fun p ↦ Fin.castAdd w (Fin.castAdd colWidth p)
  let uWires : Circuit signature (m * w + colWidth + w) w :=
    Circuit.wiring signature fun j ↦ Fin.natAdd (m * w + colWidth) j
  let indWires : Circuit signature (m * w + colWidth + w) m :=
    (allMatchIndicatorsCircuit m w colWidth col).mapInputs (Fin.castAdd w)
  let stage1 : Circuit signature (m * w + colWidth + w) (m * w + w + m) :=
    (tableWires.append uWires).append indWires
  let stage2 : Circuit signature (m * w + w + m) (m * w) :=
    combineCircuits fun p : Fin (m * w) ↦
      let r := (finProdFinEquiv.symm p).1
      let j := (finProdFinEquiv.symm p).2
      muxCircuit.mapInputs fun b : Fin 3 ↦
        if b = 0 then Fin.natAdd (m * w + w) r
        else if b = 1 then Fin.castAdd m (Fin.castAdd w p)
        else Fin.castAdd m (Fin.natAdd (m * w) j)
  stage2.comp stage1

/-- Exact gate count of `updateCircuit`. -/
theorem size_updateCircuit (m w colWidth : ℕ) (col : Fin colWidth → Fin w) :
    (updateCircuit m w colWidth col).size = m * (6 * colWidth + 1) + 4 * (m * w) := by
  simp only [updateCircuit, Circuit.size_comp, Circuit.size_append, Circuit.size_wiring,
    Circuit.mapInputs_size, size_allMatchIndicatorsCircuit, size_combineCircuits,
    size_muxCircuit, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    zero_add]
  ring

/-- `deleteCircuit` never uses more gates than `updateCircuit` (matching Section VI Table I). -/
theorem size_deleteCircuit_le_updateCircuit (m w colWidth : ℕ) (col : Fin colWidth → Fin w) :
    (deleteCircuit m w colWidth col).size ≤ (updateCircuit m w colWidth col).size := by
  rw [size_deleteCircuit, size_updateCircuit]
  omega

/-- **`updateCircuit` correctness**: block `r` of `updateCircuit` agrees bit-for-bit with
`updateTable`. -/
theorem eval_updateCircuit {m w colWidth : ℕ} (col : Fin colWidth → Fin w)
    (T : Fin m → BitString w) (v : BitString colWidth) (U : BitString w) (r : Fin m) :
    BitString.block ((updateCircuit m w colWidth col).eval interpretation
        (packUpdateInput T v U)) r =
      zmod2ToBitString (updateTable (fun row ↦ bitStringToZMod2 (T row)) col
        (bitStringToZMod2 v) (bitStringToZMod2 U) r) := by
  funext j
  simp only [BitString.block_apply, updateCircuit, Circuit.eval_comp, eval_combineCircuits,
    Circuit.eval_mapInputs, eval_muxCircuit, Function.comp_apply, Equiv.symm_apply_apply]
  have hI : (((Circuit.wiring signature fun p ↦ Fin.castAdd w (Fin.castAdd colWidth p)).append
      (Circuit.wiring signature fun j ↦ Fin.natAdd (m * w + colWidth) j)).append
      ((allMatchIndicatorsCircuit m w colWidth col).mapInputs (Fin.castAdd w))).eval
        interpretation (packUpdateInput T v U) (Fin.natAdd (m * w + w) r) =
      zmod2ToBool (matchIndicator (colBits (fun row ↦ bitStringToZMod2 (T row)) col r)
        (bitStringToZMod2 v)) := by
    rw [Circuit.eval_append, Fin.append_right, Circuit.eval_mapInputs]
    have hcomp : packUpdateInput T v U ∘ Fin.castAdd w = packDeleteInput T v :=
      Fin.append_comp_castAdd _ _
    rw [hcomp]
    exact eval_allMatchIndicatorsCircuit col T v r
  have hR : (((Circuit.wiring signature fun p ↦ Fin.castAdd w (Fin.castAdd colWidth p)).append
      (Circuit.wiring signature fun j ↦ Fin.natAdd (m * w + colWidth) j)).append
      ((allMatchIndicatorsCircuit m w colWidth col).mapInputs (Fin.castAdd w))).eval
        interpretation (packUpdateInput T v U)
        (Fin.castAdd m (Fin.castAdd w (finProdFinEquiv (r, j)))) = T r j := by
    rw [Circuit.eval_append, Fin.append_left, Circuit.eval_append, Fin.append_left,
      Circuit.eval_wiring]
    simp [packUpdateInput, packDeleteInput]
  have hU : (((Circuit.wiring signature fun p ↦ Fin.castAdd w (Fin.castAdd colWidth p)).append
      (Circuit.wiring signature fun j ↦ Fin.natAdd (m * w + colWidth) j)).append
      ((allMatchIndicatorsCircuit m w colWidth col).mapInputs (Fin.castAdd w))).eval
        interpretation (packUpdateInput T v U)
        (Fin.castAdd m (Fin.natAdd (m * w) j)) = U j := by
    rw [Circuit.eval_append, Fin.append_left, Circuit.eval_append, Fin.append_right,
      Circuit.eval_wiring]
    simp [packUpdateInput]
  have h10 : (1 : Fin 3) ≠ 0 := by decide
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  simp only [↓reduceIte, h10, h20, h21, hI, hR, hU]
  rw [zmod2ToBitString_coord, updateTable_coord, zmod2ToBool_add, zmod2ToBool_mul,
    zmod2ToBool_mul, zmod2ToBool_add, zmod2ToBool_one,
    zmod2ToBool_bitStringToZMod2_coord, zmod2ToBool_bitStringToZMod2_coord]
  cases zmod2ToBool (matchIndicator (colBits (fun row ↦ bitStringToZMod2 (T row)) col r)
    (bitStringToZMod2 v)) <;> cases T r j <;> cases U j <;> rfl

/-- **Full `SELECT` Boolean circuit (`paper.md:60–95`)**: takes `(T, v, η)` and outputs the
`w`-bit selected record `R_S = ∑_{r} I'_r · R_r`. -/
@[expose] def selectCircuit (m w colWidth countBits : ℕ) (col : Fin colWidth → Fin w) :
    Circuit signature (m * w + colWidth + countBits) w :=
  -- Stage 1: preserve `T` (`m * w`), `η` (`countBits`), and compute indicators `I` (`m`).
  let tWires : Circuit signature (m * w + colWidth + countBits) (m * w) :=
    Circuit.wiring signature fun p ↦ Fin.castAdd countBits (Fin.castAdd colWidth p)
  let etaWires : Circuit signature (m * w + colWidth + countBits) countBits :=
    Circuit.wiring signature fun i ↦ Fin.natAdd (m * w + colWidth) i
  let indWires : Circuit signature (m * w + colWidth + countBits) m :=
    (allMatchIndicatorsCircuit m w colWidth col).mapInputs (Fin.castAdd countBits)
  let stage1 : Circuit signature (m * w + colWidth + countBits) (m * w + countBits + m) :=
    (tWires.append etaWires).append indWires
  -- Stage 2: preserve `T`, `η`, `I`, and compute prefix sums `S` (`m * countBits`).
  let s2Keep : Circuit signature (m * w + countBits + m) (m * w + countBits + m) :=
    Circuit.id signature (m * w + countBits + m)
  let s2Scan : Circuit signature (m * w + countBits + m) (m * countBits) :=
    (scanIncCircuit countBits m).mapInputs (Fin.natAdd (m * w + countBits))
  let stage2 : Circuit signature (m * w + countBits + m)
      (m * w + countBits + m + m * countBits) :=
    s2Keep.append s2Scan
  -- Stage 3: preserve `T` (`m * w`) and compute second indices `I'_r` (`m`).
  let s3T : Circuit signature (m * w + countBits + m + m * countBits) (m * w) :=
    Circuit.wiring signature fun p ↦
      Fin.castAdd (m * countBits) (Fin.castAdd m (Fin.castAdd countBits p))
  let s3Ind' : Circuit signature (m * w + countBits + m + m * countBits) m :=
    combineCircuits fun r : Fin m ↦
      let iWire : Circuit signature (m * w + countBits + m + m * countBits) 1 :=
        Circuit.wiring signature fun _ ↦
          Fin.castAdd (m * countBits) (Fin.natAdd (m * w + countBits) r)
      let eqWire : Circuit signature (m * w + countBits + m + m * countBits) 1 :=
        (matchIndicatorCircuit countBits).mapInputs fun p : Fin (countBits + countBits) ↦
          Fin.addCases
            (fun i ↦ Fin.castAdd (m * countBits) (Fin.castAdd m (Fin.natAdd (m * w) i)))
            (fun i ↦ Fin.natAdd (m * w + countBits + m) (finProdFinEquiv (r, i))) p
      andCircuit.comp (iWire.append eqWire)
  let stage3 : Circuit signature (m * w + countBits + m + m * countBits) (m * w + m) :=
    s3T.append s3Ind'
  -- Stage 4: mask each bit `I'_r ∧ T_{r,j}` and XOR-sum across rows `r : Fin m`.
  let stage4 : Circuit signature (m * w + m) w :=
    combineCircuits fun j : Fin w ↦
      (xorAllCircuit m).comp <|
        combineCircuits fun r : Fin m ↦
          andCircuit.mapInputs fun b : Fin 2 ↦
            if b = 0 then Fin.natAdd (m * w) r
            else Fin.castAdd m (finProdFinEquiv (r, j))
  stage4.comp (stage3.comp (stage2.comp stage1))

/-- Explicit polynomial gate-count upper bound for `selectCircuit`. -/
theorem size_selectCircuit_le (m w colWidth countBits : ℕ) (col : Fin colWidth → Fin w) :
    (selectCircuit m w colWidth countBits col).size ≤
      m * (6 * colWidth + 1) + 6 * m * countBits + m * (6 * countBits + 2) +
        w * (5 * m + 1) := by
  have hscan := size_scanIncCircuit_le countBits m
  simp only [selectCircuit, Circuit.size_comp, Circuit.size_append, Circuit.size_wiring,
    Circuit.mapInputs_size, size_allMatchIndicatorsCircuit, size_combineCircuits,
    size_matchIndicatorCircuit, size_andCircuit, size_xorAllCircuit, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul, zero_add, add_zero]
  have h1 : m * (6 * countBits + 1 + 1) = m * (6 * countBits + 2) := by ring
  have h2 : w * (m * 1 + (4 * m + 1)) = w * (5 * m + 1) := by ring
  omega

/-- **`selectCircuit` correctness**: `selectCircuit` agrees bit-for-bit with `selectRecord`
(`paper.md:60–95`). -/
theorem eval_selectCircuit {m w colWidth countBits : ℕ} (col : Fin colWidth → Fin w)
    (T : Fin m → BitString w) (v : BitString colWidth) (n : ℕ) :
    (selectCircuit m w colWidth countBits col).eval interpretation
        (packSelectInput T v (natToBitString countBits n)) =
      zmod2ToBitString (selectRecord countBits (fun row ↦ bitStringToZMod2 (T row)) col
        (bitStringToZMod2 v) n) := by
  let x0 := packSelectInput T v (natToBitString countBits n)
  let T_z : Fin m → Fin w → ZMod 2 := fun row ↦ bitStringToZMod2 (T row)
  let v_z : Fin colWidth → ZMod 2 := bitStringToZMod2 v
  let indBits : BitString m := fun r ↦ zmod2ToBool (matchIndicator (colBits T_z col r) v_z)
  -- Track Stage 1 output.
  let s1 := (((Circuit.wiring signature fun p ↦ Fin.castAdd countBits (Fin.castAdd colWidth p))
      |>.append (Circuit.wiring signature fun i ↦ Fin.natAdd (m * w + colWidth) i)).append
      ((allMatchIndicatorsCircuit m w colWidth col).mapInputs (Fin.castAdd countBits))).eval
        interpretation x0
  have hs1_T : ∀ r j, s1 (Fin.castAdd m (Fin.castAdd countBits (finProdFinEquiv (r, j)))) =
      T r j := by
    intro r j
    simp [s1, x0, packSelectInput, packDeleteInput]
  have hs1_eta : ∀ i, s1 (Fin.castAdd m (Fin.natAdd (m * w) i)) = natToBitString countBits n i := by
    intro i
    simp [s1, x0, packSelectInput]
  have hs1_ind : ∀ r, s1 (Fin.natAdd (m * w + countBits) r) = indBits r := by
    intro r
    simp only [s1, Circuit.eval_append, Fin.append_right, Circuit.eval_mapInputs]
    have hcomp : x0 ∘ Fin.castAdd countBits = packDeleteInput T v :=
      Fin.append_comp_castAdd _ _
    rw [hcomp]
    exact eval_allMatchIndicatorsCircuit col T v r
  -- Track Stage 2 output.
  let s2 := ((Circuit.id signature (m * w + countBits + m)).append
      ((scanIncCircuit countBits m).mapInputs (Fin.natAdd (m * w + countBits)))).eval
        interpretation s1
  have hs2_left : ∀ p, s2 (Fin.castAdd (m * countBits) p) = s1 p := by
    intro p
    simp [s2]
  have hprefix_eq : ∀ r : Fin m, boolPrefixCount indBits r = prefixMatchCount T_z col v_z r := by
    intro r
    rw [prefixMatchCount_eq_sum]
    simp only [boolPrefixCount]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases h : colBits T_z col j = v_z
    · simp only [indBits, matchIndicator_eq_ite, h, ↓reduceIte, zmod2ToBool_one]; rfl
    · simp only [indBits, matchIndicator_eq_ite, h, ↓reduceIte, zmod2ToBool_zero]; rfl
  have hs2_scan : ∀ r i, s2 (Fin.natAdd (m * w + countBits + m) (finProdFinEquiv (r, i))) =
      natToBitString countBits (prefixMatchCount T_z col v_z r) i := by
    intro r i
    simp only [s2, Circuit.eval_append, Fin.append_right, Circuit.eval_mapInputs]
    have hcomp : s1 ∘ Fin.natAdd (m * w + countBits) = indBits := funext hs1_ind
    rw [hcomp]
    have hblk := congrFun (eval_scanIncCircuit countBits m indBits r) i
    simpa only [BitString.block_apply, hprefix_eq r] using hblk
  -- Track Stage 3 output.
  let s3 := ((Circuit.wiring signature fun p ↦
        Fin.castAdd (m * countBits) (Fin.castAdd m (Fin.castAdd countBits p))).append
      (combineCircuits fun r : Fin m ↦
        andCircuit.comp
          ((Circuit.wiring signature fun _ : Fin 1 ↦
              Fin.castAdd (m * countBits) (Fin.natAdd (m * w + countBits) r)).append
            ((matchIndicatorCircuit countBits).mapInputs fun p : Fin (countBits + countBits) ↦
              Fin.addCases
                (fun i ↦ Fin.castAdd (m * countBits) (Fin.castAdd m (Fin.natAdd (m * w) i)))
                (fun i ↦ Fin.natAdd (m * w + countBits + m) (finProdFinEquiv (r, i))) p)))).eval
      interpretation s2
  have hs3_T : ∀ r j, s3 (Fin.castAdd m (finProdFinEquiv (r, j))) = T r j := by
    intro r j
    simp only [s3, Circuit.eval_append, Fin.append_left, Circuit.eval_wiring, Function.comp_apply]
    rw [hs2_left, hs1_T]
  have hs3_ind' : ∀ r, s3 (Fin.natAdd (m * w) r) =
      zmod2ToBool (nthMatchIndicator countBits T_z col v_z n r) := by
    intro r
    simp only [s3, Circuit.eval_append, Fin.append_right, eval_combineCircuits, Circuit.eval_comp,
      eval_andCircuit, append_one_zero, append_one_one]
    have h0 : (Circuit.wiring signature fun _ : Fin 1 ↦
          Fin.castAdd (m * countBits) (Fin.natAdd (m * w + countBits) r)).eval
        interpretation s2 0 = indBits r := by
      simp only [Circuit.eval_wiring, Function.comp_apply]
      rw [hs2_left, hs1_ind]
    have h1 : ((matchIndicatorCircuit countBits).mapInputs fun p : Fin (countBits + countBits) ↦
          Fin.addCases
            (fun i ↦ Fin.castAdd (m * countBits) (Fin.castAdd m (Fin.natAdd (m * w) i)))
            (fun i ↦ Fin.natAdd (m * w + countBits + m) (finProdFinEquiv (r, i))) p).eval
        interpretation s2 0 =
        zmod2ToBool (matchIndicator (natToBits countBits n)
          (natToBits countBits (prefixMatchCount T_z col v_z r))) := by
      rw [Circuit.eval_mapInputs]
      have harg : s2 ∘ (fun p : Fin (countBits + countBits) ↦
          Fin.addCases
            (fun i ↦ Fin.castAdd (m * countBits) (Fin.castAdd m (Fin.natAdd (m * w) i)))
            (fun i ↦ Fin.natAdd (m * w + countBits + m) (finProdFinEquiv (r, i))) p) =
          Fin.append (natToBitString countBits n)
            (natToBitString countBits (prefixMatchCount T_z col v_z r)) := by
        funext p
        refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) p
        · simp only [Function.comp_apply, Fin.addCases_left, Fin.append_left, hs2_left, hs1_eta]
        · simp only [Function.comp_apply, Fin.addCases_right, Fin.append_right, hs2_scan]
      rw [harg, eval_matchIndicatorCircuit]
      rfl
    rw [h0, h1, nthMatchIndicator_eq_mul, zmod2ToBool_mul]
  -- Track Stage 4 output.
  funext j
  rw [selectCircuit, Circuit.eval_comp, Circuit.eval_comp, Circuit.eval_comp,
    zmod2ToBitString_coord, selectRecord_coord]
  change (combineCircuits fun j : Fin w ↦ (xorAllCircuit m).comp <|
    combineCircuits fun r : Fin m ↦ andCircuit.mapInputs fun b : Fin 2 ↦
      if b = 0 then Fin.natAdd (m * w) r else Fin.castAdd m (finProdFinEquiv (r, j))).eval
        interpretation s3 j = _
  simp only [eval_combineCircuits, Circuit.eval_comp, eval_xorAllCircuit, Circuit.eval_mapInputs,
    eval_andCircuit, Function.comp_apply, ↓reduceIte, Fin.one_eq_zero_iff, Nat.reduceEqDiff,
    hs3_ind', hs3_T, boolToZMod2_and, boolToZMod2_zmod2ToBool]
  simp_rw [maskedRecord_coord]
  rfl

/-- **`selectCircuit` retrieval theorem**: when `r₀` is the `n`-th matching record and
`m, n < 2 ^ countBits`, `selectCircuit` outputs `T r₀`. -/
theorem eval_selectCircuit_eq_nthMatch {m w colWidth countBits : ℕ}
    (col : Fin colWidth → Fin w) (T : Fin m → BitString w) (v : BitString colWidth)
    {n : ℕ} (hm : m < 2 ^ countBits) (hn : n < 2 ^ countBits) {r₀ : Fin m}
    (hmatch : IsNthMatch (fun row ↦ bitStringToZMod2 (T row)) col (bitStringToZMod2 v) n r₀) :
    (selectCircuit m w colWidth countBits col).eval interpretation
        (packSelectInput T v (natToBitString countBits n)) = T r₀ := by
  rw [eval_selectCircuit, selectRecord_eq_nthMatch countBits _ col _ hm hn hmatch,
    zmod2ToBitString_bitStringToZMod2]

/-- **`selectCircuit` zero-output theorem**: when no record is the `n`-th match and
`m, n < 2 ^ countBits`, `selectCircuit` outputs the all-`false` record. -/
theorem eval_selectCircuit_eq_zero_of_no_nthMatch {m w colWidth countBits : ℕ}
    (col : Fin colWidth → Fin w) (T : Fin m → BitString w) (v : BitString colWidth)
    {n : ℕ} (hm : m < 2 ^ countBits) (hn : n < 2 ^ countBits)
    (hnone : ∀ r : Fin m,
      ¬ IsNthMatch (fun row ↦ bitStringToZMod2 (T row)) col (bitStringToZMod2 v) n r) :
    (selectCircuit m w colWidth countBits col).eval interpretation
        (packSelectInput T v (natToBitString countBits n)) = fun _ ↦ false := by
  rw [eval_selectCircuit, selectRecord_eq_zero_of_no_nthMatch countBits _ col _ hm hn hnone]
  rfl

end Papers.arxiv_1512_03498
