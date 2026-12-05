module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianer Chen, Chao Xu, "Dealing With
   4-Variables by Resolution: An Improved MaxSAT Algorithm", arXiv:1503.02920,
   https://arxiv.org/abs/1503.02920. Original paper copyright (c) 2015 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1503_02920.PolyTimeSetCoverSteps
public import CslibFrontier.Computability.GenericRAM.Native.StackRecursion
public import CslibFrontier.Computability.GenericRAM.Native.ExpTimePolySpace
public import CslibFrontier.Computability.Complexity.FineGrained
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength

/-!
# Explicit-Stack Set Cover Solver and Theorem `rooij`

This module defines the explicit-stack depth-first Measure-and-Conquer solver scheme `scScheme`
for bounded-4 Set Cover, proves its polynomial-time step certificates, exact recursion tree size
and depth derivation (`scScheme_eval`), factored-time polynomial-space Turing-machine certificate
(`scScheme_certificate_factorTime`), and **Theorem `rooij`** (van Rooij–Bodlaender).

## Main definitions

* `Papers.arxiv_1503_02920.scScheme`, `Papers.arxiv_1503_02920.scInv`,
  `Papers.arxiv_1503_02920.scFuel`: explicit-stack solver scheme, ancestor invariant, and
  polynomial-time binary fuel.
* `Papers.arxiv_1503_02920.Bounded4SetCover`, `Papers.arxiv_1503_02920.scRoot`: bounded-4
  Set Cover decision problem and normalized root extractor.

## Main results

* `Papers.arxiv_1503_02920.scScheme_leaf_polyTime`, `Papers.arxiv_1503_02920.scScheme_polyTime`,
  `Papers.arxiv_1503_02920.scScheme_eval`: polynomial-time step certificates and exact
  Measure-and-Conquer evaluation derivation.
* `Papers.arxiv_1503_02920.scScheme_certificate_factorTime`,
  `Papers.arxiv_1503_02920.scScheme_run_eq`: generic factored-time certificate and exactness
  for any polynomial-time normalized root map.
* `Papers.arxiv_1503_02920.theorem_rooij`: `Bounded4SetCover` is decidable in time
  `O((129/100)^(0.6|U| + 0.9|C|) * (|enc| + 1)^e)`.
-/

public section

namespace Papers.arxiv_1503_02920

open Cslib.Complexity Cslib.Algorithms.StackRecursion Cslib.GenericRAM
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-! ### Explicit-stack Measure-and-Conquer scheme `scScheme` -/

/-- Explicit-stack depth-first Measure-and-Conquer solver scheme for normalized bounded-4 Set Cover.
Nodes are `SetSystem`, frame accumulators are `(childIdx, partialOpt) : ℕ × Option ℕ`, and returned
values are `scOpt S : Option ℕ`. -/
@[expose] def scScheme : Scheme SetSystem (ℕ × Option ℕ) (Option ℕ) where
  isLeaf S :=
    match scReduceAllChecked S with
    | none => true
    | some (T, _) => (pickMaxSet T).isNone
  leaf S :=
    match scReduceAllChecked S with
    | none => none
    | some (T, cost) => some (scBaseCaseSolve T + cost)
  start _ := (0, none)
  next S a :=
    match scReduceAllChecked S with
    | none => none
    | some (T, _) =>
      match pickMaxSet T with
      | none => none
      | some S₀ =>
        if a.1 == 0 then some (scBranchStep T S₀).1.1
        else if a.1 == 1 then some (scBranchStep T S₀).2.1
        else none
  absorb S a y :=
    match scReduceAllChecked S with
    | none => (a.1 + 1, a.2)
    | some (T, _) =>
      match pickMaxSet T with
      | none => (a.1 + 1, a.2)
      | some S₀ =>
        if a.1 == 0 then (1, y.map (· + (scBranchStep T S₀).1.2))
        else (2, optionMin a.2 (y.map (· + (scBranchStep T S₀).2.2)))
  finish S a :=
    match scReduceAllChecked S with
    | none => none
    | some (_, cost) => a.2.map (· + cost)

/-- `scScheme.leaf` is polynomial-time. -/
theorem scScheme_leaf_polyTime :
    ComputableInPolyTime scScheme.leaf encSetSystem (encOption encNat) := by
  have h : ComputableInPolyTime
      (fun S : SetSystem =>
        (scReduceAllChecked S).elim none fun p => some (scBaseCaseSolve p.1 + p.2))
      encSetSystem (encOption encNat) := by
    apply optionElimWithInput computableInPolyTime_scReduceAllChecked (const none)
    exact (optionSome encNat).comp
      (binary_add' (computableInPolyTime_scBaseCaseSolve.comp ((fst _ _).comp (snd _ _)))
        ((snd _ _).comp (snd _ _)))
  refine h.of_enc_eq fun S => ?_
  unfold scScheme; dsimp only
  cases scReduceAllChecked S <;> rfl

private theorem scScheme_isLeaf_polyTime :
    ComputableInPolyTime scScheme.isLeaf encSetSystem encBool := by
  have h : ComputableInPolyTime
      (fun S : SetSystem =>
        (scReduceAllChecked S).elim true fun p => !(pickMaxSet p.1).isSome)
      encSetSystem encBool := by
    apply optionElimWithInput computableInPolyTime_scReduceAllChecked (const true)
    have hp : ComputableInPolyTime
        (fun q : SetSystem × (SetSystem × ℕ) => pickMaxSet q.2.1)
        (encPair encSetSystem (encPair encSetSystem encNat)) (encOption (encList encNat)) :=
      computableInPolyTime_pickMaxSet.comp ((fst _ _).comp (snd _ _))
    exact bool_not.comp (optionIsSome hp)
  refine h.of_enc_eq fun S => congrArg _ ?_
  unfold scScheme; dsimp only
  cases scReduceAllChecked S with
  | none => rfl
  | some p =>
    rcases p with ⟨T, c⟩
    dsimp only [Option.elim]
    cases pickMaxSet T <;> simp

private theorem scScheme_next_polyTime :
    ComputableInPolyTime (fun p : SetSystem × (ℕ × Option ℕ) => scScheme.next p.1 p.2)
      (encPair encSetSystem (encPair encNat (encOption encNat))) (encOption encSetSystem) := by
  let eA := encPair encNat (encOption encNat)
  let eQ := encPair (encPair (encPair encSetSystem eA) (encPair encSetSystem encNat))
    (encList encNat)
  have hbr : ComputableInPolyTime
      (fun q : ((SetSystem × (ℕ × Option ℕ)) × (SetSystem × ℕ)) × List ℕ =>
        scBranchStep q.1.2.1 q.2)
      eQ (encPair (encPair encSetSystem encNat) (encPair encSetSystem encNat)) := by
    simpa only [Function.comp_def] using computableInPolyTime_scBranchStep.comp
      (((fst encSetSystem encNat).comp ((snd (encPair encSetSystem eA)
        (encPair encSetSystem encNat)).comp (fst _ _))).prod (snd _ _))
  have hidx : ComputableInPolyTime
      (fun q : ((SetSystem × (ℕ × Option ℕ)) × (SetSystem × ℕ)) × List ℕ => q.1.1.2.1)
      eQ encNat := by
    simpa only [Function.comp_def] using
      (fst encNat (encOption encNat)).comp ((snd encSetSystem eA).comp
        ((fst (encPair encSetSystem eA) (encPair encSetSystem encNat)).comp (fst _ _)))
  have hbranch2 : ComputableInPolyTime
      (fun q : ((SetSystem × (ℕ × Option ℕ)) × (SetSystem × ℕ)) × List ℕ =>
        if q.1.1.2.1 == 1 then some (scBranchStep q.1.2.1 q.2).2.1 else none)
      eQ (encOption encSetSystem) := by
    simpa only [Function.comp_def] using ComputableInPolyTime.ite (encC := encBool)
      (ComputableInPolyTime.beq hidx (const 1))
      ((optionSome encSetSystem).comp ((fst encSetSystem encNat).comp
        ((snd (encPair encSetSystem encNat) (encPair encSetSystem encNat)).comp hbr)))
      (const none)
  have hbranch : ComputableInPolyTime
      (fun q : ((SetSystem × (ℕ × Option ℕ)) × (SetSystem × ℕ)) × List ℕ =>
        if q.1.1.2.1 == 0 then some (scBranchStep q.1.2.1 q.2).1.1
        else if q.1.1.2.1 == 1 then some (scBranchStep q.1.2.1 q.2).2.1 else none)
      eQ (encOption encSetSystem) := by
    simpa only [Function.comp_def] using ComputableInPolyTime.ite (encC := encBool)
      (ComputableInPolyTime.beq hidx (const 0))
      ((optionSome encSetSystem).comp ((fst encSetSystem encNat).comp
        ((fst (encPair encSetSystem encNat) (encPair encSetSystem encNat)).comp hbr)))
      hbranch2
  have hpick' : ComputableInPolyTime
      (fun a : (SetSystem × (ℕ × Option ℕ)) × (SetSystem × ℕ) => pickMaxSet a.2.1)
      (encPair (encPair encSetSystem eA) (encPair encSetSystem encNat))
      (encOption (encList encNat)) := by
    simpa only [Function.comp_def] using computableInPolyTime_pickMaxSet.comp
      ((fst encSetSystem encNat).comp
        (snd (encPair encSetSystem eA) (encPair encSetSystem encNat)))
  have hinner := optionElimWithInput
    (body := fun q S₀ =>
      if q.1.2.1 == 0 then some (scBranchStep q.2.1 S₀).1.1
      else if q.1.2.1 == 1 then some (scBranchStep q.2.1 S₀).2.1 else none)
    hpick' (const none) hbranch
  have hred' : ComputableInPolyTime
      (fun p : SetSystem × (ℕ × Option ℕ) => scReduceAllChecked p.1)
      (encPair encSetSystem eA) (encOption (encPair encSetSystem encNat)) := by
    simpa only [Function.comp_def] using
      computableInPolyTime_scReduceAllChecked.comp (fst encSetSystem eA)
  have h := optionElimWithInput
    (body := fun p r =>
      (pickMaxSet r.1).elim none fun S₀ =>
        if p.2.1 == 0 then some (scBranchStep r.1 S₀).1.1
        else if p.2.1 == 1 then some (scBranchStep r.1 S₀).2.1 else none)
    hred' (const none) hinner
  refine h.of_enc_eq fun p => congrArg _ ?_
  unfold scScheme; dsimp only
  cases scReduceAllChecked p.1 with
  | none => rfl
  | some r =>
    rcases r with ⟨T, c⟩
    dsimp only [Option.elim]
    cases pickMaxSet T <;> rfl

private def scAbsorbCore (a : ℕ × Option ℕ) (y : Option ℕ) (c1 c2 : ℕ) : ℕ × Option ℕ :=
  if a.1 == 0 then (1, y.map (· + c1))
  else (2, optionMin a.2 (y.map (· + c2)))

private theorem computableInPolyTime_scAbsorbCore :
    ComputableInPolyTime
      (fun p : ((ℕ × Option ℕ) × Option ℕ) × (ℕ × ℕ) =>
        scAbsorbCore p.1.1 p.1.2 p.2.1 p.2.2)
      (encPair (encPair (encPair encNat (encOption encNat)) (encOption encNat))
        (encPair encNat encNat))
      (encPair encNat (encOption encNat)) := by
  let eIn := encPair (encPair (encPair encNat (encOption encNat)) (encOption encNat))
    (encPair encNat encNat)
  have hidx : ComputableInPolyTime
      (fun p : ((ℕ × Option ℕ) × Option ℕ) × (ℕ × ℕ) => p.1.1.1) eIn encNat := by
    simpa only [Function.comp_def] using
      (fst encNat (encOption encNat)).comp ((fst _ _).comp (fst _ _))
  have hacc : ComputableInPolyTime
      (fun p : ((ℕ × Option ℕ) × Option ℕ) × (ℕ × ℕ) => p.1.1.2) eIn (encOption encNat) := by
    simpa only [Function.comp_def] using
      (snd encNat (encOption encNat)).comp ((fst _ _).comp (fst _ _))
  have hy : ComputableInPolyTime
      (fun p : ((ℕ × Option ℕ) × Option ℕ) × (ℕ × ℕ) => p.1.2) eIn (encOption encNat) := by
    simpa only [Function.comp_def] using (snd _ _).comp (fst _ _)
  have hc1 : ComputableInPolyTime
      (fun p : ((ℕ × Option ℕ) × Option ℕ) × (ℕ × ℕ) => p.2.1) eIn encNat := by
    simpa only [Function.comp_def] using (fst encNat encNat).comp (snd _ _)
  have hc2 : ComputableInPolyTime
      (fun p : ((ℕ × Option ℕ) × Option ℕ) × (ℕ × ℕ) => p.2.2) eIn encNat := by
    simpa only [Function.comp_def] using (snd encNat encNat).comp (snd _ _)
  have hmap1 : ComputableInPolyTime
      (fun p : ((ℕ × Option ℕ) × Option ℕ) × (ℕ × ℕ) =>
        p.1.2.elim none fun v => some (v + p.2.1)) eIn (encOption encNat) :=
    optionElimWithInput hy (const none) (by
      simpa only [Function.comp_def] using
        (optionSome encNat).comp (binary_add' (snd eIn encNat) (hc1.comp (fst eIn encNat))))
  have hmap2 : ComputableInPolyTime
      (fun p : ((ℕ × Option ℕ) × Option ℕ) × (ℕ × ℕ) =>
        p.1.2.elim none fun v => some (v + p.2.2)) eIn (encOption encNat) :=
    optionElimWithInput hy (const none) (by
      simpa only [Function.comp_def] using
        (optionSome encNat).comp (binary_add' (snd eIn encNat) (hc2.comp (fst eIn encNat))))
  have h : ComputableInPolyTime
      (fun p : ((ℕ × Option ℕ) × Option ℕ) × (ℕ × ℕ) =>
        if p.1.1.1 == 0 then
          (1, p.1.2.elim none fun v => some (v + p.2.1))
        else
          (2, optionMin p.1.1.2 (p.1.2.elim none fun v => some (v + p.2.2))))
      eIn (encPair encNat (encOption encNat)) := by
    simpa only [Function.comp_def] using ComputableInPolyTime.ite (encC := encBool)
      (ComputableInPolyTime.beq hidx (const 0))
      ((const 1).prod hmap1)
      ((const 2).prod (computableInPolyTime_optionMin.comp (hacc.prod hmap2)))
  refine h.of_enc_eq fun p => congrArg _ ?_
  unfold scAbsorbCore
  cases p.1.2 <;> split_ifs <;> rfl

private def scAbsorbOn (T : SetSystem) (a : ℕ × Option ℕ) (y : Option ℕ) : ℕ × Option ℕ :=
  match pickMaxSet T with
  | none => (a.1 + 1, a.2)
  | some S₀ =>
    scAbsorbCore a y (scBranchStep T S₀).1.2 (scBranchStep T S₀).2.2

private theorem computableInPolyTime_scAbsorbOn :
    ComputableInPolyTime
      (fun p : SetSystem × ((ℕ × Option ℕ) × Option ℕ) => scAbsorbOn p.1 p.2.1 p.2.2)
      (encPair encSetSystem (encPair (encPair encNat (encOption encNat)) (encOption encNat)))
      (encPair encNat (encOption encNat)) := by
  let eAY := encPair (encPair encNat (encOption encNat)) (encOption encNat)
  let eIn := encPair encSetSystem eAY
  let eQ := encPair eIn (encList encNat)
  have hpick : ComputableInPolyTime
      (fun p : SetSystem × ((ℕ × Option ℕ) × Option ℕ) => pickMaxSet p.1)
      eIn (encOption (encList encNat)) := by
    simpa only [Function.comp_def] using computableInPolyTime_pickMaxSet.comp (fst encSetSystem eAY)
  have hfb : ComputableInPolyTime
      (fun p : SetSystem × ((ℕ × Option ℕ) × Option ℕ) => (p.2.1.1 + 1, p.2.1.2))
      eIn (encPair encNat (encOption encNat)) := by
    simpa only [Function.comp_def] using
      (binary_add' ((fst _ _).comp ((fst _ _).comp (snd encSetSystem eAY))) (const 1)).prod
      ((snd _ _).comp ((fst _ _).comp (snd encSetSystem eAY)))
  have hbr : ComputableInPolyTime
      (fun q : (SetSystem × ((ℕ × Option ℕ) × Option ℕ)) × List ℕ => scBranchStep q.1.1 q.2)
      eQ (encPair (encPair encSetSystem encNat) (encPair encSetSystem encNat)) := by
    simpa only [Function.comp_def] using computableInPolyTime_scBranchStep.comp
      (((fst encSetSystem eAY).comp (fst eIn (encList encNat))).prod (snd eIn (encList encNat)))
  have hc12 : ComputableInPolyTime
      (fun q : (SetSystem × ((ℕ × Option ℕ) × Option ℕ)) × List ℕ =>
        ((scBranchStep q.1.1 q.2).1.2, (scBranchStep q.1.1 q.2).2.2))
      eQ (encPair encNat encNat) := by
    simpa only [Function.comp_def] using
      ((snd encSetSystem encNat).comp ((fst _ _).comp hbr)).prod
      ((snd encSetSystem encNat).comp ((snd _ _).comp hbr))
  have hbody : ComputableInPolyTime
      (fun q : (SetSystem × ((ℕ × Option ℕ) × Option ℕ)) × List ℕ =>
        scAbsorbCore q.1.2.1 q.1.2.2 (scBranchStep q.1.1 q.2).1.2 (scBranchStep q.1.1 q.2).2.2)
      eQ (encPair encNat (encOption encNat)) := by
    simpa only [Function.comp_def] using computableInPolyTime_scAbsorbCore.comp
      (((snd encSetSystem eAY).comp (fst eIn (encList encNat))).prod hc12)
  have h := optionElimWithInput
    (body := fun (p : SetSystem × ((ℕ × Option ℕ) × Option ℕ)) (S₀ : List ℕ) =>
      scAbsorbCore p.2.1 p.2.2 (scBranchStep p.1 S₀).1.2 (scBranchStep p.1 S₀).2.2)
    hpick hfb hbody
  refine h.of_enc_eq fun p => congrArg _ ?_
  unfold scAbsorbOn
  cases pickMaxSet p.1 <;> rfl

private theorem scScheme_absorb_polyTime :
    ComputableInPolyTime
      (fun p : (SetSystem × (ℕ × Option ℕ)) × Option ℕ => scScheme.absorb p.1.1 p.1.2 p.2)
      (encPair (encPair encSetSystem (encPair encNat (encOption encNat))) (encOption encNat))
      (encPair encNat (encOption encNat)) := by
  let eA := encPair encNat (encOption encNat)
  let eIn := encPair (encPair encSetSystem eA) (encOption encNat)
  have hred : ComputableInPolyTime
      (fun p : (SetSystem × (ℕ × Option ℕ)) × Option ℕ => scReduceAllChecked p.1.1)
      eIn (encOption (encPair encSetSystem encNat)) := by
    simpa only [Function.comp_def] using computableInPolyTime_scReduceAllChecked.comp
      ((fst encSetSystem eA).comp (fst (encPair encSetSystem eA) (encOption encNat)))
  have hfb : ComputableInPolyTime
      (fun p : (SetSystem × (ℕ × Option ℕ)) × Option ℕ => (p.1.2.1 + 1, p.1.2.2)) eIn eA := by
    simpa only [Function.comp_def] using
      (binary_add' ((fst encNat (encOption encNat)).comp
        ((snd encSetSystem eA).comp (fst (encPair encSetSystem eA) (encOption encNat))))
        (const 1)).prod
      ((snd encNat (encOption encNat)).comp
        ((snd encSetSystem eA).comp (fst (encPair encSetSystem eA) (encOption encNat))))
  have hbody : ComputableInPolyTime
      (fun q : ((SetSystem × (ℕ × Option ℕ)) × Option ℕ) × (SetSystem × ℕ) =>
        scAbsorbOn q.2.1 q.1.1.2 q.1.2)
      (encPair eIn (encPair encSetSystem encNat)) eA := by
    simpa only [Function.comp_def] using computableInPolyTime_scAbsorbOn.comp
      (((fst encSetSystem encNat).comp (snd eIn (encPair encSetSystem encNat))).prod
        ((((snd encSetSystem eA).comp
          ((fst (encPair encSetSystem eA) (encOption encNat)).comp
            (fst eIn (encPair encSetSystem encNat)))).prod
          ((snd (encPair encSetSystem eA) (encOption encNat)).comp
            (fst eIn (encPair encSetSystem encNat))))))
  have h := optionElimWithInput
    (body := fun (p : (SetSystem × (ℕ × Option ℕ)) × Option ℕ) (r : SetSystem × ℕ) =>
      scAbsorbOn r.1 p.1.2 p.2)
    hred hfb hbody
  refine h.of_enc_eq fun p => congrArg _ ?_
  unfold scScheme; dsimp only
  cases scReduceAllChecked p.1.1 with
  | none => rfl
  | some r =>
    rcases r with ⟨T, c⟩
    dsimp only [Option.elim, scAbsorbOn]
    cases pickMaxSet T <;> rfl

private theorem scScheme_finish_polyTime :
    ComputableInPolyTime (fun p : SetSystem × (ℕ × Option ℕ) => scScheme.finish p.1 p.2)
      (encPair encSetSystem (encPair encNat (encOption encNat))) (encOption encNat) := by
  let eA := encPair encNat (encOption encNat)
  have h : ComputableInPolyTime
      (fun p : SetSystem × (ℕ × Option ℕ) =>
        (scReduceAllChecked p.1).elim none fun r =>
          p.2.2.elim none fun v => some (v + r.2))
      (encPair encSetSystem eA) (encOption encNat) := by
    apply optionElimWithInput (computableInPolyTime_scReduceAllChecked.comp (fst _ _))
      (const none)
    apply optionElimWithInput ((snd _ _).comp ((snd _ _).comp (fst _ _))) (const none)
    exact (optionSome encNat).comp
      (binary_add' (snd _ _) ((snd _ _).comp ((snd _ _).comp (fst _ _))))
  refine h.of_enc_eq fun p => congrArg _ ?_
  unfold scScheme; dsimp only
  cases scReduceAllChecked p.1 with
  | none => rfl
  | some r =>
    rcases r with ⟨T, c⟩
    cases p.2.2 <;> rfl

/-- All non-leaf components of `scScheme` are polynomial-time. -/
theorem scScheme_polyTime :
    scScheme.PolyTime encSetSystem (encPair encNat (encOption encNat)) (encOption encNat) where
  isLeaf := scScheme_isLeaf_polyTime
  start := (const 0).prod (const none)
  next := scScheme_next_polyTime
  absorb := scScheme_absorb_polyTime
  finish := scScheme_finish_polyTime

/-! ### Invariant, exact `scScheme.Eval` derivation, and polynomial-time fuel -/

/-- Ancestor-relative invariant for `scScheme` starting from root `S₀`. -/
@[expose] def scInv (S₀ : SetSystem) : Invariant SetSystem (ℕ × Option ℕ) (Option ℕ) where
  node S :=
    NormalizedSC S ∧
    S.ground.length ≤ S₀.ground.length ∧
    S.sets.length ≤ S₀.sets.length ∧
    scMaxElem S + S.ground.length ≤ scMaxElem S₀ + S₀.ground.length
  frame S a :=
    NormalizedSC S ∧
    S.ground.length ≤ S₀.ground.length ∧
    S.sets.length ≤ S₀.sets.length ∧
    scMaxElem S + S.ground.length ≤ scMaxElem S₀ + S₀.ground.length ∧
    a.1 ≤ 1 ∧
    ∀ c, a.2 = some c → c ≤ S₀.sets.length + 2
  value y := ∀ c, y = some c → c ≤ S₀.sets.length

theorem scOpt_le_sets_length (S : SetSystem) {c : ℕ} (h : scOpt S = some c) :
    c ≤ S.sets.length := by
  obtain ⟨⟨C, hC⟩, rfl⟩ := scOpt_eq_some_iff.mp h
  have hfin : S.IsCover Finset.univ := fun u hu => by
    obtain ⟨i, _, hui⟩ := hC u hu
    exact ⟨i, Finset.mem_univ i, hui⟩
  exact (SetSystem.optCoverSize_le hfin).trans_eq (by simp)

/-- Exactness, tree-size bound `(N : ℝ) ≤ 2 * scBase ^ scMeasure S - 1`, and stack-depth bound
`H ≤ scMeasure S` for `scScheme` on any node satisfying `scInv S₀`. -/
theorem scScheme_eval {S₀ : SetSystem} :
    ∀ (m : ℕ) (S : SetSystem), scMeasure S ≤ m → (scInv S₀).node S →
      ∃ N H : ℕ, scScheme.Eval (scInv S₀) S (scOpt S) N H ∧
        (N : ℝ) ≤ 2 * scBase ^ scMeasure S - 1 ∧ H ≤ scMeasure S := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro S hm hnode
    obtain ⟨hSnorm, hSg, hSs, hSmax⟩ := hnode
    have hvalS : (scInv S₀).value (scOpt S) := fun c hc =>
      (scOpt_le_sets_length S hc).trans hSs
    have hchk := scReduceAllChecked_eq_of_normalized hSnorm
    have hred := scReduceAll_spec hSnorm
    have hpow_ge1 : (1 : ℝ) ≤ scBase ^ scMeasure S :=
      one_le_pow₀ scBase_gt_one.le
    cases hr : scReduceAll S with
    | none =>
      rw [hr] at hred
      have hisLeaf : scScheme.isLeaf S = true := by simp [scScheme, hchk, hr]
      have hleaf : scScheme.leaf S = scOpt S := by simp [scScheme, hchk, hr, hred]
      refine ⟨1, 0, ?_, by push_cast; linarith, Nat.zero_le _⟩
      rw [← hleaf]
      exact Scheme.Eval.leaf ⟨hSnorm, hSg, hSs, hSmax⟩ hisLeaf (hleaf ▸ hvalS)
    | some p =>
      rcases p with ⟨T, cost⟩
      rw [hr] at hred
      obtain ⟨hTred, hoptST, hmeasT, hTg, hTs, hTmax⟩ := hred
      cases hpick : pickMaxSet T with
      | none =>
        have hle2 : ∀ A ∈ T.sets, A.length ≤ 2 := (pickMaxSet_none_iff hTred.1).mp hpick
        have hbase := scBaseCaseSolve_spec hTred hle2
        have hisLeaf : scScheme.isLeaf S = true := by simp [scScheme, hchk, hr, hpick]
        have hleaf : scScheme.leaf S = scOpt S := by
          simp only [scScheme, hchk, hr, hoptST, hbase, Option.map_some]
        refine ⟨1, 0, ?_, by push_cast; linarith, Nat.zero_le _⟩
        rw [← hleaf]
        exact Scheme.Eval.leaf ⟨hSnorm, hSg, hSs, hSmax⟩ hisLeaf (hleaf ▸ hvalS)
      | some S₁ =>
        have hbr := scBranchStep_spec hTred hpick
        rcases hbe : scBranchStep T S₁ with ⟨⟨T1, c1⟩, ⟨T2, c2⟩⟩
        rw [hbe] at hbr
        obtain ⟨hT1norm, hT2norm, hoptT, hT1g, hT1s, hT1max, hT2g, hT2s, hT2max,
          hT1m, hT2m, hrec⟩ := hbr
        have hnode1 : (scInv S₀).node T1 :=
          ⟨hT1norm, hT1g.trans (hTg.trans hSg), hT1s.trans (hTs.trans hSs),
            hT1max.trans (hTmax.trans hSmax)⟩
        have hnode2 : (scInv S₀).node T2 :=
          ⟨hT2norm, hT2g.trans (hTg.trans hSg), hT2s.trans (hTs.trans hSs),
            hT2max.trans (hTmax.trans hSmax)⟩
        obtain ⟨N1, H1, heval1, hN1, hH1⟩ := ih (scMeasure T1) (by omega) T1 le_rfl hnode1
        obtain ⟨N2, H2, heval2, hN2, hH2⟩ := ih (scMeasure T2) (by omega) T2 le_rfl hnode2
        have hisLeaf : scScheme.isLeaf S = false := by simp [scScheme, hchk, hr, hpick]
        have hnext0 : scScheme.next S (0, none) = some T1 := by
          simp [scScheme, hchk, hr, hpick, hbe]
        have habs0 : scScheme.absorb S (0, none) (scOpt T1) = (1, (scOpt T1).map (· + c1)) := by
          simp [scScheme, hchk, hr, hpick, hbe]
        have hnext1 : scScheme.next S (1, (scOpt T1).map (· + c1)) = some T2 := by
          simp [scScheme, hchk, hr, hpick, hbe]
        have habs1 : scScheme.absorb S (1, (scOpt T1).map (· + c1)) (scOpt T2) =
            (2, optionMin ((scOpt T1).map (· + c1)) ((scOpt T2).map (· + c2))) := by
          simp [scScheme, hchk, hr, hpick, hbe]
        have hnext2 : scScheme.next S
            (2, optionMin ((scOpt T1).map (· + c1)) ((scOpt T2).map (· + c2))) = none := by
          simp [scScheme, hchk, hr, hpick]
        have hfin : scScheme.finish S
            (2, optionMin ((scOpt T1).map (· + c1)) ((scOpt T2).map (· + c2))) = scOpt S := by
          simp [scScheme, hchk, hr, hoptST, hoptT]
        have hf0 : (scInv S₀).frame S (0, none) :=
          ⟨hSnorm, hSg, hSs, hSmax, by omega, fun c hc => by cases hc⟩
        have hf1 : (scInv S₀).frame S (1, (scOpt T1).map (· + c1)) := by
          refine ⟨hSnorm, hSg, hSs, hSmax, le_rfl, fun c hc => ?_⟩
          cases h1 : scOpt T1 with
          | none => simp [h1] at hc
          | some v =>
            simp only [h1, Option.map_some, Option.some.injEq] at hc
            have hv := scOpt_le_sets_length T1 h1
            have hc1 := scBranchStep_c1_le_two T S₁
            rw [hbe] at hc1
            dsimp only at hc1
            omega
        have hloop2 : scScheme.Loop (scInv S₀) S
            (2, optionMin ((scOpt T1).map (· + c1)) ((scOpt T2).map (· + c2)))
            (2, optionMin ((scOpt T1).map (· + c1)) ((scOpt T2).map (· + c2))) 0 0 :=
          Scheme.Loop.done hnext2
        have hloop1 : scScheme.Loop (scInv S₀) S (1, (scOpt T1).map (· + c1))
            (2, optionMin ((scOpt T1).map (· + c1)) ((scOpt T2).map (· + c2))) (N2 + 0)
            (max H2 0) :=
          Scheme.Loop.child hf1 hnext1 heval2 (habs1.symm ▸ hloop2)
        have hloop0 : scScheme.Loop (scInv S₀) S (scScheme.start S)
            (2, optionMin ((scOpt T1).map (· + c1)) ((scOpt T2).map (· + c2)))
            (N1 + (N2 + 0)) (max H1 (max H2 0)) :=
          Scheme.Loop.child hf0 hnext0 heval1 (habs0.symm ▸ hloop1)
        have hevalS : scScheme.Eval (scInv S₀) S (scOpt S)
            (N1 + (N2 + 0) + 1) (max H1 (max H2 0) + 1) := by
          rw [← hfin]
          exact Scheme.Eval.call ⟨hSnorm, hSg, hSs, hSmax⟩ hisLeaf hloop0 (hfin.symm ▸ hvalS)
        refine ⟨N1 + (N2 + 0) + 1, max H1 (max H2 0) + 1, hevalS, ?_, by omega⟩
        have hposT : (0 : ℝ) < scBase ^ scMeasure T := pow_pos scBase_pos _
        have hmul1 : scBase ^ scMeasure T * scBase⁻¹ ^ (scMeasure T - scMeasure T1) =
            scBase ^ scMeasure T1 := by
          calc scBase ^ scMeasure T * scBase⁻¹ ^ (scMeasure T - scMeasure T1)
              = scBase ^ (scMeasure T1 + (scMeasure T - scMeasure T1)) *
                  scBase⁻¹ ^ (scMeasure T - scMeasure T1) := by
                    rw [Nat.add_sub_of_le hT1m.le]
            _ = scBase ^ scMeasure T1 *
                  ((scBase * scBase⁻¹) ^ (scMeasure T - scMeasure T1)) := by
                    rw [pow_add, mul_assoc, mul_pow]
            _ = scBase ^ scMeasure T1 := by
                    rw [mul_inv_cancel₀ scBase_pos.ne', one_pow, mul_one]
        have hmul2 : scBase ^ scMeasure T * scBase⁻¹ ^ (scMeasure T - scMeasure T2) =
            scBase ^ scMeasure T2 := by
          calc scBase ^ scMeasure T * scBase⁻¹ ^ (scMeasure T - scMeasure T2)
              = scBase ^ (scMeasure T2 + (scMeasure T - scMeasure T2)) *
                  scBase⁻¹ ^ (scMeasure T - scMeasure T2) := by
                    rw [Nat.add_sub_of_le hT2m.le]
            _ = scBase ^ scMeasure T2 *
                  ((scBase * scBase⁻¹) ^ (scMeasure T - scMeasure T2)) := by
                    rw [pow_add, mul_assoc, mul_pow]
            _ = scBase ^ scMeasure T2 := by
                    rw [mul_inv_cancel₀ scBase_pos.ne', one_pow, mul_one]
        have hsum_lt : scBase ^ scMeasure T1 + scBase ^ scMeasure T2 < scBase ^ scMeasure T := by
          have := mul_lt_mul_of_pos_left hrec hposT
          rw [mul_add, hmul1, hmul2, mul_one] at this
          exact this
        have hpow_mono : scBase ^ scMeasure T ≤ scBase ^ scMeasure S :=
          pow_le_pow_right₀ scBase_gt_one.le hmeasT
        push_cast
        linarith

/-- Binary-encoded step fuel for `scScheme`: `4 * (394 ^ μ / 393 ^ μ + 1)`. -/
@[expose] def scFuel (S : SetSystem) : ℕ :=
  4 * (394 ^ scMeasure S / 393 ^ scMeasure S + 1)

/-- `scFuel` is polynomial-time into binary naturals. -/
@[fun_prop]
theorem computableInPolyTime_scFuel :
    ComputableInPolyTime scFuel encSetSystem encNat := by
  unfold scFuel
  have hnum : ComputableInPolyTime (fun S : SetSystem => 394 ^ scMeasure S)
      encSetSystem encNat :=
    binary_pow' (const 394) computableInPolyTime_scMeasure
  have hden : ComputableInPolyTime (fun S : SetSystem => 393 ^ scMeasure S)
      encSetSystem encNat :=
    binary_pow' (const 393) computableInPolyTime_scMeasure
  exact binary_mul.comp ((const 4).prod (binary_add' (binary_div' hnum hden) (const 1)))

theorem scFuel_ge (S : SetSystem) : 4 * scBase ^ scMeasure S ≤ (scFuel S : ℝ) := by
  unfold scFuel
  rw [scBase_eq_rat]
  set μ := scMeasure S
  have hden_pos : (0 : ℕ) < 393 ^ μ := pow_pos (by norm_num) μ
  have hdiv : 394 ^ μ < 393 ^ μ * (394 ^ μ / 393 ^ μ + 1) := by
    have hdm := Nat.div_add_mod (394 ^ μ) (393 ^ μ)
    have hmod := Nat.mod_lt (394 ^ μ) hden_pos
    nlinarith
  have hdivR : (394 : ℝ) ^ μ < (393 : ℝ) ^ μ * ((394 ^ μ / 393 ^ μ + 1 : ℕ) : ℝ) := by
    exact_mod_cast hdiv
  have hdenR : (0 : ℝ) < (393 : ℝ) ^ μ := by positivity
  have hfrac : (394 / 393 : ℝ) ^ μ < ((394 ^ μ / 393 ^ μ + 1 : ℕ) : ℝ) := by
    rw [div_pow, div_lt_iff₀ hdenR]; linarith
  push_cast at hfrac ⊢
  linarith

theorem scFuel_le (S : SetSystem) : (scFuel S : ℝ) ≤ 8 * scBase ^ scMeasure S := by
  unfold scFuel
  rw [scBase_eq_rat]
  set μ := scMeasure S
  have hdiv : 393 ^ μ * (394 ^ μ / 393 ^ μ) ≤ 394 ^ μ := Nat.mul_div_le _ _
  have hdivR : (393 : ℝ) ^ μ * ((394 ^ μ / 393 ^ μ : ℕ) : ℝ) ≤ (394 : ℝ) ^ μ := by
    exact_mod_cast hdiv
  have hdenR : (0 : ℝ) < (393 : ℝ) ^ μ := by positivity
  have hfrac : ((394 ^ μ / 393 ^ μ : ℕ) : ℝ) ≤ (394 / 393 : ℝ) ^ μ := by
    rw [div_pow, le_div_iff₀ hdenR]; linarith
  have h1 : (1 : ℝ) ≤ (394 / 393 : ℝ) ^ μ := one_le_pow₀ (by norm_num)
  push_cast
  linarith

theorem length_encNat_scFuel_le (S : SetSystem) :
    (encNat (scFuel S)).length ≤ 9 * scMeasure S + 4 := by
  apply length_encNat_le_of_lt_two_pow
  unfold scFuel
  set μ := scMeasure S
  have h394 : 394 ^ μ ≤ (2 ^ 9) ^ μ := Nat.pow_le_pow_left (by norm_num) μ
  have hdiv : 394 ^ μ / 393 ^ μ ≤ 394 ^ μ := Nat.div_le_self _ _
  have hpow : 2 ^ (9 * μ + 4) = 16 * (2 ^ 9) ^ μ := by
    rw [pow_add, pow_mul]; norm_num; ring
  have hpos : 1 ≤ (2 ^ 9) ^ μ := Nat.one_le_pow _ _ (by norm_num)
  omega

/-- Uniform encoding-length bound for every node, frame, and value of `scInv S₀`. -/
theorem scInv_encoding_bounds (S₀ : SetSystem) :
    let F := 100 * ((encSetSystem S₀).length + 1) ^ 2 + 20
    (∀ x, (scInv S₀).node x → (encSetSystem x).length ≤ F) ∧
    (∀ x a, (scInv S₀).frame x a →
      (encPair encSetSystem (encPair encNat (encOption encNat)) (x, a)).length ≤ F) ∧
    (∀ y, (scInv S₀).value y → (encOption encNat y).length ≤ F) := by
  intro F
  have hsL : S₀.sets.length ≤ (encSetSystem S₀).length :=
    (SizedListEncoding.length_le (encA := encList encNat) (encL := encNatSetList) S₀.sets).trans
      (encSetSystem_sets_length_le S₀)
  have hsq : (encSetSystem S₀).length + 1 ≤ ((encSetSystem S₀).length + 1) ^ 2 := by nlinarith
  have hlen_c : ∀ c : ℕ, c ≤ S₀.sets.length + 2 →
      (encNat c).length ≤ (encSetSystem S₀).length + 3 := fun c hc => by
    apply length_encNat_le_of_lt_two_pow
    have : (encSetSystem S₀).length + 2 < 2 ^ ((encSetSystem S₀).length + 3) := by
      calc (encSetSystem S₀).length + 2 < (encSetSystem S₀).length + 3 := by omega
        _ < 2 ^ ((encSetSystem S₀).length + 3) := Nat.lt_two_pow_self
    omega
  refine ⟨fun x hx => ?_, fun x a ha => ?_, fun y hy => ?_⟩
  · have := length_encSetSystem_le_of_inv hx.1 hx.2.1 hx.2.2.1 hx.2.2.2
    dsimp only [F]; omega
  · have hxlen := length_encSetSystem_le_of_inv ha.1 ha.2.1 ha.2.2.1 ha.2.2.2.1
    have ha1 : (encNat a.1).length ≤ 1 := by
      apply length_encNat_le_of_lt_two_pow; have := ha.2.2.2.2.1; omega
    have ha2 : (encOption encNat a.2).length ≤ (encSetSystem S₀).length + 4 := by
      cases hopt : a.2 with
      | none => simp [encOption_none]
      | some c =>
        simp only [encOption_some, List.length_cons]
        have := hlen_c c (ha.2.2.2.2.2 c hopt)
        omega
    simp only [length_encPair, F]
    omega
  · cases hopt : y with
    | none => simp [encOption_none, F]
    | some c =>
      simp only [encOption_some, List.length_cons, F]
      have := hlen_c c ((hy c hopt).trans (by omega))
      omega

/-! ### Theorem `rooij` (van Rooij–Bodlaender): Bounded-4 Set Cover -/

/-- Bounded-4 Set Cover decision problem: instances `(S, k) ∈ SetCover` where every set in
`S.sets` has cardinality at most `4`. -/
@[expose] def Bounded4SetCover : Set (SetSystem × ℕ) :=
  { p | (∀ A ∈ p.1.sets, A.length ≤ 4) ∧ p ∈ SetCover }

/-- Normalized root set system extracted from a Set Cover query `(S, k)` (empty when `S` has a
set of size `> 4`). -/
@[expose] def scRoot (p : SetSystem × ℕ) : SetSystem :=
  if p.1.sets.all (fun A => decide (A.length ≤ 4)) then normalizeSC p.1 else ⟨[], []⟩

@[fun_prop]
private theorem computableInPolyTime_scRoot :
    ComputableInPolyTime scRoot encSetCover encSetSystem := by
  unfold scRoot
  fun_prop

theorem scRoot_normalized (p : SetSystem × ℕ) : NormalizedSC (scRoot p) := by
  unfold scRoot
  split_ifs with h
  · exact normalizeSC_normalized fun A hA =>
      decide_eq_true_eq.mp ((List.all_eq_true.mp h) A hA)
  · exact ⟨List.nodup_nil, fun _ hA => by simp at hA⟩

/-- Direct factored-time, polynomial-space certificate for `scScheme.run` on any polytime
normalized `root` function. -/
theorem scScheme_certificate_factorTime {I : Type} {encIn : I ↪ List Bool}
    {root : I → SetSystem} (hroot : ComputableInPolyTime root encIn encSetSystem)
    (hnorm : ∀ a, NormalizedSC (root a)) :
    (scScheme.certificate scScheme_polyTime (NativeCertificate.ofPolyTime scScheme_leaf_polyTime)
      (NativeCertificate.ofPolyTime (computableInPolyTime_scFuel.comp hroot))
      (NativeCertificate.ofPolyTime hroot)).FactorTimePolySpace
        (fun a => scFuel (root a) + 1) := by
  let cfuel := NativeCertificate.ofPolyTime (computableInPolyTime_scFuel.comp hroot)
  let croot := NativeCertificate.ofPolyTime hroot
  let cleaf := NativeCertificate.ofPolyTime scScheme_leaf_polyTime
  let cert := scScheme.certificate scScheme_polyTime cleaf cfuel croot
  obtain ⟨K, hK⟩ := Scheme.certificate_le scScheme_polyTime cleaf
  obtain ⟨cL, dL, hL⟩ := hroot.polyBounded_length.exists_le
  obtain ⟨cLT, dLT, hLT⟩ := (NativeCertificate.ofPolyTime_isPolynomial
    scScheme_leaf_polyTime).1.exists_le
  obtain ⟨cLS, dLS, hLS⟩ := (NativeCertificate.ofPolyTime_isPolynomial
    scScheme_leaf_polyTime).2.exists_le
  obtain ⟨cFT, dFT, hFT⟩ := (NativeCertificate.ofPolyTime_isPolynomial
    (computableInPolyTime_scFuel.comp hroot)).1.exists_le
  obtain ⟨cFS, dFS, hFS⟩ := (NativeCertificate.ofPolyTime_isPolynomial
    (computableInPolyTime_scFuel.comp hroot)).2.exists_le
  obtain ⟨cRT, dRT, hRT⟩ := (NativeCertificate.ofPolyTime_isPolynomial hroot).1.exists_le
  obtain ⟨cRS, dRS, hRS⟩ := (NativeCertificate.ofPolyTime_isPolynomial hroot).2.exists_le
  let Lr : I → ℕ := fun a => cL * ((encIn a).length + 1) ^ dL
  let Fb : I → ℕ := fun a => 100 * (Lr a + 1) ^ 2 + 20
  let Hb : I → ℕ := fun a => 150 * Lr a
  let TLb : I → ℕ := fun a => cLT * (Fb a + 1) ^ dLT
  let SLb : I → ℕ := fun a => cLS * (Fb a + 1) ^ dLS
  let clockB : I → ℕ := fun a => 9 * Hb a + 4
  let Tpoly : I → ℕ := fun a =>
    cFT * ((encIn a).length + 1) ^ dFT + cRT * ((encIn a).length + 1) ^ dRT +
      2 * (encIn a).length +
      (K * ((Hb a + 1) * (Fb a + 1)) ^ K + TLb a + (clockB a + 1) ^ 2)
  let Spoly : I → ℕ := fun a =>
    cFS * ((encIn a).length + 1) ^ dFS + cRS * ((encIn a).length + 1) ^ dRS +
      2 * (encIn a).length +
      K * ((Hb a + 1) * (Fb a + 1)) ^ K + SLb a + clockB a
  have hTpoly : PolyBounded (fun a => (encIn a).length) Tpoly := by
    have hLr : PolyBounded (fun a => (encIn a).length) Lr :=
      PolyBounded.of_forall_le cL dL fun _ => le_rfl
    have hFb : PolyBounded (fun a => (encIn a).length) Fb :=
      ((PolyBounded.const 100).mul ((hLr.add (.const 1)).pow 2)).add (.const 20)
    have hHb : PolyBounded (fun a => (encIn a).length) Hb :=
      (PolyBounded.const 150).mul hLr
    have hTLb : PolyBounded (fun a => (encIn a).length) TLb :=
      (PolyBounded.const cLT).mul ((hFb.add (.const 1)).pow dLT)
    have hclk : PolyBounded (fun a => (encIn a).length) clockB :=
      ((PolyBounded.const 9).mul hHb).add (.const 4)
    exact ((((PolyBounded.of_forall_le cFT dFT fun _ => le_rfl).add
      (PolyBounded.of_forall_le cRT dRT fun _ => le_rfl)).add
      ((PolyBounded.const 2).mul .self)).add
      ((((PolyBounded.const K).mul (((hHb.add (.const 1)).mul (hFb.add (.const 1))).pow K)).add
        hTLb).add ((hclk.add (.const 1)).pow 2)))
  have hSpoly : PolyBounded (fun a => (encIn a).length) Spoly := by
    have hLr : PolyBounded (fun a => (encIn a).length) Lr :=
      PolyBounded.of_forall_le cL dL fun _ => le_rfl
    have hFb : PolyBounded (fun a => (encIn a).length) Fb :=
      ((PolyBounded.const 100).mul ((hLr.add (.const 1)).pow 2)).add (.const 20)
    have hHb : PolyBounded (fun a => (encIn a).length) Hb :=
      (PolyBounded.const 150).mul hLr
    have hSLb : PolyBounded (fun a => (encIn a).length) SLb :=
      (PolyBounded.const cLS).mul ((hFb.add (.const 1)).pow dLS)
    have hclk : PolyBounded (fun a => (encIn a).length) clockB :=
      ((PolyBounded.const 9).mul hHb).add (.const 4)
    exact (((((PolyBounded.of_forall_le cFS dFS fun _ => le_rfl).add
      (PolyBounded.of_forall_le cRS dRS fun _ => le_rfl)).add
      ((PolyBounded.const 2).mul .self)).add
      ((PolyBounded.const K).mul (((hHb.add (.const 1)).mul (hFb.add (.const 1))).pow K))).add
      hSLb).add hclk
  have hSpace : PolyBounded (fun a => (encIn a).length) cert.space := by
    refine hSpoly.mono fun a => ?_
    obtain ⟨N, H, heval, _, hH⟩ := scScheme_eval (S₀ := root a) (scMeasure (root a)) (root a)
      le_rfl ⟨hnorm a, le_rfl, le_rfl, le_rfl⟩
    have hLen : (encSetSystem (root a)).length ≤ Lr a := hL a
    have hMeas : scMeasure (root a) ≤ Hb a := by
      have hm := scMeasure_le (root a)
      have hg : (root a).ground.length ≤ (encSetSystem (root a)).length :=
        (SizedListEncoding.length_le (encA := encNat) (encL := encList encNat) _).trans
          (encSetSystem_ground_length_le _)
      have hs : (root a).sets.length ≤ (encSetSystem (root a)).length :=
        (SizedListEncoding.length_le (encA := encList encNat) (encL := encNatSetList) _).trans
          (encSetSystem_sets_length_le _)
      dsimp only [Hb]; omega
    obtain ⟨hb1, hb2, hb3⟩ := scInv_encoding_bounds (root a)
    have hFb_ge : 100 * ((encSetSystem (root a)).length + 1) ^ 2 + 20 ≤ Fb a := by
      dsimp only [Fb]
      have := Nat.pow_le_pow_left (Nat.add_le_add_right hLen 1) 2
      omega
    have hnode : ∀ x, (scInv (root a)).node x → (encSetSystem x).length ≤ Fb a ∧
        (scScheme.isLeaf x = true → cleaf.time x ≤ TLb a ∧ cleaf.space x ≤ SLb a) := fun x hx => by
      have hxl := (hb1 x hx).trans hFb_ge
      refine ⟨hxl, fun _ => ⟨(hLT x).trans ?_, (hLS x).trans ?_⟩⟩
      · exact Nat.mul_le_mul_left cLT (Nat.pow_le_pow_left (Nat.add_le_add_right hxl 1) dLT)
      · exact Nat.mul_le_mul_left cLS (Nat.pow_le_pow_left (Nat.add_le_add_right hxl 1) dLS)
    have hres := (hK cfuel croot (scInv (root a)) (Fb a) (TLb a) (SLb a) hnode
      (fun x f hf => (hb2 x f hf).trans hFb_ge)
      (fun y hy => (hb3 y hy).trans hFb_ge) a (scOpt (root a)) N H heval).2
    have hHle : H ≤ Hb a := hH.trans hMeas
    have hclk : (encNat (scFuel (root a))).length ≤ clockB a :=
      (length_encNat_scFuel_le (root a)).trans (by dsimp only [clockB]; omega)
    have hpowH : K * ((H + 1) * (Fb a + 1)) ^ K ≤ K * ((Hb a + 1) * (Fb a + 1)) ^ K :=
      Nat.mul_le_mul_left K (Nat.pow_le_pow_left
        (Nat.mul_le_mul_right _ (Nat.add_le_add_right hHle 1)) K)
    have hfs := hFS a
    have hrs := hRS a
    dsimp only [cert, Spoly, cfuel, croot, Function.comp_def] at hres hfs hrs ⊢
    omega
  refine NativeCertificate.FactorTimePolySpace.of_polyBounded hTpoly hSpace fun a => ?_
  obtain ⟨N, H, heval, _, hH⟩ := scScheme_eval (S₀ := root a) (scMeasure (root a)) (root a)
    le_rfl ⟨hnorm a, le_rfl, le_rfl, le_rfl⟩
  have hLen : (encSetSystem (root a)).length ≤ Lr a := hL a
  have hMeas : scMeasure (root a) ≤ Hb a := by
    have hm := scMeasure_le (root a)
    have hg : (root a).ground.length ≤ (encSetSystem (root a)).length :=
      (SizedListEncoding.length_le (encA := encNat) (encL := encList encNat) _).trans
        (encSetSystem_ground_length_le _)
    have hs : (root a).sets.length ≤ (encSetSystem (root a)).length :=
      (SizedListEncoding.length_le (encA := encList encNat) (encL := encNatSetList) _).trans
        (encSetSystem_sets_length_le _)
    dsimp only [Hb]; omega
  obtain ⟨hb1, hb2, hb3⟩ := scInv_encoding_bounds (root a)
  have hFb_ge : 100 * ((encSetSystem (root a)).length + 1) ^ 2 + 20 ≤ Fb a := by
    dsimp only [Fb]
    have := Nat.pow_le_pow_left (Nat.add_le_add_right hLen 1) 2
    omega
  have hnode : ∀ x, (scInv (root a)).node x → (encSetSystem x).length ≤ Fb a ∧
      (scScheme.isLeaf x = true → cleaf.time x ≤ TLb a ∧ cleaf.space x ≤ SLb a) := fun x hx => by
    have hxl := (hb1 x hx).trans hFb_ge
    refine ⟨hxl, fun _ => ⟨(hLT x).trans ?_, (hLS x).trans ?_⟩⟩
    · exact Nat.mul_le_mul_left cLT (Nat.pow_le_pow_left (Nat.add_le_add_right hxl 1) dLT)
    · exact Nat.mul_le_mul_left cLS (Nat.pow_le_pow_left (Nat.add_le_add_right hxl 1) dLS)
  have hres := (hK cfuel croot (scInv (root a)) (Fb a) (TLb a) (SLb a) hnode
    (fun x f hf => (hb2 x f hf).trans hFb_ge)
    (fun y hy => (hb3 y hy).trans hFb_ge) a (scOpt (root a)) N H heval).1
  have hHle : H ≤ Hb a := hH.trans hMeas
  have hclk : (encNat (scFuel (root a))).length ≤ clockB a :=
    (length_encNat_scFuel_le (root a)).trans (by dsimp only [clockB]; omega)
  have hpowH : K * ((H + 1) * (Fb a + 1)) ^ K ≤ K * ((Hb a + 1) * (Fb a + 1)) ^ K :=
    Nat.mul_le_mul_left K (Nat.pow_le_pow_left
      (Nat.mul_le_mul_right _ (Nat.add_le_add_right hHle 1)) K)
  have hclkSq : ((encNat (scFuel (root a))).length + 1) ^ 2 ≤ (clockB a + 1) ^ 2 :=
    Nat.pow_le_pow_left (Nat.add_le_add_right hclk 1) 2
  have hft := hFT a
  have hrt := hRT a
  dsimp only [cert, cfuel, croot, Function.comp_def] at hres hft hrt ⊢
  set F1 := scFuel (root a) + 1
  have hF1_ge1 : 1 ≤ F1 := Nat.succ_pos _
  set A1 := cFT * ((encIn a).length + 1) ^ dFT + cRT * ((encIn a).length + 1) ^ dRT +
    2 * (encIn a).length
  set A2 := K * ((Hb a + 1) * (Fb a + 1)) ^ K + TLb a + (clockB a + 1) ^ 2
  have hA1 : (NativeCertificate.ofPolyTime (computableInPolyTime_scFuel.comp hroot)).time a +
      (NativeCertificate.ofPolyTime hroot).time a + 2 * (encIn a).length ≤ A1 := by
    dsimp only [A1]; omega
  have hA2 : K * ((H + 1) * (Fb a + 1)) ^ K + TLb a +
      ((encNat (scFuel (root a))).length + 1) ^ 2 ≤ A2 := by
    dsimp only [A2]; omega
  have hmul : F1 * (K * ((H + 1) * (Fb a + 1)) ^ K + TLb a +
      ((encNat (scFuel (root a))).length + 1) ^ 2) ≤ F1 * A2 :=
    Nat.mul_le_mul_left F1 hA2
  have hA1_le : A1 ≤ F1 * A1 := Nat.le_mul_of_pos_left A1 hF1_ge1
  have hsum : A1 + F1 * A2 ≤ F1 * (A1 + A2) :=
    calc A1 + F1 * A2 ≤ F1 * A1 + F1 * A2 := Nat.add_le_add_right hA1_le _
      _ = F1 * (A1 + A2) := (Nat.mul_add F1 A1 A2).symm
  exact hres.trans ((Nat.add_le_add hA1 hmul).trans hsum)

/-- Exact correctness of `scScheme.run` with `scFuel` on any normalized `root`. -/
theorem scScheme_run_eq {I : Type} {root : I → SetSystem} (hnorm : ∀ a, NormalizedSC (root a))
    (a : I) :
    scScheme.run (fun x => scFuel (root x)) root a = some (scOpt (root a)) := by
  obtain ⟨N, H, heval, hN, _⟩ := scScheme_eval (S₀ := root a) (scMeasure (root a)) (root a)
    le_rfl ⟨hnorm a, le_rfl, le_rfl, le_rfl⟩
  apply Scheme.run_eq_some heval
  have hfuel := scFuel_ge (root a)
  have hR : ((2 * N - 1 : ℕ) : ℝ) ≤ (scFuel (root a) : ℝ) := by
    have h1 : 1 ≤ N := heval.one_le
    have hsub : ((2 * N - 1 : ℕ) : ℝ) = 2 * (N : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_mul]; norm_num
    rw [hsub]; linarith
  exact_mod_cast hR

/-- **Theorem `rooij` (van Rooij–Bodlaender)**: Bounded-4 Set Cover is decidable in time
`O((129/100) ^ (0.6 |U| + 0.9 |C|) * (|enc| + 1) ^ e)` on a multi-tape Turing machine. -/
theorem theorem_rooij :
    ∃ e : ℕ, Cslib.Complexity.DecidableInTimeO Bounded4SetCover encSetCover
      (fun p => (129 / 100 : ℝ) ^ ((3 / 5 : ℝ) * p.1.ground.length +
        (9 / 10 : ℝ) * p.1.sets.length) * ((encSetCover p).length + 1) ^ e) := by
  let cfuel := NativeCertificate.ofPolyTime
    (computableInPolyTime_scFuel.comp computableInPolyTime_scRoot)
  let croot := NativeCertificate.ofPolyTime computableInPolyTime_scRoot
  let cleaf := NativeCertificate.ofPolyTime scScheme_leaf_polyTime
  let cRun := scScheme.certificate scScheme_polyTime cleaf cfuel croot
  have hRun := scScheme_certificate_factorTime computableInPolyTime_scRoot scRoot_normalized
  let post : (SetSystem × ℕ) × Option (Option ℕ) → Bool := fun q =>
    if q.1.1.sets.all (fun A => decide (A.length ≤ 4)) then
      match q.2 with
      | some (some c) => decide (c ≤ q.1.2)
      | _ => false
    else false
  have hpost : ComputableInPolyTime post
      (encPair encSetCover (encOption (encOption encNat))) encBool := by
    have h : ComputableInPolyTime
        (fun q : (SetSystem × ℕ) × Option (Option ℕ) =>
          if q.1.1.sets.all (fun A => decide (A.length ≤ 4)) then
            q.2.elim false fun o => o.elim false fun c => decide (c ≤ q.1.2)
          else false)
        (encPair encSetCover (encOption (encOption encNat))) encBool := by
      apply ComputableInPolyTime.ite (encC := encBool)
      · fun_prop
      · apply optionElimWithInput (snd _ _) (const false)
        apply optionElimWithInput (snd _ _) (const false)
        exact binary_le.comp ((snd _ _).prod
          ((snd _ _).comp ((fst _ _).comp ((fst _ _).comp (fst _ _)))))
      · exact const false
    refine h.of_enc_eq fun q => ?_
    unfold post
    split_ifs
    · cases q.2 with
      | none => rfl
      | some o => cases o <;> rfl
    · rfl
  let cPair := (NativeCertificate.ofPolyTime (ComputableInPolyTime.id' (encIn := encSetCover))).prod
    cRun
  have hPair : cPair.FactorTimePolySpace (fun p => scFuel (scRoot p) + 1) := by
    have h1 := (NativeCertificate.FactorTimePolySpace.ofPolyTime
      (ComputableInPolyTime.id' (encIn := encSetCover))).mono
      fun p => Nat.succ_pos (scFuel (scRoot p))
    exact h1.prod_same hRun
  let cDec := (NativeCertificate.ofPolyTime hpost).comp cPair
  have hDec : cDec.FactorTimePolySpace (fun p => scFuel (scRoot p) + 1) :=
    hPair.comp_ofPolyTime (fun p => Nat.succ_pos _) hpost
  obtain ⟨e, hcomp⟩ := hDec.computableInO
  refine ⟨e, Cslib.Complexity.DecidableInTimeO.mono
    (Cslib.Complexity.DecidableInTimeO.of_computableInO hcomp
      (fun p => ?_)
      (fun p => le_rfl)) 9 (fun p => ?_) (fun p => by positivity)⟩
  · -- Decider correctness: `p ∈ Bounded4SetCover ↔ dec p = true`
    have hrun := scScheme_run_eq scRoot_normalized p
    change p ∈ Bounded4SetCover ↔
      post (p, scScheme.run (fun x => scFuel (scRoot x)) scRoot p) = true
    rw [hrun]
    rcases p with ⟨S, k⟩
    unfold Bounded4SetCover post
    simp only [Set.mem_ofPred_eq]
    by_cases h4 : S.sets.all (fun A => decide (A.length ≤ 4)) = true
    · have h4' : ∀ A ∈ S.sets, A.length ≤ 4 := fun A hA =>
        decide_eq_true_eq.mp (List.all_eq_true.mp h4 A hA)
      have hroot_eq : scRoot (S, k) = normalizeSC S := by simp [scRoot, h4]
      rw [hroot_eq, normalizeSC_opt]
      simp only [h4, ↓reduceIte, mem_SetCover_iff_optCoverSize]
      cases hsc : scOpt S with
      | none =>
        have hnc := scOpt_eq_none_iff.mp hsc
        simp [hnc]
      | some c =>
        obtain ⟨hcov, rfl⟩ := scOpt_eq_some_iff.mp hsc
        simp only [decide_eq_true_eq]
        exact ⟨fun ⟨_, _, hle⟩ => hle, fun hle => ⟨h4', hcov, hle⟩⟩
    · have h4f : S.sets.all (fun A => decide (A.length ≤ 4)) = false :=
        Bool.eq_false_iff.mpr h4
      have hnot4 : ¬ (∀ A ∈ S.sets, A.length ≤ 4) := fun hall =>
        h4 (List.all_eq_true.mpr fun A hA => decide_eq_true (hall A hA))
      simp [h4f, hnot4]
  · -- Real time bound: `(scFuel (scRoot p) + 1) * (L + 1)^e ≤ 9 * 1.29^(0.6|U|+0.9|C|) * (L+1)^e`
    have hfuel_le := scFuel_le (scRoot p)
    have hsc_le : scBase ^ scMeasure (scRoot p) ≤
        (129 / 100 : ℝ) ^ ((3 / 5 : ℝ) * p.1.ground.length + (9 / 10 : ℝ) * p.1.sets.length) := by
      unfold scRoot
      split_ifs with h4
      · have hnb := normalizeSC_bounds p.1
        calc scBase ^ scMeasure (normalizeSC p.1)
            ≤ (129 / 100 : ℝ) ^ ((3 / 5 : ℝ) * (normalizeSC p.1).ground.length +
                (9 / 10 : ℝ) * (normalizeSC p.1).sets.length) :=
              scBase_pow_scMeasure_le (normalizeSC p.1)
          _ ≤ (129 / 100 : ℝ) ^ ((3 / 5 : ℝ) * p.1.ground.length +
                (9 / 10 : ℝ) * p.1.sets.length) := by
              apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
              have hg : ((normalizeSC p.1).ground.length : ℝ) ≤ p.1.ground.length := by
                exact_mod_cast hnb.1
              have hs : ((normalizeSC p.1).sets.length : ℝ) = p.1.sets.length := by
                exact_mod_cast hnb.2.1
              linarith
      · have hexp : (0 : ℝ) ≤ (3 / 5 : ℝ) * p.1.ground.length + (9 / 10 : ℝ) * p.1.sets.length :=
          by positivity
        simp only [scMeasure_empty, pow_zero]
        exact Real.one_le_rpow (by norm_num) hexp
    have h1 : (1 : ℝ) ≤ scBase ^ scMeasure (scRoot p) := one_le_pow₀ scBase_gt_one.le
    have hK : ((scFuel (scRoot p) + 1 : ℕ) : ℝ) ≤
        9 * (129 / 100 : ℝ) ^ ((3 / 5 : ℝ) * p.1.ground.length +
          (9 / 10 : ℝ) * p.1.sets.length) := by
      push_cast; linarith
    have hpoly_nn : (0 : ℝ) ≤ (((encSetCover p).length + 1 : ℕ) : ℝ) ^ e := by positivity
    have hmul := mul_le_mul_of_nonneg_right hK hpoly_nn
    push_cast at hmul ⊢
    linarith [show (0 : ℝ) ≤ 9 by norm_num]

end Papers.arxiv_1503_02920
