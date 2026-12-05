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

public import Papers.arxiv_1503_02920.PolyTimeMaxSATBranchLow
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.OptionMatch
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary

/-!
# Polynomial-Time Certificates for MaxSAT Branching Rules (B-Rules 7–14 and `branchStep`)

This module certifies that Section 4 branching rules `bRule7Step` through `bRule14Step` (including
the Definition 1 testers `allOthersTwoTwoBool`, `allOthersSingletonBool`, `isEvenedBool`,
`isSkewedBool`, and the B-Rule 13 subroutines) together with the unified branching dispatcher
`branchStep` are computable in polynomial time on multi-tape Turing machines.

## Main results

* `Papers.arxiv_1503_02920.computableInPolyTime_bRule7Step` through
  `Papers.arxiv_1503_02920.computableInPolyTime_bRule14Step`: high B-Rule certificates.
* `Papers.arxiv_1503_02920.computableInPolyTime_branchStep`: polynomial-time certificate for the
  unified MaxSAT branching dispatcher `branchStep`.
-/

public section

namespace Papers.arxiv_1503_02920

open Cslib.Logic.PL Cslib.Complexity
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-! ### B-Rules 7–8 -/

/-- `bRule7Step` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_bRule7Step :
    ComputableInPolyTime (fun p : CNF ℕ × ℕ => bRule7Step p.1 p.2)
      (encPair encCNF encNat) (encOption (encList (encPair encCNF encNat))) := by
  let eIn := encPair encCNF encNat
  let eL := encPair encNat encBool
  have hf : ComputableInPolyTime
      (fun p : CNF ℕ × ℕ => findLit p.1 (fun z =>
        decide (litOcc p.1 z = 2 ∧ litOcc p.1 z.negate = 2 ∧ [z.negate] ∈ p.1)))
      eIn (encOption eL) :=
    computableInPolyTime_findLitWithInput (fst encCNF encNat) (by fun_prop)
  have hbodyZ := optionElimWithInput
    (body := fun (q : (CNF ℕ × ℕ) × Literal ℕ) (r : Clause ℕ × (Clause ℕ × CNF ℕ)) =>
      let C := (r.1.filter (· ≠ q.2) ++ r.2.1.filter (· ≠ q.2)).eraseDups
      let lits := q.2 :: C.map Std.Sat.Literal.negate
      some [(assignLits q.1.1 lits, q.1.2 - satByLits q.1.1 lits),
            (assignLit q.1.1 q.2.negate, q.1.2 - 2)])
    (computableInPolyTime_extractTwoWithLit.comp
      (((fst encCNF encNat).comp (fst eIn eL)).prod (snd eIn eL)))
    (const none) (by dsimp only; fun_prop)
  have h := optionElimWithInput
    (body := fun (p : CNF ℕ × ℕ) (z : Literal ℕ) =>
      (extractTwoWithLit p.1 z).elim none fun r =>
        let C := (r.1.filter (· ≠ z) ++ r.2.1.filter (· ≠ z)).eraseDups
        let lits := z :: C.map Std.Sat.Literal.negate
        some [(assignLits p.1 lits, p.2 - satByLits p.1 lits),
              (assignLit p.1 z.negate, p.2 - 2)])
    hf (const none) hbodyZ
  refine h.of_enc_eq fun p => congrArg _ ?_
  change (match findLit p.1 (fun z =>
      decide (litOcc p.1 z = 2 ∧ litOcc p.1 z.negate = 2 ∧ [z.negate] ∈ p.1)) with
    | none => none
    | some z =>
      match extractClause (fun c => decide (z ∈ c)) p.1 with
      | some (c₁, rest1) =>
        match extractClause (fun c => decide (z ∈ c)) rest1 with
        | some (c₂, _) =>
          let C := ((c₁.filter (· ≠ z)) ++ (c₂.filter (· ≠ z))).eraseDups
          let lits := z :: C.map Std.Sat.Literal.negate
          some [(assignLits p.1 lits, p.2 - satByLits p.1 lits), (assignLit p.1 z.negate, p.2 - 2)]
        | none => none
      | none => none) = _
  cases findLit p.1 (fun z =>
      decide (litOcc p.1 z = 2 ∧ litOcc p.1 z.negate = 2 ∧ [z.negate] ∈ p.1)) with
  | none => rfl
  | some z =>
    dsimp only [Option.elim]
    exact extractTwoWithLit_elim_eq p.1 z none _

/-- `bRule8Step` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_bRule8Step :
    ComputableInPolyTime (fun p : CNF ℕ × ℕ => bRule8Step p.1 p.2)
      (encPair encCNF encNat) (encOption (encList (encPair encCNF encNat))) := by
  let eIn := encPair encCNF encNat
  let eL := encPair encNat encBool
  let eC := encClause encNat
  let eT2 := encPair eC (encPair eC encCNF)
  have htest2 : ComputableInPolyTime
      (fun q : (CNF ℕ × ℕ) × Literal ℕ =>
        (extractTwoWithLit q.1.1 q.2).elim false fun r =>
          (r.1.any (fun y₁ => decide (litOcc q.1.1 y₁.negate = 1)) &&
            r.2.1.any (fun y₂ =>
              decide (y₂ ≠ q.2 ∧ litOcc q.1.1 y₂ = 2 ∧ litOcc q.1.1 y₂.negate = 2))) ||
          (r.2.1.any (fun y₁ => decide (litOcc q.1.1 y₁.negate = 1)) &&
            r.1.any (fun y₂ =>
              decide (y₂ ≠ q.2 ∧ litOcc q.1.1 y₂ = 2 ∧ litOcc q.1.1 y₂.negate = 2))))
      (encPair eIn eL) encBool :=
    optionElimWithInput
      (body := fun (q : (CNF ℕ × ℕ) × Literal ℕ) (r : Clause ℕ × (Clause ℕ × CNF ℕ)) =>
        (r.1.any (fun y₁ => decide (litOcc q.1.1 y₁.negate = 1)) &&
          r.2.1.any (fun y₂ =>
            decide (y₂ ≠ q.2 ∧ litOcc q.1.1 y₂ = 2 ∧ litOcc q.1.1 y₂.negate = 2))) ||
        (r.2.1.any (fun y₁ => decide (litOcc q.1.1 y₁.negate = 1)) &&
          r.1.any (fun y₂ =>
            decide (y₂ ≠ q.2 ∧ litOcc q.1.1 y₂ = 2 ∧ litOcc q.1.1 y₂.negate = 2))))
      (computableInPolyTime_extractTwoWithLit.comp
        (((fst encCNF encNat).comp (fst eIn eL)).prod (snd eIn eL)))
      (const false) (by fun_prop)
  have hpred := bool_and'
    (by fun_prop : ComputableInPolyTime
      (fun q : (CNF ℕ × ℕ) × Literal ℕ =>
        decide (litOcc q.1.1 q.2 = 2 ∧ litOcc q.1.1 q.2.negate = 2))
      (encPair eIn eL) encBool)
    htest2
  have hf := computableInPolyTime_findLitWithInput
    (p := fun (p : CNF ℕ × ℕ) (z : Literal ℕ) =>
      decide (litOcc p.1 z = 2 ∧ litOcc p.1 z.negate = 2) &&
      (extractTwoWithLit p.1 z).elim false fun r =>
        (r.1.any (fun y₁ => decide (litOcc p.1 y₁.negate = 1)) &&
          r.2.1.any (fun y₂ =>
            decide (y₂ ≠ z ∧ litOcc p.1 y₂ = 2 ∧ litOcc p.1 y₂.negate = 2))) ||
        (r.2.1.any (fun y₁ => decide (litOcc p.1 y₁.negate = 1)) &&
          r.1.any (fun y₂ =>
            decide (y₂ ≠ z ∧ litOcc p.1 y₂ = 2 ∧ litOcc p.1 y₂.negate = 2))))
    (fst encCNF encNat) hpred
  have hpick : ComputableInPolyTime
      (fun q : ((CNF ℕ × ℕ) × Literal ℕ) × (Clause ℕ × (Clause ℕ × CNF ℕ)) =>
        if q.2.1.any (fun y₁ => decide (litOcc q.1.1.1 y₁.negate = 1)) &&
           q.2.2.1.any (fun y₂ =>
             decide (y₂ ≠ q.1.2 ∧ litOcc q.1.1.1 y₂ = 2 ∧ litOcc q.1.1.1 y₂.negate = 2)) then
          q.2.2.1.find? (fun y₂ =>
            decide (y₂ ≠ q.1.2 ∧ litOcc q.1.1.1 y₂ = 2 ∧ litOcc q.1.1.1 y₂.negate = 2))
        else
          q.2.1.find? (fun y₂ =>
            decide (y₂ ≠ q.1.2 ∧ litOcc q.1.1.1 y₂ = 2 ∧ litOcc q.1.1.1 y₂.negate = 2)))
      (encPair (encPair eIn eL) eT2) (encOption eL) :=
    ComputableInPolyTime.ite (encC := encBool) (by fun_prop)
      (findWithInput ((fst eC encCNF).comp ((snd eC (encPair eC encCNF)).comp (snd _ _)))
        (by fun_prop))
      (findWithInput ((fst eC (encPair eC encCNF)).comp (snd _ _)) (by fun_prop))
  have hbodyY := optionElimWithInput
    (body := fun (q : ((CNF ℕ × ℕ) × Literal ℕ) × (Clause ℕ × (Clause ℕ × CNF ℕ)))
        (y₂ : Literal ℕ) =>
      some [reduceOnce (assignLit q.1.1.1 y₂) (q.1.1.2 - 2),
            (assignLit q.1.1.1 y₂.negate, q.1.1.2 - 2)])
    hpick (const none) (by fun_prop)
  have hbodyZ := optionElimWithInput
    (body := fun (q : (CNF ℕ × ℕ) × Literal ℕ) (r : Clause ℕ × (Clause ℕ × CNF ℕ)) =>
      (if r.1.any (fun y₁ => decide (litOcc q.1.1 y₁.negate = 1)) &&
          r.2.1.any (fun y₂ =>
            decide (y₂ ≠ q.2 ∧ litOcc q.1.1 y₂ = 2 ∧ litOcc q.1.1 y₂.negate = 2)) then
        r.2.1.find? (fun y₂ =>
          decide (y₂ ≠ q.2 ∧ litOcc q.1.1 y₂ = 2 ∧ litOcc q.1.1 y₂.negate = 2))
      else
        r.1.find? (fun y₂ =>
          decide (y₂ ≠ q.2 ∧ litOcc q.1.1 y₂ = 2 ∧ litOcc q.1.1 y₂.negate = 2))).elim none fun y₂ =>
        some [reduceOnce (assignLit q.1.1 y₂) (q.1.2 - 2),
              (assignLit q.1.1 y₂.negate, q.1.2 - 2)])
    (computableInPolyTime_extractTwoWithLit.comp
      (((fst encCNF encNat).comp (fst eIn eL)).prod (snd eIn eL)))
    (const none) hbodyY
  have h := optionElimWithInput
    (body := fun (p : CNF ℕ × ℕ) (z : Literal ℕ) =>
      (extractTwoWithLit p.1 z).elim none fun r =>
        (if r.1.any (fun y₁ => decide (litOcc p.1 y₁.negate = 1)) &&
            r.2.1.any (fun y₂ =>
              decide (y₂ ≠ z ∧ litOcc p.1 y₂ = 2 ∧ litOcc p.1 y₂.negate = 2)) then
          r.2.1.find? (fun y₂ =>
            decide (y₂ ≠ z ∧ litOcc p.1 y₂ = 2 ∧ litOcc p.1 y₂.negate = 2))
        else
          r.1.find? (fun y₂ =>
            decide (y₂ ≠ z ∧ litOcc p.1 y₂ = 2 ∧ litOcc p.1 y₂.negate = 2))).elim none fun y₂ =>
          some [reduceOnce (assignLit p.1 y₂) (p.2 - 2),
                (assignLit p.1 y₂.negate, p.2 - 2)])
    hf (const none) hbodyZ
  refine h.of_enc_eq fun p => congrArg _ ?_
  change (match findLit p.1 (fun z =>
      decide (litOcc p.1 z = 2 ∧ litOcc p.1 z.negate = 2) &&
      match extractClause (fun c => decide (z ∈ c)) p.1 with
      | some (c₁, rest1) =>
        match extractClause (fun c => decide (z ∈ c)) rest1 with
        | some (c₂, _) =>
          (c₁.any (fun y₁ => decide (litOcc p.1 y₁.negate = 1)) &&
            c₂.any (fun y₂ => decide (y₂ ≠ z ∧ litOcc p.1 y₂ = 2 ∧ litOcc p.1 y₂.negate = 2))) ||
          (c₂.any (fun y₁ => decide (litOcc p.1 y₁.negate = 1)) &&
            c₁.any (fun y₂ => decide (y₂ ≠ z ∧ litOcc p.1 y₂ = 2 ∧ litOcc p.1 y₂.negate = 2)))
        | none => false
      | none => false) with
    | none => none
    | some z =>
      match extractClause (fun c => decide (z ∈ c)) p.1 with
      | some (c₁, rest1) =>
        match extractClause (fun c => decide (z ∈ c)) rest1 with
        | some (c₂, _) =>
          let pick :=
            if c₁.any (fun y₁ => decide (litOcc p.1 y₁.negate = 1)) &&
               c₂.any (fun y₂ =>
                 decide (y₂ ≠ z ∧ litOcc p.1 y₂ = 2 ∧ litOcc p.1 y₂.negate = 2)) then
              c₂.find? (fun y₂ => decide (y₂ ≠ z ∧ litOcc p.1 y₂ = 2 ∧ litOcc p.1 y₂.negate = 2))
            else
              c₁.find? (fun y₂ => decide (y₂ ≠ z ∧ litOcc p.1 y₂ = 2 ∧ litOcc p.1 y₂.negate = 2))
          match pick with
          | some y₂ =>
            some [reduceOnce (assignLit p.1 y₂) (p.2 - 2), (assignLit p.1 y₂.negate, p.2 - 2)]
          | none => none
        | none => none
      | none => none) = _
  have hfind :
      findLit p.1 (fun z =>
        decide (litOcc p.1 z = 2 ∧ litOcc p.1 z.negate = 2) &&
        match extractClause (fun c => decide (z ∈ c)) p.1 with
        | some (c₁, rest1) =>
          match extractClause (fun c => decide (z ∈ c)) rest1 with
          | some (c₂, _) =>
            (c₁.any (fun y₁ => decide (litOcc p.1 y₁.negate = 1)) &&
              c₂.any (fun y₂ =>
                decide (y₂ ≠ z ∧ litOcc p.1 y₂ = 2 ∧ litOcc p.1 y₂.negate = 2))) ||
            (c₂.any (fun y₁ => decide (litOcc p.1 y₁.negate = 1)) &&
              c₁.any (fun y₂ =>
                decide (y₂ ≠ z ∧ litOcc p.1 y₂ = 2 ∧ litOcc p.1 y₂.negate = 2)))
          | none => false
        | none => false) =
      findLit p.1 (fun z =>
        decide (litOcc p.1 z = 2 ∧ litOcc p.1 z.negate = 2) &&
        (extractTwoWithLit p.1 z).elim false fun r =>
          (r.1.any (fun y₁ => decide (litOcc p.1 y₁.negate = 1)) &&
            r.2.1.any (fun y₂ =>
              decide (y₂ ≠ z ∧ litOcc p.1 y₂ = 2 ∧ litOcc p.1 y₂.negate = 2))) ||
          (r.2.1.any (fun y₁ => decide (litOcc p.1 y₁.negate = 1)) &&
            r.1.any (fun y₂ =>
              decide (y₂ ≠ z ∧ litOcc p.1 y₂ = 2 ∧ litOcc p.1 y₂.negate = 2)))) :=
    congrArg (findLit p.1) (funext fun z =>
      congrArg (decide (litOcc p.1 z = 2 ∧ litOcc p.1 z.negate = 2) && ·)
        (extractTwoWithLit_elim_eq p.1 z false _))
  erw [hfind]
  cases findLit p.1 (fun z =>
      decide (litOcc p.1 z = 2 ∧ litOcc p.1 z.negate = 2) &&
      (extractTwoWithLit p.1 z).elim false fun r =>
        (r.1.any (fun y₁ => decide (litOcc p.1 y₁.negate = 1)) &&
          r.2.1.any (fun y₂ =>
            decide (y₂ ≠ z ∧ litOcc p.1 y₂ = 2 ∧ litOcc p.1 y₂.negate = 2))) ||
        (r.2.1.any (fun y₁ => decide (litOcc p.1 y₁.negate = 1)) &&
          r.1.any (fun y₂ =>
            decide (y₂ ≠ z ∧ litOcc p.1 y₂ = 2 ∧ litOcc p.1 y₂.negate = 2)))) with
  | none => rfl
  | some z =>
    dsimp only [Option.elim]
    refine (extractTwoWithLit_elim_eq p.1 z none _).trans ?_
    cases extractTwoWithLit p.1 z with
    | none => rfl
    | some r =>
      dsimp only [Option.elim]
      split_ifs
      · cases r.2.1.find? (fun y₂ =>
          decide (y₂ ≠ z ∧ litOcc p.1 y₂ = 2 ∧ litOcc p.1 y₂.negate = 2)) <;> rfl
      · cases r.1.find? (fun y₂ =>
          decide (y₂ ≠ z ∧ litOcc p.1 y₂ = 2 ∧ litOcc p.1 y₂.negate = 2)) <;> rfl

/-! ### Definition 1 testers and B-Rules 9–14 -/

/-- `allOthersTwoTwoBool` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_allOthersTwoTwoBool :
    ComputableInPolyTime (fun p : CNF ℕ × Literal ℕ => allOthersTwoTwoBool p.1 p.2)
      (encPair encCNF (encPair encNat encBool)) encBool := by
  change ComputableInPolyTime (fun p : CNF ℕ × Literal ℕ =>
    p.1.all fun c => !decide (p.2 ∈ c) ||
      c.all fun w => decide (w = p.2 ∨ (litOcc p.1 w = 2 ∧ litOcc p.1 w.negate = 2)))
    (encPair encCNF (encPair encNat encBool)) encBool
  fun_prop

/-- Compositional `fun_prop` rule for `allOthersTwoTwoBool`. -/
@[fun_prop]
theorem computableInPolyTime_allOthersTwoTwoBool' {α : Type} {encA : α ↪ List Bool}
    {F : α → CNF ℕ} {z : α → Literal ℕ}
    (hF : ComputableInPolyTime F encA encCNF)
    (hz : ComputableInPolyTime z encA (encPair encNat encBool)) :
    ComputableInPolyTime (fun x => allOthersTwoTwoBool (F x) (z x)) encA encBool :=
  computableInPolyTime_allOthersTwoTwoBool.comp (hF.prod hz)

/-- `allOthersSingletonBool` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_allOthersSingletonBool :
    ComputableInPolyTime (fun p : CNF ℕ × Literal ℕ => allOthersSingletonBool p.1 p.2)
      (encPair encCNF (encPair encNat encBool)) encBool := by
  change ComputableInPolyTime (fun p : CNF ℕ × Literal ℕ =>
    p.1.all fun c => !decide (p.2 ∈ c) ||
      c.all fun w =>
        decide (w = p.2 ∨ (0 < litOcc p.1 w ∧ litOcc p.1 w.negate = 1 ∧ [w.negate] ∈ p.1)))
    (encPair encCNF (encPair encNat encBool)) encBool
  fun_prop

/-- Compositional `fun_prop` rule for `allOthersSingletonBool`. -/
@[fun_prop]
theorem computableInPolyTime_allOthersSingletonBool' {α : Type} {encA : α ↪ List Bool}
    {F : α → CNF ℕ} {z : α → Literal ℕ}
    (hF : ComputableInPolyTime F encA encCNF)
    (hz : ComputableInPolyTime z encA (encPair encNat encBool)) :
    ComputableInPolyTime (fun x => allOthersSingletonBool (F x) (z x)) encA encBool :=
  computableInPolyTime_allOthersSingletonBool.comp (hF.prod hz)

/-- `isEvenedBool` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_isEvenedBool :
    ComputableInPolyTime (fun p : CNF ℕ × Literal ℕ => isEvenedBool p.1 p.2)
      (encPair encCNF (encPair encNat encBool)) encBool := by
  change ComputableInPolyTime (fun p : CNF ℕ × Literal ℕ =>
    decide (litOcc p.1 p.2 = 2 ∧ litOcc p.1 p.2.negate = 2) &&
      allOthersTwoTwoBool p.1 p.2 && allOthersTwoTwoBool p.1 p.2.negate)
    (encPair encCNF (encPair encNat encBool)) encBool
  fun_prop

/-- Compositional `fun_prop` rule for `isEvenedBool`. -/
@[fun_prop]
theorem computableInPolyTime_isEvenedBool' {α : Type} {encA : α ↪ List Bool}
    {F : α → CNF ℕ} {z : α → Literal ℕ}
    (hF : ComputableInPolyTime F encA encCNF)
    (hz : ComputableInPolyTime z encA (encPair encNat encBool)) :
    ComputableInPolyTime (fun x => isEvenedBool (F x) (z x)) encA encBool :=
  computableInPolyTime_isEvenedBool.comp (hF.prod hz)

/-- `isSkewedBool` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_isSkewedBool :
    ComputableInPolyTime (fun p : CNF ℕ × Literal ℕ => isSkewedBool p.1 p.2)
      (encPair encCNF (encPair encNat encBool)) encBool := by
  change ComputableInPolyTime (fun p : CNF ℕ × Literal ℕ =>
    decide (litOcc p.1 p.2 = 2 ∧ litOcc p.1 p.2.negate = 2) &&
      ((allOthersSingletonBool p.1 p.2 && allOthersTwoTwoBool p.1 p.2.negate) ||
       (allOthersSingletonBool p.1 p.2.negate && allOthersTwoTwoBool p.1 p.2)))
    (encPair encCNF (encPair encNat encBool)) encBool
  fun_prop

/-- Compositional `fun_prop` rule for `isSkewedBool`. -/
@[fun_prop]
theorem computableInPolyTime_isSkewedBool' {α : Type} {encA : α ↪ List Bool}
    {F : α → CNF ℕ} {z : α → Literal ℕ}
    (hF : ComputableInPolyTime F encA encCNF)
    (hz : ComputableInPolyTime z encA (encPair encNat encBool)) :
    ComputableInPolyTime (fun x => isSkewedBool (F x) (z x)) encA encBool :=
  computableInPolyTime_isSkewedBool.comp (hF.prod hz)

/-- `bRule9Step` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_bRule9Step :
    ComputableInPolyTime (fun p : CNF ℕ × ℕ => bRule9Step p.1 p.2)
      (encPair encCNF encNat) (encOption (encList (encPair encCNF encNat))) := by
  let eIn := encPair encCNF encNat
  let eL := encPair encNat encBool
  let eC := encClause encNat
  have hf : ComputableInPolyTime
      (fun p : CNF ℕ × ℕ => findLit p.1 (fun z =>
        isEvenedBool p.1 z && p.1.any (fun c => decide (c.length = 2 ∧ z ∈ c))))
      eIn (encOption eL) :=
    computableInPolyTime_findLitWithInput (fst encCNF encNat) (by fun_prop)
  have hfn : ComputableInPolyTime
      (fun q : (CNF ℕ × ℕ) × Literal ℕ => q.1.1.find? (fun c => decide (q.2.negate ∈ c)))
      (encPair eIn eL) (encOption eC) :=
    findWithInput (encA := eC) ((fst encCNF encNat).comp (fst eIn eL)) (by fun_prop)
  have hinner := optionElimWithInput
    (body := fun (q : (CNF ℕ × ℕ) × Literal ℕ) (cNeg : Clause ℕ) =>
      let y := (cNeg.filter (· ≠ q.2.negate)).headD q.2
      some [reduceOnce (assignLit q.1.1 y) (q.1.2 - 2), (assignLit q.1.1 y.negate, q.1.2 - 2)])
    hfn (const none) (by dsimp only; fun_prop)
  have h := optionElimWithInput
    (body := fun (p : CNF ℕ × ℕ) (z : Literal ℕ) =>
      (p.1.find? (fun c => decide (z.negate ∈ c))).elim none fun cNeg =>
        let y := (cNeg.filter (· ≠ z.negate)).headD z
        some [reduceOnce (assignLit p.1 y) (p.2 - 2), (assignLit p.1 y.negate, p.2 - 2)])
    hf (const none) hinner
  refine h.of_enc_eq fun p => congrArg _ ?_
  change (match findLit p.1 (fun z => isEvenedBool p.1 z &&
      p.1.any (fun c => decide (c.length = 2 ∧ z ∈ c))) with
    | none => none
    | some z =>
      match p.1.find? (fun c => decide (z.negate ∈ c)) with
      | none => none
      | some cNeg =>
        let y := (cNeg.filter (· ≠ z.negate)).headD z
        some [reduceOnce (assignLit p.1 y) (p.2 - 2), (assignLit p.1 y.negate, p.2 - 2)]) = _
  cases findLit p.1 (fun z =>
      isEvenedBool p.1 z && p.1.any (fun c => decide (c.length = 2 ∧ z ∈ c))) with
  | none => rfl
  | some z =>
    dsimp only [Option.elim]
    cases p.1.find? (fun c => decide (z.negate ∈ c)) <;> rfl

/-- `bRule10Step` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_bRule10Step :
    ComputableInPolyTime (fun p : CNF ℕ × ℕ => bRule10Step p.1 p.2)
      (encPair encCNF encNat) (encOption (encList (encPair encCNF encNat))) := by
  let eIn := encPair encCNF encNat
  let eL := encPair encNat encBool
  let eC := encClause encNat
  have hfc : ComputableInPolyTime
      (fun p : CNF ℕ × ℕ => p.1.find? (fun c => decide (c.length = 2)))
      eIn (encOption eC) :=
    findWithInput (encA := eC) (fst encCNF encNat) (by fun_prop)
  have hz : ComputableInPolyTime (fun q : (CNF ℕ × ℕ) × Clause ℕ => q.2.getD 0 (0, false))
      (encPair eIn eC) eL :=
    listGetDWithInput (snd eIn eC) (const 0) (0, false)
  have hy : ComputableInPolyTime (fun q : (CNF ℕ × ℕ) × Clause ℕ => q.2.getD 1 (0, false))
      (encPair eIn eC) eL :=
    listGetDWithInput (snd eIn eC) (const 1) (0, false)
  have he2 : ComputableInPolyTime
      (fun q : (CNF ℕ × ℕ) × Clause ℕ => extractTwoWithLit q.1.1 (q.2.getD 0 (0, false)).negate)
      (encPair eIn eC) (encOption (encPair eC (encPair eC encCNF))) :=
    computableInPolyTime_extractTwoWithLit.comp
      (((fst encCNF encNat).comp (fst eIn eC)).prod
        ((Literal.computableInPolyTime_negate encNat).comp hz))
  have hbody2 := optionElimWithInput
    (body := fun (q : (CNF ℕ × ℕ) × Clause ℕ) (r : Clause ℕ × (Clause ℕ × CNF ℕ)) =>
      let z := q.2.getD 0 (0, false)
      let y := q.2.getD 1 (0, false)
      let C := (r.1.filter (· ≠ z.negate) ++ r.2.1.filter (· ≠ z.negate)).eraseDups
      let lits3 := y.negate :: z.negate :: C.map Std.Sat.Literal.negate
      some [(assignLits q.1.1 lits3, q.1.2 - satByLits q.1.1 lits3),
            (assignLits q.1.1 [y.negate, z], q.1.2 - satByLits q.1.1 [y.negate, z]),
            (assignLit q.1.1 y, q.1.2 - 2)])
    he2 (const none) (by
      have hz' : ComputableInPolyTime
          (fun w : ((CNF ℕ × ℕ) × Clause ℕ) × (Clause ℕ × (Clause ℕ × CNF ℕ)) =>
            w.1.2.getD 0 (0, false))
          (encPair (encPair eIn eC) (encPair eC (encPair eC encCNF))) eL :=
        hz.comp (fst _ _)
      have hy' : ComputableInPolyTime
          (fun w : ((CNF ℕ × ℕ) × Clause ℕ) × (Clause ℕ × (Clause ℕ × CNF ℕ)) =>
            w.1.2.getD 1 (0, false))
          (encPair (encPair eIn eC) (encPair eC (encPair eC encCNF))) eL :=
        hy.comp (fst _ _)
      dsimp only
      fun_prop)
  have hbodyC := ComputableInPolyTime.ite_decide
    (by fun_prop : ComputableInPolyTime (fun q : (CNF ℕ × ℕ) × Clause ℕ => decide (q.2.length = 2))
      (encPair eIn eC) encBool)
    hbody2 (const none)
  have h := optionElimWithInput
    (body := fun (p : CNF ℕ × ℕ) (c : Clause ℕ) =>
      if c.length = 2 then
        (extractTwoWithLit p.1 (c.getD 0 (0, false)).negate).elim none fun r =>
          let z := c.getD 0 (0, false)
          let y := c.getD 1 (0, false)
          let C := (r.1.filter (· ≠ z.negate) ++ r.2.1.filter (· ≠ z.negate)).eraseDups
          let lits3 := y.negate :: z.negate :: C.map Std.Sat.Literal.negate
          some [(assignLits p.1 lits3, p.2 - satByLits p.1 lits3),
                (assignLits p.1 [y.negate, z], p.2 - satByLits p.1 [y.negate, z]),
                (assignLit p.1 y, p.2 - 2)]
      else none)
    hfc (const none) hbodyC
  refine h.of_enc_eq fun p => congrArg _ ?_
  change (match p.1.find? (fun c : Clause ℕ => decide (c.length = 2)) with
    | none => none
    | some [z, y] =>
      match extractClause (fun c => decide (z.negate ∈ c)) p.1 with
      | some (d₁, rest1) =>
        match extractClause (fun c => decide (z.negate ∈ c)) rest1 with
        | some (d₂, _) =>
          let C := ((d₁.filter (· ≠ z.negate)) ++ (d₂.filter (· ≠ z.negate))).eraseDups
          let lits3 := y.negate :: z.negate :: C.map Std.Sat.Literal.negate
          some [(assignLits p.1 lits3, p.2 - satByLits p.1 lits3),
                (assignLits p.1 [y.negate, z], p.2 - satByLits p.1 [y.negate, z]),
                (assignLit p.1 y, p.2 - 2)]
        | none => none
      | none => none
    | some _ => none) = _
  cases p.1.find? (fun c => decide (c.length = 2)) with
  | none => rfl
  | some c =>
    dsimp only [Option.elim]
    rcases c with _ | ⟨z, _ | ⟨y, _ | _⟩⟩
    · simp
    · simp
    · simp only [List.length_cons, List.length_nil, Nat.reduceAdd, ↓reduceIte, List.getD_cons_zero,
        List.getD_cons_succ]
      exact extractTwoWithLit_elim_eq p.1 z.negate none _
    · simp

/-- `bRule11Step` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_bRule11Step :
    ComputableInPolyTime (fun p : CNF ℕ × ℕ => bRule11Step p.1 p.2)
      (encPair encCNF encNat) (encOption (encList (encPair encCNF encNat))) := by
  let eIn := encPair encCNF encNat
  let eL := encPair encNat encBool
  have hf : ComputableInPolyTime
      (fun p : CNF ℕ × ℕ => findLit p.1 (fun z =>
        decide (litOcc p.1 z = 2 ∧ litOcc p.1 z.negate = 2) &&
        p.1.any (fun c => decide (z ∈ c) &&
          c.any (fun y => decide (y ≠ z) && isSkewedBool p.1 y))))
      eIn (encOption eL) :=
    computableInPolyTime_findLitWithInput (fst encCNF encNat) (by fun_prop)
  have hbodyZ := optionElimWithInput
    (body := fun (q : (CNF ℕ × ℕ) × Literal ℕ) (r : Clause ℕ × (Clause ℕ × CNF ℕ)) =>
      let ab := if r.1.any (fun y => decide (y ≠ q.2) && isSkewedBool q.1.1 y)
        then (r.1, r.2.1) else (r.2.1, r.1)
      let lits2 := q.2 :: (ab.1.filter (· ≠ q.2)).map Std.Sat.Literal.negate
      let lits3 := q.2 :: (ab.2.filter (· ≠ q.2)).map Std.Sat.Literal.negate
      some [(assignLits q.1.1 lits2, q.1.2 - satByLits q.1.1 lits2),
            (assignLits q.1.1 lits3, q.1.2 - satByLits q.1.1 lits3),
            (assignLit q.1.1 q.2.negate, q.1.2 - 2)])
    (computableInPolyTime_extractTwoWithLit.comp
      (((fst encCNF encNat).comp (fst eIn eL)).prod (snd eIn eL)))
    (const none) (by dsimp only; fun_prop)
  have h := optionElimWithInput
    (body := fun (p : CNF ℕ × ℕ) (z : Literal ℕ) =>
      (extractTwoWithLit p.1 z).elim none fun r =>
        let ab := if r.1.any (fun y => decide (y ≠ z) && isSkewedBool p.1 y)
          then (r.1, r.2.1) else (r.2.1, r.1)
        let lits2 := z :: (ab.1.filter (· ≠ z)).map Std.Sat.Literal.negate
        let lits3 := z :: (ab.2.filter (· ≠ z)).map Std.Sat.Literal.negate
        some [(assignLits p.1 lits2, p.2 - satByLits p.1 lits2),
              (assignLits p.1 lits3, p.2 - satByLits p.1 lits3),
              (assignLit p.1 z.negate, p.2 - 2)])
    hf (const none) hbodyZ
  refine h.of_enc_eq fun p => congrArg _ ?_
  change (match findLit p.1 (fun z => decide (litOcc p.1 z = 2 ∧ litOcc p.1 z.negate = 2) &&
      p.1.any (fun c => decide (z ∈ c) &&
        c.any (fun y => decide (y ≠ z) && isSkewedBool p.1 y))) with
    | none => none
    | some z =>
      match extractClause (fun c => decide (z ∈ c)) p.1 with
      | some (c₁, rest1) =>
        match extractClause (fun c => decide (z ∈ c)) rest1 with
        | some (c₂, _) =>
          let (a, b) :=
            if c₁.any (fun y => decide (y ≠ z) && isSkewedBool p.1 y) then (c₁, c₂) else (c₂, c₁)
          let lits2 := z :: (a.filter (· ≠ z)).map Std.Sat.Literal.negate
          let lits3 := z :: (b.filter (· ≠ z)).map Std.Sat.Literal.negate
          some [(assignLits p.1 lits2, p.2 - satByLits p.1 lits2),
                (assignLits p.1 lits3, p.2 - satByLits p.1 lits3),
                (assignLit p.1 z.negate, p.2 - 2)]
        | none => none
      | none => none) = _
  cases findLit p.1 (fun z =>
      decide (litOcc p.1 z = 2 ∧ litOcc p.1 z.negate = 2) &&
      p.1.any (fun c => decide (z ∈ c) &&
        c.any (fun y => decide (y ≠ z) && isSkewedBool p.1 y))) with
  | none => rfl
  | some z =>
    dsimp only [Option.elim]
    exact extractTwoWithLit_elim_eq p.1 z none _

/-- `bRule12Step` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_bRule12Step :
    ComputableInPolyTime (fun p : CNF ℕ × ℕ => bRule12Step p.1 p.2)
      (encPair encCNF encNat) (encOption (encList (encPair encCNF encNat))) := by
  let eIn := encPair encCNF encNat
  let eL := encPair encNat encBool
  have htest2 : ComputableInPolyTime
      (fun q : (CNF ℕ × ℕ) × Literal ℕ =>
        (extractTwoWithLit q.1.1 q.2).elim false fun r =>
          r.1.any (fun y₁ => decide (y₁ ≠ q.2) &&
            r.2.1.any (fun y₂ => decide (y₂ ≠ q.2) &&
              q.1.1.any (fun c₃ =>
                decide ((y₁ ∈ c₃ ∧ y₂.negate ∈ c₃) ∨ (y₂ ∈ c₃ ∧ y₁.negate ∈ c₃))))))
      (encPair eIn eL) encBool :=
    optionElimWithInput
      (body := fun (q : (CNF ℕ × ℕ) × Literal ℕ) (r : Clause ℕ × (Clause ℕ × CNF ℕ)) =>
        r.1.any (fun y₁ => decide (y₁ ≠ q.2) &&
          r.2.1.any (fun y₂ => decide (y₂ ≠ q.2) &&
            q.1.1.any (fun c₃ =>
              decide ((y₁ ∈ c₃ ∧ y₂.negate ∈ c₃) ∨ (y₂ ∈ c₃ ∧ y₁.negate ∈ c₃))))))
      (computableInPolyTime_extractTwoWithLit.comp
        (((fst encCNF encNat).comp (fst eIn eL)).prod (snd eIn eL)))
      (const false) (by fun_prop)
  have hpred := bool_and'
    (by fun_prop : ComputableInPolyTime
      (fun q : (CNF ℕ × ℕ) × Literal ℕ =>
        decide (litOcc q.1.1 q.2 = 2 ∧ litOcc q.1.1 q.2.negate = 2))
      (encPair eIn eL) encBool)
    htest2
  have hf := computableInPolyTime_findLitWithInput
    (p := fun (p : CNF ℕ × ℕ) (z : Literal ℕ) =>
      decide (litOcc p.1 z = 2 ∧ litOcc p.1 z.negate = 2) &&
      (extractTwoWithLit p.1 z).elim false fun r =>
        r.1.any (fun y₁ => decide (y₁ ≠ z) &&
          r.2.1.any (fun y₂ => decide (y₂ ≠ z) &&
            p.1.any (fun c₃ =>
              decide ((y₁ ∈ c₃ ∧ y₂.negate ∈ c₃) ∨ (y₂ ∈ c₃ ∧ y₁.negate ∈ c₃))))))
    (fst encCNF encNat) hpred
  have h := optionElimWithInput
    (body := fun (p : CNF ℕ × ℕ) (z : Literal ℕ) =>
      some [reduceOnce (assignLit p.1 z) (p.2 - 2), (assignLit p.1 z.negate, p.2 - 2)])
    hf (const none) (by fun_prop)
  refine h.of_enc_eq fun p => congrArg _ ?_
  change (match findLit p.1 (fun z =>
      decide (litOcc p.1 z = 2 ∧ litOcc p.1 z.negate = 2) &&
      match extractClause (fun c => decide (z ∈ c)) p.1 with
      | some (c₁, rest1) =>
        match extractClause (fun c => decide (z ∈ c)) rest1 with
        | some (c₂, _) =>
          c₁.any (fun y₁ => decide (y₁ ≠ z) &&
            c₂.any (fun y₂ => decide (y₂ ≠ z) &&
              p.1.any (fun c₃ =>
                decide ((y₁ ∈ c₃ ∧ y₂.negate ∈ c₃) ∨ (y₂ ∈ c₃ ∧ y₁.negate ∈ c₃)))))
        | none => false
      | none => false) with
    | none => none
    | some z => some [reduceOnce (assignLit p.1 z) (p.2 - 2), (assignLit p.1 z.negate, p.2 - 2)]) =
      _
  have hfind :
      findLit p.1 (fun z =>
        decide (litOcc p.1 z = 2 ∧ litOcc p.1 z.negate = 2) &&
        match extractClause (fun c => decide (z ∈ c)) p.1 with
        | some (c₁, rest1) =>
          match extractClause (fun c => decide (z ∈ c)) rest1 with
          | some (c₂, _) =>
            c₁.any (fun y₁ => decide (y₁ ≠ z) &&
              c₂.any (fun y₂ => decide (y₂ ≠ z) &&
                p.1.any (fun c₃ =>
                  decide ((y₁ ∈ c₃ ∧ y₂.negate ∈ c₃) ∨ (y₂ ∈ c₃ ∧ y₁.negate ∈ c₃)))))
          | none => false
        | none => false) =
      findLit p.1 (fun z =>
        decide (litOcc p.1 z = 2 ∧ litOcc p.1 z.negate = 2) &&
        (extractTwoWithLit p.1 z).elim false fun r =>
          r.1.any (fun y₁ => decide (y₁ ≠ z) &&
            r.2.1.any (fun y₂ => decide (y₂ ≠ z) &&
              p.1.any (fun c₃ =>
                decide ((y₁ ∈ c₃ ∧ y₂.negate ∈ c₃) ∨ (y₂ ∈ c₃ ∧ y₁.negate ∈ c₃)))))) :=
    congrArg (findLit p.1) (funext fun z =>
      congrArg (decide (litOcc p.1 z = 2 ∧ litOcc p.1 z.negate = 2) && ·)
        (extractTwoWithLit_elim_eq p.1 z false _))
  erw [hfind]
  cases findLit p.1 (fun z =>
      decide (litOcc p.1 z = 2 ∧ litOcc p.1 z.negate = 2) &&
      (extractTwoWithLit p.1 z).elim false fun r =>
        r.1.any (fun y₁ => decide (y₁ ≠ z) &&
          r.2.1.any (fun y₂ => decide (y₂ ≠ z) &&
            p.1.any (fun c₃ =>
              decide ((y₁ ∈ c₃ ∧ y₂.negate ∈ c₃) ∨ (y₂ ∈ c₃ ∧ y₁.negate ∈ c₃)))))) <;> rfl

private def bRule13SubBranch (F₁ : CNF ℕ) (k₁ : ℕ) : List (CNF ℕ × ℕ) :=
  if k₁ = 0 then [(F₁, 0)]
  else match reduceR1to6Step F₁ k₁ with
    | some p => [p]
    | none =>
      match bRule2Step F₁ k₁ with
      | some bs => bs
      | none => [(F₁, k₁)]

private theorem computableInPolyTime_bRule13SubBranch :
    ComputableInPolyTime (fun p : CNF ℕ × ℕ => bRule13SubBranch p.1 p.2)
      (encPair encCNF encNat) (encList (encPair encCNF encNat)) := by
  let eIn := encPair encCNF encNat
  let eOut := encList (encPair encCNF encNat)
  have hsingle1 : ComputableInPolyTime (fun p : CNF ℕ × ℕ => [p]) eIn eOut := by fun_prop
  have hsingle2 : ComputableInPolyTime (fun q : (CNF ℕ × ℕ) × (CNF ℕ × ℕ) => [q.2])
      (encPair eIn eIn) eOut := by fun_prop
  have hzero : ComputableInPolyTime (fun p : CNF ℕ × ℕ => [(p.1, 0)]) eIn eOut := by fun_prop
  have hb2 := optionElimWithInput
    (body := fun (_ : CNF ℕ × ℕ) (bs : List (CNF ℕ × ℕ)) => bs)
    computableInPolyTime_bRule2Step hsingle1 (snd eIn eOut)
  have hr16 := optionElimWithInput
    (body := fun (_ : CNF ℕ × ℕ) (q : CNF ℕ × ℕ) => [q])
    computableInPolyTime_reduceR1to6Step hb2 hsingle2
  have h := ComputableInPolyTime.ite_decide
    (decide_eq' (snd encCNF encNat) (const 0)) hzero hr16
  refine h.of_enc_eq fun p => congrArg _ ?_
  unfold bRule13SubBranch
  split_ifs with hk
  · rfl
  · cases reduceR1to6Step p.1 p.2 with
    | some q => rfl
    | none =>
      dsimp only [Option.elim]
      cases bRule2Step p.1 p.2 <;> rfl

/-- `bRule13Half` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_bRule13Half :
    ComputableInPolyTime (fun p : (CNF ℕ × ℕ) × Literal ℕ => bRule13Half p.1.1 p.1.2 p.2)
      (encPair (encPair encCNF encNat) (encPair encNat encBool))
      (encOption (encList (encPair encCNF encNat))) := by
  let eL := encPair encNat encBool
  let eC := encClause encNat
  let eIn := encPair (encPair encCNF encNat) eL
  let eT2 := encPair eC (encPair eC encCNF)
  let eCR := encPair eC encCNF
  have he12 : ComputableInPolyTime
      (fun p : (CNF ℕ × ℕ) × Literal ℕ => extractTwoWithLit p.1.1 p.2) eIn (encOption eT2) :=
    computableInPolyTime_extractTwoWithLit.comp
      (((fst encCNF encNat).comp (fst _ _)).prod (snd _ _))
  have hed : ComputableInPolyTime
      (fun q : ((CNF ℕ × ℕ) × Literal ℕ) × (Clause ℕ × (Clause ℕ × CNF ℕ)) =>
        extractClause (fun c => decide ((q.2.1.filter (· ≠ q.1.2)).headD q.1.2 ∈ c)) q.2.2.2)
      (encPair eIn eT2) (encOption eCR) :=
    computableInPolyTime_extractClauseWithInput
      ((snd eC encCNF).comp ((snd eC eCR).comp (snd eIn eT2))) (by fun_prop)
  have hbodyD : ComputableInPolyTime
      (fun q : (((CNF ℕ × ℕ) × Literal ℕ) × (Clause ℕ × (Clause ℕ × CNF ℕ))) ×
          (Clause ℕ × CNF ℕ) =>
        let z := q.1.1.2
        let y₁ := (q.1.2.1.filter (· ≠ z)).headD z
        let F₁ := assignLits q.1.1.1.1 [z, y₁.negate]
        let k₁ := q.1.1.1.2 - satByLits q.1.1.1.1 [z, y₁.negate]
        let lits2 := z :: y₁ :: (q.2.1.filter (· ≠ y₁)).map Std.Sat.Literal.negate
        some (bRule13SubBranch F₁ k₁ ++
          [(assignLits q.1.1.1.1 lits2, q.1.1.1.2 - satByLits q.1.1.1.1 lits2)]))
      (encPair (encPair eIn eT2) eCR) (encOption (encList (encPair encCNF encNat))) := by
    have harg : ComputableInPolyTime
        (fun q : (((CNF ℕ × ℕ) × Literal ℕ) × (Clause ℕ × (Clause ℕ × CNF ℕ))) ×
            (Clause ℕ × CNF ℕ) =>
          let z := q.1.1.2
          let y₁ := (q.1.2.1.filter (· ≠ z)).headD z
          (assignLits q.1.1.1.1 [z, y₁.negate],
           q.1.1.1.2 - satByLits q.1.1.1.1 [z, y₁.negate]))
        (encPair (encPair eIn eT2) eCR) (encPair encCNF encNat) := by
      dsimp only; fun_prop
    have hsb : ComputableInPolyTime
        (fun q : (((CNF ℕ × ℕ) × Literal ℕ) × (Clause ℕ × (Clause ℕ × CNF ℕ))) ×
            (Clause ℕ × CNF ℕ) =>
          let z := q.1.1.2
          let y₁ := (q.1.2.1.filter (· ≠ z)).headD z
          bRule13SubBranch (assignLits q.1.1.1.1 [z, y₁.negate])
            (q.1.1.1.2 - satByLits q.1.1.1.1 [z, y₁.negate]))
        (encPair (encPair eIn eT2) eCR) (encList (encPair encCNF encNat)) := by
      simpa only [Function.comp_def] using computableInPolyTime_bRule13SubBranch.comp harg
    have htail : ComputableInPolyTime
        (fun q : (((CNF ℕ × ℕ) × Literal ℕ) × (Clause ℕ × (Clause ℕ × CNF ℕ))) ×
            (Clause ℕ × CNF ℕ) =>
          let z := q.1.1.2
          let y₁ := (q.1.2.1.filter (· ≠ z)).headD z
          let lits2 := z :: y₁ :: (q.2.1.filter (· ≠ y₁)).map Std.Sat.Literal.negate
          [(assignLits q.1.1.1.1 lits2, q.1.1.1.2 - satByLits q.1.1.1.1 lits2)])
        (encPair (encPair eIn eT2) eCR) (encList (encPair encCNF encNat)) := by
      dsimp only; fun_prop
    dsimp only
    simpa only [Function.comp_def] using
      (optionSome (encList (encPair encCNF encNat))).comp
        ((listAppend (encPair encCNF encNat)).comp (hsb.prod htail))
  have hinner := optionElimWithInput
    (body := fun (q : ((CNF ℕ × ℕ) × Literal ℕ) × (Clause ℕ × (Clause ℕ × CNF ℕ)))
        (rd : Clause ℕ × CNF ℕ) =>
      let z := q.1.2
      let y₁ := (q.2.1.filter (· ≠ z)).headD z
      let F₁ := assignLits q.1.1.1 [z, y₁.negate]
      let k₁ := q.1.1.2 - satByLits q.1.1.1 [z, y₁.negate]
      let lits2 := z :: y₁ :: (rd.1.filter (· ≠ y₁)).map Std.Sat.Literal.negate
      some (bRule13SubBranch F₁ k₁ ++
        [(assignLits q.1.1.1 lits2, q.1.1.2 - satByLits q.1.1.1 lits2)]))
    hed (const none) hbodyD
  have h := optionElimWithInput
    (body := fun (p : (CNF ℕ × ℕ) × Literal ℕ) (r : Clause ℕ × (Clause ℕ × CNF ℕ)) =>
      (extractClause (fun c => decide ((r.1.filter (· ≠ p.2)).headD p.2 ∈ c)) r.2.2).elim none
        fun rd =>
          let y₁ := (r.1.filter (· ≠ p.2)).headD p.2
          let F₁ := assignLits p.1.1 [p.2, y₁.negate]
          let k₁ := p.1.2 - satByLits p.1.1 [p.2, y₁.negate]
          let lits2 := p.2 :: y₁ :: (rd.1.filter (· ≠ y₁)).map Std.Sat.Literal.negate
          some (bRule13SubBranch F₁ k₁ ++
            [(assignLits p.1.1 lits2, p.1.2 - satByLits p.1.1 lits2)]))
    he12 (const none) hinner
  refine h.of_enc_eq fun p => congrArg _ ?_
  change (match extractClause (fun c => decide (p.2 ∈ c)) p.1.1 with
    | some (c₁, rest1) =>
      match extractClause (fun c => decide (p.2 ∈ c)) rest1 with
      | some (_, rest_z) =>
        let y₁ := (c₁.filter (· ≠ p.2)).headD p.2
        match extractClause (fun c => decide (y₁ ∈ c)) rest_z with
        | some (d, _) =>
          let F₁ := assignLits p.1.1 [p.2, y₁.negate]
          let k₁ := p.1.2 - satByLits p.1.1 [p.2, y₁.negate]
          let lits2 := p.2 :: y₁ :: (d.filter (· ≠ y₁)).map Std.Sat.Literal.negate
          some (bRule13SubBranch F₁ k₁ ++
            [(assignLits p.1.1 lits2, p.1.2 - satByLits p.1.1 lits2)])
        | none => none
      | none => none
    | none => none) = _
  refine (extractTwoWithLit_elim_eq p.1.1 p.2 none _).trans ?_
  cases extractTwoWithLit p.1.1 p.2 with
  | none => rfl
  | some r =>
    dsimp only [Option.elim]
    cases extractClause (fun c => decide ((r.1.filter (· ≠ p.2)).headD p.2 ∈ c)) r.2.2 <;> rfl

/-- `bRule13Step` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_bRule13Step :
    ComputableInPolyTime (fun p : CNF ℕ × ℕ => bRule13Step p.1 p.2)
      (encPair encCNF encNat) (encOption (encList (encPair encCNF encNat))) := by
  let eIn := encPair encCNF encNat
  let eL := encPair encNat encBool
  let eOut := encList (encPair encCNF encNat)
  have hf : ComputableInPolyTime
      (fun p : CNF ℕ × ℕ => findLit p.1 (fun z =>
        decide (litOcc p.1 z = 2 ∧ litOcc p.1 z.negate = 2)))
      eIn (encOption eL) :=
    computableInPolyTime_findLitWithInput (fst encCNF encNat) (by fun_prop)
  have hh2 : ComputableInPolyTime
      (fun q : ((CNF ℕ × ℕ) × Literal ℕ) × List (CNF ℕ × ℕ) =>
        bRule13Half q.1.1.1 q.1.1.2 q.1.2.negate)
      (encPair (encPair eIn eL) eOut) (encOption eOut) :=
    computableInPolyTime_bRule13Half.comp
      (((fst eIn eL).comp (fst _ _)).prod
        ((Literal.computableInPolyTime_negate encNat).comp ((snd eIn eL).comp (fst _ _))))
  have hcomb2 := optionElimWithInput
    (body := fun (q : ((CNF ℕ × ℕ) × Literal ℕ) × List (CNF ℕ × ℕ)) (bs2 : List (CNF ℕ × ℕ)) =>
      some (q.2 ++ bs2))
    hh2 (const none) (by fun_prop)
  have hcomb1 := optionElimWithInput
    (body := fun (q : (CNF ℕ × ℕ) × Literal ℕ) (bs1 : List (CNF ℕ × ℕ)) =>
      (bRule13Half q.1.1 q.1.2 q.2.negate).elim none fun bs2 => some (bs1 ++ bs2))
    computableInPolyTime_bRule13Half (const none) hcomb2
  have h := optionElimWithInput
    (body := fun (p : CNF ℕ × ℕ) (z : Literal ℕ) =>
      (bRule13Half p.1 p.2 z).elim none fun bs1 =>
        (bRule13Half p.1 p.2 z.negate).elim none fun bs2 => some (bs1 ++ bs2))
    hf (const none) hcomb1
  refine h.of_enc_eq fun p => congrArg _ ?_
  change (match findLit p.1 (fun z => decide (litOcc p.1 z = 2 ∧ litOcc p.1 z.negate = 2)) with
    | none => none
    | some z =>
      match bRule13Half p.1 p.2 z, bRule13Half p.1 p.2 z.negate with
      | some bs1, some bs2 => some (bs1 ++ bs2)
      | _, _ => none) = _
  cases findLit p.1 (fun z => decide (litOcc p.1 z = 2 ∧ litOcc p.1 z.negate = 2)) with
  | none => rfl
  | some z =>
    dsimp only [Option.elim]
    cases bRule13Half p.1 p.2 z with
    | none => rfl
    | some bs1 =>
      dsimp only [Option.elim]
      cases bRule13Half p.1 p.2 z.negate <;> rfl

/-- `bRule14Step` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_bRule14Step :
    ComputableInPolyTime (fun p : CNF ℕ × ℕ => bRule14Step p.1 p.2)
      (encPair encCNF encNat) (encOption (encList (encPair encCNF encNat))) := by
  let eIn := encPair encCNF encNat
  let eL := encPair encNat encBool
  let eC := encClause encNat
  have hfc : ComputableInPolyTime
      (fun p : CNF ℕ × ℕ => p.1.find? (fun c => decide (c.length = 3)))
      eIn (encOption eC) :=
    findWithInput (encA := eC) (fst encCNF encNat) (by fun_prop)
  have hz1 : ComputableInPolyTime (fun q : (CNF ℕ × ℕ) × Clause ℕ => q.2.getD 0 (0, false))
      (encPair eIn eC) eL :=
    listGetDWithInput (snd eIn eC) (const 0) (0, false)
  have hz2 : ComputableInPolyTime (fun q : (CNF ℕ × ℕ) × Clause ℕ => q.2.getD 1 (0, false))
      (encPair eIn eC) eL :=
    listGetDWithInput (snd eIn eC) (const 1) (0, false)
  have hz3 : ComputableInPolyTime (fun q : (CNF ℕ × ℕ) × Clause ℕ => q.2.getD 2 (0, false))
      (encPair eIn eC) eL :=
    listGetDWithInput (snd eIn eC) (const 2) (0, false)
  have hbodyC := ComputableInPolyTime.ite_decide
    (by fun_prop : ComputableInPolyTime (fun q : (CNF ℕ × ℕ) × Clause ℕ => decide (q.2.length = 3))
      (encPair eIn eC) encBool)
    (by
      have h : ComputableInPolyTime
          (fun q : (CNF ℕ × ℕ) × Clause ℕ =>
            let z₁ := q.2.getD 0 (0, false)
            let z₂ := q.2.getD 1 (0, false)
            let z₃ := q.2.getD 2 (0, false)
            let lits3 := [z₁.negate, z₂.negate, z₃]
            let lits2 := [z₁.negate, z₂]
            some [(assignLits q.1.1 lits3, q.1.2 - satByLits q.1.1 lits3),
                  (assignLits q.1.1 lits2, q.1.2 - satByLits q.1.1 lits2),
                  (assignLit q.1.1 z₁, q.1.2 - litOcc q.1.1 z₁)])
          (encPair eIn eC) (encOption (encList (encPair encCNF encNat))) := by
        dsimp only
        fun_prop
      exact h)
    (const none)
  have h := optionElimWithInput
    (body := fun (p : CNF ℕ × ℕ) (c : Clause ℕ) =>
      if c.length = 3 then
        let z₁ := c.getD 0 (0, false)
        let z₂ := c.getD 1 (0, false)
        let z₃ := c.getD 2 (0, false)
        let lits3 := [z₁.negate, z₂.negate, z₃]
        let lits2 := [z₁.negate, z₂]
        some [(assignLits p.1 lits3, p.2 - satByLits p.1 lits3),
              (assignLits p.1 lits2, p.2 - satByLits p.1 lits2),
              (assignLit p.1 z₁, p.2 - litOcc p.1 z₁)]
      else none)
    hfc (const none) hbodyC
  refine h.of_enc_eq fun p => congrArg _ ?_
  change (match p.1.find? (fun c : Clause ℕ => decide (c.length = 3)) with
    | some [z₁, z₂, z₃] =>
      let lits3 := [z₁.negate, z₂.negate, z₃]
      let lits2 := [z₁.negate, z₂]
      some [(assignLits p.1 lits3, p.2 - satByLits p.1 lits3),
            (assignLits p.1 lits2, p.2 - satByLits p.1 lits2),
            (assignLit p.1 z₁, p.2 - litOcc p.1 z₁)]
    | _ => none) = _
  cases p.1.find? (fun c => decide (c.length = 3)) with
  | none => rfl
  | some c =>
    dsimp only [Option.elim]
    rcases c with _ | ⟨z₁, _ | ⟨z₂, _ | ⟨z₃, _ | _⟩⟩⟩ <;> simp

/-- The unified Section 4 branching dispatcher `branchStep` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_branchStep :
    ComputableInPolyTime (fun p : CNF ℕ × ℕ => branchStep p.1 p.2)
      (encPair encCNF encNat) (encOption (encList (encPair encCNF encNat))) := by
  change ComputableInPolyTime (fun p : CNF ℕ × ℕ =>
    bRule1Step p.1 p.2 <|> bRule2Step p.1 p.2 <|> bRule3Step p.1 p.2 <|> bRule4Step p.1 p.2 <|>
    bRule5Step p.1 p.2 <|> bRule6Step p.1 p.2 <|> bRule7Step p.1 p.2 <|> bRule8Step p.1 p.2 <|>
    bRule9Step p.1 p.2 <|> bRule10Step p.1 p.2 <|> bRule11Step p.1 p.2 <|> bRule12Step p.1 p.2 <|>
    bRule13Step p.1 p.2 <|> bRule14Step p.1 p.2)
    (encPair encCNF encNat) (encOption (encList (encPair encCNF encNat)))
  fun_prop

end Papers.arxiv_1503_02920
