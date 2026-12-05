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

public import Papers.arxiv_1503_02920.Simplified
public import Papers.arxiv_1503_02920.PolyTimeSetCoverSteps
public import CslibFrontier.Logics.Propositional.CNF.PolyTime
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.OptionMatch
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Foundations.Data.List.EraseDups

/-!
# Polynomial-Time Certificates for MaxSAT Primitives, Reductions, and Simplified Encoding

This module certifies that all MaxSAT CNF primitives (`cleanClause`, `cleanCNF`, `litOcc`,
`unitOcc`, `varDeg`, `CNF.isTautClause`, `resolvent`, `assignLit`, `assignLits`, `satByLits`,
`formulaLits`, `findLit`, `extractClause`, `hasOneNegLit`), all reduction steps (`reduceR1to6Step`,
`reduceStep`, `reduceOnce`, `reduceAll`), and all Section 5.1 simplified-instance transformations
(`flipLitIfSinglePos`, `flipToSimplified`, `nonUnitClauses`, `varClauseSet`, `toSetSystem`,
`isSimplifiedBool`) are computable in polynomial time on multi-tape Turing machines. It also proves
the uniform cubic encoding-length invariant `length_encCNF_le_of_inv` for ancestor-bounded
well-formed CNF formulas.

## Main definitions

* `Papers.arxiv_1503_02920.reduceIterStep`: single-step iterate of `reduceLoop`.
* `Papers.arxiv_1503_02920.isSimplifiedBool`: Boolean decision procedure for `IsSimplified`.

## Main results

* `Papers.arxiv_1503_02920.computableInPolyTime_optionOrElse'`,
  `Papers.arxiv_1503_02920.computableInPolyTime_headDWithInput`,
  `Papers.arxiv_1503_02920.computableInPolyTime_extractClauseWithInput`: reusable polytime rules.
* `Papers.arxiv_1503_02920.length_encCNF_le_of_inv`: uniform cubic CNF encoding-length bound.
* `Papers.arxiv_1503_02920.computableInPolyTime_reduceR1to6Step`,
  `Papers.arxiv_1503_02920.computableInPolyTime_reduceStep`,
  `Papers.arxiv_1503_02920.computableInPolyTime_reduceOnce`,
  `Papers.arxiv_1503_02920.computableInPolyTime_reduceAll`: polytime reduction certificates.
* `Papers.arxiv_1503_02920.computableInPolyTime_flipToSimplified`,
  `Papers.arxiv_1503_02920.computableInPolyTime_toSetSystem`,
  `Papers.arxiv_1503_02920.computableInPolyTime_isSimplifiedBool`: Section 5.1 certificates.
-/

public section

namespace Papers.arxiv_1503_02920

open Cslib.Logic.PL Cslib.Complexity
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-! ### Reusable polynomial-time combinators -/

/-- `Option` alternative `a <|> b` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_optionOrElse' {α β : Type}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {f g : α → Option β}
    (hf : ComputableInPolyTime f encA (encOption encB))
    (hg : ComputableInPolyTime g encA (encOption encB)) :
    ComputableInPolyTime (fun x => f x <|> g x) encA (encOption encB) := by
  have h := optionElimWithInput (body := fun (_ : α) (b : β) => some b) hf hg
    ((optionSome encB).comp (snd encA encB))
  refine h.of_enc_eq fun x => congrArg _ ?_
  cases f x <;> rfl

/-- `List.headD` with a polynomial-time computed fallback is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_headDWithInput {α β : Type} [Inhabited β]
    {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {l : α → List β} {d : α → β}
    (hl : ComputableInPolyTime l encA (encList encB))
    (hd : ComputableInPolyTime d encA encB) :
    ComputableInPolyTime (fun x => (l x).headD (d x)) encA encB := by
  have h : ComputableInPolyTime
      (fun x => if (l x).isEmpty then d x else (l x).headD default) encA encB :=
    ComputableInPolyTime.ite (encC := encBool) (by fun_prop) hd
      ((ComputableInPolyTime.headD (encA := encB) (encL := encList encB) default).comp hl)
  refine h.of_enc_eq fun x => congrArg _ ?_
  cases l x <;> rfl

/-- Extracting the first clause matching `p` equals `find?` paired with `List.erase`. -/
theorem extractClause_eq_find_erase (p : Clause ℕ → Bool) (F : CNF ℕ) :
    extractClause p F =
      match F.find? p with
      | none => none
      | some c => some (c, F.erase c) := by
  induction F with
  | nil => rfl
  | cons a rest ih =>
    rw [extractClause_cons, List.find?_cons]
    cases hp : p a with
    | true =>
      simp only [↓reduceIte, List.erase_cons_head]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, ih]
      cases hf : rest.find? p with
      | none => rfl
      | some c =>
        have hpc : p c = true := List.find?_some hf
        have hne : (a == c) = false := by
          cases heq : (a == c)
          · rfl
          · have h : a = c := beq_iff_eq.mp heq
            rw [h, hpc] at hp
            cases hp
        simp [hne]

/-- Extracting a clause matching a captured predicate is polynomial-time. -/
theorem computableInPolyTime_extractClauseWithInput {α : Type} {encA : α ↪ List Bool}
    {F : α → CNF ℕ} {p : α → Clause ℕ → Bool}
    (hF : ComputableInPolyTime F encA encCNF)
    (hp : ComputableInPolyTime (fun q : α × Clause ℕ => p q.1 q.2)
      (encPair encA (encClause encNat)) encBool) :
    ComputableInPolyTime (fun x => extractClause (p x) (F x))
      encA (encOption (encPair (encClause encNat) encCNF)) := by
  have hfind : ComputableInPolyTime (fun x => (F x).find? (p x))
      encA (encOption (encClause encNat)) :=
    findWithInput (encA := encClause encNat) hF hp
  have hbody : ComputableInPolyTime
      (fun q : α × Clause ℕ => some (q.2, (F q.1).erase q.2))
      (encPair encA (encClause encNat))
      (encOption (encPair (encClause encNat) encCNF)) := by
    simpa only [Function.comp_def] using
      (optionSome (encPair (encClause encNat) encCNF)).comp
        ((snd encA (encClause encNat)).prod
          (computableInPolyTime_listErase' (encA := encClause encNat)
            (hF.comp (fst encA (encClause encNat))) (snd encA (encClause encNat))))
  have h := optionElimWithInput
    (body := fun (x : α) (c : Clause ℕ) => some (c, (F x).erase c))
    hfind (const none) hbody
  refine h.of_enc_eq fun x => congrArg _ ?_
  rw [extractClause_eq_find_erase]
  cases (F x).find? (p x) <;> rfl

/-! ### Core CNF primitive certificates -/

/-- `cleanClause` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_cleanClause :
    ComputableInPolyTime cleanClause (encClause encNat) (encClause encNat) :=
  computableInPolyTime_listEraseDups (encPair encNat encBool)

/-- `cleanCNF` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_cleanCNF :
    ComputableInPolyTime cleanCNF encCNF encCNF := by
  change ComputableInPolyTime
    (fun F : CNF ℕ => (F.map cleanClause).filter (fun c => !c.isEmpty)) encCNF encCNF
  fun_prop

/-- `litOcc` (in binary `encNat`) is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_litOcc :
    ComputableInPolyTime (fun p : CNF ℕ × Literal ℕ => litOcc p.1 p.2)
      (encPair encCNF (encPair encNat encBool)) encNat := by
  have h : ComputableInPolyTime (fun p : CNF ℕ × Literal ℕ => litOcc p.1 p.2)
      (encPair encCNF (encPair encNat encBool)) encUnary := by
    simp only [litOcc_eq_countP]
    fun_prop
  exact unary_to_binary.comp h

/-- Compositional `fun_prop` rule for `litOcc` in binary `encNat`. -/
@[fun_prop]
theorem computableInPolyTime_litOcc' {α : Type} {encA : α ↪ List Bool}
    {F : α → CNF ℕ} {z : α → Literal ℕ}
    (hF : ComputableInPolyTime F encA encCNF)
    (hz : ComputableInPolyTime z encA (encPair encNat encBool)) :
    ComputableInPolyTime (fun x => litOcc (F x) (z x)) encA encNat :=
  computableInPolyTime_litOcc.comp (hF.prod hz)

/-- `unitOcc` (in binary `encNat`) is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_unitOcc :
    ComputableInPolyTime (fun p : CNF ℕ × Literal ℕ => unitOcc p.1 p.2)
      (encPair encCNF (encPair encNat encBool)) encNat := by
  have h : ComputableInPolyTime (fun p : CNF ℕ × Literal ℕ => unitOcc p.1 p.2)
      (encPair encCNF (encPair encNat encBool)) encUnary := by
    simp only [unitOcc_eq_countP]
    fun_prop
  exact unary_to_binary.comp h

/-- Compositional `fun_prop` rule for `unitOcc` in binary `encNat`. -/
@[fun_prop]
theorem computableInPolyTime_unitOcc' {α : Type} {encA : α ↪ List Bool}
    {F : α → CNF ℕ} {z : α → Literal ℕ}
    (hF : ComputableInPolyTime F encA encCNF)
    (hz : ComputableInPolyTime z encA (encPair encNat encBool)) :
    ComputableInPolyTime (fun x => unitOcc (F x) (z x)) encA encNat :=
  computableInPolyTime_unitOcc.comp (hF.prod hz)

/-- `varDeg` (in binary `encNat`) is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_varDeg :
    ComputableInPolyTime (fun p : CNF ℕ × ℕ => varDeg p.1 p.2)
      (encPair encCNF encNat) encNat :=
  binary_add'
    (computableInPolyTime_litOcc' (fst encCNF encNat) ((snd encCNF encNat).prod (const true)))
    (computableInPolyTime_litOcc' (fst encCNF encNat) ((snd encCNF encNat).prod (const false)))

/-- Compositional `fun_prop` rule for `varDeg` in binary `encNat`. -/
@[fun_prop]
theorem computableInPolyTime_varDeg' {α : Type} {encA : α ↪ List Bool}
    {F : α → CNF ℕ} {v : α → ℕ}
    (hF : ComputableInPolyTime F encA encCNF)
    (hv : ComputableInPolyTime v encA encNat) :
    ComputableInPolyTime (fun x => varDeg (F x) (v x)) encA encNat :=
  computableInPolyTime_varDeg.comp (hF.prod hv)

/-- `CNF.isTautClause` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_isTautClause :
    ComputableInPolyTime (CNF.isTautClause (V := ℕ)) (encClause encNat) encBool := by
  unfold CNF.isTautClause
  fun_prop

/-- `resolvent` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_resolvent :
    ComputableInPolyTime (fun p : Clause ℕ × Clause ℕ => resolvent p.1 p.2)
      (encPair (encClause encNat) (encClause encNat)) (encClause encNat) := by
  simp only [resolvent_eq_eraseDups]
  fun_prop

/-- Compositional `fun_prop` rule for `resolvent`. -/
@[fun_prop]
theorem computableInPolyTime_resolvent' {α : Type} {encA : α ↪ List Bool}
    {c₁ c₂ : α → Clause ℕ}
    (hc₁ : ComputableInPolyTime c₁ encA (encClause encNat))
    (hc₂ : ComputableInPolyTime c₂ encA (encClause encNat)) :
    ComputableInPolyTime (fun x => resolvent (c₁ x) (c₂ x)) encA (encClause encNat) :=
  computableInPolyTime_resolvent.comp (hc₁.prod hc₂)

/-- `assignLit` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_assignLit :
    ComputableInPolyTime (fun p : CNF ℕ × Literal ℕ => assignLit p.1 p.2)
      (encPair encCNF (encPair encNat encBool)) encCNF := by
  simp only [assignLit_eq_filter_map]
  fun_prop

/-- Compositional `fun_prop` rule for `assignLit`. -/
@[fun_prop]
theorem computableInPolyTime_assignLit' {α : Type} {encA : α ↪ List Bool}
    {F : α → CNF ℕ} {z : α → Literal ℕ}
    (hF : ComputableInPolyTime F encA encCNF)
    (hz : ComputableInPolyTime z encA (encPair encNat encBool)) :
    ComputableInPolyTime (fun x => assignLit (F x) (z x)) encA encCNF :=
  computableInPolyTime_assignLit.comp (hF.prod hz)

/-- Encoded length of `assignLit F z` never exceeds that of `F`. -/
theorem length_encCNF_assignLit_le (F : CNF ℕ) (z : Literal ℕ) :
    (encCNF (assignLit F z)).length ≤ (encCNF F).length := by
  change (encList (encClause encNat) (assignLit F z)).length ≤
    (encList (encClause encNat) F).length
  rw [assignLit_eq_filter_map]
  exact (length_encList_sublist _ List.filter_sublist).trans
    ((length_encList_map_le _ _ fun _ _ => length_encList_sublist _ List.filter_sublist).trans
      (length_encList_sublist _ List.filter_sublist))

/-- Encoded length of `assignLits F ls` never exceeds that of `F`. -/
theorem length_encCNF_assignLits_le (F : CNF ℕ) (ls : List (Literal ℕ)) :
    (encCNF (assignLits F ls)).length ≤ (encCNF F).length := by
  induction ls generalizing F with
  | nil => exact le_rfl
  | cons z ls ih => exact (ih (assignLit F z)).trans (length_encCNF_assignLit_le F z)

/-- `assignLits` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_assignLits :
    ComputableInPolyTime (fun p : CNF ℕ × List (Literal ℕ) => assignLits p.1 p.2)
      (encPair encCNF (encList (encPair encNat encBool))) encCNF :=
  ComputableInPolyTime.foldl'
    (encA := encPair encNat encBool) (encL := encList (encPair encNat encBool)) (encB := encCNF)
    (snd encCNF _) (fst encCNF _) computableInPolyTime_assignLit
    (B := fun p => (encPair encCNF (encList (encPair encNat encBool)) p).length) .self
    fun p i _ =>
      (length_encCNF_assignLits_le p.1 (p.2.take i)).trans
        (length_le_encPair_left encCNF (encList (encPair encNat encBool)) p)

/-- Compositional `fun_prop` rule for `assignLits`. -/
@[fun_prop]
theorem computableInPolyTime_assignLits' {α : Type} {encA : α ↪ List Bool}
    {F : α → CNF ℕ} {ls : α → List (Literal ℕ)}
    (hF : ComputableInPolyTime F encA encCNF)
    (hls : ComputableInPolyTime ls encA (encList (encPair encNat encBool))) :
    ComputableInPolyTime (fun x => assignLits (F x) (ls x)) encA encCNF :=
  computableInPolyTime_assignLits.comp (hF.prod hls)

/-- `satByLits` (in binary `encNat`) is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_satByLits :
    ComputableInPolyTime (fun p : CNF ℕ × List (Literal ℕ) => satByLits p.1 p.2)
      (encPair encCNF (encList (encPair encNat encBool))) encNat := by
  have h : ComputableInPolyTime (fun p : CNF ℕ × List (Literal ℕ) => satByLits p.1 p.2)
      (encPair encCNF (encList (encPair encNat encBool))) encUnary := by
    simp only [satByLits_eq_countP]
    fun_prop
  exact unary_to_binary.comp h

/-- Compositional `fun_prop` rule for `satByLits` in binary `encNat`. -/
@[fun_prop]
theorem computableInPolyTime_satByLits' {α : Type} {encA : α ↪ List Bool}
    {F : α → CNF ℕ} {ls : α → List (Literal ℕ)}
    (hF : ComputableInPolyTime F encA encCNF)
    (hls : ComputableInPolyTime ls encA (encList (encPair encNat encBool))) :
    ComputableInPolyTime (fun x => satByLits (F x) (ls x)) encA encNat :=
  computableInPolyTime_satByLits.comp (hF.prod hls)

/-- `formulaLits` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_formulaLits :
    ComputableInPolyTime formulaLits encCNF (encList (encPair encNat encBool)) := by
  change ComputableInPolyTime (fun F : CNF ℕ => F.flatten.eraseDups)
    encCNF (encList (encPair encNat encBool))
  fun_prop

/-- Searching `formulaLits` with a captured predicate is polynomial-time. -/
theorem computableInPolyTime_findLitWithInput {α : Type} {encA : α ↪ List Bool}
    {F : α → CNF ℕ} {p : α → Literal ℕ → Bool}
    (hF : ComputableInPolyTime F encA encCNF)
    (hp : ComputableInPolyTime (fun q : α × Literal ℕ => p q.1 q.2)
      (encPair encA (encPair encNat encBool)) encBool) :
    ComputableInPolyTime (fun x => findLit (F x) (p x))
      encA (encOption (encPair encNat encBool)) :=
  findWithInput (computableInPolyTime_formulaLits.comp hF) hp

/-- `hasOneNegLit` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_hasOneNegLit :
    ComputableInPolyTime (fun p : (CNF ℕ × Literal ℕ) × Clause ℕ => hasOneNegLit p.1.1 p.1.2 p.2)
      (encPair (encPair encCNF (encPair encNat encBool)) (encClause encNat)) encBool := by
  simp only [hasOneNegLit_eq_any]
  fun_prop

/-- Compositional `fun_prop` rule for `hasOneNegLit`. -/
@[fun_prop]
theorem computableInPolyTime_hasOneNegLit' {α : Type} {encA : α ↪ List Bool}
    {F : α → CNF ℕ} {z : α → Literal ℕ} {c : α → Clause ℕ}
    (hF : ComputableInPolyTime F encA encCNF)
    (hz : ComputableInPolyTime z encA (encPair encNat encBool))
    (hc : ComputableInPolyTime c encA (encClause encNat)) :
    ComputableInPolyTime (fun x => hasOneNegLit (F x) (z x) (c x)) encA encBool :=
  computableInPolyTime_hasOneNegLit.comp ((hF.prod hz).prod hc)

/-! ### Polynomial-time certificates for R-Rules 1–7 -/

private def r1bApply (F : CNF ℕ) (k : ℕ) (z : Literal ℕ) : Option (CNF ℕ × ℕ) :=
  match extractClause (fun c => decide (c = [z])) F with
  | some (_, rest1) =>
    match extractClause (fun c => decide (c = [z.negate])) rest1 with
    | some (_, rest2) => some (rest2, k - 1)
    | none => none
  | none => none

private theorem computableInPolyTime_r1bApply :
    ComputableInPolyTime (fun p : (CNF ℕ × ℕ) × Literal ℕ => r1bApply p.1.1 p.1.2 p.2)
      (encPair (encPair encCNF encNat) (encPair encNat encBool))
      (encOption (encPair encCNF encNat)) := by
  let eIn := encPair (encPair encCNF encNat) (encPair encNat encBool)
  let eC := encClause encNat
  let eCR := encPair eC encCNF
  have he1 : ComputableInPolyTime
      (fun p : (CNF ℕ × ℕ) × Literal ℕ => extractClause (fun c => decide (c = [p.2])) p.1.1)
      eIn (encOption eCR) :=
    computableInPolyTime_extractClauseWithInput ((fst encCNF encNat).comp (fst _ _)) (by fun_prop)
  have he2 : ComputableInPolyTime
      (fun q : ((CNF ℕ × ℕ) × Literal ℕ) × (Clause ℕ × CNF ℕ) =>
        extractClause (fun c => decide (c = [q.1.2.negate])) q.2.2)
      (encPair eIn eCR) (encOption eCR) :=
    computableInPolyTime_extractClauseWithInput ((snd eC encCNF).comp (snd _ _)) (by fun_prop)
  have hinner := optionElimWithInput
    (body := fun (q : ((CNF ℕ × ℕ) × Literal ℕ) × (Clause ℕ × CNF ℕ)) (r : Clause ℕ × CNF ℕ) =>
      some (r.2, q.1.1.2 - 1))
    he2 (const none) (by fun_prop)
  have h := optionElimWithInput
    (body := fun (p : (CNF ℕ × ℕ) × Literal ℕ) (r1 : Clause ℕ × CNF ℕ) =>
      (extractClause (fun c => decide (c = [p.2.negate])) r1.2).elim none fun r2 =>
        some (r2.2, p.1.2 - 1))
    he1 (const none) hinner
  refine h.of_enc_eq fun p => congrArg _ ?_
  unfold r1bApply
  cases extractClause (fun c => decide (c = [p.2])) p.1.1 with
  | none => rfl
  | some r1 =>
    dsimp only [Option.elim]
    cases extractClause (fun c => decide (c = [p.2.negate])) r1.2 <;> rfl

private def r3Apply (F : CNF ℕ) (k : ℕ) (z : Literal ℕ) : Option (CNF ℕ × ℕ) :=
  match extractClause (fun c => decide (z ∈ c)) F with
  | some (c₁, rest1) =>
    match extractClause (fun c => decide (z.negate ∈ c)) rest1 with
    | some (c₂, rest2) =>
      let r := resolvent (c₁.filter (· ≠ z)) (c₂.filter (· ≠ z.negate))
      some (cleanCNF (r :: rest2), k - 1)
    | none => none
  | none => none

private theorem computableInPolyTime_extractLitFromPair :
    ComputableInPolyTime
      (fun p : (CNF ℕ × ℕ) × Literal ℕ => extractClause (fun c => decide (p.2 ∈ c)) p.1.1)
      (encPair (encPair encCNF encNat) (encPair encNat encBool))
      (encOption (encPair (encClause encNat) encCNF)) :=
  computableInPolyTime_extractClauseWithInput ((fst encCNF encNat).comp (fst _ _)) (by fun_prop)

private theorem computableInPolyTime_extractLitFromSnd {α : Type} {encA : α ↪ List Bool}
    {z : α → Literal ℕ} (hz : ComputableInPolyTime z encA (encPair encNat encBool)) :
    ComputableInPolyTime
      (fun q : α × (Clause ℕ × CNF ℕ) => extractClause (fun c => decide (z q.1 ∈ c)) q.2.2)
      (encPair encA (encPair (encClause encNat) encCNF))
      (encOption (encPair (encClause encNat) encCNF)) :=
  computableInPolyTime_extractClauseWithInput ((snd (encClause encNat) encCNF).comp (snd _ _))
    (by
      have hz' : ComputableInPolyTime
          (fun w : (α × (Clause ℕ × CNF ℕ)) × Clause ℕ => z w.1.1)
          (encPair (encPair encA (encPair (encClause encNat) encCNF)) (encClause encNat))
          (encPair encNat encBool) :=
        hz.comp ((fst encA _).comp (fst _ _))
      fun_prop)

private theorem computableInPolyTime_r3Apply :
    ComputableInPolyTime (fun p : (CNF ℕ × ℕ) × Literal ℕ => r3Apply p.1.1 p.1.2 p.2)
      (encPair (encPair encCNF encNat) (encPair encNat encBool))
      (encOption (encPair encCNF encNat)) := by
  let eIn := encPair (encPair encCNF encNat) (encPair encNat encBool)
  have he2 := computableInPolyTime_extractLitFromSnd (encA := eIn)
    (z := fun p : (CNF ℕ × ℕ) × Literal ℕ => p.2.negate)
    (by fun_prop)
  have hinner := optionElimWithInput
    (body := fun (q : ((CNF ℕ × ℕ) × Literal ℕ) × (Clause ℕ × CNF ℕ)) (r2 : Clause ℕ × CNF ℕ) =>
      some (cleanCNF (resolvent (q.2.1.filter (· ≠ q.1.2))
        (r2.1.filter (· ≠ q.1.2.negate)) :: r2.2), q.1.1.2 - 1))
    he2 (const none) (by fun_prop)
  have h := optionElimWithInput
    (body := fun (p : (CNF ℕ × ℕ) × Literal ℕ) (r1 : Clause ℕ × CNF ℕ) =>
      (extractClause (fun c => decide (p.2.negate ∈ c)) r1.2).elim none fun r2 =>
        some (cleanCNF (resolvent (r1.1.filter (· ≠ p.2))
          (r2.1.filter (· ≠ p.2.negate)) :: r2.2), p.1.2 - 1))
    computableInPolyTime_extractLitFromPair (const none) hinner
  refine h.of_enc_eq fun p => congrArg _ ?_
  unfold r3Apply
  cases extractClause (fun c => decide (p.2 ∈ c)) p.1.1 with
  | none => rfl
  | some r1 =>
    dsimp only [Option.elim]
    cases extractClause (fun c => decide (p.2.negate ∈ c)) r1.2 <;> rfl

private def r4Apply (F : CNF ℕ) (k : ℕ) (z : Literal ℕ) : Option (CNF ℕ × ℕ) :=
  match extractClause (fun c => decide (z ∈ c ∧ c.length = 2)) F with
  | some (c₁, rest1) =>
    match extractClause (fun c => decide (z ∈ c)) rest1 with
    | some (c₂, rest2) =>
      match extractClause (fun c => decide (z.negate ∈ c)) rest2 with
      | some (c₃, rest3) =>
        let y := (c₁.filter (· ≠ z)).headD z
        let c₂' := c₂.filter (· ≠ z)
        let c₃' := c₃.filter (· ≠ z.negate)
        let r₁ := resolvent [y] c₃'
        let r₂ := resolvent [y.negate] (c₂' ++ c₃')
        some (cleanCNF (r₁ :: r₂ :: rest3), k - 1)
      | none => none
    | none => none
  | none => none

private theorem optionBindWithInput {α β γ : Type}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool} {encC : γ ↪ List Bool}
    {f : α → Option β} {g : α × β → Option γ}
    (hf : ComputableInPolyTime f encA (encOption encB))
    (hg : ComputableInPolyTime g (encPair encA encB) (encOption encC)) :
    ComputableInPolyTime (fun x => match f x with | some b => g (x, b) | none => none)
      encA (encOption encC) := by
  have h := optionElimWithInput (body := fun a b => g (a, b)) hf (const none) hg
  refine h.of_enc_eq fun x => congrArg _ ?_
  cases f x <;> rfl

private theorem computableInPolyTime_r4Apply :
    ComputableInPolyTime (fun p : (CNF ℕ × ℕ) × Literal ℕ => r4Apply p.1.1 p.1.2 p.2)
      (encPair (encPair encCNF encNat) (encPair encNat encBool))
      (encOption (encPair encCNF encNat)) := by
  let eIn := encPair (encPair encCNF encNat) (encPair encNat encBool)
  let eCR := encPair (encClause encNat) encCNF
  have he1 : ComputableInPolyTime
      (fun p : (CNF ℕ × ℕ) × Literal ℕ =>
        extractClause (fun c => decide (p.2 ∈ c ∧ c.length = 2)) p.1.1)
      eIn (encOption eCR) :=
    computableInPolyTime_extractClauseWithInput ((fst encCNF encNat).comp (fst _ _)) (by fun_prop)
  have he2 := computableInPolyTime_extractLitFromSnd (encA := eIn)
    (z := fun p : (CNF ℕ × ℕ) × Literal ℕ => p.2) (by fun_prop)
  have he3 := computableInPolyTime_extractLitFromSnd (encA := encPair eIn eCR)
    (z := fun q : ((CNF ℕ × ℕ) × Literal ℕ) × (Clause ℕ × CNF ℕ) => q.1.2.negate) (by fun_prop)
  have hleaf : ComputableInPolyTime
      (fun q : ((((CNF ℕ × ℕ) × Literal ℕ) × (Clause ℕ × CNF ℕ)) × (Clause ℕ × CNF ℕ)) ×
          (Clause ℕ × CNF ℕ) =>
        let z := q.1.1.1.2
        let y := (q.1.1.2.1.filter (· ≠ z)).headD z
        let c₂' := q.1.2.1.filter (· ≠ z)
        let c₃' := q.2.1.filter (· ≠ z.negate)
        some (cleanCNF (resolvent [y] c₃' :: resolvent [y.negate] (c₂' ++ c₃') :: q.2.2),
          q.1.1.1.1.2 - 1))
      (encPair (encPair (encPair eIn eCR) eCR) eCR) (encOption (encPair encCNF encNat)) := by
    dsimp only; fun_prop
  have h := optionBindWithInput he1 (optionBindWithInput he2 (optionBindWithInput he3 hleaf))
  refine h.of_enc_eq fun p => congrArg _ ?_
  unfold r4Apply
  cases extractClause (fun c => decide (p.2 ∈ c ∧ c.length = 2)) p.1.1 with
  | none => rfl
  | some r1 =>
    dsimp only
    cases extractClause (fun c => decide (p.2 ∈ c)) r1.2 with
    | none => rfl
    | some r2 =>
      dsimp only
      cases extractClause (fun c => decide (p.2.negate ∈ c)) r2.2 <;> rfl

private def r5Apply (F : CNF ℕ) (k : ℕ) (z : Literal ℕ) : Option (CNF ℕ × ℕ) :=
  match extractClause (fun c => decide (z ∈ c)) F with
  | some (c₁, rest1) =>
    match extractClause (fun c => decide (z ∈ c)) rest1 with
    | some (c₂, rest2) =>
      match extractClause (fun c => decide (z.negate ∈ c)) rest2 with
      | some (c₃, rest3) =>
        let c₁' := c₁.filter (· ≠ z)
        let c₂' := c₂.filter (· ≠ z)
        let c₃' := c₃.filter (· ≠ z.negate)
        some (cleanCNF (resolvent c₁' c₃' :: resolvent c₂' c₃' :: rest3), k - 1)
      | none => none
    | none => none
  | none => none

private theorem computableInPolyTime_r5Apply :
    ComputableInPolyTime (fun p : (CNF ℕ × ℕ) × Literal ℕ => r5Apply p.1.1 p.1.2 p.2)
      (encPair (encPair encCNF encNat) (encPair encNat encBool))
      (encOption (encPair encCNF encNat)) := by
  let eIn := encPair (encPair encCNF encNat) (encPair encNat encBool)
  let eCR := encPair (encClause encNat) encCNF
  have he2 := computableInPolyTime_extractLitFromSnd (encA := eIn)
    (z := fun p : (CNF ℕ × ℕ) × Literal ℕ => p.2) (by fun_prop)
  have he3 := computableInPolyTime_extractLitFromSnd (encA := encPair eIn eCR)
    (z := fun q : ((CNF ℕ × ℕ) × Literal ℕ) × (Clause ℕ × CNF ℕ) => q.1.2.negate) (by fun_prop)
  have hleaf : ComputableInPolyTime
      (fun q : ((((CNF ℕ × ℕ) × Literal ℕ) × (Clause ℕ × CNF ℕ)) × (Clause ℕ × CNF ℕ)) ×
          (Clause ℕ × CNF ℕ) =>
        let z := q.1.1.1.2
        let c₁' := q.1.1.2.1.filter (· ≠ z)
        let c₂' := q.1.2.1.filter (· ≠ z)
        let c₃' := q.2.1.filter (· ≠ z.negate)
        some (cleanCNF (resolvent c₁' c₃' :: resolvent c₂' c₃' :: q.2.2), q.1.1.1.1.2 - 1))
      (encPair (encPair (encPair eIn eCR) eCR) eCR) (encOption (encPair encCNF encNat)) := by
    dsimp only; fun_prop
  have h := optionBindWithInput computableInPolyTime_extractLitFromPair
    (optionBindWithInput he2 (optionBindWithInput he3 hleaf))
  refine h.of_enc_eq fun p => congrArg _ ?_
  unfold r5Apply
  cases extractClause (fun c => decide (p.2 ∈ c)) p.1.1 with
  | none => rfl
  | some r1 =>
    dsimp only
    cases extractClause (fun c => decide (p.2 ∈ c)) r1.2 with
    | none => rfl
    | some r2 =>
      dsimp only
      cases extractClause (fun c => decide (p.2.negate ∈ c)) r2.2 <;> rfl

private def r6Apply (F : CNF ℕ) (k : ℕ) (z : Literal ℕ) : Option (CNF ℕ × ℕ) :=
  match extractClause (fun c => decide (z.negate ∈ c)) F with
  | some (cz, rest1) =>
    let cz' := cz.filter (· ≠ z.negate)
    let zClauses := rest1.filter (fun c => decide (z ∈ c))
    let other := rest1.filter (fun c => !decide (z ∈ c))
    let resClauses := zClauses.map (fun c => resolvent cz' (c.filter (· ≠ z)))
    some (cleanCNF (resClauses ++ other), k - 1)
  | none => none

private theorem computableInPolyTime_r6Apply :
    ComputableInPolyTime (fun p : (CNF ℕ × ℕ) × Literal ℕ => r6Apply p.1.1 p.1.2 p.2)
      (encPair (encPair encCNF encNat) (encPair encNat encBool))
      (encOption (encPair encCNF encNat)) := by
  let eIn := encPair (encPair encCNF encNat) (encPair encNat encBool)
  let eC := encClause encNat
  let eCR := encPair eC encCNF
  have he1 : ComputableInPolyTime
      (fun p : (CNF ℕ × ℕ) × Literal ℕ => extractClause (fun c => decide (p.2.negate ∈ c)) p.1.1)
      eIn (encOption eCR) :=
    computableInPolyTime_extractClauseWithInput ((fst encCNF encNat).comp (fst _ _)) (by fun_prop)
  have hbody : ComputableInPolyTime
      (fun q : ((CNF ℕ × ℕ) × Literal ℕ) × (Clause ℕ × CNF ℕ) =>
        let z := q.1.2
        let cz' := q.2.1.filter (· ≠ z.negate)
        let zClauses := q.2.2.filter (fun c => decide (z ∈ c))
        let other := q.2.2.filter (fun c => !decide (z ∈ c))
        let resClauses := zClauses.map (fun c => resolvent cz' (c.filter (· ≠ z)))
        some (cleanCNF (resClauses ++ other), q.1.1.2 - 1))
      (encPair eIn eCR) (encOption (encPair encCNF encNat)) := by
    dsimp only
    fun_prop
  have h := optionElimWithInput
    (body := fun (p : (CNF ℕ × ℕ) × Literal ℕ) (r : Clause ℕ × CNF ℕ) =>
      let cz' := r.1.filter (· ≠ p.2.negate)
      let zClauses := r.2.filter (fun c => decide (p.2 ∈ c))
      let other := r.2.filter (fun c => !decide (p.2 ∈ c))
      let resClauses := zClauses.map (fun c => resolvent cz' (c.filter (· ≠ p.2)))
      some (cleanCNF (resClauses ++ other), p.1.2 - 1))
    he1 (const none) hbody
  refine h.of_enc_eq fun p => congrArg _ ?_
  unfold r6Apply
  cases extractClause (fun c => decide (p.2.negate ∈ c)) p.1.1 <;> rfl

/-- `reduceR1to6Step` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_reduceR1to6Step :
    ComputableInPolyTime (fun p : CNF ℕ × ℕ => reduceR1to6Step p.1 p.2)
      (encPair encCNF encNat) (encOption (encPair encCNF encNat)) := by
  let eIn := encPair encCNF encNat
  let eC := encClause encNat
  let eCR := encPair eC encCNF
  let eL := encPair encNat encBool
  -- Stage 6 (R-Rule 6)
  have hf6 : ComputableInPolyTime
      (fun p : CNF ℕ × ℕ => findLit p.1 (fun z =>
        decide (0 < litOcc p.1 z ∧ litOcc p.1 z.negate = 1) &&
        p.1.any (fun c => decide (z.negate ∈ c) && hasOneNegLit p.1 z c)))
      eIn (encOption eL) :=
    computableInPolyTime_findLitWithInput (fst encCNF encNat) (by fun_prop)
  have hs6 := optionElimWithInput
    (body := fun (p : CNF ℕ × ℕ) (z : Literal ℕ) => r6Apply p.1 p.2 z)
    hf6 (const none) computableInPolyTime_r6Apply
  -- Stage 5 (R-Rule 5)
  have hf5 : ComputableInPolyTime
      (fun p : CNF ℕ × ℕ => findLit p.1 (fun z =>
        decide (litOcc p.1 z = 2 ∧ litOcc p.1 z.negate = 1) &&
        let cs := p.1.filter (fun c => decide (z ∈ c ∨ z.negate ∈ c))
        let flat := (cs.map (fun c =>
          c.filter (fun l => decide (l ≠ z ∧ l ≠ z.negate)))).flatten
        CNF.isTautClause flat))
      eIn (encOption eL) :=
    computableInPolyTime_findLitWithInput (fst encCNF encNat) (by dsimp only; fun_prop)
  have hs5 := optionElimWithInput
    (body := fun (p : CNF ℕ × ℕ) (z : Literal ℕ) => r5Apply p.1 p.2 z)
    hf5 hs6 computableInPolyTime_r5Apply
  -- Stage 4 (R-Rule 4)
  have hf4 : ComputableInPolyTime
      (fun p : CNF ℕ × ℕ => findLit p.1 (fun z =>
        decide (litOcc p.1 z = 2 ∧ litOcc p.1 z.negate = 1 ∧
          p.1.any (fun c => decide (z ∈ c ∧ c.length = 2)))))
      eIn (encOption eL) :=
    computableInPolyTime_findLitWithInput (fst encCNF encNat) (by fun_prop)
  have hs4 := optionElimWithInput
    (body := fun (p : CNF ℕ × ℕ) (z : Literal ℕ) => r4Apply p.1 p.2 z)
    hf4 hs5 computableInPolyTime_r4Apply
  -- Stage 3 (R-Rule 3)
  have hf3 : ComputableInPolyTime
      (fun p : CNF ℕ × ℕ => findLit p.1 (fun z =>
        decide (litOcc p.1 z = 1 ∧ litOcc p.1 z.negate = 1)))
      eIn (encOption eL) :=
    computableInPolyTime_findLitWithInput (fst encCNF encNat) (by fun_prop)
  have hs3 := optionElimWithInput
    (body := fun (p : CNF ℕ × ℕ) (z : Literal ℕ) => r3Apply p.1 p.2 z)
    hf3 hs4 computableInPolyTime_r3Apply
  -- Stage 2 (R-Rule 2)
  have hf2 : ComputableInPolyTime
      (fun p : CNF ℕ × ℕ => findLit p.1 (fun z =>
        decide (0 < litOcc p.1 z ∧ litOcc p.1 z.negate ≤ unitOcc p.1 z)))
      eIn (encOption eL) :=
    computableInPolyTime_findLitWithInput (fst encCNF encNat) (by fun_prop)
  have hs2 := optionElimWithInput
    (body := fun (p : CNF ℕ × ℕ) (z : Literal ℕ) =>
      some (cleanCNF (assignLit p.1 z), p.2 - litOcc p.1 z))
    hf2 hs3 (by fun_prop)
  -- Stage 1b (R-Rule 1b)
  have hf1b : ComputableInPolyTime
      (fun p : CNF ℕ × ℕ => findLit p.1 (fun z =>
        decide ([z] ∈ p.1 ∧ [z.negate] ∈ p.1)))
      eIn (encOption eL) :=
    computableInPolyTime_findLitWithInput (fst encCNF encNat) (by fun_prop)
  have hs1b := optionElimWithInput
    (body := fun (p : CNF ℕ × ℕ) (z : Literal ℕ) => r1bApply p.1 p.2 z)
    hf1b hs2 computableInPolyTime_r1bApply
  -- Stage 1-large (kernelization large clause)
  have heLarge : ComputableInPolyTime
      (fun p : CNF ℕ × ℕ => extractClause (fun c => decide (p.2 ≤ c.length)) p.1)
      eIn (encOption eCR) :=
    computableInPolyTime_extractClauseWithInput (fst encCNF encNat)
      (binary_le' ((snd encCNF encNat).comp (fst eIn eC))
        (unary_to_binary.comp ((length_list eL).comp (snd eIn eC))))
  have hsLarge := optionElimWithInput
    (body := fun (p : CNF ℕ × ℕ) (r : Clause ℕ × CNF ℕ) => some (r.2, p.2 - 1))
    heLarge hs1b (by fun_prop)
  -- Stage 1a (tautological clause)
  have he1a : ComputableInPolyTime
      (fun p : CNF ℕ × ℕ => extractClause CNF.isTautClause p.1)
      eIn (encOption eCR) :=
    computableInPolyTime_extractClauseWithInput (fst encCNF encNat)
      (computableInPolyTime_isTautClause.comp (snd eIn eC))
  have hs1a := optionElimWithInput
    (body := fun (p : CNF ℕ × ℕ) (r : Clause ℕ × CNF ℕ) => some (r.2, p.2 - 1))
    he1a hsLarge (by fun_prop)
  have h := ComputableInPolyTime.ite_decide
    (binary_lt' (const 0) (snd encCNF encNat)) hs1a (const none)
  refine h.of_enc_eq fun p => congrArg _ ?_
  change (if 0 < p.2 then
    match extractClause CNF.isTautClause p.1 with
    | some (_, rest) => some (rest, p.2 - 1)
    | none => match extractClause (fun c => decide (p.2 ≤ c.length)) p.1 with
      | some (_, rest) => some (rest, p.2 - 1)
      | none => match findLit p.1 (fun z => decide ([z] ∈ p.1 ∧ [z.negate] ∈ p.1)) with
        | some z => r1bApply p.1 p.2 z
        | none => match findLit p.1 (fun z =>
            decide (0 < litOcc p.1 z ∧ litOcc p.1 z.negate ≤ unitOcc p.1 z)) with
          | some z => some (cleanCNF (assignLit p.1 z), p.2 - litOcc p.1 z)
          | none => match findLit p.1 (fun z =>
              decide (litOcc p.1 z = 1 ∧ litOcc p.1 z.negate = 1)) with
            | some z => r3Apply p.1 p.2 z
            | none => match findLit p.1 (fun z =>
                decide (litOcc p.1 z = 2 ∧ litOcc p.1 z.negate = 1 ∧
                  p.1.any (fun c => decide (z ∈ c ∧ c.length = 2)))) with
              | some z => r4Apply p.1 p.2 z
              | none => match findLit p.1 (fun z =>
                  decide (litOcc p.1 z = 2 ∧ litOcc p.1 z.negate = 1) &&
                  let cs := p.1.filter (fun c => decide (z ∈ c ∨ z.negate ∈ c))
                  let flat := (cs.map (fun c =>
                    c.filter (fun l => decide (l ≠ z ∧ l ≠ z.negate)))).flatten
                  CNF.isTautClause flat) with
                | some z => r5Apply p.1 p.2 z
                | none => match findLit p.1 (fun z =>
                    decide (0 < litOcc p.1 z ∧ litOcc p.1 z.negate = 1) &&
                    p.1.any (fun c => decide (z.negate ∈ c) && hasOneNegLit p.1 z c)) with
                  | some z => r6Apply p.1 p.2 z
                  | none => none
    else none) = _
  split_ifs with hk
  · cases extractClause CNF.isTautClause p.1 with
    | some r => rfl
    | none =>
      dsimp only [Option.elim]
      cases extractClause (fun c => decide (p.2 ≤ c.length)) p.1 with
      | some r => rfl
      | none =>
        dsimp only [Option.elim]
        cases findLit p.1 (fun z => decide ([z] ∈ p.1 ∧ [z.negate] ∈ p.1)) with
        | some z => rfl
        | none =>
          dsimp only [Option.elim]
          cases findLit p.1 (fun z =>
              decide (0 < litOcc p.1 z ∧ litOcc p.1 z.negate ≤ unitOcc p.1 z)) with
          | some z => rfl
          | none =>
            dsimp only [Option.elim]
            cases findLit p.1 (fun z => decide (litOcc p.1 z = 1 ∧ litOcc p.1 z.negate = 1)) with
            | some z => rfl
            | none =>
              dsimp only [Option.elim]
              cases findLit p.1 (fun z => decide (litOcc p.1 z = 2 ∧ litOcc p.1 z.negate = 1 ∧
                  p.1.any (fun c => decide (z ∈ c ∧ c.length = 2)))) with
              | some z => rfl
              | none =>
                dsimp only [Option.elim]
                cases findLit p.1 (fun z =>
                    decide (litOcc p.1 z = 2 ∧ litOcc p.1 z.negate = 1) &&
                    let cs := p.1.filter (fun c => decide (z ∈ c ∨ z.negate ∈ c))
                    let flat := (cs.map (fun c =>
                      c.filter (fun l => decide (l ≠ z ∧ l ≠ z.negate)))).flatten
                    CNF.isTautClause flat) with
                | some z => rfl
                | none =>
                  dsimp only [Option.elim]
                  cases findLit p.1 (fun z =>
                      decide (0 < litOcc p.1 z ∧ litOcc p.1 z.negate = 1) &&
                      p.1.any (fun c => decide (z.negate ∈ c) && hasOneNegLit p.1 z c)) <;> rfl
  · rfl

private def r7Apply (F : CNF ℕ) (k : ℕ) (z : Literal ℕ) : Option (CNF ℕ × ℕ) :=
  match extractClause (fun c => decide (z ∈ c)) F with
  | some (c₁, rest1) =>
    match extractClause (fun c => decide (z ∈ c)) rest1 with
    | some (c₂, rest2) =>
      match extractClause (fun c => decide (z.negate ∈ c)) rest2 with
      | some (c₃, rest3) =>
        match extractClause (fun c => decide (z.negate ∈ c)) rest3 with
        | some (c₄, rest4) =>
          let c₁' := c₁.filter (· ≠ z)
          let c₂' := c₂.filter (· ≠ z)
          let c₃' := c₃.filter (· ≠ z.negate)
          let c₄' := c₄.filter (· ≠ z.negate)
          let res := [resolvent c₁' c₃', resolvent c₂' c₃',
            resolvent c₁' c₄', resolvent c₂' c₄']
          some (cleanCNF (res ++ rest4), k)
        | none => none
      | none => none
    | none => none
  | none => none

private theorem computableInPolyTime_r7Apply :
    ComputableInPolyTime (fun p : (CNF ℕ × ℕ) × Literal ℕ => r7Apply p.1.1 p.1.2 p.2)
      (encPair (encPair encCNF encNat) (encPair encNat encBool))
      (encOption (encPair encCNF encNat)) := by
  let eIn := encPair (encPair encCNF encNat) (encPair encNat encBool)
  let eCR := encPair (encClause encNat) encCNF
  have he2 := computableInPolyTime_extractLitFromSnd (encA := eIn)
    (z := fun p : (CNF ℕ × ℕ) × Literal ℕ => p.2) (by fun_prop)
  have he3 := computableInPolyTime_extractLitFromSnd (encA := encPair eIn eCR)
    (z := fun q : ((CNF ℕ × ℕ) × Literal ℕ) × (Clause ℕ × CNF ℕ) => q.1.2.negate) (by fun_prop)
  have he4 := computableInPolyTime_extractLitFromSnd (encA := encPair (encPair eIn eCR) eCR)
    (z := fun q : (((CNF ℕ × ℕ) × Literal ℕ) × (Clause ℕ × CNF ℕ)) × (Clause ℕ × CNF ℕ) =>
      q.1.1.2.negate)
    (by fun_prop)
  have hleaf : ComputableInPolyTime
      (fun q : (((((CNF ℕ × ℕ) × Literal ℕ) × (Clause ℕ × CNF ℕ)) × (Clause ℕ × CNF ℕ)) ×
          (Clause ℕ × CNF ℕ)) × (Clause ℕ × CNF ℕ) =>
        let z := q.1.1.1.1.2
        let c₁' := q.1.1.1.2.1.filter (· ≠ z)
        let c₂' := q.1.1.2.1.filter (· ≠ z)
        let c₃' := q.1.2.1.filter (· ≠ z.negate)
        let c₄' := q.2.1.filter (· ≠ z.negate)
        let res := [resolvent c₁' c₃', resolvent c₂' c₃', resolvent c₁' c₄', resolvent c₂' c₄']
        some (cleanCNF (res ++ q.2.2), q.1.1.1.1.1.2))
      (encPair (encPair (encPair (encPair eIn eCR) eCR) eCR) eCR)
      (encOption (encPair encCNF encNat)) := by
    dsimp only
    fun_prop
  have h4 := optionElimWithInput
    (body := fun (q : ((((CNF ℕ × ℕ) × Literal ℕ) × (Clause ℕ × CNF ℕ)) × (Clause ℕ × CNF ℕ)) ×
        (Clause ℕ × CNF ℕ)) (r4 : Clause ℕ × CNF ℕ) =>
      let z := q.1.1.1.2
      let c₁' := q.1.1.2.1.filter (· ≠ z)
      let c₂' := q.1.2.1.filter (· ≠ z)
      let c₃' := q.2.1.filter (· ≠ z.negate)
      let c₄' := r4.1.filter (· ≠ z.negate)
      let res := [resolvent c₁' c₃', resolvent c₂' c₃', resolvent c₁' c₄', resolvent c₂' c₄']
      some (cleanCNF (res ++ r4.2), q.1.1.1.1.2))
    he4 (const none) hleaf
  have h3 := optionElimWithInput
    (body := fun (q : (((CNF ℕ × ℕ) × Literal ℕ) × (Clause ℕ × CNF ℕ)) × (Clause ℕ × CNF ℕ))
        (r3 : Clause ℕ × CNF ℕ) =>
      (extractClause (fun c => decide (q.1.1.2.negate ∈ c)) r3.2).elim none fun r4 =>
        let z := q.1.1.2
        let c₁' := q.1.2.1.filter (· ≠ z)
        let c₂' := q.2.1.filter (· ≠ z)
        let c₃' := r3.1.filter (· ≠ z.negate)
        let c₄' := r4.1.filter (· ≠ z.negate)
        let res := [resolvent c₁' c₃', resolvent c₂' c₃', resolvent c₁' c₄', resolvent c₂' c₄']
        some (cleanCNF (res ++ r4.2), q.1.1.1.2))
    he3 (const none) h4
  have h2 := optionElimWithInput
    (body := fun (q : ((CNF ℕ × ℕ) × Literal ℕ) × (Clause ℕ × CNF ℕ)) (r2 : Clause ℕ × CNF ℕ) =>
      (extractClause (fun c => decide (q.1.2.negate ∈ c)) r2.2).elim none fun r3 =>
        (extractClause (fun c => decide (q.1.2.negate ∈ c)) r3.2).elim none fun r4 =>
          let z := q.1.2
          let c₁' := q.2.1.filter (· ≠ z)
          let c₂' := r2.1.filter (· ≠ z)
          let c₃' := r3.1.filter (· ≠ z.negate)
          let c₄' := r4.1.filter (· ≠ z.negate)
          let res := [resolvent c₁' c₃', resolvent c₂' c₃', resolvent c₁' c₄', resolvent c₂' c₄']
          some (cleanCNF (res ++ r4.2), q.1.1.2))
    he2 (const none) h3
  have h := optionElimWithInput
    (body := fun (p : (CNF ℕ × ℕ) × Literal ℕ) (r1 : Clause ℕ × CNF ℕ) =>
      (extractClause (fun c => decide (p.2 ∈ c)) r1.2).elim none fun r2 =>
        (extractClause (fun c => decide (p.2.negate ∈ c)) r2.2).elim none fun r3 =>
          (extractClause (fun c => decide (p.2.negate ∈ c)) r3.2).elim none fun r4 =>
            let c₁' := r1.1.filter (· ≠ p.2)
            let c₂' := r2.1.filter (· ≠ p.2)
            let c₃' := r3.1.filter (· ≠ p.2.negate)
            let c₄' := r4.1.filter (· ≠ p.2.negate)
            let res := [resolvent c₁' c₃', resolvent c₂' c₃', resolvent c₁' c₄', resolvent c₂' c₄']
            some (cleanCNF (res ++ r4.2), p.1.2))
    computableInPolyTime_extractLitFromPair (const none) h2
  refine h.of_enc_eq fun p => congrArg _ ?_
  unfold r7Apply
  cases extractClause (fun c => decide (p.2 ∈ c)) p.1.1 with
  | none => rfl
  | some r1 =>
    dsimp only [Option.elim]
    cases extractClause (fun c => decide (p.2 ∈ c)) r1.2 with
    | none => rfl
    | some r2 =>
      dsimp only [Option.elim]
      cases extractClause (fun c => decide (p.2.negate ∈ c)) r2.2 with
      | none => rfl
      | some r3 =>
        dsimp only [Option.elim]
        cases extractClause (fun c => decide (p.2.negate ∈ c)) r3.2 <;> rfl

/-- `reduceStep` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_reduceStep :
    ComputableInPolyTime (fun p : CNF ℕ × ℕ => reduceStep p.1 p.2)
      (encPair encCNF encNat) (encOption (encPair encCNF encNat)) := by
  let eIn := encPair encCNF encNat
  let eL := encPair encNat encBool
  have hf7 : ComputableInPolyTime
      (fun p : CNF ℕ × ℕ => findLit p.1 (fun z =>
        decide (litOcc p.1 z = 2 ∧ litOcc p.1 z.negate = 2) &&
        p.1.all (fun c => !decide (z ∈ c ∨ z.negate ∈ c) || hasOneNegLit p.1 z c)))
      eIn (encOption eL) :=
    computableInPolyTime_findLitWithInput (fst encCNF encNat) (by fun_prop)
  have hs7 := optionElimWithInput
    (body := fun (p : CNF ℕ × ℕ) (z : Literal ℕ) => r7Apply p.1 p.2 z)
    hf7 (const none) computableInPolyTime_r7Apply
  have hr7 := ComputableInPolyTime.ite_decide
    (binary_lt' (const 0) (snd encCNF encNat)) hs7 (const none)
  have h := computableInPolyTime_optionOrElse' computableInPolyTime_reduceR1to6Step hr7
  refine h.of_enc_eq fun p => congrArg _ ?_
  change (match reduceR1to6Step p.1 p.2 with
    | some q => some q
    | none => if 0 < p.2 then
        match findLit p.1 (fun z =>
          decide (litOcc p.1 z = 2 ∧ litOcc p.1 z.negate = 2) &&
          p.1.all (fun c => !decide (z ∈ c ∨ z.negate ∈ c) || hasOneNegLit p.1 z c)) with
        | some z => r7Apply p.1 p.2 z
        | none => none
      else none) = _
  cases reduceR1to6Step p.1 p.2 with
  | some q => rfl
  | none =>
    dsimp only [OrElse.orElse, Option.orElse]
    split_ifs with hk
    · cases findLit p.1 (fun z =>
          decide (litOcc p.1 z = 2 ∧ litOcc p.1 z.negate = 2) &&
          p.1.all (fun c => !decide (z ∈ c ∨ z.negate ∈ c) || hasOneNegLit p.1 z c)) <;> rfl
    · rfl

/-- `reduceOnce` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_reduceOnce :
    ComputableInPolyTime (fun p : CNF ℕ × ℕ => reduceOnce p.1 p.2)
      (encPair encCNF encNat) (encPair encCNF encNat) := by
  have h := optionElimWithInput (body := fun (_ : CNF ℕ × ℕ) (q : CNF ℕ × ℕ) => q)
    computableInPolyTime_reduceR1to6Step id' (snd (encPair encCNF encNat) (encPair encCNF encNat))
  refine h.of_enc_eq fun p => congrArg _ ?_
  change (match reduceR1to6Step p.1 p.2 with | some q => q | none => (p.1, p.2)) = _
  cases reduceR1to6Step p.1 p.2 <;> rfl

/-- Compositional `fun_prop` rule for `reduceOnce`. -/
@[fun_prop]
theorem computableInPolyTime_reduceOnce' {α : Type} {encA : α ↪ List Bool}
    {F : α → CNF ℕ} {k : α → ℕ}
    (hF : ComputableInPolyTime F encA encCNF)
    (hk : ComputableInPolyTime k encA encNat) :
    ComputableInPolyTime (fun x => reduceOnce (F x) (k x)) encA (encPair encCNF encNat) :=
  computableInPolyTime_reduceOnce.comp (hF.prod hk)

/-! ### Uniform cubic CNF encoding-length invariant and `reduceAll` certificate -/

private theorem length_encList_le_of_elem_le {α : Type} (enc : α ↪ List Bool) (l : List α) {B : ℕ}
    (h : ∀ a ∈ l, (enc a).length ≤ B) :
    (encList enc l).length ≤ l.length * (2 * B + 1) := by
  induction l with
  | nil => simp [encList_nil]
  | cons a rest ih =>
    simp only [encList_cons, List.length_append, length_frame, List.length_cons]
    have ha := h a List.mem_cons_self
    have hr := ih fun x hx => h x (List.mem_cons_of_mem a hx)
    have hmul : (rest.length + 1) * (2 * B + 1) = rest.length * (2 * B + 1) + (2 * B + 1) := by
      ring
    omega

private theorem length_encCNF_cleanCNF_le (F : CNF ℕ) :
    (encCNF (cleanCNF F)).length ≤ (encCNF F).length := by
  change (encList (encClause encNat) (cleanCNF F)).length ≤
    (encList (encClause encNat) F).length
  rw [cleanCNF_eq_filter_map]
  exact (length_encList_sublist _ List.filter_sublist).trans
    (length_encList_map_le _ _ fun c _ => by
      rw [cleanClause_eq_eraseDups]
      exact length_encList_sublist _ (List.eraseDups_sublist c))

/-- Uniform cubic encoding-length bound for any well-formed CNF formula `F'` whose clause count
and variable set are bounded by those of `F₀`. -/
theorem length_encCNF_le_of_inv {F₀ F' : CNF ℕ}
    (hwf : WellFormedCNF F') (hlen : F'.length ≤ F₀.length)
    (hvars : ∀ v ∈ F'.vars, v ∈ F₀.vars) :
    (encCNF F').length ≤ 25 * ((encCNF F₀).length + 1) ^ 3 := by
  set L := (encCNF F₀).length
  have hF0_len : F₀.length ≤ L := length_le_length_encList (encClause encNat) F₀
  have hF0_vars : F₀.vars.length ≤ L := SAT.length_vars_le F₀
  have hv_len : ∀ v ∈ F₀.vars, (encNat v).length ≤ L := fun v hv => by
    obtain ⟨c, hcF, b, hlb⟩ := CNF.mem_vars.mp hv
    have h1 : (encNat v).length ≤ (encPair encNat encBool (v, b)).length :=
      length_le_encPair_left encNat encBool (v, b)
    have h2 : (encPair encNat encBool (v, b)).length ≤ (encClause encNat c).length :=
      SizedListEncoding.length_elem_le (encA := encPair encNat encBool) (encL := encClause encNat)
        c (v, b) hlb
    have h3 : (encClause encNat c).length ≤ (encCNF F₀).length :=
      SizedListEncoding.length_elem_le (encA := encClause encNat)
        (encL := encList (encClause encNat)) F₀ c hcF
    exact h1.trans (h2.trans h3)
  have hc_len_bound : ∀ c ∈ F', c.length ≤ 2 * L := fun c hcF' => by
    have hnd := (hwf c hcF').1
    let pool : List (Literal ℕ) := F₀.vars.flatMap fun v => [(v, false), (v, true)]
    have hsub : c.toFinset ⊆ pool.toFinset := by
      intro l hl
      rw [List.mem_toFinset] at hl ⊢
      have hv : l.1 ∈ F₀.vars := hvars l.1 (CNF.mem_vars.mpr ⟨c, hcF', l.2, hl⟩)
      rw [List.mem_flatMap]
      refine ⟨l.1, hv, ?_⟩
      rcases l with ⟨v, false | true⟩ <;> simp
    have hcard : c.length ≤ pool.length := by
      rw [← List.toFinset_card_of_nodup hnd]
      exact (Finset.card_le_card hsub).trans (List.toFinset_card_le pool)
    have hpool : pool.length = 2 * F₀.vars.length := by
      simp [pool, List.length_flatMap, Nat.mul_comm]
    omega
  have hc_enc : ∀ c ∈ F', (encClause encNat c).length ≤ 2 * L * (4 * L + 5) := fun c hcF' => by
    have hlit : ∀ l ∈ c, (encPair encNat encBool l).length ≤ 2 * L + 2 := fun l hl => by
      have hv : l.1 ∈ F₀.vars := hvars l.1 (CNF.mem_vars.mpr ⟨c, hcF', l.2, hl⟩)
      have hvl := hv_len l.1 hv
      rw [length_encPair]
      have hb : (encBool l.2).length = 1 := by cases l.2 <;> rfl
      omega
    have h1 := length_encList_le_of_elem_le (encPair encNat encBool) c hlit
    have h2 := hc_len_bound c hcF'
    have h3 : 2 * (2 * L + 2) + 1 = 4 * L + 5 := by omega
    rw [h3] at h1
    exact h1.trans (Nat.mul_le_mul_right _ h2)
  have htop : (encCNF F').length ≤ F'.length * (2 * (2 * L * (4 * L + 5)) + 1) :=
    length_encList_le_of_elem_le (encClause encNat) F' hc_enc
  have hF'L : F'.length ≤ L := hlen.trans hF0_len
  have hmul : F'.length * (2 * (2 * L * (4 * L + 5)) + 1) ≤ L * (2 * (2 * L * (4 * L + 5)) + 1) :=
    Nat.mul_le_mul_right _ hF'L
  nlinarith

/-- One iteration step of `reduceLoop`. -/
@[expose] def reduceIterStep (p : CNF ℕ × ℕ) : CNF ℕ × ℕ :=
  if p.2 = 0 ∨ 2 * p.2 ≤ p.1.length ∨ p.1.length < p.2 then p
  else match reduceStep p.1 p.2 with
    | none => p
    | some q => q

private theorem reduceLoop_eq_iterate (fuel : ℕ) (F : CNF ℕ) (k : ℕ) :
    reduceLoop fuel F k = reduceIterStep^[fuel] (F, k) := by
  induction fuel generalizing F k with
  | zero => rfl
  | succ f ih =>
    rw [Function.iterate_succ_apply, reduceLoop_succ]
    by_cases hstop : k = 0 ∨ 2 * k ≤ F.length ∨ F.length < k
    · have hfix : reduceIterStep (F, k) = (F, k) := by simp [reduceIterStep, hstop]
      simp only [hstop, ↓reduceIte, hfix, Function.iterate_fixed hfix f]
    · simp only [hstop, ↓reduceIte]
      cases hr : reduceStep F k with
      | none =>
        have hfix : reduceIterStep (F, k) = (F, k) := by simp [reduceIterStep, hstop, hr]
        rw [hfix, Function.iterate_fixed hfix f]
      | some q =>
        rcases q with ⟨F', k'⟩
        have hstep : reduceIterStep (F, k) = (F', k') := by simp [reduceIterStep, hstop, hr]
        rw [hstep]
        exact ih F' k'

private theorem computableInPolyTime_reduceIterStep :
    ComputableInPolyTime reduceIterStep (encPair encCNF encNat) (encPair encCNF encNat) := by
  let eIn := encPair encCNF encNat
  have hlenBin : ComputableInPolyTime (fun p : CNF ℕ × ℕ => p.1.length) eIn encNat :=
    unary_to_binary.comp ((length_list (encClause encNat)).comp (fst encCNF encNat))
  have hcond1 : ComputableInPolyTime (fun p : CNF ℕ × ℕ => decide (p.2 = 0)) eIn encBool :=
    decide_eq' (snd encCNF encNat) (const 0)
  have hcond2 : ComputableInPolyTime (fun p : CNF ℕ × ℕ => decide (2 * p.2 ≤ p.1.length))
      eIn encBool :=
    binary_le' (binary_mul' (const 2) (snd encCNF encNat)) hlenBin
  have hcond3 : ComputableInPolyTime (fun p : CNF ℕ × ℕ => decide (p.1.length < p.2))
      eIn encBool :=
    binary_lt' hlenBin (snd encCNF encNat)
  have hstop : ComputableInPolyTime
      (fun p : CNF ℕ × ℕ => decide (p.2 = 0 ∨ 2 * p.2 ≤ p.1.length ∨ p.1.length < p.2))
      eIn encBool := by
    have h := bool_or.comp (hcond1.prod (bool_or.comp (hcond2.prod hcond3)))
    refine h.of_enc_eq fun p => congrArg _ ?_
    simp [Bool.decide_or]
  have hstep := optionElimWithInput (body := fun (_ : CNF ℕ × ℕ) (q : CNF ℕ × ℕ) => q)
    computableInPolyTime_reduceStep id' (snd eIn eIn)
  have h := ComputableInPolyTime.ite_decide hstop id' hstep
  refine h.of_enc_eq fun p => congrArg _ ?_
  unfold reduceIterStep
  split_ifs with hcond
  · rfl
  · cases reduceStep p.1 p.2 <;> rfl

/-- `reduceAll` is polynomial-time on all `(F, k) : CNF ℕ × ℕ`. -/
@[fun_prop]
theorem computableInPolyTime_reduceAll :
    ComputableInPolyTime (fun p : CNF ℕ × ℕ => reduceAll p.1 p.2)
      (encPair encCNF encNat) (encPair encCNF encNat) := by
  let eIn := encPair encCNF encNat
  let count : CNF ℕ × ℕ → ℕ := fun p =>
    let F₀ := cleanCNF p.1
    if p.2 = 0 ∨ 2 * p.2 ≤ F₀.length ∨ F₀.length < p.2 then 0
    else F₀.length + F₀.vars.length + 1
  let init : CNF ℕ × ℕ → CNF ℕ × ℕ := fun p => (cleanCNF p.1, p.2)
  let inv : CNF ℕ × ℕ → ℕ → CNF ℕ × ℕ → Prop := fun p _ q =>
    WellFormedCNF q.1 ∧ q.1.length ≤ (cleanCNF p.1).length ∧
      (∀ v ∈ q.1.vars, v ∈ (cleanCNF p.1).vars) ∧ q.2 ≤ p.2
  have hclean : ComputableInPolyTime (fun p : CNF ℕ × ℕ => cleanCNF p.1) eIn encCNF :=
    computableInPolyTime_cleanCNF.comp (fst encCNF encNat)
  have hlenU : ComputableInPolyTime (fun p : CNF ℕ × ℕ => (cleanCNF p.1).length) eIn encUnary :=
    (length_list (encClause encNat)).comp hclean
  have hvarsU : ComputableInPolyTime (fun p : CNF ℕ × ℕ => (cleanCNF p.1).vars.length)
      eIn encUnary :=
    (length_list encNat).comp ((CNF.computableInPolyTime_vars encNat).comp hclean)
  have hlenB : ComputableInPolyTime (fun p : CNF ℕ × ℕ => (cleanCNF p.1).length) eIn encNat :=
    unary_to_binary.comp hlenU
  have hstop : ComputableInPolyTime
      (fun p : CNF ℕ × ℕ =>
        decide (p.2 = 0 ∨ 2 * p.2 ≤ (cleanCNF p.1).length ∨ (cleanCNF p.1).length < p.2))
      eIn encBool := by
    have h1 := decide_eq' (snd encCNF encNat) (const 0)
    have h2 := binary_le' (binary_mul' (const 2) (snd encCNF encNat)) hlenB
    have h3 := binary_lt' hlenB (snd encCNF encNat)
    have h := bool_or.comp (h1.prod (bool_or.comp (h2.prod h3)))
    refine h.of_enc_eq fun p => congrArg _ ?_
    simp [Bool.decide_or]
  have hcount : ComputableInPolyTime count eIn encUnary :=
    ComputableInPolyTime.ite_decide hstop (const 0)
      (unary_add' (unary_add' hlenU hvarsU) (const 1))
  have hinit : ComputableInPolyTime init eIn eIn := hclean.prod (snd encCNF encNat)
  have hpoly : PolyBounded (fun p : CNF ℕ × ℕ => (eIn p).length)
      (fun p => 100 * ((eIn p).length + 1) ^ 3) :=
    PolyBounded.of_forall_le 100 3 fun _ => le_rfl
  have hiter := ComputableInPolyTime.iterate_spec
    (count := count) (init := init) (step := reduceIterStep)
    hcount hinit computableInPolyTime_reduceIterStep inv
    (fun p => ⟨wellFormedCNF_cleanCNF p.1, le_rfl, fun _ hv => hv, le_rfl⟩)
    (fun p i q _ ⟨hwf, hlen, hvars, hk⟩ => by
      unfold reduceIterStep
      split_ifs with hst
      · exact ⟨hwf, hlen, hvars, hk⟩
      · cases hr : reduceStep q.1 q.2 with
        | none => exact ⟨hwf, hlen, hvars, hk⟩
        | some q' =>
          obtain ⟨hwf', _, hk', hlen', hvars', _⟩ := reduceStep_sound hwf hr
          exact ⟨hwf', hlen'.trans hlen, fun v hv => hvars v (hvars' v hv), hk'.trans hk⟩)
    hpoly
    (fun p i q _ ⟨hwf, hlen, hvars, hk⟩ => by
      have hF : (encCNF q.1).length ≤ 25 * ((encCNF (cleanCNF p.1)).length + 1) ^ 3 :=
        length_encCNF_le_of_inv hwf hlen hvars
      have hclean_len : (encCNF (cleanCNF p.1)).length ≤ (encCNF p.1).length :=
        length_encCNF_cleanCNF_le p.1
      have hFL : (encCNF p.1).length ≤ (eIn p).length := length_le_encPair_left encCNF encNat p
      have hkL : (encNat q.2).length ≤ (eIn p).length :=
        (length_encNat_mono hk).trans (length_le_encPair_right encCNF encNat p)
      have hF' : (encCNF q.1).length ≤ 25 * ((eIn p).length + 1) ^ 3 :=
        hF.trans (Nat.mul_le_mul_left 25 (Nat.pow_le_pow_left (by omega) 3))
      change (encPair encCNF encNat q).length ≤ 100 * ((eIn p).length + 1) ^ 3
      rw [length_encPair]
      have h1 : 1 ≤ ((eIn p).length + 1) ^ 3 := Nat.one_le_pow 3 _ (Nat.succ_pos _)
      have hpow : (eIn p).length ≤ ((eIn p).length + 1) ^ 3 :=
        (Nat.le_succ _).trans (Nat.le_self_pow (by norm_num) _)
      omega)
  refine hiter.1.of_enc_eq fun p => congrArg _ ?_
  change (let F₀ := cleanCNF p.1
    if p.2 = 0 ∨ 2 * p.2 ≤ F₀.length ∨ F₀.length < p.2 then (F₀, p.2)
    else reduceLoop (F₀.length + F₀.vars.length + 1) F₀ p.2) = _
  dsimp only [count, init]
  split_ifs with hstop
  · rfl
  · exact reduceLoop_eq_iterate _ _ _

/-! ### Section 5.1 simplified-instance transformations and Boolean tester -/

/-- `flipLitIfSinglePos` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_flipLitIfSinglePos :
    ComputableInPolyTime (fun p : CNF ℕ × Literal ℕ => flipLitIfSinglePos p.1 p.2)
      (encPair encCNF (encPair encNat encBool)) (encPair encNat encBool) := by
  change ComputableInPolyTime
    (fun p : CNF ℕ × Literal ℕ => if litOcc p.1 (p.2.1, true) = 1 then p.2.negate else p.2)
    (encPair encCNF (encPair encNat encBool)) (encPair encNat encBool)
  fun_prop

/-- `flipToSimplified` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_flipToSimplified :
    ComputableInPolyTime flipToSimplified encCNF encCNF := by
  change ComputableInPolyTime (fun F : CNF ℕ => F.map (fun c => c.map (flipLitIfSinglePos F)))
    encCNF encCNF
  fun_prop

/-- `nonUnitClauses` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_nonUnitClauses :
    ComputableInPolyTime nonUnitClauses encCNF encCNF := by
  change ComputableInPolyTime (fun F : CNF ℕ => F.filter (fun c => decide (2 ≤ c.length)))
    encCNF encCNF
  fun_prop

/-- `varClauseSet` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_varClauseSet :
    ComputableInPolyTime (fun p : CNF ℕ × ℕ => varClauseSet p.1 p.2)
      (encPair encCNF encNat) (encList encNat) := by
  let eIn := encPair encCNF encNat
  have hnu : ComputableInPolyTime (fun p : CNF ℕ × ℕ => nonUnitClauses p.1) eIn encCNF :=
    computableInPolyTime_nonUnitClauses.comp (fst encCNF encNat)
  have hrangeU : ComputableInPolyTime
      (fun p : CNF ℕ × ℕ => List.range (nonUnitClauses p.1).length) eIn (encList encUnary) := by
    fun_prop
  have hfiltU : ComputableInPolyTime
      (fun p : CNF ℕ × ℕ =>
        (List.range (nonUnitClauses p.1).length).filter
          (fun j => decide ((p.2, true) ∈ (nonUnitClauses p.1).getD j [])))
      eIn (encList encUnary) :=
    filterWithInput hrangeU (by
      have hget : ComputableInPolyTime
          (fun q : (CNF ℕ × ℕ) × ℕ => (nonUnitClauses q.1.1).getD q.2 [])
          (encPair eIn encUnary) (encClause encNat) :=
        listGetDWithInput (hnu.comp (fst eIn encUnary)) (snd eIn encUnary) []
      have hlit : ComputableInPolyTime
          (fun q : (CNF ℕ × ℕ) × ℕ => (q.1.2, true))
          (encPair eIn encUnary) (encPair encNat encBool) :=
        ((snd encCNF encNat).comp (fst eIn encUnary)).prod (const true)
      fun_prop)
  have h := (ComputableInPolyTime.map unary_to_binary).comp hfiltU
  refine h.of_enc_eq fun p => congrArg _ ?_
  simp only [Function.comp_def, List.map_id']
  rfl

/-- `toSetSystem` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_toSetSystem :
    ComputableInPolyTime toSetSystem encCNF encSetSystem := by
  have hgroundU : ComputableInPolyTime
      (fun F : CNF ℕ => List.range (nonUnitClauses F).length) encCNF (encList encUnary) := by
    fun_prop
  have hground : ComputableInPolyTime
      (fun F : CNF ℕ => List.range (nonUnitClauses F).length) encCNF (encList encNat) := by
    have h := (ComputableInPolyTime.map unary_to_binary).comp hgroundU
    refine h.of_enc_eq fun F => congrArg _ ?_
    simp
  have hsets : ComputableInPolyTime
      (fun F : CNF ℕ => F.distinctVars.map (varClauseSet F)) encCNF encNatSetList :=
    mapWithInput (CNF.computableInPolyTime_distinctVars encNat) computableInPolyTime_varClauseSet
  exact (hground.prod hsets).of_enc_eq fun F => by
    rw [encSetSystem_apply]; rfl

/-- Executable Boolean decision procedure for `IsSimplified F`. -/
@[expose] def isSimplifiedBool (F : CNF ℕ) : Bool :=
  F.all (fun c => decide (c.eraseDups = c ∧ !c.isEmpty)) &&
  F.all (fun c => decide (c.length = 1 ∨ 4 ≤ c.length)) &&
  F.all (fun c => !(decide (c.length = 1) && (c.headD (0, false)).2)) &&
  F.distinctVars.all (fun x =>
    decide ((litOcc F (x, true) = 3 ∨ litOcc F (x, true) = 4) ∧
      litOcc F (x, false) = 1 ∧ [(x, false)] ∈ F))

private theorem eraseDups_eq_self_of_nodup {α : Type*} [BEq α] [LawfulBEq α]
    {l : List α} (h : l.Nodup) : l.eraseDups = l := by
  induction l with
  | nil => rfl
  | cons a r ih =>
    rw [List.nodup_cons] at h
    rw [List.eraseDups_cons]
    have hfilt : r.filter (fun b => !b == a) = r :=
      List.filter_eq_self.mpr fun b hb => by
        simp only [Bool.not_eq_true', beq_eq_false_iff_ne]
        exact fun e => h.1 (e ▸ hb)
    rw [hfilt, ih h.2]

/-- `isSimplifiedBool F = true` iff `IsSimplified F`. -/
theorem isSimplifiedBool_eq_true_iff (F : CNF ℕ) :
    isSimplifiedBool F = true ↔ IsSimplified F := by
  unfold isSimplifiedBool
  rw [isSimplified_iff]
  simp only [wellFormedCNF_iff, isSingleton_iff, Bool.and_eq_true, List.all_eq_true,
    decide_eq_true_eq, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not,
    List.isEmpty_eq_false_iff]
  constructor
  · rintro ⟨⟨⟨hwf, hlen⟩, hnopos⟩, hvars⟩
    refine ⟨fun c hc => ?_, fun x hmem => ?_, hlen, fun x hx => ?_⟩
    · obtain ⟨hed, hne⟩ := hwf c hc
      exact ⟨hed ▸ List.nodup_eraseDups c, hne⟩
    · rcases hnopos [(x, true)] hmem with h1 | h2
      · exact h1 rfl
      · simp at h2
    · have hxmem : x ∈ F.distinctVars := CNF.mem_distinctVars.mpr ((varDeg_pos_iff F x).mp hx)
      obtain ⟨h34, hf1, hu⟩ := hvars x hxmem
      exact ⟨h34, by omega, hf1, hu⟩
  · rintro ⟨hwf, hnopos, hlen, hvars⟩
    refine ⟨⟨⟨fun c hc => ?_, hlen⟩, fun c hc => ?_⟩, fun x hx => ?_⟩
    · obtain ⟨hnd, hne⟩ := hwf c hc
      exact ⟨eraseDups_eq_self_of_nodup hnd, hne⟩
    · by_cases h1 : c.length = 1
      · rcases c with _ | ⟨⟨v, b⟩, _ | _⟩ <;> simp at h1
        cases b with
        | false => exact Or.inr rfl
        | true => exact absurd hc (hnopos v)
      · exact Or.inl h1
    · have hpos : 0 < varDeg F x := (varDeg_pos_iff F x).mpr (CNF.mem_distinctVars.mp hx)
      obtain ⟨h34, _, hf1, hu⟩ := hvars x hpos
      exact ⟨h34, hf1, hu⟩

/-- `isSimplifiedBool` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_isSimplifiedBool :
    ComputableInPolyTime isSimplifiedBool encCNF encBool := by
  unfold isSimplifiedBool
  have h1 : ComputableInPolyTime
      (fun F : CNF ℕ => F.all (fun c => decide (c.eraseDups = c ∧ !c.isEmpty)))
      encCNF encBool := by fun_prop
  have h2 : ComputableInPolyTime
      (fun F : CNF ℕ => F.all (fun c => decide (c.length = 1 ∨ 4 ≤ c.length)))
      encCNF encBool := by fun_prop
  have h3 : ComputableInPolyTime
      (fun F : CNF ℕ => F.all (fun c => !(decide (c.length = 1) && (c.headD (0, false)).2)))
      encCNF encBool := by
    refine allWithInput id' ?_
    have hl : ComputableInPolyTime
        (fun p : CNF ℕ × Clause ℕ => decide (p.2.length = 1))
        (encPair encCNF (encClause encNat)) encBool := by fun_prop
    have hb : ComputableInPolyTime
        (fun p : CNF ℕ × Clause ℕ => (p.2.headD (0, false)).2)
        (encPair encCNF (encClause encNat)) encBool :=
      (snd encNat encBool).comp
        ((ComputableInPolyTime.headD (encA := encPair encNat encBool)
          (encL := encClause encNat) (0, false)).comp (snd encCNF (encClause encNat)))
    exact bool_not.comp (bool_and' hl hb)
  have h4 : ComputableInPolyTime
      (fun F : CNF ℕ => F.distinctVars.all (fun x =>
        decide ((litOcc F (x, true) = 3 ∨ litOcc F (x, true) = 4) ∧
          litOcc F (x, false) = 1 ∧ [(x, false)] ∈ F)))
      encCNF encBool :=
    allWithInput (CNF.computableInPolyTime_distinctVars encNat) (by fun_prop)
  exact bool_and' (bool_and' (bool_and' h1 h2) h3) h4

end Papers.arxiv_1503_02920
