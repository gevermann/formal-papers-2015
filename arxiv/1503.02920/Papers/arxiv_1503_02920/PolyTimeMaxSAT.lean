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

public import Papers.arxiv_1503_02920.PolyTimeSetCover
public import Papers.arxiv_1503_02920.PolyTimeMaxSATBranch
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Sum
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.OptionMatch
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary

/-!
# Unified Explicit-Stack MaxSAT + Set Cover Scheme (`maxSatScheme`)

This module defines the unified explicit-stack depth-first branching scheme `maxSatScheme` for
Jianer Chen and Chao Xu, *Dealing With 4-Variables by Resolution: An Improved MaxSAT Algorithm*
(`arXiv:1503.02920`). Nodes belong to `(CNF ℕ × ℕ) ⊕ SetSystem`:

* `Sum.inl (F, k)` runs `reduceAll F k` (kernelization + R-Rules 1–7), stops at trivial bases
  (`k' = 0`, `2 * k' ≤ m'`, `m' < k'`), branches via `branchStep` (B-Rules 1–14, stopping early as
  a Yes-leaf whenever any child reaches target `0`), or transitions at simplified instances to the
  Section 5.1 Yannakakis bound (`lemma_yana`) or the bounded-4 Set Cover subproblem `Sum.inr
  (toSetSystem (flipToSimplified F'))`.
* `Sum.inr S` delegates directly to `scScheme` (`PolyTimeSetCover`).

## Main definitions

* `Papers.arxiv_1503_02920.maxSatTrivialStop`, `maxSatInlIsLeaf`, `maxSatInlLeaf`,
  `maxSatInlNext`, `maxSatInlAbsorb`: components of the MaxSAT side of the unified scheme.
* `Papers.arxiv_1503_02920.maxSatScheme`: unified explicit-stack branching scheme.

## Main results

* `Papers.arxiv_1503_02920.maxSatScheme_leaf_polyTime`,
  `Papers.arxiv_1503_02920.maxSatScheme_polyTime`: polynomial-time Turing-machine certificates
  for every field of `maxSatScheme`.
-/

public section

namespace Papers.arxiv_1503_02920

open Cslib.Logic.PL Cslib.Complexity Cslib.Algorithms.StackRecursion
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-! ### Helper lemma for binary-indexed list lookup via `zipIdx` -/

private theorem find?_zipIdx_map_fst {α : Type*} (l : List α) (k n : ℕ) :
    ((l.zipIdx k).find? (fun e => decide (e.2 = n))).map Prod.fst =
      if k ≤ n then l[n - k]? else none := by
  induction l generalizing k with
  | nil => simp
  | cons a r ih =>
    rw [List.zipIdx_cons, List.find?_cons]
    by_cases hkn : k = n
    · subst hkn
      simp
    · have hne : decide (k = n) = false := decide_eq_false hkn
      simp only [hne, ih]
      split_ifs with h1 h2
      · have hsub : n - k = (n - (k + 1)) + 1 := by omega
        rw [hsub]; rfl
      · omega
      · omega
      · rfl

private theorem find?_zipIdx_elim {α β : Type*} (l : List α) (n : ℕ) (f : α → β) :
    ((l.zipIdx).find? (fun e => decide (e.2 = n))).elim none (fun e => some (f e.1)) =
      (l[n]?).map f := by
  have h := find?_zipIdx_map_fst l 0 n
  simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero] at h
  rw [← h]
  cases (l.zipIdx).find? (fun e => decide (e.2 = n)) <;> rfl

/-! ### Components of the unified MaxSAT + Set Cover scheme -/

/-- Trivial MaxSAT termination test: `k' = 0`, `2 * k' ≤ m'`, or `m' < k'`. -/
@[expose] def maxSatTrivialStop (F' : CNF ℕ) (k' : ℕ) : Bool :=
  decide (k' = 0 ∨ 2 * k' ≤ F'.length ∨ F'.length < k')

/-- Leaf predicate on MaxSAT nodes `Sum.inl (F, k)`. -/
@[expose] def maxSatInlIsLeaf (p : CNF ℕ × ℕ) : Bool :=
  let r := reduceAll p.1 p.2
  if maxSatTrivialStop r.1 r.2 then true
  else match branchStep r.1 r.2 with
    | some bs => bs.any (fun b => decide (b.2 = 0))
    | none =>
      let Fs := flipToSimplified r.1
      decide (3658 * r.2 ≤ 1000 * (2 * Fs.length + Fs.numVars))

/-- Leaf value on MaxSAT nodes `Sum.inl (F, k)` (`some 1` = Yes, `some 0` = No). -/
@[expose] def maxSatInlLeaf (p : CNF ℕ × ℕ) : Option ℕ :=
  let r := reduceAll p.1 p.2
  if r.2 = 0 ∨ 2 * r.2 ≤ r.1.length then some 1
  else if r.1.length < r.2 then some 0
  else some 1

/-- Child generator on MaxSAT nodes `Sum.inl (F, k)`. -/
@[expose] def maxSatInlNext (p : CNF ℕ × ℕ) (a : ℕ × Option ℕ) :
    Option ((CNF ℕ × ℕ) ⊕ SetSystem) :=
  let r := reduceAll p.1 p.2
  match branchStep r.1 r.2 with
  | some bs => (bs[a.1]?).map Sum.inl
  | none =>
    if a.1 == 0 then some (Sum.inr (toSetSystem (flipToSimplified r.1)))
    else none

/-- Child-result absorption on MaxSAT nodes `Sum.inl (F, k)`. -/
@[expose] def maxSatInlAbsorb (p : CNF ℕ × ℕ) (a : ℕ × Option ℕ) (y : Option ℕ) :
    ℕ × Option ℕ :=
  let r := reduceAll p.1 p.2
  match branchStep r.1 r.2 with
  | some _ =>
    (a.1 + 1, if a.2 == some 1 || y == some 1 then some 1 else some 0)
  | none =>
    (1, match y with
      | none => some 0
      | some t => if decide (t ≤ r.1.length - r.2) then some 1 else some 0)

/-- Unified explicit-stack depth-first scheme combining Section 2–4 MaxSAT reduction/branching
with Section 5.1 simplified-instance Set Cover delegation (`scScheme`). -/
@[expose] def maxSatScheme :
    Scheme ((CNF ℕ × ℕ) ⊕ SetSystem) (ℕ × Option ℕ) (Option ℕ) where
  isLeaf := Sum.elim maxSatInlIsLeaf scScheme.isLeaf
  leaf := Sum.elim maxSatInlLeaf scScheme.leaf
  start := Sum.elim (fun _ => (0, some 0)) scScheme.start
  next x a := x.elim (fun p => maxSatInlNext p a) (fun S => (scScheme.next S a).map Sum.inr)
  absorb x a y := x.elim (fun p => maxSatInlAbsorb p a y) (fun S => scScheme.absorb S a y)
  finish x a := x.elim (fun _ => a.2) (fun S => scScheme.finish S a)

/-! ### Polynomial-time certificates for `maxSatScheme` -/

private theorem computableInPolyTime_maxSatTrivialStop :
    ComputableInPolyTime (fun p : CNF ℕ × ℕ => maxSatTrivialStop p.1 p.2)
      (encPair encCNF encNat) encBool := by
  let eIn := encPair encCNF encNat
  have hlenB : ComputableInPolyTime (fun p : CNF ℕ × ℕ => p.1.length) eIn encNat :=
    unary_to_binary.comp ((length_list (encClause encNat)).comp (fst encCNF encNat))
  have h1 := decide_eq' (snd encCNF encNat) (const 0)
  have h2 := binary_le' (binary_mul' (const 2) (snd encCNF encNat)) hlenB
  have h3 := binary_lt' hlenB (snd encCNF encNat)
  have h := bool_or.comp (h1.prod (bool_or.comp (h2.prod h3)))
  refine h.of_enc_eq fun p => congrArg _ ?_
  unfold maxSatTrivialStop
  simp [Bool.decide_or]

private theorem computableInPolyTime_maxSatInlIsLeaf :
    ComputableInPolyTime maxSatInlIsLeaf (encPair encCNF encNat) encBool := by
  let eIn := encPair encCNF encNat
  let eBs := encList (encPair encCNF encNat)
  have hred := computableInPolyTime_reduceAll
  have htriv : ComputableInPolyTime
      (fun p : CNF ℕ × ℕ => maxSatTrivialStop (reduceAll p.1 p.2).1 (reduceAll p.1 p.2).2)
      eIn encBool :=
    computableInPolyTime_maxSatTrivialStop.comp hred
  have hbr : ComputableInPolyTime
      (fun p : CNF ℕ × ℕ => branchStep (reduceAll p.1 p.2).1 (reduceAll p.1 p.2).2)
      eIn (encOption eBs) :=
    computableInPolyTime_branchStep.comp hred
  have hyana : ComputableInPolyTime
      (fun p : CNF ℕ × ℕ =>
        let Fs := flipToSimplified (reduceAll p.1 p.2).1
        decide (3658 * (reduceAll p.1 p.2).2 ≤ 1000 * (2 * Fs.length + Fs.numVars)))
      eIn encBool := by
    have hFs : ComputableInPolyTime
        (fun p : CNF ℕ × ℕ => flipToSimplified (reduceAll p.1 p.2).1) eIn encCNF :=
      computableInPolyTime_flipToSimplified.comp ((fst encCNF encNat).comp hred)
    have hlenB : ComputableInPolyTime
        (fun p : CNF ℕ × ℕ => (flipToSimplified (reduceAll p.1 p.2).1).length) eIn encNat :=
      unary_to_binary.comp ((length_list (encClause encNat)).comp hFs)
    have hnvB : ComputableInPolyTime
        (fun p : CNF ℕ × ℕ => (flipToSimplified (reduceAll p.1 p.2).1).numVars) eIn encNat :=
      unary_to_binary.comp ((CNF.computableInPolyTime_numVars encNat).comp hFs)
    have hk' : ComputableInPolyTime (fun p : CNF ℕ × ℕ => (reduceAll p.1 p.2).2) eIn encNat :=
      (snd encCNF encNat).comp hred
    dsimp only
    exact binary_le' (binary_mul' (const 3658) hk')
      (binary_mul' (const 1000) (binary_add' (binary_mul' (const 2) hlenB) hnvB))
  have hany : ComputableInPolyTime
      (fun q : (CNF ℕ × ℕ) × List (CNF ℕ × ℕ) => q.2.any (fun b => decide (b.2 = 0)))
      (encPair eIn eBs) encBool := by
    fun_prop
  have hbrCase := optionElimWithInput
    (body := fun (_ : CNF ℕ × ℕ) (bs : List (CNF ℕ × ℕ)) => bs.any (fun b => decide (b.2 = 0)))
    hbr hyana hany
  have h := ComputableInPolyTime.ite (encC := encBool) htriv (const true) hbrCase
  refine h.of_enc_eq fun p => congrArg _ ?_
  unfold maxSatInlIsLeaf
  dsimp only
  split_ifs with hstop
  · rfl
  · cases branchStep (reduceAll p.1 p.2).1 (reduceAll p.1 p.2).2 <;> rfl

private theorem computableInPolyTime_maxSatInlLeaf :
    ComputableInPolyTime maxSatInlLeaf (encPair encCNF encNat) (encOption encNat) := by
  let eIn := encPair encCNF encNat
  have hred := computableInPolyTime_reduceAll
  have hlenB : ComputableInPolyTime (fun p : CNF ℕ × ℕ => (reduceAll p.1 p.2).1.length)
      eIn encNat :=
    unary_to_binary.comp ((length_list (encClause encNat)).comp ((fst encCNF encNat).comp hred))
  have hk' : ComputableInPolyTime (fun p : CNF ℕ × ℕ => (reduceAll p.1 p.2).2) eIn encNat :=
    (snd encCNF encNat).comp hred
  have hcond1 : ComputableInPolyTime
      (fun p : CNF ℕ × ℕ =>
        decide ((reduceAll p.1 p.2).2 = 0 ∨
          2 * (reduceAll p.1 p.2).2 ≤ (reduceAll p.1 p.2).1.length))
      eIn encBool := by
    have h := bool_or.comp
      ((decide_eq' hk' (const 0)).prod (binary_le' (binary_mul' (const 2) hk') hlenB))
    refine h.of_enc_eq fun p => congrArg _ ?_
    simp [Bool.decide_or]
  have hcond2 : ComputableInPolyTime
      (fun p : CNF ℕ × ℕ => decide ((reduceAll p.1 p.2).1.length < (reduceAll p.1 p.2).2))
      eIn encBool :=
    binary_lt' hlenB hk'
  have h : ComputableInPolyTime
      (fun p : CNF ℕ × ℕ =>
        if (reduceAll p.1 p.2).2 = 0 ∨ 2 * (reduceAll p.1 p.2).2 ≤ (reduceAll p.1 p.2).1.length
        then some 1
        else if (reduceAll p.1 p.2).1.length < (reduceAll p.1 p.2).2 then some 0 else some 1)
      eIn (encOption encNat) :=
    ComputableInPolyTime.ite_decide hcond1 (const (some 1))
      (ComputableInPolyTime.ite_decide hcond2 (const (some 0)) (const (some 1)))
  refine h.of_enc_eq fun p => congrArg _ ?_
  unfold maxSatInlLeaf
  rfl

private theorem computableInPolyTime_maxSatInlNext :
    ComputableInPolyTime
      (fun q : (CNF ℕ × ℕ) × (ℕ × Option ℕ) => maxSatInlNext q.1 q.2)
      (encPair (encPair encCNF encNat) (encPair encNat (encOption encNat)))
      (encOption (encSum (encPair encCNF encNat) encSetSystem)) := by
  let eP := encPair encCNF encNat
  let eA := encPair encNat (encOption encNat)
  let eIn := encPair eP eA
  let eN := encSum eP encSetSystem
  let eBs := encList eP
  have hred : ComputableInPolyTime
      (fun q : (CNF ℕ × ℕ) × (ℕ × Option ℕ) => reduceAll q.1.1 q.1.2) eIn eP :=
    computableInPolyTime_reduceAll.comp (fst eP eA)
  have hbr : ComputableInPolyTime
      (fun q : (CNF ℕ × ℕ) × (ℕ × Option ℕ) =>
        branchStep (reduceAll q.1.1 q.1.2).1 (reduceAll q.1.1 q.1.2).2)
      eIn (encOption eBs) :=
    computableInPolyTime_branchStep.comp hred
  have hnone : ComputableInPolyTime
      (fun q : (CNF ℕ × ℕ) × (ℕ × Option ℕ) =>
        if q.2.1 == 0 then
          some (Sum.inr (toSetSystem (flipToSimplified (reduceAll q.1.1 q.1.2).1)))
        else none)
      eIn (encOption eN) :=
    ComputableInPolyTime.ite (encC := encBool)
      (ComputableInPolyTime.beq ((fst encNat (encOption encNat)).comp (snd eP eA)) (const 0))
      ((optionSome eN).comp ((sumInr eP encSetSystem).comp
        (computableInPolyTime_toSetSystem.comp
          (computableInPolyTime_flipToSimplified.comp ((fst encCNF encNat).comp hred)))))
      (const none)
  have hfind : ComputableInPolyTime
      (fun w : ((CNF ℕ × ℕ) × (ℕ × Option ℕ)) × List (CNF ℕ × ℕ) =>
        w.2.zipIdx.find? (fun e => decide (e.2 = w.1.2.1)))
      (encPair eIn eBs) (encOption (encPair eP encUnary)) :=
    findWithInput ((zipIdx eP).comp (snd eIn eBs))
      (decide_eq'
        (unary_to_binary.comp
          ((snd eP encUnary).comp (snd (encPair eIn eBs) (encPair eP encUnary))))
        ((fst encNat (encOption encNat)).comp
          ((snd eP eA).comp ((fst eIn eBs).comp (fst (encPair eIn eBs) (encPair eP encUnary))))))
  have hbody := optionElimWithInput
    (body := fun (_ : ((CNF ℕ × ℕ) × (ℕ × Option ℕ)) × List (CNF ℕ × ℕ))
        (e : (CNF ℕ × ℕ) × ℕ) => some (Sum.inl e.1))
    hfind (const none)
    (by
      simpa only [Function.comp_def] using
        (optionSome eN).comp ((sumInl eP encSetSystem).comp
          ((fst eP encUnary).comp (snd (encPair eIn eBs) (encPair eP encUnary)))))
  have h := optionElimWithInput
    (body := fun (q : (CNF ℕ × ℕ) × (ℕ × Option ℕ)) (bs : List (CNF ℕ × ℕ)) =>
      (bs.zipIdx.find? (fun e => decide (e.2 = q.2.1))).elim none fun e => some (Sum.inl e.1))
    hbr hnone hbody
  refine h.of_enc_eq fun q => congrArg _ ?_
  unfold maxSatInlNext
  dsimp only
  cases branchStep (reduceAll q.1.1 q.1.2).1 (reduceAll q.1.1 q.1.2).2 with
  | none => rfl
  | some bs => exact (find?_zipIdx_elim bs q.2.1 Sum.inl).symm

private theorem computableInPolyTime_maxSatInlAbsorb :
    ComputableInPolyTime
      (fun q : ((CNF ℕ × ℕ) × (ℕ × Option ℕ)) × Option ℕ => maxSatInlAbsorb q.1.1 q.1.2 q.2)
      (encPair (encPair (encPair encCNF encNat) (encPair encNat (encOption encNat)))
        (encOption encNat))
      (encPair encNat (encOption encNat)) := by
  let eP := encPair encCNF encNat
  let eA := encPair encNat (encOption encNat)
  let eIn := encPair (encPair eP eA) (encOption encNat)
  let eBs := encList eP
  have hred : ComputableInPolyTime
      (fun q : ((CNF ℕ × ℕ) × (ℕ × Option ℕ)) × Option ℕ => reduceAll q.1.1.1 q.1.1.2) eIn eP :=
    computableInPolyTime_reduceAll.comp ((fst eP eA).comp (fst (encPair eP eA) (encOption encNat)))
  have hbr : ComputableInPolyTime
      (fun q : ((CNF ℕ × ℕ) × (ℕ × Option ℕ)) × Option ℕ =>
        branchStep (reduceAll q.1.1.1 q.1.1.2).1 (reduceAll q.1.1.1 q.1.1.2).2)
      eIn (encOption eBs) :=
    computableInPolyTime_branchStep.comp hred
  have hlenB : ComputableInPolyTime
      (fun q : ((CNF ℕ × ℕ) × (ℕ × Option ℕ)) × Option ℕ => (reduceAll q.1.1.1 q.1.1.2).1.length)
      eIn encNat :=
    unary_to_binary.comp ((length_list (encClause encNat)).comp ((fst encCNF encNat).comp hred))
  have hk' : ComputableInPolyTime
      (fun q : ((CNF ℕ × ℕ) × (ℕ × Option ℕ)) × Option ℕ => (reduceAll q.1.1.1 q.1.1.2).2)
      eIn encNat :=
    (snd encCNF encNat).comp hred
  have hnoneVal : ComputableInPolyTime
      (fun q : ((CNF ℕ × ℕ) × (ℕ × Option ℕ)) × Option ℕ =>
        q.2.elim (some 0) fun t =>
          if decide (t ≤ (reduceAll q.1.1.1 q.1.1.2).1.length - (reduceAll q.1.1.1 q.1.1.2).2)
          then some 1 else some 0)
      eIn (encOption encNat) :=
    optionElimWithInput
      (body := fun (q : ((CNF ℕ × ℕ) × (ℕ × Option ℕ)) × Option ℕ) (t : ℕ) =>
        if decide (t ≤ (reduceAll q.1.1.1 q.1.1.2).1.length - (reduceAll q.1.1.1 q.1.1.2).2)
        then some 1 else some 0)
      (snd (encPair eP eA) (encOption encNat))
      (const (some 0))
      (ComputableInPolyTime.ite (encC := encBool)
        (binary_le' (snd eIn encNat)
          (binary_sub' (hlenB.comp (fst eIn encNat)) (hk'.comp (fst eIn encNat))))
        (const (some 1)) (const (some 0)))
  have hnone : ComputableInPolyTime
      (fun q : ((CNF ℕ × ℕ) × (ℕ × Option ℕ)) × Option ℕ =>
        (1, q.2.elim (some 0) fun t =>
          if decide (t ≤ (reduceAll q.1.1.1 q.1.1.2).1.length - (reduceAll q.1.1.1 q.1.1.2).2)
          then some 1 else some 0))
      eIn eA :=
    (const 1).prod hnoneVal
  have hsome : ComputableInPolyTime
      (fun w : (((CNF ℕ × ℕ) × (ℕ × Option ℕ)) × Option ℕ) × List (CNF ℕ × ℕ) =>
        (w.1.1.2.1 + 1, if w.1.1.2.2 == some 1 || w.1.2 == some 1 then some 1 else some 0))
      (encPair eIn eBs) eA := by
    have hidx : ComputableInPolyTime
        (fun w : (((CNF ℕ × ℕ) × (ℕ × Option ℕ)) × Option ℕ) × List (CNF ℕ × ℕ) => w.1.1.2.1)
        (encPair eIn eBs) encNat := by
      simpa only [Function.comp_def] using
        (fst encNat (encOption encNat)).comp
          ((snd eP eA).comp ((fst (encPair eP eA) (encOption encNat)).comp (fst eIn eBs)))
    have ha2 : ComputableInPolyTime
        (fun w : (((CNF ℕ × ℕ) × (ℕ × Option ℕ)) × Option ℕ) × List (CNF ℕ × ℕ) => w.1.1.2.2)
        (encPair eIn eBs) (encOption encNat) := by
      simpa only [Function.comp_def] using
        (snd encNat (encOption encNat)).comp
          ((snd eP eA).comp ((fst (encPair eP eA) (encOption encNat)).comp (fst eIn eBs)))
    have hy : ComputableInPolyTime
        (fun w : (((CNF ℕ × ℕ) × (ℕ × Option ℕ)) × Option ℕ) × List (CNF ℕ × ℕ) => w.1.2)
        (encPair eIn eBs) (encOption encNat) := by
      simpa only [Function.comp_def] using
        (snd (encPair eP eA) (encOption encNat)).comp (fst eIn eBs)
    exact (binary_add' hidx (const 1)).prod
      (ComputableInPolyTime.ite (encC := encBool)
        (bool_or.comp ((ComputableInPolyTime.beq ha2 (const (some 1))).prod
          (ComputableInPolyTime.beq hy (const (some 1)))))
        (const (some 1)) (const (some 0)))
  have h := optionElimWithInput
    (body := fun (q : ((CNF ℕ × ℕ) × (ℕ × Option ℕ)) × Option ℕ) (_ : List (CNF ℕ × ℕ)) =>
      (q.1.2.1 + 1, if q.1.2.2 == some 1 || q.2 == some 1 then some 1 else some 0))
    hbr hnone hsome
  refine h.of_enc_eq fun q => congrArg _ ?_
  unfold maxSatInlAbsorb
  dsimp only
  cases branchStep (reduceAll q.1.1.1 q.1.1.2).1 (reduceAll q.1.1.1 q.1.1.2).2 with
  | some bs => rfl
  | none =>
    dsimp only [Option.elim]
    cases q.2 <;> rfl

/-- `maxSatScheme.leaf` is polynomial-time. -/
theorem maxSatScheme_leaf_polyTime :
    ComputableInPolyTime maxSatScheme.leaf
      (encSum (encPair encCNF encNat) encSetSystem) (encOption encNat) :=
  sumElim computableInPolyTime_maxSatInlLeaf scScheme_leaf_polyTime

/-- All non-leaf components of `maxSatScheme` are polynomial-time. -/
theorem maxSatScheme_polyTime :
    maxSatScheme.PolyTime (encSum (encPair encCNF encNat) encSetSystem)
      (encPair encNat (encOption encNat)) (encOption encNat) := by
  let eP := encPair encCNF encNat
  let eN := encSum eP encSetSystem
  let eA := encPair encNat (encOption encNat)
  let eY := encOption encNat
  refine
    { isLeaf := sumElim computableInPolyTime_maxSatInlIsLeaf scScheme_polyTime.isLeaf
      start := sumElim ((const 0).prod (const (some 0))) scScheme_polyTime.start
      next := ?_
      absorb := ?_
      finish := ?_ }
  · -- next
    have hL : ComputableInPolyTime
        (fun q : (((CNF ℕ × ℕ) ⊕ SetSystem) × (ℕ × Option ℕ)) × (CNF ℕ × ℕ) =>
          maxSatInlNext q.2 q.1.2)
        (encPair (encPair eN eA) eP) (encOption eN) := by
      simpa only [Function.comp_def] using computableInPolyTime_maxSatInlNext.comp
        ((snd (encPair eN eA) eP).prod ((snd eN eA).comp (fst (encPair eN eA) eP)))
    have hRsc : ComputableInPolyTime
        (fun q : (((CNF ℕ × ℕ) ⊕ SetSystem) × (ℕ × Option ℕ)) × SetSystem =>
          scScheme.next q.2 q.1.2)
        (encPair (encPair eN eA) encSetSystem) (encOption encSetSystem) := by
      simpa only [Function.comp_def] using scScheme_polyTime.next.comp
        ((snd (encPair eN eA) encSetSystem).prod
          ((snd eN eA).comp (fst (encPair eN eA) encSetSystem)))
    have hR : ComputableInPolyTime
        (fun q : (((CNF ℕ × ℕ) ⊕ SetSystem) × (ℕ × Option ℕ)) × SetSystem =>
          (scScheme.next q.2 q.1.2).map Sum.inr)
        (encPair (encPair eN eA) encSetSystem) (encOption eN) := by
      have hm := optionElimWithInput
        (body := fun (_ : (((CNF ℕ × ℕ) ⊕ SetSystem) × (ℕ × Option ℕ)) × SetSystem)
            (T : SetSystem) => some (Sum.inr T))
        hRsc (const none)
        (by
          simpa only [Function.comp_def] using
            (optionSome eN).comp ((sumInr eP encSetSystem).comp (snd _ encSetSystem)))
      refine hm.of_enc_eq fun q => congrArg _ ?_
      cases scScheme.next q.2 q.1.2 <;> rfl
    exact sumElimWithInput
      (left := fun (q : ((CNF ℕ × ℕ) ⊕ SetSystem) × (ℕ × Option ℕ)) (p : CNF ℕ × ℕ) =>
        maxSatInlNext p q.2)
      (right := fun (q : ((CNF ℕ × ℕ) ⊕ SetSystem) × (ℕ × Option ℕ)) (S : SetSystem) =>
        (scScheme.next S q.2).map Sum.inr)
      (fst eN eA) hL hR
  · -- absorb
    have hL : ComputableInPolyTime
        (fun q : ((((CNF ℕ × ℕ) ⊕ SetSystem) × (ℕ × Option ℕ)) × Option ℕ) × (CNF ℕ × ℕ) =>
          maxSatInlAbsorb q.2 q.1.1.2 q.1.2)
        (encPair (encPair (encPair eN eA) eY) eP) eA := by
      simpa only [Function.comp_def] using computableInPolyTime_maxSatInlAbsorb.comp
        (((snd _ eP).prod
          ((snd eN eA).comp ((fst (encPair eN eA) eY).comp (fst _ eP)))).prod
          ((snd (encPair eN eA) eY).comp (fst _ eP)))
    have hR : ComputableInPolyTime
        (fun q : ((((CNF ℕ × ℕ) ⊕ SetSystem) × (ℕ × Option ℕ)) × Option ℕ) × SetSystem =>
          scScheme.absorb q.2 q.1.1.2 q.1.2)
        (encPair (encPair (encPair eN eA) eY) encSetSystem) eA := by
      simpa only [Function.comp_def] using scScheme_polyTime.absorb.comp
        (((snd _ encSetSystem).prod
          ((snd eN eA).comp ((fst (encPair eN eA) eY).comp (fst _ encSetSystem)))).prod
          ((snd (encPair eN eA) eY).comp (fst _ encSetSystem)))
    exact sumElimWithInput
      (left := fun (q : (((CNF ℕ × ℕ) ⊕ SetSystem) × (ℕ × Option ℕ)) × Option ℕ) (p : CNF ℕ × ℕ) =>
        maxSatInlAbsorb p q.1.2 q.2)
      (right := fun (q : (((CNF ℕ × ℕ) ⊕ SetSystem) × (ℕ × Option ℕ)) × Option ℕ) (S : SetSystem) =>
        scScheme.absorb S q.1.2 q.2)
      ((fst eN eA).comp (fst (encPair eN eA) eY)) hL hR
  · -- finish
    have hL : ComputableInPolyTime
        (fun q : (((CNF ℕ × ℕ) ⊕ SetSystem) × (ℕ × Option ℕ)) × (CNF ℕ × ℕ) => q.1.2.2)
        (encPair (encPair eN eA) eP) eY := by
      simpa only [Function.comp_def] using
        (snd encNat eY).comp ((snd eN eA).comp (fst (encPair eN eA) eP))
    have hR : ComputableInPolyTime
        (fun q : (((CNF ℕ × ℕ) ⊕ SetSystem) × (ℕ × Option ℕ)) × SetSystem =>
          scScheme.finish q.2 q.1.2)
        (encPair (encPair eN eA) encSetSystem) eY := by
      simpa only [Function.comp_def] using scScheme_polyTime.finish.comp
        ((snd (encPair eN eA) encSetSystem).prod
          ((snd eN eA).comp (fst (encPair eN eA) encSetSystem)))
    exact sumElimWithInput
      (left := fun (q : ((CNF ℕ × ℕ) ⊕ SetSystem) × (ℕ × Option ℕ)) (_ : CNF ℕ × ℕ) => q.2.2)
      (right := fun (q : ((CNF ℕ × ℕ) ⊕ SetSystem) × (ℕ × Option ℕ)) (S : SetSystem) =>
        scScheme.finish S q.2)
      (fst eN eA) hL hR

theorem maxSatScheme_isLeaf_inl (p : CNF ℕ × ℕ) :
    maxSatScheme.isLeaf (Sum.inl p) = maxSatInlIsLeaf p := rfl

theorem maxSatScheme_isLeaf_inr (S : SetSystem) :
    maxSatScheme.isLeaf (Sum.inr S) = scScheme.isLeaf S := rfl

theorem maxSatScheme_leaf_inl (p : CNF ℕ × ℕ) :
    maxSatScheme.leaf (Sum.inl p) = maxSatInlLeaf p := rfl

theorem maxSatScheme_leaf_inr (S : SetSystem) :
    maxSatScheme.leaf (Sum.inr S) = scScheme.leaf S := rfl

theorem maxSatScheme_start_inl (p : CNF ℕ × ℕ) :
    maxSatScheme.start (Sum.inl p) = (0, some 0) := rfl

theorem maxSatScheme_start_inr (S : SetSystem) :
    maxSatScheme.start (Sum.inr S) = scScheme.start S := rfl

theorem maxSatScheme_next_inl (p : CNF ℕ × ℕ) (a : ℕ × Option ℕ) :
    maxSatScheme.next (Sum.inl p) a = maxSatInlNext p a := rfl

theorem maxSatScheme_next_inr (S : SetSystem) (a : ℕ × Option ℕ) :
    maxSatScheme.next (Sum.inr S) a = (scScheme.next S a).map Sum.inr := rfl

theorem maxSatScheme_absorb_inl (p : CNF ℕ × ℕ) (a : ℕ × Option ℕ) (y : Option ℕ) :
    maxSatScheme.absorb (Sum.inl p) a y = maxSatInlAbsorb p a y := rfl

theorem maxSatScheme_absorb_inr (S : SetSystem) (a : ℕ × Option ℕ) (y : Option ℕ) :
    maxSatScheme.absorb (Sum.inr S) a y = scScheme.absorb S a y := rfl

theorem maxSatScheme_finish_inl (p : CNF ℕ × ℕ) (a : ℕ × Option ℕ) :
    maxSatScheme.finish (Sum.inl p) a = a.2 := rfl

theorem maxSatScheme_finish_inr (S : SetSystem) (a : ℕ × Option ℕ) :
    maxSatScheme.finish (Sum.inr S) a = scScheme.finish S a := rfl

theorem maxSatTrivialStop_eq (F' : CNF ℕ) (k' : ℕ) :
    maxSatTrivialStop F' k' = decide (k' = 0 ∨ 2 * k' ≤ F'.length ∨ F'.length < k') := rfl

theorem maxSatInlIsLeaf_eq (p : CNF ℕ × ℕ) :
    maxSatInlIsLeaf p =
      let r := reduceAll p.1 p.2
      if maxSatTrivialStop r.1 r.2 then true
      else match branchStep r.1 r.2 with
        | some bs => bs.any (fun b => decide (b.2 = 0))
        | none =>
          let Fs := flipToSimplified r.1
          decide (3658 * r.2 ≤ 1000 * (2 * Fs.length + Fs.numVars)) := rfl

theorem maxSatInlLeaf_eq (p : CNF ℕ × ℕ) :
    maxSatInlLeaf p =
      let r := reduceAll p.1 p.2
      if r.2 = 0 ∨ 2 * r.2 ≤ r.1.length then some 1
      else if r.1.length < r.2 then some 0
      else some 1 := rfl

theorem maxSatInlNext_eq (p : CNF ℕ × ℕ) (a : ℕ × Option ℕ) :
    maxSatInlNext p a =
      let r := reduceAll p.1 p.2
      match branchStep r.1 r.2 with
      | some bs => (bs[a.1]?).map Sum.inl
      | none =>
        if a.1 == 0 then some (Sum.inr (toSetSystem (flipToSimplified r.1)))
        else none := rfl

theorem maxSatInlAbsorb_eq (p : CNF ℕ × ℕ) (a : ℕ × Option ℕ) (y : Option ℕ) :
    maxSatInlAbsorb p a y =
      let r := reduceAll p.1 p.2
      match branchStep r.1 r.2 with
      | some _ =>
        (a.1 + 1, if a.2 == some 1 || y == some 1 then some 1 else some 0)
      | none =>
        (1, match y with
          | none => some 0
          | some t => if decide (t ≤ r.1.length - r.2) then some 1 else some 0) := rfl

end Papers.arxiv_1503_02920
