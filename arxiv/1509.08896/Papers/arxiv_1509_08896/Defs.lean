/-
Copyright (c) 2026 FormalPapers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Holden Lee, "Quadratic polynomials of small
   modulus cannot represent OR", arXiv:1509.08896, https://arxiv.org/abs/1509.08896. Original
   paper copyright (c) 2015 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Foundations.BooleanAnalysis.LowDegree
public import CslibFrontier.Foundations.Data.BitString.Sign
public import CslibFrontier.Foundations.Data.BitString.Threshold
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.MvPolynomial.Basic

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Find
import Mathlib.GroupTheory.FiniteAbelian.Basic

/-!
# Definitions for "Quadratic polynomials of small modulus cannot represent OR"

This file introduces the core definitions from Holden Lee, *"Quadratic polynomials of small modulus
cannot represent OR"* (`arXiv:1509.08896`), built directly on canonical `Mathlib`, `Cslib`, and
`CslibFrontier` carriers:

* `Cslib.BitString`, `Cslib.BooleanFunction`, `Cslib.threshold n 1` (the `n`-bit `OR` function),
  `Cslib.BitString.bitVal`, and `Cslib.BitString.lowDegree` for Boolean functions and low-degree
  polynomials modulo `m`.
* `ZMod.stdAddChar` for the canonical additive character `e_m(j) = exp(2πi j / m)`.

## Main definitions

* `Papers.arxiv_1509_08896.orFunc`: the `n`-bit Boolean OR function (`Cslib.threshold n 1`).
* `Papers.arxiv_1509_08896.WeaklyRepresents`, `Papers.arxiv_1509_08896.weakDegree`:
  weak polynomial representation modulo `m` and weak degree `Δ(g, m)` (Definition 1.1).
* `Papers.arxiv_1509_08896.groupRank`: minimal number of cyclic factors `ZMod (m i)` in a product
  decomposition of an abelian group `G` (Definition A.1).
* `Papers.arxiv_1509_08896.colSpace`, `Papers.arxiv_1509_08896.rowSpace`,
  `Papers.arxiv_1509_08896.matrixRank`, `Papers.arxiv_1509_08896.matrixRowRank`:
  column space, row space, and rank of a matrix over `ZMod m` (Definition A.1).
* `Papers.arxiv_1509_08896.polyRank`, `Papers.arxiv_1509_08896.boolRank`:
  polynomial rank and Boolean rank of functions modulo `m` (Definition 3.1 / Definition A.1).
* `Papers.arxiv_1509_08896.quadForm`: quadratic form `x ↦ x ⬝ᵥ (A *ᵥ x)` of a matrix `A`.
* `Papers.arxiv_1509_08896.davenportConst`: the Davenport constant `d(G)` of a finite abelian
  group `G` (Definition 3.4).
* `Papers.arxiv_1509_08896.IsDiagonalRigid`, `Papers.arxiv_1509_08896.diagRigidity`:
  diagonal rigidity of a square matrix over `ZMod m` (Definition 4.2).
* `Papers.arxiv_1509_08896.degreeRank`: degree-`d` rank of a function on `R^n`
  (Section 6, Green–Tao Definition 1.5).
-/

public section

namespace Papers.arxiv_1509_08896

open Finset
open scoped DirectSum Matrix

/-! ### 1. Boolean OR, weak representation, and weak degree (Definition 1.1) -/

/-- The `n`-bit Boolean `OR` function, defined directly as `Cslib.threshold n 1`. -/
abbrev orFunc (n : ℕ) : Cslib.BooleanFunction n := Cslib.threshold n 1

/-- The cardinality of the `n`-dimensional Boolean cube `{0, 1}^n` is `2^n`. -/
theorem card_bitString (n : ℕ) : Fintype.card (Cslib.BitString n) = 2 ^ n := by
  change Fintype.card (Fin n → Bool) = 2 ^ n
  simp [Fintype.card_bool, Fintype.card_fin]

/-- Embed a bitstring `x : Cslib.BitString n` into `Fin n → R` via `0`/`1` (`bitVal`). -/
@[expose] def bitVec (R : Type*) [CommRing R] {n : ℕ} (x : Cslib.BitString n) : Fin n → R :=
  fun i => Cslib.BitString.bitVal R (x i)

theorem bitVec_apply (R : Type*) [CommRing R] {n : ℕ} (x : Cslib.BitString n) (i : Fin n) :
    bitVec R x i = Cslib.BitString.bitVal R (x i) := rfl

/-- A function `f : Cslib.BitString n → ZMod m` weakly represents a Boolean function `g` modulo `m`
if there exists a set `A ⊆ ZMod m` such that `g x = false ↔ f x ∈ A` for all `x ∈ {0, 1}^n`
(Definition 1.1, `df:1`). -/
@[expose] def WeaklyRepresents {n m : ℕ} (f : Cslib.BitString n → ZMod m)
    (g : Cslib.BooleanFunction n) : Prop :=
  ∃ A : Set (ZMod m), ∀ x : Cslib.BitString n, g x = false ↔ f x ∈ A

theorem weaklyRepresents_iff_disjoint_images {n m : ℕ} (f : Cslib.BitString n → ZMod m)
    (g : Cslib.BooleanFunction n) :
    WeaklyRepresents f g ↔
      ∀ x y : Cslib.BitString n, g x = false → g y = true → f x ≠ f y := by
  constructor
  · rintro ⟨A, hA⟩ x y hx hy hxy
    have h1 : f x ∈ A := (hA x).mp hx
    have h2 : f y ∉ A := by
      intro hmem
      have := (hA y).mpr hmem
      simp [hy] at this
    exact h2 (hxy ▸ h1)
  · intro h
    refine ⟨{a : ZMod m | ∃ x : Cslib.BitString n, g x = false ∧ f x = a}, fun x => ?_⟩
    constructor
    · intro hx
      exact ⟨x, hx, rfl⟩
    · rintro ⟨y, hy, hfy⟩
      by_contra hgx
      have hgt : g x = true := by cases hgx' : g x <;> simp_all
      exact h y x hy hgt hfy

theorem weaklyRepresents_orFunc_iff {n m : ℕ} (f : Cslib.BitString n → ZMod m) :
    WeaklyRepresents f (orFunc n) ↔
      ∀ x : Cslib.BitString n, (∃ i, x i = true) → f x ≠ f (fun _ => false) := by
  rw [weaklyRepresents_iff_disjoint_images]
  have h0 : orFunc n (fun _ => false) = false := by
    simp [orFunc, Cslib.threshold_one_right]
  constructor
  · intro h x hx
    have hxt : orFunc n x = true := by
      simp [orFunc, Cslib.threshold_one_right, hx]
    exact (h (fun _ => false) x h0 hxt).symm
  · intro h x y hx hy
    have hxf : x = fun _ => false := by
      funext i
      by_contra hxi
      have hxtrue : x i = true := by cases hxi' : x i <;> simp_all
      have : orFunc n x = true := by
        rw [orFunc, Cslib.threshold_one_right, decide_eq_true_iff]
        exact ⟨i, hxtrue⟩
      simp [hx] at this
    have hyt : ∃ i, y i = true := by
      simpa [orFunc, Cslib.threshold_one_right] using hy
    subst hxf
    exact (h y hyt).symm

/-- Every Boolean function on `n` bits is weakly represented modulo `m ≥ 2` by a polynomial of
degree at most `n`. -/
theorem exists_weaklyRepresents_lowDegree {n m : ℕ} (hm : 2 ≤ m) (g : Cslib.BooleanFunction n) :
    ∃ d : ℕ, ∃ f : Cslib.BitString n → ZMod m,
      f ∈ Cslib.BitString.lowDegree (ZMod m) (Fin n) d ∧ WeaklyRepresents f g := by
  have : NeZero m := ⟨by omega⟩
  have : Nontrivial (ZMod m) := ZMod.nontrivial_iff.mpr (by omega)
  refine ⟨n, fun x => Cslib.BitString.bitVal (ZMod m) (g x), ?_, ?_⟩
  · simpa [Fintype.card_fin] using
      Cslib.BitString.mem_lowDegree_self (R := ZMod m) (ι := Fin n)
        (fun x => Cslib.BitString.bitVal (ZMod m) (g x))
  · refine ⟨{0}, fun x => ?_⟩
    cases hgx : g x
    · simp [Cslib.BitString.bitVal, hgx]
    · simp [Cslib.BitString.bitVal, hgx]

/-- The weak degree `Δ(g, m)` of a Boolean function `g` modulo `m` (Definition 1.1): the minimum
degree `d` of a polynomial `f ∈ lowDegree (ZMod m) (Fin n) d` weakly representing `g` (taking `0`
if no weak representation exists, which can only happen when `m = 1` and `g` is nonconstant). -/
noncomputable def weakDegree {n : ℕ} (g : Cslib.BooleanFunction n) (m : ℕ) : ℕ :=
  by
    classical
    exact if h : ∃ d, ∃ f : Cslib.BitString n → ZMod m,
        f ∈ Cslib.BitString.lowDegree (ZMod m) (Fin n) d ∧ WeaklyRepresents f g
      then Nat.find h else 0

theorem weakDegree_le_of_weaklyRepresents {n m d : ℕ} {g : Cslib.BooleanFunction n}
    {f : Cslib.BitString n → ZMod m}
    (hf : f ∈ Cslib.BitString.lowDegree (ZMod m) (Fin n) d) (hrep : WeaklyRepresents f g) :
    weakDegree g m ≤ d := by
  classical
  have hex : ∃ d', ∃ f' : Cslib.BitString n → ZMod m,
      f' ∈ Cslib.BitString.lowDegree (ZMod m) (Fin n) d' ∧ WeaklyRepresents f' g :=
    ⟨d, f, hf, hrep⟩
  unfold weakDegree
  rw [dite_eq_left hex]
  exact Nat.find_min' hex ⟨f, hf, hrep⟩

theorem exists_weaklyRepresents_of_two_le {n m : ℕ} (hm : 2 ≤ m) (g : Cslib.BooleanFunction n) :
    ∃ f : Cslib.BitString n → ZMod m,
      f ∈ Cslib.BitString.lowDegree (ZMod m) (Fin n) (weakDegree g m) ∧ WeaklyRepresents f g := by
  classical
  have hex := exists_weaklyRepresents_lowDegree hm g
  unfold weakDegree
  rw [dite_eq_left hex]
  exact Nat.find_spec hex

/-! ### 2. Group rank and matrix rank over `ZMod m` (Definition A.1) -/

/-- A finite abelian group `G` has a decomposition into `r` cyclic factors `ZMod (m i)`. -/
@[expose] def HasCyclicDecomp (G : Type*) [AddCommGroup G] (r : ℕ) : Prop :=
  ∃ m : Fin r → ℕ, Nonempty (G ≃+ ∀ i : Fin r, ZMod (m i))

theorem exists_hasCyclicDecomp (G : Type*) [AddCommGroup G] [Finite G] :
    ∃ r : ℕ, HasCyclicDecomp G r := by
  classical
  obtain ⟨ι, hι, n, _, ⟨e⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite' G
  let eFin : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  refine ⟨Fintype.card ι, fun j => n (eFin.symm j), ⟨?_⟩⟩
  let eqv : (⨁ i : ι, ZMod (n i)) ≃ (∀ j : Fin (Fintype.card ι), ZMod (n (eFin.symm j))) :=
    DFinsupp.equivFunOnFintype.trans (Equiv.piCongrLeft (fun i : ι => ZMod (n i)) eFin.symm).symm
  let e12 : (⨁ i : ι, ZMod (n i)) ≃+ (∀ j : Fin (Fintype.card ι), ZMod (n (eFin.symm j))) :=
    { toFun := eqv
      invFun := eqv.symm
      left_inv := eqv.left_inv
      right_inv := eqv.right_inv
      map_add' := fun f g => funext fun j => by
        change (DFinsupp.equivFunOnFintype (f + g)) (eFin.symm j) =
          (DFinsupp.equivFunOnFintype f) (eFin.symm j) +
            (DFinsupp.equivFunOnFintype g) (eFin.symm j)
        rfl }
  exact e.trans e12

/-- The rank of an abelian group `G` (Definition A.1): the minimal `r` such that
`G ≃+ ∀ i : Fin r, ZMod (m i)` for some `m : Fin r → ℕ` (taking `0` if `G` has no such finite
cyclic product decomposition). -/
noncomputable def groupRank (G : Type*) [AddCommGroup G] : ℕ :=
  by
    classical
    exact if h : ∃ r, HasCyclicDecomp G r then Nat.find h else 0

theorem groupRank_le_of_hasCyclicDecomp {G : Type*} [AddCommGroup G] {r : ℕ}
    (h : HasCyclicDecomp G r) : groupRank G ≤ r := by
  classical
  have hex : ∃ r', HasCyclicDecomp G r' := ⟨r, h⟩
  unfold groupRank
  rw [dite_eq_left hex]
  exact Nat.find_min' hex h

theorem hasCyclicDecomp_groupRank (G : Type*) [AddCommGroup G] [Finite G] :
    HasCyclicDecomp G (groupRank G) := by
  classical
  have hex := exists_hasCyclicDecomp G
  unfold groupRank
  rw [dite_eq_left hex]
  exact Nat.find_spec hex

theorem groupRank_congr {G H : Type*} [AddCommGroup G] [AddCommGroup H] (e : G ≃+ H) :
    groupRank G = groupRank H := by
  classical
  have hiff : ∀ r, HasCyclicDecomp G r ↔ HasCyclicDecomp H r := fun r =>
    ⟨fun ⟨m, ⟨f⟩⟩ => ⟨m, ⟨e.symm.trans f⟩⟩, fun ⟨m, ⟨f⟩⟩ => ⟨m, ⟨e.trans f⟩⟩⟩
  unfold groupRank
  by_cases hG : ∃ r, HasCyclicDecomp G r
  · have hH : ∃ r, HasCyclicDecomp H r := hG.imp fun r hr => (hiff r).mp hr
    rw [dite_eq_left hG, dite_eq_left hH]
    exact le_antisymm
      (Nat.find_min' hG ((hiff _).mpr (Nat.find_spec hH)))
      (Nat.find_min' hH ((hiff _).mp (Nat.find_spec hG)))
  · have hH : ¬ ∃ r, HasCyclicDecomp H r := fun ⟨r, hr⟩ => hG ⟨r, (hiff r).mpr hr⟩
    rw [dite_eq_right hG, dite_eq_right hH]

theorem groupRank_of_subsingleton {G : Type*} [AddCommGroup G] [Subsingleton G] :
    groupRank G = 0 := by
  refine Nat.eq_zero_of_le_zero (groupRank_le_of_hasCyclicDecomp ?_)
  refine ⟨Fin.elim0, ⟨{
    toFun := fun _ i => Fin.elim0 i
    invFun := fun _ => 0
    left_inv := fun _ => Subsingleton.elim _ _
    right_inv := fun _ => funext fun i => Fin.elim0 i
    map_add' := fun _ _ => funext fun i => Fin.elim0 i }⟩⟩

/-- The column space (image of `A.mulVec`) of a matrix `A` over `ZMod m`, as an additive subgroup
of `Fin k → ZMod m`. -/
@[expose] def colSpace {k l m : ℕ} (A : Matrix (Fin k) (Fin l) (ZMod m)) :
    AddSubgroup (Fin k → ZMod m) :=
  (Matrix.mulVecLin A).range.toAddSubgroup

theorem mem_colSpace_iff {k l m : ℕ} {A : Matrix (Fin k) (Fin l) (ZMod m)}
    {y : Fin k → ZMod m} :
    y ∈ colSpace A ↔ ∃ x : Fin l → ZMod m, A *ᵥ x = y := by
  simp [colSpace]

/-- The row space of a matrix `A` over `ZMod m` (column space of `Aᵀ`). -/
@[expose] def rowSpace {k l m : ℕ} (A : Matrix (Fin k) (Fin l) (ZMod m)) :
    AddSubgroup (Fin l → ZMod m) :=
  colSpace Aᵀ

theorem rowSpace_eq_colSpace_transpose {k l m : ℕ} (A : Matrix (Fin k) (Fin l) (ZMod m)) :
    rowSpace A = colSpace Aᵀ := rfl

theorem mem_rowSpace_iff {k l m : ℕ} {A : Matrix (Fin k) (Fin l) (ZMod m)}
    {y : Fin l → ZMod m} :
    y ∈ rowSpace A ↔ ∃ x : Fin k → ZMod m, Aᵀ *ᵥ x = y :=
  mem_colSpace_iff

/-- The rank of a matrix `A` over `ZMod m` (Definition A.1): the group rank of its column space. -/
@[expose] noncomputable def matrixRank {k l m : ℕ} (A : Matrix (Fin k) (Fin l) (ZMod m)) : ℕ :=
  groupRank (colSpace A)

theorem matrixRank_eq_groupRank_colSpace {k l m : ℕ} (A : Matrix (Fin k) (Fin l) (ZMod m)) :
    matrixRank A = groupRank (colSpace A) := rfl

/-- The row rank of a matrix `A` over `ZMod m`: the group rank of its row space. -/
@[expose] noncomputable def matrixRowRank {k l m : ℕ} (A : Matrix (Fin k) (Fin l) (ZMod m)) : ℕ :=
  groupRank (rowSpace A)

theorem matrixRowRank_eq_groupRank_rowSpace {k l m : ℕ} (A : Matrix (Fin k) (Fin l) (ZMod m)) :
    matrixRowRank A = groupRank (rowSpace A) := rfl

theorem matrixRowRank_eq_matrixRank_transpose {k l m : ℕ}
    (A : Matrix (Fin k) (Fin l) (ZMod m)) :
    matrixRowRank A = matrixRank Aᵀ := rfl

/-! ### 3. Polynomial rank, Boolean rank, and quadratic forms (Definition 3.1 / A.1) -/

/-- A function `f : (Fin n → ZMod m) → ZMod m` factors through `r` linear forms over `ZMod m`. -/
@[expose] def FactorsThroughLinear {n m : ℕ} (f : (Fin n → ZMod m) → ZMod m) (r : ℕ) : Prop :=
  ∃ (v : Fin r → Fin n → ZMod m) (F : (Fin r → ZMod m) → ZMod m),
    ∀ x : Fin n → ZMod m, f x = F (fun i => v i ⬝ᵥ x)

theorem exists_factorsThroughLinear {n m : ℕ} (f : (Fin n → ZMod m) → ZMod m) :
    ∃ r : ℕ, FactorsThroughLinear f r := by
  refine ⟨n, fun i j => if i = j then 1 else 0, f, fun x => ?_⟩
  congr 1
  funext i
  simp [dotProduct]

/-- The rank `rank(f)` of a function (in particular a quadratic polynomial)
`f : (Fin n → ZMod m) → ZMod m` (Definition 3.1 and Definition A.1). -/
noncomputable def polyRank {n m : ℕ} (f : (Fin n → ZMod m) → ZMod m) : ℕ :=
  by
    classical
    exact Nat.find (exists_factorsThroughLinear f)

theorem polyRank_le_of_factors {n m r : ℕ} {f : (Fin n → ZMod m) → ZMod m}
    (h : FactorsThroughLinear f r) : polyRank f ≤ r := by
  classical
  exact Nat.find_min' (exists_factorsThroughLinear f) h

theorem factorsThroughLinear_polyRank {n m : ℕ} (f : (Fin n → ZMod m) → ZMod m) :
    FactorsThroughLinear f (polyRank f) := by
  classical
  exact Nat.find_spec (exists_factorsThroughLinear f)

/-- A Boolean-domain function `f : Cslib.BitString n → ZMod m` factors through `r` linear forms
over `ZMod m` evaluated on `{0, 1}^n`. -/
@[expose] def FactorsThroughBoolLinear {n m : ℕ} (f : Cslib.BitString n → ZMod m) (r : ℕ) : Prop :=
  ∃ (v : Fin r → Fin n → ZMod m) (F : (Fin r → ZMod m) → ZMod m),
    ∀ x : Cslib.BitString n, f x = F (fun i => v i ⬝ᵥ bitVec (ZMod m) x)

theorem exists_factorsThroughBoolLinear {n m : ℕ} (hm : 2 ≤ m)
    (f : Cslib.BitString n → ZMod m) :
    ∃ r : ℕ, FactorsThroughBoolLinear f r := by
  have : NeZero m := ⟨by omega⟩
  have : Nontrivial (ZMod m) := ZMod.nontrivial_iff.mpr (by omega)
  refine ⟨n, fun i j => if i = j then 1 else 0,
    fun y => f (fun i => decide (y i ≠ 0)), fun x => ?_⟩
  congr 1
  funext i
  dsimp only
  have hdot : (fun j : Fin n => if i = j then (1 : ZMod m) else 0) ⬝ᵥ bitVec (ZMod m) x =
      bitVec (ZMod m) x i := by
    simp [dotProduct]
  simp only [hdot]
  cases hx : x i <;> simp [bitVec, Cslib.BitString.bitVal, hx]

/-- The Boolean rank `brank(f)` of a function `f : {0, 1}^n → ZMod m` (Definition 3.1): the minimal
`r` such that `f(x) = F(v₁ᵀ x, ..., vᵣᵀ x)` for all `x ∈ {0, 1}^n` (taking `0` if `m = 1` where
every function is constant). -/
noncomputable def boolRank {n m : ℕ} (f : Cslib.BitString n → ZMod m) : ℕ :=
  by
    classical
    exact if h : ∃ r, FactorsThroughBoolLinear f r then Nat.find h else 0

theorem boolRank_le_of_factors {n m r : ℕ} {f : Cslib.BitString n → ZMod m}
    (h : FactorsThroughBoolLinear f r) : boolRank f ≤ r := by
  classical
  have hex : ∃ r', FactorsThroughBoolLinear f r' := ⟨r, h⟩
  unfold boolRank
  rw [dite_eq_left hex]
  exact Nat.find_min' hex h

theorem factorsThroughBoolLinear_boolRank {n m : ℕ} (hm : 1 ≤ m)
    (f : Cslib.BitString n → ZMod m) :
    FactorsThroughBoolLinear f (boolRank f) := by
  classical
  have hex : ∃ r, FactorsThroughBoolLinear f r := by
    rcases eq_or_lt_of_le hm with rfl | hm2
    · refine ⟨0, Fin.elim0, fun _ => 0, fun x => ?_⟩
      exact Subsingleton.elim _ _
    · exact exists_factorsThroughBoolLinear hm2 f
  unfold boolRank
  rw [dite_eq_left hex]
  exact Nat.find_spec hex

theorem boolRank_le_polyRank {n m : ℕ} (f : (Fin n → ZMod m) → ZMod m) :
    boolRank (fun x : Cslib.BitString n => f (bitVec (ZMod m) x)) ≤ polyRank f := by
  obtain ⟨v, F, hF⟩ := factorsThroughLinear_polyRank f
  exact boolRank_le_of_factors ⟨v, F, fun x => hF (bitVec (ZMod m) x)⟩

/-- The quadratic form `x ↦ x ⬝ᵥ (A *ᵥ x)` associated to a matrix `A` over `R`. -/
@[expose] def quadForm {n : ℕ} {R : Type*} [CommRing R] (A : Matrix (Fin n) (Fin n) R)
    (x : Fin n → R) : R :=
  x ⬝ᵥ (A *ᵥ x)

theorem quadForm_apply {n : ℕ} {R : Type*} [CommRing R] (A : Matrix (Fin n) (Fin n) R)
    (x : Fin n → R) : quadForm A x = x ⬝ᵥ (A *ᵥ x) := rfl

/-- The canonical symmetric off-diagonal matrix `B_f` of a Boolean function `f : {0, 1}^n → ZMod m`:
`(B_f)_{i,i} = 0`, and for `i ≠ j`, `(B_f)_{i,j}` is the discrete mixed second difference
`f(e_i + e_j) - f(e_i) - f(e_j) + f(0)`. For every quadratic polynomial `f` on `{0, 1}^n`,
`f(x) = f(0) + ∑_i c_i x_i + ∑_{i < j} (B_f)_{i,j} x_i x_j`. -/
@[expose] def quadOffDiagMatrix {n m : ℕ} (f : Cslib.BitString n → ZMod m) :
    Matrix (Fin n) (Fin n) (ZMod m) :=
  Matrix.of fun i j =>
    if i = j then 0
    else
      f (fun k => decide (k = i ∨ k = j)) - f (fun k => decide (k = i)) -
        f (fun k => decide (k = j)) + f (fun _ => false)

theorem quadOffDiagMatrix_apply {n m : ℕ} (f : Cslib.BitString n → ZMod m) (i j : Fin n) :
    quadOffDiagMatrix f i j =
      if i = j then 0
      else f (fun k => decide (k = i ∨ k = j)) - f (fun k => decide (k = i)) -
        f (fun k => decide (k = j)) + f (fun _ => false) := rfl

theorem quadOffDiagMatrix_isSymm {n m : ℕ} (f : Cslib.BitString n → ZMod m) :
    (quadOffDiagMatrix f).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, quadOffDiagMatrix, Matrix.of_apply]
  by_cases hij : i = j
  · subst hij; simp
  · have hji : j ≠ i := Ne.symm hij
    simp only [hij, hji, ↓reduceIte]
    have hset : (fun k : Fin n => decide (k = j ∨ k = i)) =
        (fun k : Fin n => decide (k = i ∨ k = j)) := by
      funext k; simp [or_comm]
    rw [hset]
    ring

theorem quadOffDiagMatrix_diag {n m : ℕ} (f : Cslib.BitString n → ZMod m) (i : Fin n) :
    quadOffDiagMatrix f i i = 0 := by
  simp [quadOffDiagMatrix]

/-! ### 4. Davenport constant (Definition 3.4) -/

/-- A sequence `g : Fin n → G` has a nontrivial Boolean zero-sum solution. -/
@[expose] def HasNontrivialZeroSum {G : Type*} [AddCommGroup G] {n : ℕ} (g : Fin n → G) : Prop :=
  ∃ x : Cslib.BitString n, (∃ i, x i = true) ∧ (∑ i : Fin n, if x i then g i else 0) = 0

theorem exists_davenportBound (G : Type*) [AddCommGroup G] [Finite G] :
    ∃ d : ℕ, ∀ n : ℕ, d < n → ∀ g : Fin n → G, HasNontrivialZeroSum g := by
  classical
  have := Fintype.ofFinite G
  refine ⟨Fintype.card G, fun n hn g => ?_⟩
  let pref : Fin (n + 1) → G := fun k => ∑ i : Fin n, if (i : ℕ) < k then g i else 0
  have hcard : Fintype.card G < Fintype.card (Fin (n + 1)) := by
    simp only [Fintype.card_fin]; omega
  obtain ⟨a, b, hab, hpref⟩ := Fintype.exists_ne_map_eq_of_card_lt pref hcard
  wlog hlt : (a : ℕ) < (b : ℕ) generalizing a b
  · have hba : (b : ℕ) < (a : ℕ) := by omega
    exact this b a hab.symm hpref.symm hba
  let x : Cslib.BitString n := fun i => decide ((a : ℕ) ≤ (i : ℕ) ∧ (i : ℕ) < (b : ℕ))
  refine ⟨x, ⟨⟨a, by omega⟩, by simp [x, hlt]⟩, ?_⟩
  have hsplit : pref b = pref a + ∑ i : Fin n, if x i then g i else 0 := by
    simp only [pref, x, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hia : (i : ℕ) < a
    · have hib : (i : ℕ) < b := lt_trans hia hlt
      simp [hia, hib, Nat.not_le_of_gt hia]
    · by_cases hib : (i : ℕ) < b
      · have hmem : (a : ℕ) ≤ (i : ℕ) ∧ (i : ℕ) < b := by omega
        simp [hia, hib, hmem]
      · simp [hia, hib]
  have : pref a + ∑ i : Fin n, (if x i then g i else 0) = pref a + 0 := by
    rw [← hsplit, hpref, add_zero]
  exact add_left_cancel this

/-- The Davenport constant `d(G)` of a finite abelian group `G` (Definition 3.4): the minimal `d`
such that for all `n > d` and all `g₁, ..., gₙ ∈ G`, there is a nonzero `x ∈ {0, 1}^n` with
`∑ᵢ xᵢ gᵢ = 0`. Note that with this convention `d(ℤ_m) = m - 1` (one less than the standard
convention `D(G) = d(G) + 1`). -/
noncomputable def davenportConst (G : Type*) [AddCommGroup G] [Finite G] : ℕ :=
  by
    classical
    exact Nat.find (exists_davenportBound G)

theorem hasNontrivialZeroSum_of_davenportConst_lt {G : Type*} [AddCommGroup G] [Finite G]
    {n : ℕ} (hn : davenportConst G < n) (g : Fin n → G) : HasNontrivialZeroSum g := by
  classical
  exact Nat.find_spec (exists_davenportBound G) n hn g

theorem davenportConst_le {G : Type*} [AddCommGroup G] [Finite G] {d : ℕ}
    (hd : ∀ n : ℕ, d < n → ∀ g : Fin n → G, HasNontrivialZeroSum g) :
    davenportConst G ≤ d := by
  classical
  exact Nat.find_min' (exists_davenportBound G) hd

/-! ### 5. Diagonal rigidity (Definition 4.2) -/

/-- A square matrix `A` over `ZMod m` is `r`-diagonal rigid if `rank(A + D) ≥ r` for every diagonal
matrix `D` over `ZMod m` (Definition 4.2, `df:rigid`). -/
@[expose] def IsDiagonalRigid {n m : ℕ} (r : ℕ) (A : Matrix (Fin n) (Fin n) (ZMod m)) : Prop :=
  ∀ D : Fin n → ZMod m, r ≤ matrixRank (A + Matrix.diagonal D)

theorem isDiagonalRigid_iff {n m : ℕ} {r : ℕ} {A : Matrix (Fin n) (Fin n) (ZMod m)} :
    IsDiagonalRigid r A ↔ ∀ D : Fin n → ZMod m, r ≤ matrixRank (A + Matrix.diagonal D) :=
  Iff.rfl

/-- The exact diagonal rigidity of a square matrix `A` over `ZMod m`: the minimum of
`matrixRank (A + diagonal D)` over all diagonal vectors `D`. -/
noncomputable def diagRigidity {n m : ℕ} (A : Matrix (Fin n) (Fin n) (ZMod m)) : ℕ :=
  by
    classical
    exact Nat.find (⟨matrixRank (A + Matrix.diagonal 0), 0, rfl⟩ :
      ∃ r, ∃ D : Fin n → ZMod m, matrixRank (A + Matrix.diagonal D) = r)

theorem isDiagonalRigid_diagRigidity {n m : ℕ} (A : Matrix (Fin n) (Fin n) (ZMod m)) :
    IsDiagonalRigid (diagRigidity A) A := by
  classical
  intro D
  exact Nat.find_min'
    (⟨matrixRank (A + Matrix.diagonal 0), 0, rfl⟩ :
      ∃ r, ∃ D' : Fin n → ZMod m, matrixRank (A + Matrix.diagonal D') = r)
    ⟨D, rfl⟩

theorem exists_diagonal_matrixRank_eq_diagRigidity {n m : ℕ}
    (A : Matrix (Fin n) (Fin n) (ZMod m)) :
    ∃ D : Fin n → ZMod m, matrixRank (A + Matrix.diagonal D) = diagRigidity A := by
  classical
  exact Nat.find_spec
    (⟨matrixRank (A + Matrix.diagonal 0), 0, rfl⟩ :
      ∃ r, ∃ D' : Fin n → ZMod m, matrixRank (A + Matrix.diagonal D') = r)

theorem le_diagRigidity_iff {n m : ℕ} {r : ℕ} {A : Matrix (Fin n) (Fin n) (ZMod m)} :
    r ≤ diagRigidity A ↔ IsDiagonalRigid r A := by
  constructor
  · intro hr D
    exact hr.trans (isDiagonalRigid_diagRigidity A D)
  · intro hr
    obtain ⟨D, hD⟩ := exists_diagonal_matrixRank_eq_diagRigidity A
    rw [← hD]
    exact hr D

/-! ### 6. Higher-degree rank (Section 6, Green–Tao Definition 1.5) -/

/-- A function `f : (Fin n → R) → R` factors through `k` multivariate polynomials of total degree
at most `d`. -/
@[expose] def FactorsThroughDegree {n : ℕ} {R : Type*} [CommSemiring R] (d : ℕ)
    (f : (Fin n → R) → R) (k : ℕ) : Prop :=
  ∃ (Q : Fin k → MvPolynomial (Fin n) R) (F : (Fin k → R) → R),
    (∀ i : Fin k, (Q i).totalDegree ≤ d) ∧
      ∀ x : Fin n → R, f x = F (fun i => MvPolynomial.eval x (Q i))

/-- The degree-`d` rank `rank_d(f)` of a function `f : R^n → R` (Section 6, Green–Tao
Definition 1.5): the least `k` such that `f = F(Q₁, ..., Qₖ)` for polynomials `Qᵢ` of total degree
at most `d` (taking `0` when no such factorization exists, e.g. for `d = 0` and nonconstant `f`). -/
noncomputable def degreeRank {n : ℕ} {R : Type*} [CommSemiring R] (d : ℕ)
    (f : (Fin n → R) → R) : ℕ :=
  by
    classical
    exact if h : ∃ k, FactorsThroughDegree d f k then Nat.find h else 0

theorem degreeRank_le_of_factorsThroughDegree {n : ℕ} {R : Type*} [CommSemiring R] {d k : ℕ}
    {f : (Fin n → R) → R} (h : FactorsThroughDegree d f k) : degreeRank d f ≤ k := by
  classical
  have hex : ∃ k', FactorsThroughDegree d f k' := ⟨k, h⟩
  unfold degreeRank
  rw [dite_eq_left hex]
  exact Nat.find_min' hex h

theorem exists_factorsThroughDegree_of_one_le {n : ℕ} {R : Type*} [CommSemiring R] {d : ℕ}
    (hd : 1 ≤ d) (f : (Fin n → R) → R) : ∃ k, FactorsThroughDegree d f k := by
  refine ⟨n, fun i => MvPolynomial.X i, f, fun i => ?_, fun x => ?_⟩
  · have h1 : (MvPolynomial.X i : MvPolynomial (Fin n) R).totalDegree ≤ 1 := by
      rw [MvPolynomial.X]
      exact (MvPolynomial.totalDegree_monomial_le (Finsupp.single i 1) (1 : R)).trans (by simp)
    exact h1.trans hd
  · congr 1; funext i; simp

end Papers.arxiv_1509_08896
