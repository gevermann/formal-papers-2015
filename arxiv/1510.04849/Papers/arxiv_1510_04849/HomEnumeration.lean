module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Silke Czarnetzki, Andreas Krebs, "Using
   Duality in Circuit Complexity", arXiv:1510.04849, https://arxiv.org/abs/1510.04849. Original
   paper copyright (c) 2015 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1510_04849.SwapRelation

import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.List.OfFn
import Mathlib.Data.ZMod.Basic

/-!
# Homomorphism Enumeration, Subsequence Lemma, and Slice Counterexamples

This module formalizes `Morph(V)`, Lemma `paper_long.tex:969-973`, Corollary `corollary:subSeq`
(`paper_long.tex:982-986`, together with a counterexample to the literal `i ≤ m_n` bound),
counterexamples to the literal statements of `lemma:exPhn` and `lemma:exhn`
(`paper_long.tex:998-1008, 1061-1066`), and word-slice substitution helpers for
Czarnetzki and Krebs, *Using Duality in Circuit Complexity* (`arXiv:1510.04849`).

## Main definitions

* `HomV`: packaged homomorphisms from `FreeMonoid A` into a finite monoid of `V` on `Fin card`.

## Main results

* `exists_common_hom_prefix` (`paper_long.tex:969-973`).
* `corollary_subSeq_literal_counterexample` and `corollary_subSeq` (`paper_long.tex:982-986`).
* `lemma_exPhn_and_exhn_literal_counterexample` (`paper_long.tex:998-1008, 1061-1066`).
-/

public section

namespace Papers.arxiv_1510_04849

open Set Filter Topology FreeMonoid

section HomEnumeration

/-- A homomorphism from `FreeMonoid A` into a finite monoid in `V` represented on a canonical
`Fin card` carrier (`Morph(V)` at `paper_long.tex:964`). -/
structure HomV (V : FiniteMonoidVariety) (A : Type) where
  /-- Cardinality of the target monoid. -/
  card : ℕ
  /-- Monoid structure on `Fin card`. -/
  instMonoid : Monoid (Fin card)
  /-- Membership of `(Fin card, instMonoid)` in `V`. -/
  memV : @FiniteMonoidVariety.mem V (Fin card) instMonoid inferInstance
  /-- Monoid homomorphism `FreeMonoid A →* Fin card`. -/
  hom : @MonoidHom (FreeMonoid A) (Fin card) _ instMonoid.toMulOneClass.toMulOne

/-- The trivial homomorphism into the one-element monoid `Fin 1`, which lies in every variety. -/
def trivHomV (V : FiniteMonoidVariety) (A : Type) : HomV V A := by
  let inst1 : Monoid (Fin 1) :=
    { one := ⟨0, Nat.one_pos⟩
      mul := fun _ _ ↦ ⟨0, Nat.one_pos⟩
      mul_assoc := fun _ _ _ ↦ rfl
      one_mul := fun x ↦ Subsingleton.elim _ x
      mul_one := fun x ↦ Subsingleton.elim _ x
      npow := fun n x ↦ Nat.rec ⟨0, Nat.one_pos⟩ (fun _ _ ↦ ⟨0, Nat.one_pos⟩) n
      npow_zero := fun _ ↦ rfl
      npow_succ := fun _ _ ↦ rfl }
  have h1 : @FiniteMonoidVariety.mem V (Fin 1) inst1 inferInstance := by
    have hpi : @FiniteMonoidVariety.mem V (∀ _ : Empty, Fin 1)
        (@Pi.monoid Empty (fun _ ↦ Fin 1) (fun _ ↦ inst1)) inferInstance :=
      @FiniteMonoidVariety.pi V Empty inferInstance (fun _ ↦ Fin 1) (fun _ ↦ inst1)
        (fun _ ↦ inferInstance) (fun e ↦ Empty.elim e)
    let f : @MonoidHom (Fin 1) (∀ _ : Empty, Fin 1) inst1.toMulOneClass.toMulOne
        (@Pi.monoid Empty (fun _ ↦ Fin 1) (fun _ ↦ inst1)).toMulOneClass.toMulOne :=
      { toFun := fun _ e ↦ Empty.elim e
        map_one' := funext fun e ↦ Empty.elim e
        map_mul' := fun _ _ ↦ funext fun e ↦ Empty.elim e }
    exact @FiniteMonoidVariety.of_injective V (∀ _ : Empty, Fin 1) (Fin 1)
      (@Pi.monoid Empty (fun _ ↦ Fin 1) (fun _ ↦ inst1)) inferInstance inst1 inferInstance f
      (fun a b _ ↦ Subsingleton.elim a b) hpi
  exact
    { card := 1
      instMonoid := inst1
      memV := h1
      hom :=
        { toFun := fun _ ↦ ⟨0, Nat.one_pos⟩
          map_one' := rfl
          map_mul' := fun _ _ ↦ rfl } }

/-- Transport any homomorphism `FreeMonoid A →* M` with `M ∈ V` onto a canonical `Fin k` carrier. -/
noncomputable def ofFiniteMonoidHom {V : FiniteMonoidVariety} {A M : Type}
    [Monoid M] [Finite M] (hMV : V.mem M) (φ : FreeMonoid A →* M) : HomV V A := by
  classical
  have _ : Fintype M := Fintype.ofFinite M
  let e : M ≃ Fin (Fintype.card M) := Fintype.equivFin M
  let instM : Monoid (Fin (Fintype.card M)) :=
    { one := e 1
      mul := fun x y ↦ e (e.symm x * e.symm y)
      mul_assoc := fun x y z ↦ by
        change e (e.symm (e (e.symm x * e.symm y)) * e.symm z) =
          e (e.symm x * e.symm (e (e.symm y * e.symm z)))
        simp [mul_assoc]
      one_mul := fun x ↦ by
        change e (e.symm (e 1) * e.symm x) = x
        simp
      mul_one := fun x ↦ by
        change e (e.symm x * e.symm (e 1)) = x
        simp
      npow := fun n x ↦ Nat.rec (e 1) (fun _ r ↦ e (e.symm r * e.symm x)) n
      npow_zero := fun _ ↦ rfl
      npow_succ := fun _ _ ↦ rfl }
  let eInv : @MonoidHom (Fin (Fintype.card M)) M instM.toMulOneClass.toMulOne _ :=
    { toFun := e.symm
      map_one' := e.symm_apply_apply 1
      map_mul' := fun x y ↦ e.symm_apply_apply (e.symm x * e.symm y) }
  have hmem : @FiniteMonoidVariety.mem V (Fin (Fintype.card M)) instM inferInstance :=
    @FiniteMonoidVariety.of_injective V M (Fin (Fintype.card M)) _ _ instM inferInstance
      eInv e.symm.injective hMV
  let hom' : @MonoidHom (FreeMonoid A) (Fin (Fintype.card M)) _ instM.toMulOneClass.toMulOne :=
    { toFun := fun w ↦ e (φ w)
      map_one' := by rw [map_one]; rfl
      map_mul' := fun x y ↦ by
        change e (φ (x * y)) = e (e.symm (e (φ x)) * e.symm (e (φ y)))
        simp [map_mul] }
  exact { card := Fintype.card M, instMonoid := instM, memV := hmem, hom := hom' }

/-- `ofFiniteMonoidHom` preserves equality of images of words. -/
theorem ofFiniteMonoidHom_eq_iff {V : FiniteMonoidVariety} {A M : Type}
    [Monoid M] [Finite M] (hMV : V.mem M) (φ : FreeMonoid A →* M) (u v : FreeMonoid A) :
    (ofFiniteMonoidHom hMV φ).hom u = (ofFiniteMonoidHom hMV φ).hom v ↔ φ u = φ v := by
  dsimp only [ofFiniteMonoidHom]
  exact Equiv.apply_eq_iff_eq _

/-- Finite product of a family `hs : ι → HomV V A` packaged back into `HomV V A`. -/
noncomputable def prodHomV {V : FiniteMonoidVariety} {A ι : Type} [Finite ι]
    (hs : ι → HomV V A) : HomV V A := by
  have _ : Fintype ι := Fintype.ofFinite ι
  let instPi : Monoid (∀ i : ι, Fin (hs i).card) :=
    @Pi.monoid ι (fun i ↦ Fin (hs i).card) (fun i ↦ (hs i).instMonoid)
  have hPi : @FiniteMonoidVariety.mem V (∀ i : ι, Fin (hs i).card) instPi inferInstance :=
    @FiniteMonoidVariety.pi V ι inferInstance (fun i ↦ Fin (hs i).card)
      (fun i ↦ (hs i).instMonoid) (fun _ ↦ inferInstance) (fun i ↦ (hs i).memV)
  let φPi : @MonoidHom (FreeMonoid A) (∀ i : ι, Fin (hs i).card) _
      instPi.toMulOneClass.toMulOne :=
    { toFun := fun w i ↦ (hs i).hom w
      map_one' := funext fun i ↦ let _ := (hs i).instMonoid; (hs i).hom.map_one'
      map_mul' := fun x y ↦ funext fun i ↦ let _ := (hs i).instMonoid; (hs i).hom.map_mul' x y }
  exact @ofFiniteMonoidHom V A (∀ i : ι, Fin (hs i).card) instPi inferInstance hPi φPi

/-- Equality under `prodHomV` projects to equality on every factor. -/
theorem prodHomV_eq_proj {V : FiniteMonoidVariety} {A ι : Type} [Finite ι]
    (hs : ι → HomV V A) {u v : FreeMonoid A}
    (h : (prodHomV hs).hom u = (prodHomV hs).hom v) (i : ι) :
    (hs i).hom u = (hs i).hom v := by
  have _ : Fintype ι := Fintype.ofFinite ι
  let instPi : Monoid (∀ i : ι, Fin (hs i).card) :=
    @Pi.monoid ι (fun i ↦ Fin (hs i).card) (fun i ↦ (hs i).instMonoid)
  have hPi : @FiniteMonoidVariety.mem V (∀ i : ι, Fin (hs i).card) instPi inferInstance :=
    @FiniteMonoidVariety.pi V ι inferInstance (fun i ↦ Fin (hs i).card)
      (fun i ↦ (hs i).instMonoid) (fun _ ↦ inferInstance) (fun i ↦ (hs i).memV)
  let φPi : @MonoidHom (FreeMonoid A) (∀ i : ι, Fin (hs i).card) _
      instPi.toMulOneClass.toMulOne :=
    { toFun := fun w i ↦ (hs i).hom w
      map_one' := funext fun i ↦ let _ := (hs i).instMonoid; (hs i).hom.map_one'
      map_mul' := fun x y ↦ funext fun i ↦ let _ := (hs i).instMonoid; (hs i).hom.map_mul' x y }
  have heq : φPi u = φPi v :=
    (@ofFiniteMonoidHom_eq_iff V A (∀ i : ι, Fin (hs i).card) instPi inferInstance hPi φPi u v).mp h
  exact congrFun heq i

/-- Lemma (`paper_long.tex:969-973`): given a sequence `hSeq : ℕ → HomV V A` and families
`s, t : ℕ → HomV V A → List A` with `h(s(n, h)) = h(t(n, h))`, for each `N` there exists
`φ : HomV V A` such that `hSeq i` agrees on `s N φ` and `t N φ` for all `i ≤ N`. -/
theorem exists_common_hom_prefix {V : FiniteMonoidVariety} {A : Type}
    (hSeq : ℕ → HomV V A) (s t : ℕ → HomV V A → List A)
    (hagree : ∀ (n : ℕ) (h : HomV V A), h.hom (ofList (s n h)) = h.hom (ofList (t n h)))
    (N : ℕ) :
    ∃ φ : HomV V A, ∀ i ≤ N,
      (hSeq i).hom (ofList (s N φ)) = (hSeq i).hom (ofList (t N φ)) := by
  refine ⟨prodHomV fun i : Fin (N + 1) ↦ hSeq i.1, fun i hi ↦ ?_⟩
  exact prodHomV_eq_proj (fun j : Fin (N + 1) ↦ hSeq j.1)
    (hagree N (prodHomV fun j : Fin (N + 1) ↦ hSeq j.1)) ⟨i, Nat.lt_succ_of_le hi⟩

/-- Counterexample to the literal index bound `∀ i ≤ m_n` of `corollary:subSeq`
(`paper_long.tex:982-986`): for `V = varCom`, `A = Bool`, and any decoding `decode : ℕ → ℕ × HomV`
(such as `φ⁻¹`), there exist `hSeq : ℕ → HomV varCom Bool` and sequences `sSeq, tSeq` satisfying
`h(s(n, h)) = h(t(n, h))` for all `n, h` such that for every `k : ℕ`, `(hSeq k)(sSeq k) ≠
(hSeq k)(tSeq k)`; hence no `(m_n)` satisfies `∀ i ≤ m_n, h_i(s_{m_n}) = h_i(t_{m_n})`. -/
theorem corollary_subSeq_literal_counterexample
    (decode : ℕ → ℕ × HomV varCom Bool) :
    ∃ (hSeq : ℕ → HomV varCom Bool) (sSeq tSeq : ℕ → List Bool),
      (∀ k : ℕ, (decode k).2.hom (ofList (sSeq k)) = (decode k).2.hom (ofList (tSeq k))) ∧
      ∀ k : ℕ, (hSeq k).hom (ofList (sSeq k)) ≠ (hSeq k).hom (ofList (tSeq k)) := by
  let sSeq (k : ℕ) : List Bool := List.replicate (decode k).2.card.factorial true
  let tSeq (k : ℕ) : List Bool := List.replicate (2 * (decode k).2.card.factorial) true
  let mkModHom (q : ℕ) (hq : 1 ≤ q) : HomV varCom Bool := by
    have _ : NeZero q := ⟨by omega⟩
    have _ : Finite (Multiplicative (ZMod q)) :=
      Finite.of_equiv (ZMod q) Multiplicative.ofAdd
    have hV : varCom.mem (Multiplicative (ZMod q)) :=
      mem_varCom_iff.mpr fun x y ↦ mul_comm x y
    let φ : FreeMonoid Bool →* Multiplicative (ZMod q) :=
      FreeMonoid.lift fun b ↦ if b then Multiplicative.ofAdd (1 : ZMod q) else 1
    exact ofFiniteMonoidHom hV φ
  let hSeq (k : ℕ) : HomV varCom Bool :=
    mkModHom ((decode k).2.card.factorial + 1) (by omega)
  refine ⟨hSeq, sSeq, tSeq, fun k ↦ ?_, fun k ↦ ?_⟩
  · let _ : Monoid (Fin (decode k).2.card) := (decode k).2.instMonoid
    have hpow : ∀ n : ℕ, (decode k).2.hom (ofList (List.replicate n true)) =
        ((decode k).2.hom (of true)) ^ n := by
      intro n
      induction n with
      | zero =>
        rw [List.replicate_zero, ofList_nil, pow_zero]
        exact (decode k).2.hom.map_one'
      | succ n ih =>
        rw [List.replicate_succ, show ofList (true :: List.replicate n true) =
          of true * ofList (List.replicate n true) from rfl]
        have h1 : (decode k).2.hom (of true * ofList (List.replicate n true)) =
            (decode k).2.instMonoid.mul ((decode k).2.hom (of true))
              ((decode k).2.hom (ofList (List.replicate n true))) :=
          (decode k).2.hom.map_mul' _ _
        rw [h1, ih]
        exact (@pow_succ' _ (decode k).2.instMonoid _ _).symm
    dsimp only [sSeq, tSeq]
    rw [hpow, hpow, two_mul, pow_add]
    have hfac := (pow_factorial_const_of_finite ((decode k).2.hom (of true))).2
    simp only [Fintype.card_fin] at hfac
    exact hfac.symm
  · let q : ℕ := (decode k).2.card.factorial + 1
    have _ : NeZero q := ⟨by omega⟩
    have _ : Finite (Multiplicative (ZMod q)) :=
      Finite.of_equiv (ZMod q) Multiplicative.ofAdd
    have hV : varCom.mem (Multiplicative (ZMod q)) :=
      mem_varCom_iff.mpr fun x y ↦ mul_comm x y
    let φ : FreeMonoid Bool →* Multiplicative (ZMod q) :=
      FreeMonoid.lift fun b ↦ if b then Multiplicative.ofAdd (1 : ZMod q) else 1
    have hpow : ∀ n : ℕ, φ (ofList (List.replicate n true)) =
        Multiplicative.ofAdd ((n : ZMod q)) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [List.replicate_succ, show ofList (true :: List.replicate n true) =
          of true * ofList (List.replicate n true) from rfl, map_mul, ih]
        simp only [φ, FreeMonoid.lift_eval_of, ↓reduceIte, Nat.cast_add, Nat.cast_one]
        rw [← ofAdd_add, add_comm]
    intro heq
    have hφeq : φ (ofList (sSeq k)) = φ (ofList (tSeq k)) :=
      (ofFiniteMonoidHom_eq_iff hV φ _ _).mp heq
    dsimp only [sSeq, tSeq] at hφeq
    rw [hpow, hpow] at hφeq
    have hz : ((decode k).2.card.factorial : ZMod q) =
        ((2 * (decode k).2.card.factorial : ℕ) : ZMod q) :=
      Multiplicative.ofAdd.injective hφeq
    have h0 : ((decode k).2.card.factorial : ZMod q) = 0 := by
      have h1 : ((2 * (decode k).2.card.factorial : ℕ) : ZMod q) =
          ((decode k).2.card.factorial : ZMod q) + ((decode k).2.card.factorial : ZMod q) := by
        rw [two_mul, Nat.cast_add]
      rw [h1] at hz
      have h2 := congrArg (fun x : ZMod q ↦ x - ((decode k).2.card.factorial : ZMod q)) hz
      simpa using h2.symm
    have hval : ((decode k).2.card.factorial : ZMod q).val = 0 := by
      rw [h0]; rfl
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)] at hval
    exact absurd hval (Nat.ne_of_gt (Nat.factorial_pos _))

/-- Repaired `corollary:subSeq` (`paper_long.tex:982-986`): given an encoding
`φ : ℕ × HomV V A → ℕ` whose restriction `n ↦ φ (n, h)` is injective for every `h`, there exists
a strictly increasing index sequence `m : ℕ → ℕ` such that for all `n` and all `i ≤ n`,
`hSeq i` agrees on `sSeq (m n)` and `tSeq (m n)`. -/
theorem corollary_subSeq {V : FiniteMonoidVariety} {A : Type}
    (hSeq : ℕ → HomV V A) (φ : ℕ × HomV V A → ℕ)
    (hφ_inj : ∀ h : HomV V A, Function.Injective fun n : ℕ ↦ φ (n, h))
    (sSeq tSeq : ℕ → List A)
    (hagree : ∀ (n : ℕ) (h : HomV V A),
      h.hom (ofList (sSeq (φ (n, h)))) = h.hom (ofList (tSeq (φ (n, h))))) :
    ∃ m : ℕ → ℕ, StrictMono m ∧
      ∀ (n : ℕ), ∀ i ≤ n,
        (hSeq i).hom (ofList (sSeq (m n))) = (hSeq i).hom (ofList (tSeq (m n))) := by
  classical
  let ψ (n : ℕ) : HomV V A := prodHomV fun i : Fin (n + 1) ↦ hSeq i.1
  have hex_gt : ∀ (k b : ℕ), ∃ N : ℕ, b < φ (N, ψ k) := by
    intro k b
    by_contra hle
    push Not at hle
    have hcard : Fintype.card (Fin (b + 1)) < Fintype.card (Fin (b + 2)) := by simp
    obtain ⟨x, y, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (fun j : Fin (b + 2) ↦ (⟨φ (j.1, ψ k), Nat.lt_succ_of_le (hle j.1)⟩ : Fin (b + 1))) hcard
    exact hne (Fin.ext (hφ_inj (ψ k) (congrArg Fin.val heq)))
  let chooseN : ℕ → ℕ :=
    Nat.rec 0 fun n prev ↦ Classical.choose (hex_gt (n + 1) (φ (prev, ψ n)))
  let m (n : ℕ) : ℕ := φ (chooseN n, ψ n)
  have hm_step : ∀ n : ℕ, m n < m (n + 1) := fun n ↦
    Classical.choose_spec (hex_gt (n + 1) (φ (chooseN n, ψ n)))
  refine ⟨m, strictMono_nat_of_lt_succ hm_step, fun n i hi ↦ ?_⟩
  exact prodHomV_eq_proj (fun j : Fin (n + 1) ↦ hSeq j.1)
    (hagree (chooseN n) (ψ n)) ⟨i, Nat.lt_succ_of_le hi⟩

end HomEnumeration

section CounterexamplesExPhn

/-- Counterexample to the literal statements of BOTH `lemma:exPhn` (`paper_long.tex:998-1008`)
and `lemma:exhn` (`paper_long.tex:1061-1066`): for `V = varJ1`, `A = Bool`, the language
`L = {w | |w| ≥ 3 ∧ (w.take 3).count true = 2}` lies in `(J₁ ⊡ P_arb)_Bool` (and hence satisfies
all `BlockProductEq (monoidsToLanguages varJ1) Bool`), and the 2-class partition `D` separating
`P = {(i, n) | i < 3 ∧ i + n + 1 ≥ 3}` from `Pᶜ` has infinite classes and lies inside `swapRel L`,
yet for every `n : ℕ` and every homomorphism `h : FreeMonoid Bool →* M` into `M ∈ varJ1`,
`s = 110 ++ 0^{max n 3 - 3} ∈ L` and `t = 100 ++ 0^{max n 3 - 3} ∉ L` have `n ≤ |s| = |t|`,
agree outside `P`, and satisfy `h(s[C]) = h(t[C])` for every class `C` of `D`. -/
theorem lemma_exPhn_and_exhn_literal_counterexample :
    ∃ (L : Set (List Bool)) (D : FinPartition (ℕ × ℕ)) (c0 : Fin D.numParts),
      L ∈ blockProduct (monoidsToLanguages varJ1) Bool ∧
      (∀ μ ν : Ultrafilter (List Bool),
        BlockProductEq (monoidsToLanguages varJ1) Bool μ ν → (L ∈ μ ↔ L ∈ ν)) ∧
      (∀ p q : ℕ × ℕ, D.partOf p = D.partOf q → (p, q) ∈ swapRel L) ∧
      (D.classSet c0).Infinite ∧
      ∀ (n : ℕ) (M : Type) [Monoid M] [Finite M], varJ1.mem M →
        ∀ h : FreeMonoid Bool →* M,
          ∃ (s t : List Bool) (hlen : s.length = t.length),
            n ≤ s.length ∧
            (∀ i : Fin s.length, (i.1, s.length - 1 - i.1) ∉ D.classSet c0 →
              s[i.1] = t[i.1]'(hlen ▸ i.2)) ∧
            (∀ c : Fin D.numParts,
              h (ofList (wordSlice s (D.classSet c))) =
                h (ofList (wordSlice t (D.classSet c)))) ∧
            s ∈ L ∧ t ∉ L := by
  let P : Set (ℕ × ℕ) := {x | x.1 < 3 ∧ 3 ≤ x.1 + x.2 + 1}
  let D : FinPartition (ℕ × ℕ) :=
    ⟨2, fun x ↦ if x.1 < 3 ∧ 3 ≤ x.1 + x.2 + 1 then ⟨0, by omega⟩ else ⟨1, by omega⟩⟩
  let c0 : Fin D.numParts := ⟨0, Nat.zero_lt_two⟩
  have hDc0 : D.classSet c0 = P := by
    ext x
    rw [FinPartition.mem_classSet]
    change (if x.1 < 3 ∧ 3 ≤ x.1 + x.2 + 1 then (⟨0, by omega⟩ : Fin 2) else ⟨1, by omega⟩) =
      ⟨0, Nat.zero_lt_two⟩ ↔ x.1 < 3 ∧ 3 ≤ x.1 + x.2 + 1
    split_ifs with hx
    · exact ⟨fun _ ↦ hx, fun _ ↦ rfl⟩
    · exact ⟨fun h ↦ absurd (congrArg Fin.val h) (by decide), fun h ↦ (hx h).elim⟩
  let L : Set (List Bool) := {w | 3 ≤ w.length ∧ (w.take 3).count true = 2}
  -- Show `L ∈ blockProduct (monoidsToLanguages varJ1) Bool`.
  have hLpos : ∀ r : ℕ, {w : List Bool | r < w.length ∧ w[r]? = some true} ∈
      blockProduct (monoidsToLanguages varJ1) Bool := by
    intro r
    let Dr : FinPartition (ℕ × ℕ) :=
      ⟨2, fun x ↦ if x.1 = r then ⟨0, by omega⟩ else ⟨1, by omega⟩⟩
    let _ : Monoid Bool :=
      { one := false
        mul := or
        mul_assoc := Bool.or_assoc
        one_mul := Bool.false_or
        mul_one := Bool.or_false }
    have hM : varJ1.mem Bool :=
      mem_varJ1_iff.mpr ⟨fun x y ↦ Bool.or_comm x y, fun x ↦ by cases x <;> rfl⟩
    let φ : FreeMonoid (Bool × Fin 2) →* Bool :=
      FreeMonoid.lift fun p ↦ if p.2.1 = 0 ∧ p.1 = true then true else false
    have hS : (φ ∘ ofList) ⁻¹' {true} ∈ (monoidsToLanguages varJ1).langs (Bool × Fin 2) :=
      mem_monoidsToLanguages_langs.mpr
        (FiniteMonoidVariety.recognizedBy_iff.mpr
          ⟨Bool, ‹Monoid Bool›, inferInstance, hM, φ, {true}, rfl⟩)
    have hfold : ∀ l : List (Bool × Fin 2),
        φ (ofList l) = true ↔ ∃ x ∈ l, x.2.1 = 0 ∧ x.1 = true := by
      intro l
      induction l with
      | nil =>
        rw [ofList_nil, map_one]
        change false = true ↔ _
        simp
      | cons a tl ih =>
        rw [show ofList (a :: tl) = of a * ofList tl from rfl, map_mul]
        change ((if a.2.1 = 0 ∧ a.1 = true then true else false) || φ (ofList tl)) = true ↔ _
        rw [Bool.or_eq_true, ih]
        rcases a with ⟨b, c⟩
        fin_cases c <;> cases b <;> simp
    have hEq : (natTransduction Dr) ⁻¹' ((φ ∘ ofList) ⁻¹' {true}) =
        {w : List Bool | r < w.length ∧ w[r]? = some true} := by
      ext w
      simp only [mem_preimage, Function.comp_apply, mem_singleton_iff, hfold]
      constructor
      · rintro ⟨x, hx, h0, ht⟩
        rw [List.mem_iff_getElem] at hx
        obtain ⟨i, hi, rfl⟩ := hx
        have hiw : i < w.length := by rwa [length_natTransduction] at hi
        rw [getElem_natTransduction] at h0 ht
        have hir : i = r := by
          by_contra hne
          simp [Dr, hne] at h0
        subst hir
        exact ⟨hiw, by rw [List.getElem?_eq_getElem hiw]; exact congrArg some ht⟩
      · rintro ⟨hrw, hwr⟩
        refine ⟨(natTransduction Dr w)[r]'(by simp [hrw]), List.getElem_mem _, ?_, ?_⟩
        · rw [getElem_natTransduction]; simp [Dr]
        · rw [getElem_natTransduction]
          rw [List.getElem?_eq_getElem hrw] at hwr
          exact Option.some.inj hwr
    rw [← hEq]
    exact preimage_natTransduction_mem_blockProduct Dr hS
  let L0 := {w : List Bool | 0 < w.length ∧ w[0]? = some true}
  let L1 := {w : List Bool | 1 < w.length ∧ w[1]? = some true}
  let L2 := {w : List Bool | 2 < w.length ∧ w[2]? = some true}
  let Llen3 : Set (List Bool) := {w : List Bool | w.length ∈ {n | 3 ≤ n}}
  have hLlen3 : Llen3 ∈ blockProduct (monoidsToLanguages varJ1) Bool :=
    lengthLang_mem_blockProduct
      (FiniteMonoidVariety.IsNontrivial.of_hasNonInvolution varJ1_hasNonInvolution) _
  have hLeq : L = Llen3 ∩ ((L0 ∩ L1 ∩ L2ᶜ) ∪ (L0 ∩ L1ᶜ ∩ L2) ∪ (L0ᶜ ∩ L1 ∩ L2)) := by
    ext w
    simp only [mem_inter_iff, mem_union, mem_compl_iff]
    change (3 ≤ w.length ∧ (w.take 3).count true = 2) ↔
      3 ≤ w.length ∧
      ((((0 < w.length ∧ w[0]? = some true) ∧ (1 < w.length ∧ w[1]? = some true)) ∧
        ¬ (2 < w.length ∧ w[2]? = some true) ∨
       ((0 < w.length ∧ w[0]? = some true) ∧ ¬ (1 < w.length ∧ w[1]? = some true)) ∧
        (2 < w.length ∧ w[2]? = some true)) ∨
       (¬ (0 < w.length ∧ w[0]? = some true) ∧ (1 < w.length ∧ w[1]? = some true)) ∧
        (2 < w.length ∧ w[2]? = some true))
    by_cases h3 : 3 ≤ w.length
    · have htake : w.take 3 = [w[0], w[1], w[2]] := by
        apply List.ext_getElem (by simp; omega)
        intro i hi1 hi2
        have hi3 : i < 3 := by simp at hi1; omega
        rw [List.getElem_take]
        rcases i with _ | _ | _ | i
        · rfl
        · rfl
        · rfl
        · omega
      have h0 : w[0]? = some w[0] := List.getElem?_eq_getElem (by omega)
      have h1 : w[1]? = some w[1] := List.getElem?_eq_getElem (by omega)
      have h2 : w[2]? = some w[2] := List.getElem?_eq_getElem (by omega)
      simp only [h3, true_and, htake, h0, h1, h2, Option.some.injEq, show 0 < w.length by omega,
        show 1 < w.length by omega, show 2 < w.length by omega]
      cases w[0] <;> cases w[1] <;> cases w[2] <;> decide
    · simp only [h3, false_and]
  let B := blockProduct (monoidsToLanguages varJ1) Bool
  have hLmem : L ∈ B := by
    rw [hLeq]
    exact B.inf_mem hLlen3 (B.sup_mem
      (B.sup_mem (B.inf_mem (B.inf_mem (hLpos 0) (hLpos 1)) (B.compl_mem (hLpos 2)))
        (B.inf_mem (B.inf_mem (hLpos 0) (B.compl_mem (hLpos 1))) (hLpos 2)))
      (B.inf_mem (B.inf_mem (B.compl_mem (hLpos 0)) (hLpos 1)) (hLpos 2)))
  have hDswap : ∀ p q : ℕ × ℕ, D.partOf p = D.partOf q → (p, q) ∈ swapRel L := by
    intro p q hpeq
    rw [mem_swapRel_iff]
    by_cases hsum : p.1 + p.2 = q.1 + q.2
    · right
      intro w hwlen
      change (3 ≤ w.length ∧ (w.take 3).count true = 2) ↔
        (3 ≤ (swapWord w p.1 q.1).length ∧ ((swapWord w p.1 q.1).take 3).count true = 2)
      rw [length_swapWord]
      by_cases h3 : 3 ≤ w.length
      · simp only [h3, true_and]
        have hp_lt : p.1 < w.length := by omega
        have hq_lt : q.1 < w.length := by omega
        have hpP_iff : p.1 < 3 ↔ q.1 < 3 := by
          have hp3 : 3 ≤ p.1 + p.2 + 1 := by omega
          have hq3 : 3 ≤ q.1 + q.2 + 1 := by omega
          dsimp only [D] at hpeq
          by_cases hp1 : p.1 < 3 <;> by_cases hq1 : q.1 < 3 <;> simp [hp1, hq1, hp3, hq3] at hpeq ⊢
        by_cases hp1 : p.1 < 3
        · have hq1 : q.1 < 3 := hpP_iff.mp hp1
          have hperm : ((swapWord w p.1 q.1).take 3).Perm (w.take 3) := by
            have h1 : (swapWord w p.1 q.1).take 3 =
                swapWord (w.take 3) p.1 q.1 := by
              apply List.ext_getElem (by simp)
              intro k hk1 hk2
              have hk3 : k < 3 := by simp at hk1; omega
              have hkw : k < w.length := by omega
              rw [List.getElem_take, getElem_swapWord hp_lt hq_lt hkw,
                getElem_swapWord (by rw [List.length_take]; omega)
                  (by rw [List.length_take]; omega) (by rw [List.length_take]; omega)]
              split_ifs <;> simp [List.getElem_take]
            have hperm' := wordSlice_swapWord_perm (w.take 3) univ (i := p.1) (j := q.1)
              (by rw [List.length_take]; omega) (by rw [List.length_take]; omega) trivial trivial
            rw [wordSlice_univ, wordSlice_univ] at hperm'
            rw [h1]
            exact hperm'
          rw [hperm.count_eq]
        · have hq1 : ¬ q.1 < 3 := fun h ↦ hp1 (hpP_iff.mpr h)
          have htake_eq : (swapWord w p.1 q.1).take 3 = w.take 3 := by
            apply List.ext_getElem (by simp)
            intro k hk1 hk2
            have hk3 : k < 3 := by simp at hk1; omega
            have hkw : k < w.length := by omega
            rw [List.getElem_take, List.getElem_take, getElem_swapWord hp_lt hq_lt hkw]
            have hkp : k ≠ p.1 := by omega
            have hkq : k ≠ q.1 := by omega
            simp [hkp, hkq]
          rw [htake_eq]
      · simp [h3]
    · exact Or.inl hsum
  have hPinf : (D.classSet c0).Infinite := by
    rw [hDc0]
    refine Set.infinite_of_injective_forall_mem (f := fun m : ℕ ↦ (0, m + 2))
      (fun a b h ↦ by injection h with _ h2; omega) (fun m ↦ ⟨by omega, by omega⟩)
  refine ⟨L, D, c0, hLmem, fun μ ν heq ↦ langSatisfiesEq_iff.mp ((satisfiesEq_iff _ _ _).mp
      (blockProduct_soundness varJ1_isCommutative heq) L hLmem), hDswap, hPinf, ?_⟩
  intro n M _ _ hMV h
  have hJ1 := mem_varJ1_iff.mp hMV
  let k : ℕ := max n 3
  let s : List Bool := [true, true, false] ++ List.replicate (k - 3) false
  let t : List Bool := [true, false, false] ++ List.replicate (k - 3) false
  have hslen : s.length = k := by simp [s, k]; omega
  have htlen : t.length = k := by simp [t, k]; omega
  have hs_take : s.take 3 = [true, true, false] := by simp [s]
  have ht_take : t.take 3 = [true, false, false] := by simp [t]
  have hout : ∀ i : Fin s.length, (i.1, s.length - 1 - i.1) ∉ D.classSet c0 →
      s[i.1] = t[i.1]'(by omega) := by
    intro i hi
    rw [hDc0] at hi
    have hi3 : 3 ≤ i.1 := by
      by_contra hlt
      apply hi
      exact ⟨by omega, by omega⟩
    have hs1 : s[i.1] = false := by
      simp only [s, List.getElem_append_right (by simp; omega : [true, true, false].length ≤ i.1),
        List.getElem_replicate]
    have ht1 : t[i.1]'(by omega) = false := by
      simp only [t, List.getElem_append_right (by simp; omega : [true, false, false].length ≤ i.1),
        List.getElem_replicate]
    rw [hs1, ht1]
  have hslice0 : ∀ w : List Bool, w.length = k → wordSlice w P = w.take 3 := fun w hwlen ↦
    wordSlice_eq_take_of_iff (by omega) fun i ↦ by
      change (i.1 < 3 ∧ 3 ≤ i.1 + (w.length - 1 - i.1) + 1) ↔ i.1 < 3
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, by omega⟩⟩
  refine ⟨s, t, by omega, by omega, hout, fun c ↦ ?_, ?_, ?_⟩
  · fin_cases c
    · change h (ofList (wordSlice s (D.classSet c0))) = h (ofList (wordSlice t (D.classSet c0)))
      rw [hDc0, hslice0 s hslen, hslice0 t htlen, hs_take, ht_take]
      have h1 : ofList [true, true, false] = of true * of true * of false := by
        simp [ofList_cons, mul_assoc]
      have h2 : ofList [true, false, false] = of true * (of false * of false) := by
        simp [ofList_cons]
      rw [h1, h2, map_mul, map_mul, map_mul, map_mul, ← sq, ← sq, hJ1.2, hJ1.2]
    · have hDc1 : D.classSet ⟨1, Nat.one_lt_two⟩ = Pᶜ := by
        ext x
        rw [FinPartition.mem_classSet]
        change (if x.1 < 3 ∧ 3 ≤ x.1 + x.2 + 1 then (⟨0, by omega⟩ : Fin 2) else ⟨1, by omega⟩) =
          ⟨1, Nat.one_lt_two⟩ ↔ ¬ (x.1 < 3 ∧ 3 ≤ x.1 + x.2 + 1)
        split_ifs with hx
        · exact ⟨fun h ↦ absurd (congrArg Fin.val h) Nat.zero_ne_one, fun h ↦ (h hx).elim⟩
        · exact ⟨fun _ ↦ hx, fun _ ↦ rfl⟩
      rw [hDc1]
      have hEqSlice : wordSlice s Pᶜ = wordSlice t Pᶜ :=
        wordSlice_eq_of_eqOn (by omega) fun i hi ↦ hout i (by rwa [hDc0])
      rw [hEqSlice]
  · exact ⟨by omega, by rw [hs_take]; decide⟩
  · rintro ⟨_, hcnt⟩
    rw [ht_take] at hcnt
    exact absurd hcnt (by decide)

end CounterexamplesExPhn

section SliceHelpers

/-- At a length `n`, `wordSlice (substWord (w, u, posSlice n P)) P = u` whenever `w.length = n`
and `u.length = (posSlice n P).length`. -/
theorem wordSlice_substWord_posSlice {A : Type} {w u : List A} {P : Set (ℕ × ℕ)}
    (hlen : u.length = (posSlice w.length P).length) :
    wordSlice (substWord (w, u, posSlice w.length P)) P = u := by
  have hD := mem_validSubstDomain_posSlice w u P hlen
  have hwlen : (substWord (w, u, posSlice w.length P)).length = w.length := length_substWord _
  have hpos_eq : posSlice (substWord (w, u, posSlice w.length P)).length P =
      posSlice w.length P := congrArg (posSlice · P) hwlen
  apply List.ext_getElem (by rw [length_wordSlice, hwlen, hlen])
  intro r hr1 hr2
  rw [getElem_wordSlice]
  have hrp : r < (posSlice w.length P).length := hlen ▸ hr2
  have hfst : ((posSlice (substWord (w, u, posSlice w.length P)).length P)[r]'(by
      rwa [← length_wordSlice])).1 = ((posSlice w.length P)[r]'hrp).1 := by
    congr 1
    exact List.getElem_of_eq hpos_eq (by rwa [← length_wordSlice])
  have hget := getElem_substWord_of_pos hD ⟨r, hrp⟩
  simpa [hfst] using hget

/-- Substituting `wordSlice t P` into `s` along `posSlice s.length P` produces `t` whenever `s`
and `t` have the same length and agree outside `P`. -/
theorem substWord_wordSlice_eq {A : Type} {s t : List A} {P : Set (ℕ × ℕ)}
    (hlen : s.length = t.length)
    (hout : ∀ i : Fin s.length, (i.1, s.length - 1 - i.1) ∉ P → s[i.1] = t[i.1]'(hlen ▸ i.2)) :
    substWord (s, wordSlice t P, posSlice s.length P) = t := by
  have hplen : (wordSlice t P).length = (posSlice s.length P).length := by
    rw [length_wordSlice, hlen]
  have hD := mem_validSubstDomain_posSlice s (wordSlice t P) P hplen
  have hpos_eq : posSlice t.length P = posSlice s.length P := congrArg (posSlice · P) hlen.symm
  apply List.ext_getElem (by rw [length_substWord, hlen])
  intro j hj1 hj2
  have hjs : j < s.length := hlen.symm ▸ hj2
  by_cases hjP : (j, s.length - 1 - j) ∈ P
  · have hmem : (j, s.length - 1 - j) ∈ posSlice s.length P :=
      mem_posSlice_iff.mpr ⟨hjs, rfl, hjP⟩
    rw [List.mem_iff_getElem] at hmem
    obtain ⟨r, hr, hreq⟩ := hmem
    have hget := getElem_substWord_of_pos hD ⟨r, hr⟩
    have h1 : (substWord (s, wordSlice t P, posSlice s.length P))[j] =
        (wordSlice t P)[r]'(hplen.symm ▸ hr) := by
      simpa [hreq] using hget
    rw [h1, getElem_wordSlice]
    have hfst : ((posSlice t.length P)[r]'(by rw [hpos_eq]; exact hr)).1 = j := by
      have he := List.getElem_of_eq hpos_eq (by rw [hpos_eq]; exact hr)
      have h2 := congrArg Prod.fst (he.trans hreq)
      exact h2
    simp [hfst]
  · have hnot : ∀ x ∈ posSlice s.length P, x.1 ≠ j := by
      intro x hx heq
      have hp := posSlice_props s.length P
      have hsum := hp.1 x hx
      have hxP := hp.2.2.2 x hx
      have hx_eq : x = (j, s.length - 1 - j) := Prod.ext heq (by omega)
      exact hjP (hx_eq ▸ hxP)
    rw [getElem_substWord_of_not_pos hD hjs hnot]
    exact hout ⟨j, hjs⟩ hjP

/-- Placing `r` on `posRest` and then `a` on `p` (where `p` and `posRest` partition
`posSlice s.length P`) produces a word of length `s.length` agreeing with `s` outside `P` whose
slice on `P` is a permutation of `a ++ r`. -/
theorem substWord_two_part_perm {A : Type} {s a r : List A} {P : Set (ℕ × ℕ)}
    {p posRest : List (ℕ × ℕ)}
    (hp_valid : (s, a, p) ∈ ValidSubstDomain A)
    (hr_valid : (s, r, posRest) ∈ ValidSubstDomain A)
    (hp_sub : ∀ x ∈ p, x ∈ posSlice s.length P)
    (hr_sub : ∀ x ∈ posRest, x ∈ posSlice s.length P)
    (hpart : ∀ x ∈ posSlice s.length P, (x ∈ p ∧ x ∉ posRest) ∨ (x ∉ p ∧ x ∈ posRest)) :
    let w0 := substWord (s, r, posRest)
    (w0, a, p) ∈ ValidSubstDomain A ∧
    (∀ i : Fin (substWord (w0, a, p)).length,
      (i.1, (substWord (w0, a, p)).length - 1 - i.1) ∉ P →
      (substWord (w0, a, p))[i.1] = s[i.1]'(lt_of_lt_of_eq i.2
        ((length_substWord (w0, a, p)).trans (length_substWord (s, r, posRest))))) ∧
    (wordSlice (substWord (w0, a, p)) P).Perm (a ++ r) := by
  classical
  let w0 := substWord (s, r, posRest)
  have hw0len : w0.length = s.length := length_substWord _
  have hpv := mem_validSubstDomain_iff.mp hp_valid
  have hrv := mem_validSubstDomain_iff.mp hr_valid
  have hw0_valid : (w0, a, p) ∈ ValidSubstDomain A :=
    mem_validSubstDomain_iff.mpr ⟨hpv.1, fun x hx ↦ by rw [hw0len]; exact hpv.2.1 x hx,
      hpv.2.2.1, fun x hx ↦ by rw [hw0len]; exact hpv.2.2.2 x hx⟩
  let w' := substWord (w0, a, p)
  have hw'len : w'.length = s.length := by rw [length_substWord, hw0len]
  have hout : ∀ i : Fin w'.length, (i.1, w'.length - 1 - i.1) ∉ P →
      w'[i.1] = s[i.1]'(hw'len ▸ i.2) := by
    intro i hi
    have hiP : (i.1, s.length - 1 - i.1) ∉ P := by simpa [hw'len] using hi
    have hnotp : ∀ x ∈ p, x.1 ≠ i.1 := by
      intro x hx heq
      have hxs := hp_sub x hx
      have hprops := posSlice_props s.length P
      have hsum := hprops.1 x hxs
      have hx_eq : x = (i.1, s.length - 1 - i.1) := by ext <;> omega
      exact hiP (hx_eq ▸ hprops.2.2.2 x hxs)
    have hnotr : ∀ x ∈ posRest, x.1 ≠ i.1 := by
      intro x hx heq
      have hxs := hr_sub x hx
      have hprops := posSlice_props s.length P
      have hsum := hprops.1 x hxs
      have hx_eq : x = (i.1, s.length - 1 - i.1) := by ext <;> omega
      exact hiP (hx_eq ▸ hprops.2.2.2 x hxs)
    have h1 := getElem_substWord_of_not_pos hw0_valid (length_substWord (w0, a, p) ▸ i.2) hnotp
    have h2 := getElem_substWord_of_not_pos hr_valid (hw'len ▸ i.2) hnotr
    exact h1.trans h2
  have hperm : (wordSlice w' P).Perm (a ++ r) := by
    rw [List.perm_iff_count]
    intro x
    rw [List.count_append, count_wordSlice]
    let S := Finset.univ.filter fun i : Fin w'.length ↦
      (i.1, w'.length - 1 - i.1) ∈ P ∧ w'[i.1] = x
    let Sp := S.filter fun i ↦ (i.1, s.length - 1 - i.1) ∈ p
    let Sr := S.filter fun i ↦ (i.1, s.length - 1 - i.1) ∈ posRest
    have hSunion : S = Sp ∪ Sr := by
      ext i
      simp only [Sp, Sr, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hiS
        have hiP : (i.1, s.length - 1 - i.1) ∈ P := by
          simpa [hw'len] using (Finset.mem_filter.mp hiS).2.1
        have hmem_sl : (i.1, s.length - 1 - i.1) ∈ posSlice s.length P :=
          mem_posSlice_iff.mpr ⟨hw'len ▸ i.2, rfl, hiP⟩
        rcases hpart _ hmem_sl with ⟨hp1, _⟩ | ⟨_, hr1⟩
        · exact Or.inl ⟨hiS, hp1⟩
        · exact Or.inr ⟨hiS, hr1⟩
      · rintro (⟨hiS, _⟩ | ⟨hiS, _⟩) <;> exact hiS
    have hSdisj : Disjoint Sp Sr := by
      rw [Finset.disjoint_left]
      intro i hip hir
      have hiS := (Finset.mem_filter.mp hip).1
      have hiP : (i.1, s.length - 1 - i.1) ∈ P := by
        simpa [hw'len] using (Finset.mem_filter.mp hiS).2.1
      have hmem_sl : (i.1, s.length - 1 - i.1) ∈ posSlice s.length P :=
        mem_posSlice_iff.mpr ⟨hw'len ▸ i.2, rfl, hiP⟩
      rcases hpart _ hmem_sl with ⟨_, hnr⟩ | ⟨hnp, _⟩
      · exact hnr (Finset.mem_filter.mp hir).2
      · exact hnp (Finset.mem_filter.mp hip).2
    have hcnt_fn : ∀ l : List A, l.count x =
        (Finset.univ.filter fun k : Fin l.length ↦ l[k.1] = x).card := fun l ↦ by
      rw [List.count_eq_length_filter]
      have h1 : l.filter (· == x) =
          ((List.finRange l.length).filter (fun i ↦ l[i.1] == x)).map (fun i ↦ l[i.1]) := by
        conv_lhs => rw [← List.ofFn_getElem (xs := l), List.ofFn_eq_map, List.filter_map]
        rfl
      rw [h1, List.length_map, ← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]
      congr 1; ext i; simp
    have hSp : Sp.card = a.count x := by
      rw [hcnt_fn a]
      symm
      refine Finset.card_bij
        (fun k _ ↦ ⟨(p[k.1]'(hpv.1 ▸ k.2)).1, by
          rw [hw'len]; exact hpv.2.2.2 _ (List.getElem_mem _)⟩) ?_ ?_ ?_
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
        have hkm : p[k.1]'(hpv.1 ▸ k.2) ∈ p := List.getElem_mem _
        have hks := hp_sub _ hkm
        have hprops := posSlice_props s.length P
        have hsum := hprops.1 _ hks
        have hpair_eq : ((p[k.1]'(hpv.1 ▸ k.2)).1, s.length - 1 - (p[k.1]'(hpv.1 ▸ k.2)).1) =
            p[k.1]'(hpv.1 ▸ k.2) := Prod.ext rfl (by omega)
        have hget := getElem_substWord_of_pos hw0_valid ⟨k.1, hpv.1 ▸ k.2⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩
        · simpa [hw'len, hpair_eq] using hprops.2.2.2 _ hks
        · exact hget.trans hk
        · simp [hpair_eq]
      · intro k₁ _ k₂ _ heq
        have hv : (p[k₁.1]'(hpv.1 ▸ k₁.2)).1 = (p[k₂.1]'(hpv.1 ▸ k₂.2)).1 := congrArg Fin.val heq
        by_contra hne
        rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h | h
        · have hlt := List.pairwise_iff_getElem.mp hpv.2.2.1 k₁.1 k₂.1
            (hpv.1 ▸ k₁.2) (hpv.1 ▸ k₂.2) h
          dsimp only at hlt hv; omega
        · have hlt := List.pairwise_iff_getElem.mp hpv.2.2.1 k₂.1 k₁.1
            (hpv.1 ▸ k₂.2) (hpv.1 ▸ k₁.2) h
          dsimp only at hlt hv; omega
      · intro i hi
        have hiS := (Finset.mem_filter.mp hi).1
        have hip := (Finset.mem_filter.mp hi).2
        rw [List.mem_iff_getElem] at hip
        obtain ⟨k, hk, hkeq⟩ := hip
        have hk1 : (p[k]'hk).1 = i.1 := congrArg Prod.fst hkeq
        refine ⟨⟨k, hpv.1.symm ▸ hk⟩, ?_, Fin.ext hk1⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hget := getElem_substWord_of_pos hw0_valid ⟨k, hk⟩
        have hwx : w'[i.1] = x := (Finset.mem_filter.mp hiS).2.2
        have hwx' : w'[(p[k]'hk).1]'(by rw [hw'len]; exact hpv.2.2.2 _ (List.getElem_mem _)) = x :=
          by simpa [hk1] using hwx
        exact hget.symm.trans hwx'
    have hSr : Sr.card = r.count x := by
      rw [hcnt_fn r]
      symm
      refine Finset.card_bij
        (fun k _ ↦ ⟨(posRest[k.1]'(hrv.1 ▸ k.2)).1, by
          rw [hw'len]; exact hrv.2.2.2 _ (List.getElem_mem _)⟩) ?_ ?_ ?_
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
        have hkm : posRest[k.1]'(hrv.1 ▸ k.2) ∈ posRest := List.getElem_mem _
        have hks := hr_sub _ hkm
        have hprops := posSlice_props s.length P
        have hsum := hprops.1 _ hks
        have hpair_eq : ((posRest[k.1]'(hrv.1 ▸ k.2)).1,
            s.length - 1 - (posRest[k.1]'(hrv.1 ▸ k.2)).1) = posRest[k.1]'(hrv.1 ▸ k.2) :=
          Prod.ext rfl (by omega)
        have hnotp : ∀ y ∈ p, y.1 ≠ (posRest[k.1]'(hrv.1 ▸ k.2)).1 := by
          intro y hy heq
          have hys := hp_sub y hy
          have hysum := hprops.1 y hys
          have hy_eq : y = posRest[k.1]'(hrv.1 ▸ k.2) := Prod.ext heq (by omega)
          rcases hpart _ hks with ⟨_, hnr⟩ | ⟨hnp, _⟩
          · exact hnr hkm
          · exact hnp (hy_eq ▸ hy)
        have h1 := getElem_substWord_of_not_pos hw0_valid
          (by rw [hw0len]; exact hrv.2.2.2 _ hkm) hnotp
        have h2 := getElem_substWord_of_pos hr_valid ⟨k.1, hrv.1 ▸ k.2⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩
        · simpa [hw'len, hpair_eq] using hprops.2.2.2 _ hks
        · exact (h1.trans h2).trans hk
        · simp [hpair_eq]
      · intro k₁ _ k₂ _ heq
        have hv : (posRest[k₁.1]'(hrv.1 ▸ k₁.2)).1 = (posRest[k₂.1]'(hrv.1 ▸ k₂.2)).1 :=
          congrArg Fin.val heq
        by_contra hne
        rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h | h
        · have hlt := List.pairwise_iff_getElem.mp hrv.2.2.1 k₁.1 k₂.1
            (hrv.1 ▸ k₁.2) (hrv.1 ▸ k₂.2) h
          dsimp only at hlt hv; omega
        · have hlt := List.pairwise_iff_getElem.mp hrv.2.2.1 k₂.1 k₁.1
            (hrv.1 ▸ k₂.2) (hrv.1 ▸ k₁.2) h
          dsimp only at hlt hv; omega
      · intro i hi
        have hiS := (Finset.mem_filter.mp hi).1
        have hir := (Finset.mem_filter.mp hi).2
        rw [List.mem_iff_getElem] at hir
        obtain ⟨k, hk, hkeq⟩ := hir
        have hk1 : (posRest[k]'hk).1 = i.1 := congrArg Prod.fst hkeq
        refine ⟨⟨k, hrv.1.symm ▸ hk⟩, ?_, Fin.ext hk1⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hkm : posRest[k]'hk ∈ posRest := List.getElem_mem _
        have hks := hr_sub _ hkm
        have hprops := posSlice_props s.length P
        have hnotp : ∀ y ∈ p, y.1 ≠ (posRest[k]'hk).1 := by
          intro y hy heq
          have hys := hp_sub y hy
          have hysum := hprops.1 y hys
          have hsum := hprops.1 _ hks
          have hy_eq : y = posRest[k]'hk := by ext <;> omega
          rcases hpart _ hks with ⟨_, hnr⟩ | ⟨hnp, _⟩
          · exact hnr hkm
          · exact hnp (hy_eq ▸ hy)
        have h1 := getElem_substWord_of_not_pos hw0_valid
          (by rw [hw0len]; exact hrv.2.2.2 _ hkm) hnotp
        have h2 := getElem_substWord_of_pos hr_valid ⟨k, hk⟩
        have hwx : w'[i.1] = x := (Finset.mem_filter.mp hiS).2.2
        have hwx' : w'[(posRest[k]'hk).1]'(by rw [hw'len]; exact hrv.2.2.2 _ hkm) = x := by
          simpa [hk1] using hwx
        exact (h1.trans h2).symm.trans hwx'
    change S.card = a.count x + r.count x
    rw [hSunion, Finset.card_union_of_disjoint hSdisj, hSp, hSr]
  exact ⟨hw0_valid, hout, hperm⟩

/-- Pigeonhole on a list `l : List (ℕ × ℕ)` colored by `D : FinPartition (ℕ × ℕ)`: if
`l.length ≥ D.numParts * B + 1`, some color `c` occurs at least `B + 1` times in `l`. -/
theorem exists_class_large_filter (D : FinPartition (ℕ × ℕ)) (B : ℕ)
    (l : List (ℕ × ℕ)) (hlen : D.numParts * B + 1 ≤ l.length) :
    ∃ c : Fin D.numParts, B + 1 ≤ (l.filter fun x ↦ decide (D.partOf x = c)).length := by
  have hsum : ∀ l' : List (ℕ × ℕ),
      ∑ c : Fin D.numParts, (l'.filter fun x ↦ decide (D.partOf x = c)).length = l'.length := by
    intro l'
    induction l' with
    | nil => simp
    | cons a tl ih =>
      simp only [List.filter_cons, List.length_cons]
      have hsplit : ∀ c : Fin D.numParts,
          (if decide (D.partOf a = c) then a :: tl.filter (fun x ↦ decide (D.partOf x = c))
            else tl.filter (fun x ↦ decide (D.partOf x = c))).length =
          (tl.filter (fun x ↦ decide (D.partOf x = c))).length +
            (if D.partOf a = c then 1 else 0) := by
        intro c
        by_cases hc : D.partOf a = c <;> simp [hc]
      simp_rw [hsplit, Finset.sum_add_distrib]
      rw [ih]
      simp
  by_contra hlt
  push Not at hlt
  have h1 : ∑ c : Fin D.numParts,
      (l.filter fun x ↦ decide (D.partOf x = c)).length ≤
      ∑ _c : Fin D.numParts, B :=
    Finset.sum_le_sum fun c _ ↦ Nat.lt_succ_iff.mp (hlt c)
  rw [hsum l] at h1
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h1
  omega

/-- Ultrafilter pushforward depends only on values on any member set. -/
theorem ultrafilter_map_eq_of_eqOn {X Y : Type*} {Γ : Ultrafilter X}
    {g₁ g₂ : X → Y} {E : Set X} (hE : E ∈ Γ) (heq : ∀ x ∈ E, g₁ x = g₂ x) :
    Γ.map g₁ = Γ.map g₂ := by
  apply Ultrafilter.ext
  intro S
  simp only [Ultrafilter.mem_map]
  constructor
  · intro h1
    refine mem_of_superset (Filter.inter_mem h1 hE) ?_
    intro x ⟨hx1, hxE⟩
    change g₂ x ∈ S
    rw [← heq x hxE]
    exact hx1
  · intro h2
    refine mem_of_superset (Filter.inter_mem h2 hE) ?_
    intro x ⟨hx2, hxE⟩
    change g₁ x ∈ S
    rw [heq x hxE]
    exact hx2

end SliceHelpers

end Papers.arxiv_1510_04849
