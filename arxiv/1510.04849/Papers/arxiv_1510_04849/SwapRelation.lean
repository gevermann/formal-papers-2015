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

public import Papers.arxiv_1510_04849.Soundness

import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.List.OfFn

/-!
# Position-Swap Relation `R_L`, Finite-Index Partition, and Slice Permutation Invariance

This module formalizes the first part of Section 8 (`paper_long.tex:857-960`) of Czarnetzki and
Krebs, *Using Duality in Circuit Complexity* (`arXiv:1510.04849`): the swap operation `w · (ij)`,
the swap equivalence relation `R_L` (with a counterexample to the literal definition at
`paper_long.tex:859` that omits `|w| = i + n + 1`), Lemma `lemma:finIndex`, Corollary
`corollary:finIndex`, and permutation invariance of `L` inside any `R_L`-homogeneous class `P`.

## Main definitions

* `swapWord`: exchanges letters at positions `i` and `j` of a word `w` (`paper_long.tex:857`).
* `swapRelLiteral` and `swapRel`: the literal (`paper_long.tex:859`) and repaired (exact length
  `|w| = i + n + 1`) swap relations `R_L` on `ℕ × ℕ`.
* `SatisfiesBlockProductEqOfId`: satisfaction of the equation family `ℰ_{[u=v]}`.
* `wordSlice` and `posSlice`: the extracted subword `w[P]` and sorted position list `P[w]`
  (`paper_long.tex:992-995`).

## Main results

* `lemma_finIndex_literal_counterexample`: concrete language in `(J₁ ⊡ P_arb)_Bool` whose literal
  `swapRelLiteral` contains no finite-index equivalence relation.
* `lemma_finIndex`: repaired `lemma:finIndex` (`paper_long.tex:913-915`).
* `corollary_finIndex`: repaired `corollary:finIndex` (`paper_long.tex:958-960`).
* `mem_iff_of_perm_in_class`: permuting letters within an `R_L`-homogeneous class preserves
  membership in `L`.
-/

public section

namespace Papers.arxiv_1510_04849

open Set Filter Topology FreeMonoid

section SwapWord

/-- Word `w · (ij)` obtained by swapping the letters at positions `i` and `j` when both are in
bounds, and leaving `w` unchanged otherwise (`paper_long.tex:857`). -/
def swapWord {A : Type} (w : List A) (i j : ℕ) : List A :=
  if h : i < w.length ∧ j < w.length then
    List.ofFn fun k : Fin w.length ↦
      if k.1 = i then w[j]'h.2
      else if k.1 = j then w[i]'h.1
      else w[k.1]
  else w

/-- `swapWord` preserves word length. -/
@[simp]
theorem length_swapWord {A : Type} (w : List A) (i j : ℕ) :
    (swapWord w i j).length = w.length := by
  unfold swapWord
  split_ifs <;> simp

/-- Indexing into `swapWord w i j` when `i, j < w.length`. -/
theorem getElem_swapWord {A : Type} {w : List A} {i j k : ℕ}
    (hi : i < w.length) (hj : j < w.length) (hk : k < w.length) :
    (swapWord w i j)[k]'(by simpa using hk) =
      if k = i then w[j] else if k = j then w[i] else w[k] := by
  simp only [swapWord, hi, hj, and_self, ↓reduceDIte, List.getElem_ofFn]

/-- Swapping a position with itself leaves `w` unchanged. -/
@[simp]
theorem swapWord_self {A : Type} (w : List A) (i : ℕ) :
    swapWord w i i = w := by
  by_cases hi : i < w.length
  · apply List.ext_getElem (length_swapWord w i i)
    intro k hk1 hk2
    rw [getElem_swapWord hi hi hk2]
    split_ifs with h
    · subst h; rfl
    · rfl
  · simp [swapWord, hi]

/-- Swapping positions `i` and `j` is symmetric in `i` and `j`. -/
theorem swapWord_comm {A : Type} (w : List A) (i j : ℕ) :
    swapWord w i j = swapWord w j i := by
  by_cases h : i < w.length ∧ j < w.length
  · apply List.ext_getElem (by simp)
    intro k hk1 hk2
    have hkw : k < w.length := by simpa using hk1
    rw [getElem_swapWord h.1 h.2 hkw, getElem_swapWord h.2 h.1 hkw]
    by_cases hki : k = i
    · subst hki
      by_cases hkj : k = j
      · subst hkj; simp
      · simp [hkj]
    · by_cases hkj : k = j
      · subst hkj; simp [hki]
      · simp [hki, hkj]
  · have h' : ¬ (j < w.length ∧ i < w.length) := fun ⟨h1, h2⟩ ↦ h ⟨h2, h1⟩
    simp [swapWord, h, h']

/-- Swapping positions `i` and `j` twice recovers `w`. -/
@[simp]
theorem swapWord_swapWord {A : Type} (w : List A) (i j : ℕ) :
    swapWord (swapWord w i j) i j = w := by
  by_cases h : i < w.length ∧ j < w.length
  · apply List.ext_getElem (by simp)
    intro k hk1 hk2
    have hi' : i < (swapWord w i j).length := by simpa using h.1
    have hj' : j < (swapWord w i j).length := by simpa using h.2
    have hk' : k < (swapWord w i j).length := by simpa using hk2
    rw [getElem_swapWord hi' hj' hk']
    by_cases hki : k = i
    · subst hki
      simp only [↓reduceIte, getElem_swapWord h.1 h.2 h.2]
      by_cases hij : j = k
      · subst hij; simp
      · simp [hij]
    · by_cases hkj : k = j
      · subst hkj
        simp only [hki, ↓reduceIte, getElem_swapWord h.1 h.2 h.1]
      · simp only [hki, hkj, ↓reduceIte, getElem_swapWord h.1 h.2 hk2]
  · simp [swapWord, h]

/-- Validity of a 2-position substitution tuple `(w, [a, b], [(i, |w|-1-i), (j, |w|-1-j)])`. -/
theorem pair_mem_validSubstDomain {A : Type} (w : List A) (a b : A) {i j : ℕ}
    (hij : i < j) (hj : j < w.length) :
    (w, [a, b], [(i, w.length - 1 - i), (j, w.length - 1 - j)]) ∈ ValidSubstDomain A := by
  refine mem_validSubstDomain_iff.mpr ⟨rfl, ?_, ?_, ?_⟩
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> dsimp only <;> omega
  · simp [hij]
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> dsimp only <;> omega

/-- Substituting `[w[i], w[j]]` back into positions `i < j` recovers `w`. -/
theorem substWord_pair_self {A : Type} (w : List A) {i j : ℕ}
    (hij : i < j) (hj : j < w.length) :
    substWord (w, [w[i]'(Nat.lt_trans hij hj), w[j]],
      [(i, w.length - 1 - i), (j, w.length - 1 - j)]) = w := by
  have hi : i < w.length := Nat.lt_trans hij hj
  have hD := pair_mem_validSubstDomain w w[i] w[j] hij hj
  apply List.ext_getElem (length_substWord _)
  intro k hk1 hk2
  by_cases hki : k = i
  · subst hki
    simpa using getElem_substWord_of_pos hD ⟨0, by simp⟩
  · by_cases hkj : k = j
    · subst hkj
      simpa using getElem_substWord_of_pos hD ⟨1, by simp⟩
    · have hnot : ∀ p ∈ [(i, w.length - 1 - i), (j, w.length - 1 - j)], p.1 ≠ k := by
        intro p hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl
        · exact Ne.symm hki
        · exact Ne.symm hkj
      exact getElem_substWord_of_not_pos hD hk2 hnot

/-- Substituting `[w[j], w[i]]` into positions `i < j` yields `swapWord w i j`. -/
theorem substWord_pair_swap {A : Type} (w : List A) {i j : ℕ}
    (hij : i < j) (hj : j < w.length) :
    substWord (w, [w[j], w[i]'(Nat.lt_trans hij hj)],
      [(i, w.length - 1 - i), (j, w.length - 1 - j)]) = swapWord w i j := by
  have hi : i < w.length := Nat.lt_trans hij hj
  have hD := pair_mem_validSubstDomain w w[j] w[i] hij hj
  apply List.ext_getElem (by simp)
  intro k hk1 hk2
  have hkw : k < w.length := by simpa using hk2
  rw [getElem_swapWord hi hj hkw]
  by_cases hki : k = i
  · subst hki
    simp only [↓reduceIte]
    simpa using getElem_substWord_of_pos hD ⟨0, by simp⟩
  · by_cases hkj : k = j
    · subst hkj
      simp only [hki, ↓reduceIte]
      simpa using getElem_substWord_of_pos hD ⟨1, by simp⟩
    · simp only [hki, hkj, ↓reduceIte]
      have hnot : ∀ p ∈ [(i, w.length - 1 - i), (j, w.length - 1 - j)], p.1 ≠ k := by
        intro p hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl
        · exact Ne.symm hki
        · exact Ne.symm hkj
      exact getElem_substWord_of_not_pos hD hkw hnot

end SwapWord

section SwapRelAndFinIndex

/-- Literal swap relation `R_L` from `paper_long.tex:859`, which tests all words of length
`> i, j` rather than only words of length `i + n + 1`. -/
def swapRelLiteral {A : Type} (L : Set (List A)) : Set ((ℕ × ℕ) × (ℕ × ℕ)) :=
  {pq | pq.1.1 + pq.1.2 ≠ pq.2.1 + pq.2.2 ∨
    ∀ w : List A, pq.1.1 < w.length → pq.2.1 < w.length →
      (w ∈ L ↔ swapWord w pq.1.1 pq.2.1 ∈ L)}

/-- Membership characterization for `swapRelLiteral`. -/
theorem mem_swapRelLiteral_iff {A : Type} {L : Set (List A)} {p q : ℕ × ℕ} :
    (p, q) ∈ swapRelLiteral L ↔
      p.1 + p.2 ≠ q.1 + q.2 ∨
        ∀ w : List A, p.1 < w.length → q.1 < w.length → (w ∈ L ↔ swapWord w p.1 q.1 ∈ L) :=
  Iff.rfl

/-- Repaired swap relation `R_L` (`paper_long.tex:859`) enforcing exact word length
`|w| = i + n + 1` so that `(i, n)` and `(j, m)` correspond to the actual positions
`(i, |w| - 1 - i)` and `(j, |w| - 1 - j)` in `w`. -/
def swapRel {A : Type} (L : Set (List A)) : Set ((ℕ × ℕ) × (ℕ × ℕ)) :=
  {pq | pq.1.1 + pq.1.2 ≠ pq.2.1 + pq.2.2 ∨
    ∀ w : List A, w.length = pq.1.1 + pq.1.2 + 1 →
      (w ∈ L ↔ swapWord w pq.1.1 pq.2.1 ∈ L)}

/-- Membership characterization for `swapRel`. -/
theorem mem_swapRel_iff {A : Type} {L : Set (List A)} {p q : ℕ × ℕ} :
    (p, q) ∈ swapRel L ↔
      p.1 + p.2 ≠ q.1 + q.2 ∨
        ∀ w : List A, w.length = p.1 + p.2 + 1 → (w ∈ L ↔ swapWord w p.1 q.1 ∈ L) :=
  Iff.rfl

/-- Satisfaction of the block-product equation family `ℰ_{[u=v]}` by a language `L`
(`paper_long.tex:849-852`). -/
def SatisfiesBlockProductEqOfId {A : Type}
    (u v : FreeProfiniteMonoid A) (L : Set (List A)) : Prop :=
  ∀ (γu γv : Ultrafilter (SubstTuple A)) (α : Ultrafilter (ℕ × ℕ)),
    γu.map lenPresMap = γv.map lenPresMap →
    (FreeProfiniteMonoid.toStoneReg u).sets ⊆ (γu.map projSub).sets →
    (FreeProfiniteMonoid.toStoneReg v).sets ⊆ (γv.map projSub).sets →
    betaContentPos γu = singletonCompact α →
    betaContentPos γv = singletonCompact α →
    (L ∈ γu.map substWord ↔ L ∈ γv.map substWord)

/-- If `L` satisfies all equations in `BlockProductEq (monoidsToLanguages V) A` for a commutative
variety `V`, then `L` satisfies `ℰ_{[ab=ba]}` for all `a, b ∈ A`. -/
theorem satisfiesBlockProductEqOfId_comm {V : FiniteMonoidVariety} (hcomm : V.IsCommutative)
    {A : Type} [Finite A] {L : Set (List A)}
    (hL : ∀ μ ν : Ultrafilter (List A),
      BlockProductEq (monoidsToLanguages V) A μ ν → (L ∈ μ ↔ L ∈ ν))
    (a b : A) :
    SatisfiesBlockProductEqOfId
      (FreeProfiniteMonoid.ofWord [a, b]) (FreeProfiniteMonoid.ofWord [b, a]) L := by
  intro γu γv α hlam hu hv hcu hcv
  have hVid : VarietySatisfiesProfiniteId (monoidsToLanguages V)
      (FreeProfiniteMonoid.ofWord [a, b]) (FreeProfiniteMonoid.ofWord [b, a]) := by
    rw [varietySatisfiesProfiniteId_iff]
    intro M _ _ hMV
    rw [monoidSatisfiesProfiniteId_iff]
    intro φ
    simp only [FreeProfiniteMonoid.extendHom_ofWord]
    have h1 : ofList [a, b] = of a * of b := by simp [ofList_cons]
    have h2 : ofList [b, a] = of b * of a := by simp [ofList_cons]
    rw [h1, h2, map_mul, map_mul, hcomm.mul_comm hMV]
  exact hL (γu.map substWord) (γv.map substWord)
    (blockProductEq_iff.mpr
      ⟨FreeProfiniteMonoid.ofWord [a, b], FreeProfiniteMonoid.ofWord [b, a],
        γu, γv, α, hVid, hlam, hu, hv, hcu, hcv, rfl, rfl⟩)

/-- Counterexample to the literal definition of `R_L` (`paper_long.tex:859`) in
`lemma:finIndex` (`paper_long.tex:913-915`): the language `L_mid` of even-length binary words
having a single `true` at their midpoint `k` (`|w| = 2k, k ≥ 1`) belongs to `(J₁ ⊡ P_arb)_Bool`
(and hence satisfies all `BlockProductEq (monoidsToLanguages varJ1) Bool`, in particular all
`ℰ_{[ab=ba]}`), yet `swapRelLiteral L_mid` contains no finite-index equivalence relation. -/
theorem lemma_finIndex_literal_counterexample :
    ∃ L : Set (List Bool),
      L ∈ blockProduct (monoidsToLanguages varJ1) Bool ∧
      (∀ a b : Bool, SatisfiesBlockProductEqOfId
        (FreeProfiniteMonoid.ofWord [a, b]) (FreeProfiniteMonoid.ofWord [b, a]) L) ∧
      ∀ D : FinPartition (ℕ × ℕ),
        ∃ p q : ℕ × ℕ, D.partOf p = D.partOf q ∧ (p, q) ∉ swapRelLiteral L := by
  let L : Set (List Bool) :=
    {w | ∃ k ≥ 1, w.length = 2 * k ∧ w[k]? = some true ∧ ∀ j, j ≠ k → w[j]? ≠ some true}
  let Dmid : FinPartition (ℕ × ℕ) :=
    ⟨2, fun p ↦ if p.1 = p.2 + 1 then ⟨0, by omega⟩ else ⟨1, by omega⟩⟩
  let Llen : Set (List Bool) := {w : List Bool | w.length ∈ {n | ∃ k ≥ 1, n = 2 * k}}
  have hLlen : Llen ∈ blockProduct (monoidsToLanguages varJ1) Bool :=
    lengthLang_mem_blockProduct
      (FiniteMonoidVariety.IsNontrivial.of_hasNonInvolution varJ1_hasNonInvolution) _
  -- `Lhas1`: at least one `true` in `Dmid`-class 0 (recognized by `(Bool, ||)` in `varJ1`).
  have hLhas1 : {w : List Bool | ∃ i : Fin w.length,
      (Dmid.partOf (i.1, w.length - 1 - i.1)).1 = 0 ∧ w[i.1] = true} ∈
      blockProduct (monoidsToLanguages varJ1) Bool := by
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
        (FiniteMonoidVariety.recognizedBy_iff.mpr ⟨Bool, ‹Monoid Bool›, inferInstance, hM, φ,
          {true}, rfl⟩)
    have hEq : (natTransduction Dmid) ⁻¹' ((φ ∘ ofList) ⁻¹' {true}) =
        {w : List Bool | ∃ i : Fin w.length,
          (Dmid.partOf (i.1, w.length - 1 - i.1)).1 = 0 ∧ w[i.1] = true} := by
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
      ext w
      simp only [mem_preimage, Function.comp_apply, mem_singleton_iff, hfold]
      constructor
      · rintro ⟨x, hx, h0, ht⟩
        rw [List.mem_iff_getElem] at hx
        obtain ⟨i, hi, rfl⟩ := hx
        have hiw : i < w.length := by rwa [length_natTransduction] at hi
        rw [getElem_natTransduction] at h0 ht
        exact ⟨⟨i, hiw⟩, h0, ht⟩
      · rintro ⟨i, hi0, hit⟩
        refine ⟨(natTransduction Dmid w)[i.1]'(by simp), List.getElem_mem _, ?_, ?_⟩
        · rw [getElem_natTransduction]; exact hi0
        · rw [getElem_natTransduction]; exact hit
    rw [← hEq]
    exact preimage_natTransduction_mem_blockProduct Dmid hS
  -- `Lno1`: no `true` in `Dmid`-class 1 (recognized by `(Bool, &&)` in `varJ1`).
  have hLno1 : {w : List Bool | ∀ i : Fin w.length,
      (Dmid.partOf (i.1, w.length - 1 - i.1)).1 = 1 → w[i.1] = false} ∈
      blockProduct (monoidsToLanguages varJ1) Bool := by
    let _ : Monoid Bool :=
      { one := true
        mul := and
        mul_assoc := Bool.and_assoc
        one_mul := Bool.true_and
        mul_one := Bool.and_true }
    have hM : varJ1.mem Bool :=
      mem_varJ1_iff.mpr ⟨fun x y ↦ Bool.and_comm x y, fun x ↦ by cases x <;> rfl⟩
    let φ : FreeMonoid (Bool × Fin 2) →* Bool :=
      FreeMonoid.lift fun p ↦ if p.2.1 = 1 ∧ p.1 = true then false else true
    have hS : (φ ∘ ofList) ⁻¹' {true} ∈ (monoidsToLanguages varJ1).langs (Bool × Fin 2) :=
      mem_monoidsToLanguages_langs.mpr
        (FiniteMonoidVariety.recognizedBy_iff.mpr ⟨Bool, ‹Monoid Bool›, inferInstance, hM, φ,
          {true}, rfl⟩)
    have hEq : (natTransduction Dmid) ⁻¹' ((φ ∘ ofList) ⁻¹' {true}) =
        {w : List Bool | ∀ i : Fin w.length,
          (Dmid.partOf (i.1, w.length - 1 - i.1)).1 = 1 → w[i.1] = false} := by
      have hfold : ∀ l : List (Bool × Fin 2),
          φ (ofList l) = true ↔ ∀ x ∈ l, x.2.1 = 1 → x.1 = false := by
        intro l
        induction l with
        | nil =>
          rw [ofList_nil, map_one]
          change true = true ↔ _
          simp
        | cons a tl ih =>
          rw [show ofList (a :: tl) = of a * ofList tl from rfl, map_mul]
          change ((if a.2.1 = 1 ∧ a.1 = true then false else true) && φ (ofList tl)) = true ↔ _
          rw [Bool.and_eq_true, ih]
          rcases a with ⟨b, c⟩
          fin_cases c <;> cases b <;> simp
      ext w
      simp only [mem_preimage, Function.comp_apply, mem_singleton_iff, hfold]
      constructor
      · intro hall i hi1
        have hmem := hall ((natTransduction Dmid w)[i.1]'(by simp)) (List.getElem_mem _)
        rw [getElem_natTransduction] at hmem
        exact hmem hi1
      · intro hall x hx hx1
        rw [List.mem_iff_getElem] at hx
        obtain ⟨i, hi, rfl⟩ := hx
        have hiw : i < w.length := by rwa [length_natTransduction] at hi
        rw [getElem_natTransduction] at hx1 ⊢
        exact hall ⟨i, hiw⟩ hx1
    rw [← hEq]
    exact preimage_natTransduction_mem_blockProduct Dmid hS
  have hLeq : L = Llen ∩
      {w : List Bool | ∃ i : Fin w.length,
        (Dmid.partOf (i.1, w.length - 1 - i.1)).1 = 0 ∧ w[i.1] = true} ∩
      {w : List Bool | ∀ i : Fin w.length,
        (Dmid.partOf (i.1, w.length - 1 - i.1)).1 = 1 → w[i.1] = false} := by
    ext w
    simp only [mem_inter_iff, L, Llen]
    constructor
    · rintro ⟨k, hk1, hlen, hwk, hoth⟩
      refine ⟨⟨⟨k, hk1, hlen⟩, ⟨⟨k, by omega⟩, ?_, ?_⟩⟩, fun i hi1 ↦ ?_⟩
      · simp [Dmid]; omega
      · rw [List.getElem?_eq_getElem (by omega)] at hwk
        exact Option.some.inj hwk
      · have hne : i.1 ≠ k := by
          intro heq
          have : (Dmid.partOf (i.1, w.length - 1 - i.1)).1 = 0 := by
            simp [Dmid]; omega
          omega
        have hnot := hoth i.1 hne
        rw [List.getElem?_eq_getElem i.2] at hnot
        cases hb : w[i.1]
        · rfl
        · exact (hnot (congrArg some hb)).elim
    · rintro ⟨⟨⟨k, hk1, hlen⟩, ⟨i, hi0, hit⟩⟩, hno1⟩
      have hik : i.1 = k := by
        by_contra hne
        have : (Dmid.partOf (i.1, w.length - 1 - i.1)).1 = 1 := by
          simp only [Dmid]
          have : i.1 ≠ w.length - 1 - i.1 + 1 := by omega
          simp [this]
        omega
      refine ⟨k, hk1, hlen, ?_, fun j hj ↦ ?_⟩
      · rw [← hik, List.getElem?_eq_getElem i.2]
        exact congrArg some hit
      · by_cases hjw : j < w.length
        · have hj1 : (Dmid.partOf (j, w.length - 1 - j)).1 = 1 := by
            simp only [Dmid]
            have : j ≠ w.length - 1 - j + 1 := by omega
            simp [this]
          have hf := hno1 ⟨j, hjw⟩ hj1
          rw [List.getElem?_eq_getElem hjw, hf]
          decide
        · rw [List.getElem?_eq_none (by omega)]
          decide
  have hLmem : L ∈ blockProduct (monoidsToLanguages varJ1) Bool := by
    rw [hLeq]
    exact (blockProduct (monoidsToLanguages varJ1) Bool).inf_mem
      ((blockProduct (monoidsToLanguages varJ1) Bool).inf_mem hLlen hLhas1) hLno1
  refine ⟨L, hLmem, fun a b ↦ satisfiesBlockProductEqOfId_comm varJ1_isCommutative
    (fun μ ν heq ↦ langSatisfiesEq_iff.mp ((satisfiesEq_iff _ _ _).mp
      (blockProduct_soundness varJ1_isCommutative heq) L hLmem)) a b, fun D ↦ ?_⟩
  let S : ℕ := D.numParts
  have hcard : Fintype.card (Fin D.numParts) < Fintype.card (Fin (S + 1)) := by simp [S]
  obtain ⟨i, j, hij_ne, hpart_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun t : Fin (S + 1) ↦ D.partOf (t.1, S - t.1)) hcard
  have hord : i.1 < j.1 ∨ j.1 < i.1 := Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hij_ne)
  obtain ⟨a, b, hab_lt, hbS, hpeq⟩ : ∃ a b : ℕ, a < b ∧ b ≤ S ∧
      D.partOf (a, S - a) = D.partOf (b, S - b) := by
    rcases hord with h | h
    · exact ⟨i.1, j.1, h, Nat.le_of_lt_succ j.2, hpart_eq⟩
    · exact ⟨j.1, i.1, h, Nat.le_of_lt_succ i.2, hpart_eq.symm⟩
  refine ⟨(a, S - a), (b, S - b), hpeq, ?_⟩
  rw [mem_swapRelLiteral_iff]
  push Not
  have hsum : a + (S - a) = b + (S - b) := by omega
  refine ⟨hsum, ?_⟩
  let w : List Bool := List.ofFn fun t : Fin (2 * b) ↦ decide (t.1 = b)
  refine ⟨w, by simp [w]; omega, by simp [w]; omega, ?_⟩
  have hwL : w ∈ L := by
    refine ⟨b, by omega, by simp [w], ?_, fun j hj ↦ ?_⟩
    · rw [List.getElem?_eq_getElem (by simp [w]; omega)]
      simp [w]
    · by_cases hjb : j < 2 * b
      · rw [List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact hjb)]
        simp [w, hj]
      · rw [List.getElem?_eq_none (by simp [w]; omega)]
        decide
  have hswapNotL : swapWord w a b ∉ L := by
    rintro ⟨k, _, hlen, hwk, _⟩
    have hkb : k = b := by
      have : (swapWord w a b).length = 2 * b := by simp [w]
      omega
    subst k
    have hget := getElem_swapWord (w := w) (i := a) (j := b) (k := b)
      (by simp [w]; omega) (by simp [w]; omega) (by simp [w]; omega)
    have hab_ne : b ≠ a := Nat.ne_of_gt hab_lt
    simp only [hab_ne, ↓reduceIte] at hget
    have hwa : w[a]'(by simp [w]; omega) = false := by simp [w, Nat.ne_of_lt hab_lt]
    rw [hwa] at hget
    rw [List.getElem?_eq_getElem (by simp [w]; omega), hget] at hwk
    exact absurd hwk (by decide)
  exact Or.inl ⟨hwL, hswapNotL⟩

/-- Repaired `lemma:finIndex` (`paper_long.tex:913-915`): if a language `L` over a finite alphabet
`A` satisfies all equations `ℰ_{[ab=ba]}` for `a, b ∈ A`, then `swapRel L` contains a finite-index
equivalence relation (represented as a `FinPartition (ℕ × ℕ)`). -/
theorem lemma_finIndex {A : Type} [Finite A] {L : Set (List A)}
    (hcomm : ∀ a b : A, SatisfiesBlockProductEqOfId
      (FreeProfiniteMonoid.ofWord [a, b]) (FreeProfiniteMonoid.ofWord [b, a]) L) :
    ∃ D : FinPartition (ℕ × ℕ),
      ∀ p q : ℕ × ℕ, D.partOf p = D.partOf q → (p, q) ∈ swapRel L := by
  classical
  -- For each `(a, b) ∈ A × A`, define `S_ab`, `S_ba`, and `M_ab` (`paper_long.tex:918-929`).
  let Sab (a b : A) : Set (SubstTuple A) :=
    {t | ∃ (i j : ℕ) (hi : i < t.1.length) (hj : j < t.1.length),
      i < j ∧ t.2.1 = [a, b] ∧
      t.2.2 = [(i, t.1.length - 1 - i), (j, t.1.length - 1 - j)] ∧
      t.1[i] = a ∧ t.1[j] = b ∧ t.1 ∈ L ∧ swapWord t.1 i j ∉ L}
  let Sba (a b : A) : Set (SubstTuple A) :=
    {t | ∃ (i j : ℕ) (hi : i < t.1.length) (hj : j < t.1.length),
      i < j ∧ t.2.1 = [b, a] ∧
      t.2.2 = [(i, t.1.length - 1 - i), (j, t.1.length - 1 - j)] ∧
      t.1[i] = a ∧ t.1[j] = b ∧ t.1 ∈ L ∧ swapWord t.1 i j ∉ L}
  let Mab (a b : A) : Set ((ℕ × ℕ) × (ℕ × ℕ)) :=
    {pq | ∃ w : List A, (w, [a, b], [pq.1, pq.2]) ∈ Sab a b ∨
      (w, [a, b], [pq.2, pq.1]) ∈ Sab a b}
  -- First show `(swapRel L)ᶜ ⊆ ⋃ a b, Mab a b`.
  have hcover : ∀ p q : ℕ × ℕ, (p, q) ∉ swapRel L → ∃ a b : A, (p, q) ∈ Mab a b := by
    intro p q hnot
    rw [mem_swapRel_iff] at hnot
    push Not at hnot
    obtain ⟨hsum, w0, hw0len, hnotiff⟩ := hnot
    have hne_pq : p.1 ≠ q.1 := by
      intro heq
      rw [heq, swapWord_self] at hnotiff
      rcases hnotiff with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact h2 h1
      · exact h1 h2
    have hex_w : ∃ w : List A, w.length = p.1 + p.2 + 1 ∧ w ∈ L ∧ swapWord w p.1 q.1 ∉ L := by
      rcases hnotiff with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨w0, hw0len, h1, h2⟩
      · refine ⟨swapWord w0 p.1 q.1, by simp [hw0len], h2, ?_⟩
        rw [swapWord_swapWord]
        exact h1
    obtain ⟨w, hwlen, hwL, hswNotL⟩ := hex_w
    have hp1 : p.1 < w.length := by omega
    have hq1 : q.1 < w.length := by omega
    have hp2 : p = (p.1, w.length - 1 - p.1) := Prod.ext rfl (by omega)
    have hq2 : q = (q.1, w.length - 1 - q.1) := Prod.ext rfl (by omega)
    rcases Nat.lt_or_gt_of_ne hne_pq with hlt | hlt
    · refine ⟨w[p.1], w[q.1], w, Or.inl ?_⟩
      refine ⟨p.1, q.1, hp1, hq1, hlt, rfl, ?_, rfl, rfl, hwL, hswNotL⟩
      rw [← hp2, ← hq2]
    · refine ⟨w[q.1], w[p.1], w, Or.inr ?_⟩
      refine ⟨q.1, p.1, hq1, hp1, hlt, rfl, ?_, rfl, rfl, hwL, ?_⟩
      · rw [← hp2, ← hq2]
      · rwa [swapWord_comm]
  -- Next show each `(a, b)` admits a finite partition avoiding `Mab a b`.
  have hpair : ∀ a b : A, ∃ D : FinPartition (ℕ × ℕ),
      ∀ p q : ℕ × ℕ, D.partOf p = D.partOf q → (p, q) ∉ Mab a b := by
    intro a b
    by_contra hno
    push Not at hno
    let S2 (D : FinPartition (ℕ × ℕ)) : Set (List A × ℕ × List (ℕ × ℕ)) :=
      ⋃ c : Fin D.numParts, {q | ∀ x ∈ q.2.2, x ∈ D.classSet c}
    let ℱ : Set (Set (List A × ℕ × List (ℕ × ℕ))) :=
      insert (lenPresMap '' Sab a b) (Set.range S2)
    have hℱ : IsFilterBase ℱ := isFilterBase_iff.mpr fun T hT ↦ by
      let T2 : Finset (Set (List A × ℕ × List (ℕ × ℕ))) := T.filter (· ∈ Set.range S2)
      choose getD hgetD using fun s : T2 ↦ (Finset.mem_filter.mp s.2).2
      let RefType := ∀ s : T2, Fin (getD s).numParts
      have _ : Fintype RefType := inferInstance
      let eRef := Fintype.equivFin RefType
      let Dref : FinPartition (ℕ × ℕ) :=
        { numParts := Fintype.card RefType
          partOf := fun x ↦ eRef (fun s ↦ (getD s).partOf x) }
      obtain ⟨p, q, hpeq, w, hM⟩ := hno Dref
      let t : SubstTuple A :=
        if (w, [a, b], [p, q]) ∈ Sab a b then (w, [a, b], [p, q]) else (w, [a, b], [q, p])
      have htSab : t ∈ Sab a b := by
        dsimp only [t]
        split_ifs with h1
        · exact h1
        · exact hM.resolve_left h1
      have htMono : ∀ x ∈ t.2.2, Dref.partOf x = Dref.partOf p := by
        intro x hx
        dsimp only [t] at hx
        split_ifs at hx
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl
          · rfl
          · exact hpeq.symm
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl
          · exact hpeq.symm
          · rfl
      refine ⟨lenPresMap t, fun s hs ↦ ?_⟩
      rcases hT hs with rfl | h2
      · exact ⟨t, htSab, rfl⟩
      · have hs2 : s ∈ T2 := Finset.mem_filter.mpr ⟨hs, h2⟩
        have hsEq : S2 (getD ⟨s, hs2⟩) = s := hgetD ⟨s, hs2⟩
        rw [← hsEq]
        refine mem_iUnion.mpr ⟨(getD ⟨s, hs2⟩).partOf p, fun x hx ↦ ?_⟩
        rw [FinPartition.mem_classSet]
        have h1 := htMono x hx
        have h2' : (fun s' ↦ (getD s').partOf x) = (fun s' ↦ (getD s').partOf p) :=
          eRef.injective h1
        exact congrFun h2' ⟨s, hs2⟩
    obtain ⟨μ, hμ⟩ := exists_ultrafilter_of_isFilterBase hℱ
    have hSab_img : lenPresMap '' Sab a b ∈ μ := hμ (mem_insert _ _)
    have hImgEq : lenPresMap '' Sab a b = lenPresMap '' Sba a b := by
      ext q
      constructor
      · rintro ⟨⟨w, s, pos⟩, ⟨i, j, hi, hj, hij, hs, hpos, hwi, hwj, hwL, hsw⟩, rfl⟩
        dsimp only at hs
        exact ⟨(w, [b, a], pos), ⟨i, j, hi, hj, hij, rfl, hpos, hwi, hwj, hwL, hsw⟩,
          by simp [lenPresMap_eq, hs]⟩
      · rintro ⟨⟨w, s, pos⟩, ⟨i, j, hi, hj, hij, hs, hpos, hwi, hwj, hwL, hsw⟩, rfl⟩
        dsimp only at hs
        exact ⟨(w, [a, b], pos), ⟨i, j, hi, hj, hij, rfl, hpos, hwi, hwj, hwL, hsw⟩,
          by simp [lenPresMap_eq, hs]⟩
    have hSba_img : lenPresMap '' Sba a b ∈ μ := hImgEq ▸ hSab_img
    obtain ⟨γab, hγab⟩ := exists_ultrafilter_of_isFilterBase
      (isFilterBase_pullback_insert lenPresMap μ hSab_img)
    obtain ⟨γba, hγba⟩ := exists_ultrafilter_of_isFilterBase
      (isFilterBase_pullback_insert lenPresMap μ hSba_img)
    have hlam_ab : γab.map lenPresMap = μ :=
      (ultrafilterMap_eq_iff_pullback_subset lenPresMap γab μ).mpr
        ((subset_insert (Sab a b) _).trans hγab)
    have hlam_ba : γba.map lenPresMap = μ :=
      (ultrafilterMap_eq_iff_pullback_subset lenPresMap γba μ).mpr
        ((subset_insert (Sba a b) _).trans hγba)
    have hSab_in : Sab a b ∈ γab := hγab (mem_insert _ _)
    have hSba_in : Sba a b ∈ γba := hγba (mem_insert _ _)
    have hne_ab : {t : SubstTuple A | t.2.2 ≠ []} ∈ γab :=
      mem_of_superset hSab_in fun t ⟨_, _, _, _, _, _, hpos, _, _, _, _⟩ hnil ↦ by
        rw [hpos] at hnil; exact List.cons_ne_nil _ _ hnil
    have hne_ba : {t : SubstTuple A | t.2.2 ≠ []} ∈ γba :=
      mem_of_superset hSba_in fun t ⟨_, _, _, _, _, _, hpos, _, _, _, _⟩ hnil ↦ by
        rw [hpos] at hnil; exact List.cons_ne_nil _ _ hnil
    have hpart_ab : ∀ D : FinPartition (ℕ × ℕ),
        (⋃ c : Fin D.numParts, {t : SubstTuple A | ∀ x ∈ t.2.2, x ∈ D.classSet c}) ∈ γab := by
      intro D
      have hDμ : S2 D ∈ μ := hμ (mem_insert_of_mem _ ⟨D, rfl⟩)
      rw [← hlam_ab] at hDμ
      exact mem_of_superset (Ultrafilter.mem_map.mp hDμ) fun t ht ↦ by
        simpa [S2, lenPresMap_eq] using ht
    obtain ⟨α, hα_ab⟩ := (theorem_contPos γab hne_ab).2.mpr hpart_ab
    have hα_ba : betaContentPos γba = singletonCompact α := by
      rw [(theorem_contPos γba hne_ba).1]
      intro P hP
      have h1 := ((theorem_contPos γab hne_ab).1 α).mp hα_ab P hP
      have hμP : {q : List A × ℕ × List (ℕ × ℕ) | ∀ x ∈ q.2.2, x ∈ P} ∈ μ := by
        rw [← hlam_ab]; exact Ultrafilter.mem_map.mpr h1
      rw [← hlam_ba] at hμP
      exact Ultrafilter.mem_map.mp hμP
    have hcond2_ab : (FreeProfiniteMonoid.toStoneReg
        (FreeProfiniteMonoid.ofWord [a, b])).sets ⊆ (γab.map projSub).sets := by
      intro K hK
      have hK' : K ∈ FreeProfiniteMonoid.toStoneReg (FreeProfiniteMonoid.ofWord [a, b]) := hK
      rw [FreeProfiniteMonoid.toStoneReg_ofWord, StoneSpace.mem_ofPoint] at hK'
      exact Ultrafilter.mem_map.mpr (mem_of_superset hSab_in
        fun t ⟨_, _, _, _, _, hs, _, _, _, _, _⟩ ↦ by change t.2.1 ∈ K; rw [hs]; exact hK'.2)
    have hcond2_ba : (FreeProfiniteMonoid.toStoneReg
        (FreeProfiniteMonoid.ofWord [b, a])).sets ⊆ (γba.map projSub).sets := by
      intro K hK
      have hK' : K ∈ FreeProfiniteMonoid.toStoneReg (FreeProfiniteMonoid.ofWord [b, a]) := hK
      rw [FreeProfiniteMonoid.toStoneReg_ofWord, StoneSpace.mem_ofPoint] at hK'
      exact Ultrafilter.mem_map.mpr (mem_of_superset hSba_in
        fun t ⟨_, _, _, _, _, hs, _, _, _, _, _⟩ ↦ by change t.2.1 ∈ K; rw [hs]; exact hK'.2)
    have hIn_ab : L ∈ γab.map substWord := by
      refine Ultrafilter.mem_map.mpr (mem_of_superset hSab_in ?_)
      rintro ⟨w, s, pos⟩ ⟨i, j, hi, hj, hij, hs, hpos, hwi, hwj, hwL, _⟩
      change s = [a, b] at hs
      change pos = [(i, w.length - 1 - i), (j, w.length - 1 - j)] at hpos
      change substWord (w, s, pos) ∈ L
      have hs' : s = [w[i], w[j]] := by rw [hs, hwi, hwj]
      rw [hs', hpos, substWord_pair_self w hij hj]
      exact hwL
    have hNotIn_ba : Lᶜ ∈ γba.map substWord := by
      refine Ultrafilter.mem_map.mpr (mem_of_superset hSba_in ?_)
      rintro ⟨w, s, pos⟩ ⟨i, j, hi, hj, hij, hs, hpos, hwi, hwj, _, hswNotL⟩
      change s = [b, a] at hs
      change pos = [(i, w.length - 1 - i), (j, w.length - 1 - j)] at hpos
      change substWord (w, s, pos) ∉ L
      have hs' : s = [w[j], w[i]] := by rw [hs, hwi, hwj]
      rw [hs', hpos, substWord_pair_swap w hij hj]
      exact hswNotL
    have hiff := hcomm a b γab γba α (hlam_ab.trans hlam_ba.symm)
      hcond2_ab hcond2_ba hα_ab hα_ba
    exact (Ultrafilter.compl_mem_iff_notMem.mp hNotIn_ba) (hiff.mp hIn_ab)
  -- Take the common refinement of the partitions over `A × A`.
  choose getD hgetD using fun ab : A × A ↦ hpair ab.1 ab.2
  let RefType := ∀ ab : A × A, Fin (getD ab).numParts
  have _ : Fintype A := Fintype.ofFinite A
  have _ : Fintype RefType := inferInstance
  let eRef := Fintype.equivFin RefType
  refine ⟨⟨Fintype.card RefType, fun x ↦ eRef (fun ab ↦ (getD ab).partOf x)⟩, ?_⟩
  intro p q hpeq
  by_contra hnot
  obtain ⟨a, b, hMab⟩ := hcover p q hnot
  have h1 : (fun ab ↦ (getD ab).partOf p) = (fun ab ↦ (getD ab).partOf q) := eRef.injective hpeq
  exact hgetD (a, b) p q (congrFun h1 (a, b)) hMab

/-- Repaired `corollary:finIndex` (`paper_long.tex:958-960`): `swapRel L` contains a finite-index
partition in which every finite equivalence class is a singleton. -/
theorem corollary_finIndex {A : Type} [Finite A] {L : Set (List A)}
    (hcomm : ∀ a b : A, SatisfiesBlockProductEqOfId
      (FreeProfiniteMonoid.ofWord [a, b]) (FreeProfiniteMonoid.ofWord [b, a]) L) :
    ∃ D : FinPartition (ℕ × ℕ),
      (∀ p q : ℕ × ℕ, D.partOf p = D.partOf q → (p, q) ∈ swapRel L) ∧
      ∀ c : Fin D.numParts, (D.classSet c).Finite → (D.classSet c).Subsingleton := by
  classical
  obtain ⟨D0, hD0⟩ := lemma_finIndex hcomm
  let FinUnion : Set (ℕ × ℕ) :=
    ⋃ c ∈ {c : Fin D0.numParts | (D0.classSet c).Finite}, D0.classSet c
  have hFUfin : FinUnion.Finite :=
    (Set.toFinite _).biUnion fun c hc ↦ hc
  have _ : Fintype FinUnion := hFUfin.fintype
  let eFU := Fintype.equivFin FinUnion
  let N : ℕ := Fintype.card FinUnion
  let D : FinPartition (ℕ × ℕ) :=
    { numParts := N + D0.numParts
      partOf := fun x ↦
        if hx : x ∈ FinUnion then Fin.castAdd D0.numParts (eFU ⟨x, hx⟩)
        else Fin.natAdd N (D0.partOf x) }
  refine ⟨D, ?_, ?_⟩
  · intro p q hpeq
    dsimp only [D] at hpeq
    by_cases hp : p ∈ FinUnion <;> by_cases hq : q ∈ FinUnion <;>
      simp only [hp, hq, ↓reduceDIte] at hpeq
    · have hpq : (⟨p, hp⟩ : FinUnion) = ⟨q, hq⟩ :=
        eFU.injective (Fin.castAdd_injective N D0.numParts hpeq)
      have heq : p = q := congrArg Subtype.val hpq
      subst heq
      exact hD0 p p rfl
    · exfalso
      have h1 := congrArg Fin.val hpeq
      have h2 := (eFU ⟨p, hp⟩).2
      simp only [Fin.val_castAdd, Fin.val_natAdd] at h1
      omega
    · exfalso
      have h1 := congrArg Fin.val hpeq
      have h2 := (eFU ⟨q, hq⟩).2
      simp only [Fin.val_castAdd, Fin.val_natAdd] at h1
      omega
    · exact hD0 p q (Fin.natAdd_injective D0.numParts N hpeq)
  · intro c hcfin
    by_cases hlt : c.1 < N
    · intro x hx y hy
      rw [FinPartition.mem_classSet] at hx hy
      dsimp only [D] at hx hy
      by_cases hxf : x ∈ FinUnion <;> by_cases hyf : y ∈ FinUnion <;>
        simp only [hxf, hyf, ↓reduceDIte] at hx hy
      · have h1 : Fin.castAdd D0.numParts (eFU ⟨x, hxf⟩) =
            Fin.castAdd D0.numParts (eFU ⟨y, hyf⟩) := hx.trans hy.symm
        exact congrArg Subtype.val (eFU.injective (Fin.castAdd_injective N D0.numParts h1))
      · exfalso
        have h1 := congrArg Fin.val hy
        simp only [Fin.val_natAdd] at h1
        omega
      · exfalso
        have h1 := congrArg Fin.val hx
        simp only [Fin.val_natAdd] at h1
        omega
      · exfalso
        have h1 := congrArg Fin.val hx
        simp only [Fin.val_natAdd] at h1
        omega
    · -- In this branch `c = Fin.natAdd N c0`; if `D.classSet c` is finite, either it is empty
      -- (subsingleton) or `D0.classSet c0` is finite (contradiction since then all elements lie
      -- in `FinUnion`, so `D.classSet c = ∅`).
      intro x hx y _
      exfalso
      rw [FinPartition.mem_classSet] at hx
      dsimp only [D] at hx
      split_ifs at hx with hxf
      · have h1 := congrArg Fin.val hx
        have h2 := (eFU ⟨x, hxf⟩).2
        simp only [Fin.val_castAdd] at h1
        omega
      · have hc0_inf : ¬ (D0.classSet (D0.partOf x)).Finite := fun hfin ↦
          hxf (mem_iUnion₂.mpr ⟨D0.partOf x, hfin, (FinPartition.mem_classSet D0 _ x).mpr rfl⟩)
        have hsub : D0.classSet (D0.partOf x) ⊆ D.classSet c := by
          intro z hz
          rw [FinPartition.mem_classSet] at hz ⊢
          have hz_not : z ∉ FinUnion := by
            intro hzFU
            obtain ⟨c', hc'fin, hzc'⟩ := mem_iUnion₂.mp hzFU
            rw [FinPartition.mem_classSet] at hzc'
            rw [hz] at hzc'
            exact hc0_inf (hzc' ▸ hc'fin)
          dsimp only [D]
          simp only [hz_not, ↓reduceDIte, hz, hx]
        exact hc0_inf (hcfin.subset hsub)

end SwapRelAndFinIndex

section WordSliceAndPerm

/-- Sorted list `P[n]` of positions `(i, n - 1 - i) ∈ P` for `0 ≤ i < n`
(`paper_long.tex:995`). -/
noncomputable def posSlice (n : ℕ) (P : Set (ℕ × ℕ)) : List (ℕ × ℕ) := by
  classical
  exact ((List.finRange n).filter fun i ↦ decide ((i.1, n - 1 - i.1) ∈ P)).map
    fun i ↦ (i.1, n - 1 - i.1)

/-- Extracted subword `w[P]` of letters of `w` at positions `(i, |w| - 1 - i) ∈ P` in increasing
order (`paper_long.tex:993`). -/
noncomputable def wordSlice {A : Type} (w : List A) (P : Set (ℕ × ℕ)) : List A := by
  classical
  exact ((List.finRange w.length).filter
    fun i ↦ decide ((i.1, w.length - 1 - i.1) ∈ P)).map fun i ↦ w[i.1]

/-- Length of `wordSlice w P` equals length of `posSlice w.length P`. -/
@[simp]
theorem length_wordSlice {A : Type} (w : List A) (P : Set (ℕ × ℕ)) :
    (wordSlice w P).length = (posSlice w.length P).length := by
  classical
  simp [wordSlice, posSlice]

/-- `posSlice w.length P` has valid coordinates summing to `w.length - 1`, strictly increasing,
and all lying in `P`. -/
theorem posSlice_props (n : ℕ) (P : Set (ℕ × ℕ)) :
    (∀ x ∈ posSlice n P, x.1 + x.2 + 1 = n) ∧
    (posSlice n P).Pairwise (fun p q ↦ p.1 < q.1) ∧
    (∀ x ∈ posSlice n P, x.1 < n) ∧
    (∀ x ∈ posSlice n P, x ∈ P) := by
  classical
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx
    simp only [posSlice, List.mem_map, List.mem_filter, List.mem_finRange, true_and,
      decide_eq_true_eq] at hx
    obtain ⟨i, _, rfl⟩ := hx
    omega
  · simp only [posSlice, List.pairwise_map]
    exact (List.pairwise_lt_finRange n).filter _
  · intro x hx
    simp only [posSlice, List.mem_map, List.mem_filter, List.mem_finRange, true_and,
      decide_eq_true_eq] at hx
    obtain ⟨i, _, rfl⟩ := hx
    exact i.2
  · intro x hx
    simp only [posSlice, List.mem_map, List.mem_filter, List.mem_finRange, true_and,
      decide_eq_true_eq] at hx
    obtain ⟨i, hi, rfl⟩ := hx
    exact hi

/-- Membership characterization of `posSlice n P`. -/
theorem mem_posSlice_iff {n : ℕ} {P : Set (ℕ × ℕ)} {x : ℕ × ℕ} :
    x ∈ posSlice n P ↔ x.1 < n ∧ x.2 = n - 1 - x.1 ∧ x ∈ P := by
  classical
  simp only [posSlice, List.mem_map, List.mem_filter, List.mem_finRange, true_and,
    decide_eq_true_eq]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i.2, rfl, hi⟩
  · rintro ⟨h1, h2, hP⟩
    refine ⟨⟨x.1, h1⟩, ?_, Prod.ext rfl h2.symm⟩
    simpa [← h2] using hP

/-- Element access for `wordSlice w P`: the `r`-th letter of `wordSlice w P` is the letter of `w`
at the first coordinate of `(posSlice w.length P)[r]`. -/
theorem getElem_wordSlice {A : Type} (w : List A) (P : Set (ℕ × ℕ)) {r : ℕ}
    (hr : r < (wordSlice w P).length) :
    (wordSlice w P)[r] =
      w[((posSlice w.length P)[r]'(by rwa [← length_wordSlice])).1]'
        ((posSlice_props w.length P).2.2.1 _ (List.getElem_mem _)) := by
  classical
  simp only [wordSlice, posSlice, List.getElem_map]

/-- Slicing a word on `Set.univ` recovers the entire word. -/
theorem wordSlice_univ {A : Type} (w : List A) : wordSlice w univ = w := by
  classical
  unfold wordSlice
  apply List.ext_getElem (by simp)
  intro i hi1 hi2
  simp

/-- Two equal-length words agreeing on all positions in `P` have equal `wordSlice` on `P`. -/
theorem wordSlice_eq_of_eqOn {A : Type} {w₁ w₂ : List A} {P : Set (ℕ × ℕ)}
    (hlen : w₁.length = w₂.length)
    (heq : ∀ i : Fin w₁.length, (i.1, w₁.length - 1 - i.1) ∈ P →
      w₁[i.1] = w₂[i.1]'(hlen ▸ i.2)) :
    wordSlice w₁ P = wordSlice w₂ P := by
  classical
  have hpos_eq : posSlice w₁.length P = posSlice w₂.length P := congrArg (posSlice · P) hlen
  apply List.ext_getElem (by rw [length_wordSlice, length_wordSlice, hlen])
  intro r hr1 hr2
  rw [getElem_wordSlice, getElem_wordSlice]
  have hrp : r < (posSlice w₁.length P).length := by rwa [← length_wordSlice]
  have hp := posSlice_props w₁.length P
  have hmem : (posSlice w₁.length P)[r] ∈ posSlice w₁.length P := List.getElem_mem hrp
  have hfst : ((posSlice w₁.length P)[r]).1 =
      ((posSlice w₂.length P)[r]'(by rwa [← length_wordSlice])).1 := by
    congr 1
    exact List.getElem_of_eq hpos_eq hrp
  have hpair : (((posSlice w₁.length P)[r]).1,
      w₁.length - 1 - ((posSlice w₁.length P)[r]).1) = (posSlice w₁.length P)[r] := by
    have hsum := hp.1 _ hmem
    exact Prod.ext rfl (by omega)
  have hP : (((posSlice w₁.length P)[r]).1,
      w₁.length - 1 - ((posSlice w₁.length P)[r]).1) ∈ P := by
    rw [hpair]; exact hp.2.2.2 _ hmem
  have h1 := heq ⟨((posSlice w₁.length P)[r]).1, hp.2.2.1 _ hmem⟩ hP
  simpa [hfst] using h1

/-- Slicing a word `w` on a set `P` whose length-`w.length` positions are precisely `{0, ..., r-1}`
recovers `w.take r`. -/
theorem wordSlice_eq_take_of_iff {A : Type} {w : List A} {P : Set (ℕ × ℕ)} {r : ℕ}
    (hr : r ≤ w.length)
    (hiff : ∀ i : Fin w.length, (i.1, w.length - 1 - i.1) ∈ P ↔ i.1 < r) :
    wordSlice w P = w.take r := by
  classical
  unfold wordSlice
  have hfilt : (List.finRange w.length).filter
      (fun i ↦ decide ((i.1, w.length - 1 - i.1) ∈ P)) =
      (List.finRange w.length).take r := by
    have h1 : (List.finRange w.length).filter
        (fun i ↦ decide ((i.1, w.length - 1 - i.1) ∈ P)) =
        (List.finRange w.length).filter (fun i ↦ decide (i.1 < r)) := by
      apply List.filter_congr
      intro i _
      simp only [hiff i]
    rw [h1]
    have hsort1 : ((List.finRange w.length).filter
        (fun i : Fin w.length ↦ decide (i.1 < r))).Pairwise (· < ·) :=
      (List.pairwise_lt_finRange w.length).filter _
    have hsort2 : ((List.finRange w.length).take r).Pairwise (· < ·) :=
      (List.pairwise_lt_finRange w.length).take
    have hperm : ((List.finRange w.length).filter (fun i : Fin w.length ↦ decide (i.1 < r))).Perm
        ((List.finRange w.length).take r) := by
      rw [List.perm_ext_iff_of_nodup (hsort1.imp ne_of_lt) (hsort2.imp ne_of_lt)]
      intro j
      simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
      constructor
      · intro hj
        rw [List.mem_iff_getElem]
        exact ⟨j.1, by simp [Nat.min_eq_left hr, hj], by simp⟩
      · intro hj
        rw [List.mem_iff_getElem] at hj
        obtain ⟨idx, hidx, hval⟩ := hj
        have hidx_lt : idx < r := by
          have := List.length_take_le r (List.finRange w.length); omega
        simp only [List.getElem_take, List.getElem_finRange] at hval
        have hv : idx = j.1 := congrArg Fin.val hval
        omega
    have hsorted_eq : ∀ {l₁ l₂ : List (Fin w.length)},
        l₁.Perm l₂ → l₁.Pairwise (· < ·) → l₂.Pairwise (· < ·) → l₁ = l₂ := by
      intro l₁
      induction l₁ with
      | nil => intro l₂ hp _ _; exact hp.nil_eq
      | cons a t₁ ih =>
        intro l₂ hp hs1 hs2
        cases l₂ with
        | nil => exact (List.cons_ne_nil a t₁ hp.symm.nil_eq.symm).elim
        | cons b t₂ =>
          rw [List.pairwise_cons] at hs1 hs2
          have hab : a = b := by
            have ha_mem : a ∈ b :: t₂ := hp.subset List.mem_cons_self
            have hb_mem : b ∈ a :: t₁ := hp.symm.subset List.mem_cons_self
            rcases List.mem_cons.mp ha_mem with rfl | ha2
            · rfl
            · rcases List.mem_cons.mp hb_mem with rfl | hb1
              · rfl
              · exact absurd (lt_trans (hs2.1 a ha2) (hs1.1 b hb1)) (lt_irrefl b)
          subst hab
          exact congrArg (a :: ·) (ih hp.cons_inv hs1.2 hs2.2)
    exact hsorted_eq hperm hsort1 hsort2
  rw [hfilt]
  apply List.ext_getElem
    (by rw [List.length_map, List.length_take, List.length_take, List.length_finRange])
  intro i hi1 hi2
  simp

/-- Explicit filter-map formula for `wordSlice`. -/
theorem wordSlice_eq_map_filter_finRange {A : Type} (w : List A) (P : Set (ℕ × ℕ))
    [DecidablePred (· ∈ P)] :
    wordSlice w P =
      ((List.finRange w.length).filter fun i ↦ decide ((i.1, w.length - 1 - i.1) ∈ P)).map
        fun i ↦ w[i.1] := by
  classical
  unfold wordSlice
  congr 1
  apply List.filter_congr
  intro i _
  simp only [decide_eq_decide]

/-- General congruence for `wordSlice`: if two words have equal length, two position sets agree
at that length, and the words agree on all positions in the set, then their slices coincide. -/
theorem wordSlice_congr {A : Type} {w₁ w₂ : List A} {P₁ P₂ : Set (ℕ × ℕ)}
    (hlen : w₁.length = w₂.length)
    (hset : ∀ i : Fin w₁.length, (i.1, w₁.length - 1 - i.1) ∈ P₁ ↔
      (i.1, w₁.length - 1 - i.1) ∈ P₂)
    (heq : ∀ i : Fin w₁.length, (i.1, w₁.length - 1 - i.1) ∈ P₁ →
      w₁[i.1] = w₂[i.1]'(hlen ▸ i.2)) :
    wordSlice w₁ P₁ = wordSlice w₂ P₂ := by
  classical
  have h1 : wordSlice w₁ P₁ = wordSlice w₁ P₂ := by
    unfold wordSlice
    congr 1
    apply List.filter_congr
    intro i _
    simp only [hset i]
  rw [h1]
  exact wordSlice_eq_of_eqOn hlen fun i hi ↦ heq i ((hset i).mpr hi)

/-- If `i` is the unique position of `w` lying in `P`, then `wordSlice w P = [w[i]]`. -/
theorem wordSlice_eq_singleton_of_unique {A : Type} {w : List A} {P : Set (ℕ × ℕ)}
    (i : Fin w.length) (huniq : ∀ j : Fin w.length, (j.1, w.length - 1 - j.1) ∈ P ↔ j = i) :
    wordSlice w P = [w[i.1]] := by
  classical
  unfold wordSlice
  have hnd : ((List.finRange w.length).filter
      (fun j ↦ decide ((j.1, w.length - 1 - j.1) ∈ P))).Nodup :=
    (List.nodup_finRange _).filter _
  have hperm : ((List.finRange w.length).filter
      (fun j ↦ decide ((j.1, w.length - 1 - j.1) ∈ P))).Perm [i] := by
    rw [List.perm_ext_iff_of_nodup hnd (List.nodup_singleton _)]
    intro j
    simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq, List.mem_singleton]
    exact huniq j
  rw [hperm.eq_singleton]
  rfl

/-- `(w, s, posSlice w.length P) ∈ ValidSubstDomain A` whenever
`s.length = (posSlice w.length P).length`. -/
theorem mem_validSubstDomain_posSlice {A : Type} (w s : List A) (P : Set (ℕ × ℕ))
    (hlen : s.length = (posSlice w.length P).length) :
    (w, s, posSlice w.length P) ∈ ValidSubstDomain A := by
  have hp := posSlice_props w.length P
  exact mem_validSubstDomain_iff.mpr ⟨hlen, hp.1, hp.2.1, hp.2.2.1⟩

/-- Count of a letter `a` in `wordSlice w P` equals the cardinality of the set of positions
`i : Fin w.length` in `P` where `w[i] = a`. -/
theorem count_wordSlice {A : Type} [DecidableEq A] (w : List A) (P : Set (ℕ × ℕ))
    [DecidablePred (· ∈ P)] (a : A) :
    (wordSlice w P).count a =
      (Finset.univ.filter fun i : Fin w.length ↦
        (i.1, w.length - 1 - i.1) ∈ P ∧ w[i.1] = a).card := by
  classical
  unfold wordSlice
  rw [List.count_eq_length_filter, List.filter_map, List.length_map, List.filter_filter]
  rw [← List.toFinset_card_of_nodup ((List.nodup_finRange w.length).filter _)]
  congr 1
  ext i
  simp [Function.comp_apply, and_comm]

/-- Swapping two positions that both lie in `P` preserves the multiset of `wordSlice w P`. -/
theorem wordSlice_swapWord_perm {A : Type} (w : List A) (P : Set (ℕ × ℕ)) {i j : ℕ}
    (hi : i < w.length) (hj : j < w.length)
    (hiP : (i, w.length - 1 - i) ∈ P) (hjP : (j, w.length - 1 - j) ∈ P) :
    (wordSlice (swapWord w i j) P).Perm (wordSlice w P) := by
  classical
  rw [List.perm_iff_count]
  intro a
  rw [count_wordSlice, count_wordSlice]
  have hlen : (swapWord w i j).length = w.length := length_swapWord w i j
  let sw : Fin w.length → Fin w.length := fun k ↦
    if k.1 = i then ⟨j, hj⟩ else if k.1 = j then ⟨i, hi⟩ else k
  have hsw_inv : ∀ k : Fin w.length, sw (sw k) = k := by
    intro k
    dsimp only [sw]
    by_cases h1 : k.1 = i
    · by_cases hij : j = i
      · ext; simp [h1, hij]
      · ext; simp [h1, hij]
    · by_cases h2 : k.1 = j
      · have hij : j ≠ i := fun h ↦ h1 (h2.trans h)
        ext; simp [h2, hij]
      · ext; simp [h1, h2]
  refine Finset.card_bij
    (fun k _ ↦ sw (Fin.cast hlen k)) ?_ ?_ ?_
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    have hkw : k.1 < w.length := hlen ▸ k.2
    have hget := getElem_swapWord hi hj hkw
    have hkeq : (swapWord w i j)[k.1] =
        if k.1 = i then w[j] else if k.1 = j then w[i] else w[k.1] := hget
    rw [hkeq] at hk
    dsimp only [sw, Fin.cast]
    by_cases hki : k.1 = i
    · simp only [hki, ↓reduceIte] at hk ⊢
      exact ⟨hjP, hk.2⟩
    · by_cases hkj : k.1 = j
      · have hij : j ≠ i := fun h ↦ hki (hkj.trans h)
        simp only [hkj, hij, ↓reduceIte] at hk ⊢
        exact ⟨hiP, hk.2⟩
      · simp only [hki, hkj, ↓reduceIte] at hk ⊢
        exact ⟨by simpa [hlen] using hk.1, hk.2⟩
  · intro k₁ _ k₂ _ heq
    have h := congrArg sw heq
    rw [hsw_inv, hsw_inv] at h
    exact Fin.ext (congrArg (fun x : Fin w.length ↦ x.1) h)
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    let k' : Fin (swapWord w i j).length := Fin.cast hlen.symm (sw k)
    refine ⟨k', ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, k', Fin.val_cast]
      have hget := getElem_swapWord hi hj (sw k).2
      by_cases h1 : k.1 = i
      · have hswk : sw k = ⟨j, hj⟩ := by simp [sw, h1]
        rw [hswk] at hget ⊢
        refine ⟨by simpa [hlen] using hjP, ?_⟩
        rw [hget]
        by_cases hij : j = i
        · simp only [hij, ↓reduceIte]
          simpa [← h1, hij] using hk.2
        · simp only [hij, ↓reduceIte]
          simpa [← h1] using hk.2
      · by_cases h2 : k.1 = j
        · have hswk : sw k = ⟨i, hi⟩ := by simp [sw, h2]
          rw [hswk] at hget ⊢
          refine ⟨by simpa [hlen] using hiP, ?_⟩
          rw [hget]
          simp only [↓reduceIte]
          simpa [← h2] using hk.2
        · have hswk : sw k = k := by simp [sw, h1, h2]
          rw [hswk] at hget ⊢
          refine ⟨by simpa [hlen] using hk.1, ?_⟩
          rw [hget]
          simp only [h1, h2, ↓reduceIte]
          exact hk.2
    · simpa [k'] using hsw_inv k

/-- Permutation invariance inside an `R_L`-homogeneous class: if `P × P ⊆ swapRel L` and two
equal-length words `w₁, w₂` agree outside `P` and have `w₁[P] ~ w₂[P]` as multisets, then
`w₁ ∈ L ↔ w₂ ∈ L`. -/
theorem mem_iff_of_perm_in_class {A : Type} {L : Set (List A)} {P : Set (ℕ × ℕ)}
    (hP : ∀ x ∈ P, ∀ y ∈ P, (x, y) ∈ swapRel L)
    {w₁ w₂ : List A} (hlen : w₁.length = w₂.length)
    (hout : ∀ i : Fin w₁.length, (i.1, w₁.length - 1 - i.1) ∉ P →
      w₁[i.1] = w₂[i.1]'(hlen ▸ i.2))
    (hperm : (wordSlice w₁ P).Perm (wordSlice w₂ P)) :
    w₁ ∈ L ↔ w₂ ∈ L := by
  classical
  -- Induct on the number of mismatching indices between `w₁` and `w₂`.
  have hmain : ∀ n : ℕ, ∀ w₁ w₂ : List A, (hlen : w₁.length = w₂.length) →
      (Finset.univ.filter fun i : Fin w₁.length ↦ w₁[i.1] ≠ w₂[i.1]'(hlen ▸ i.2)).card ≤ n →
      (∀ i : Fin w₁.length, (i.1, w₁.length - 1 - i.1) ∉ P → w₁[i.1] = w₂[i.1]'(hlen ▸ i.2)) →
      (wordSlice w₁ P).Perm (wordSlice w₂ P) →
      (w₁ ∈ L ↔ w₂ ∈ L) := by
    intro n
    induction n with
    | zero =>
      intro w₁ w₂ hlen hcard _ _
      have hemp : Finset.univ.filter
          (fun i : Fin w₁.length ↦ w₁[i.1] ≠ w₂[i.1]'(hlen ▸ i.2)) = ∅ :=
        Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
      have heq : w₁ = w₂ := by
        apply List.ext_getElem hlen
        intro i hi1 hi2
        by_contra hne
        have hmem : (⟨i, hi1⟩ : Fin w₁.length) ∈
            Finset.univ.filter (fun k : Fin w₁.length ↦ w₁[k.1] ≠ w₂[k.1]'(hlen ▸ k.2)) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
        rw [hemp] at hmem
        exact Finset.notMem_empty _ hmem
      rw [heq]
    | succ n ih =>
      intro w₁ w₂ hlen hcard hout hperm
      let M : Finset (Fin w₁.length) :=
        Finset.univ.filter fun i : Fin w₁.length ↦ w₁[i.1] ≠ w₂[i.1]'(hlen ▸ i.2)
      by_cases hM0 : M = ∅
      · exact ih w₁ w₂ hlen (by rw [Finset.card_eq_zero.mpr hM0]; omega) hout hperm
      · obtain ⟨i, hiM⟩ := Finset.nonempty_iff_ne_empty.mpr hM0
        have hi_ne : w₁[i.1] ≠ w₂[i.1]'(hlen ▸ i.2) := (Finset.mem_filter.mp hiM).2
        have hiP : (i.1, w₁.length - 1 - i.1) ∈ P := by
          by_contra hnotP
          exact hi_ne (hout i hnotP)
        let a : A := w₂[i.1]'(hlen ▸ i.2)
        -- Among mismatching indices in `P`, `a` occurs at least once in `w₂` (at `i`),
        -- so by count equality on `P` it must occur in `w₁` at some `j ∈ M` with `j ∈ P`.
        have hcnt_eq : (Finset.univ.filter fun k : Fin w₁.length ↦
              (k.1, w₁.length - 1 - k.1) ∈ P ∧ w₁[k.1] = a).card =
            (Finset.univ.filter fun k : Fin w₁.length ↦
              (k.1, w₁.length - 1 - k.1) ∈ P ∧ w₂[k.1]'(hlen ▸ k.2) = a).card := by
          have hc := hperm.count_eq (a := a)
          rw [count_wordSlice, count_wordSlice] at hc
          rw [hc]
          refine Finset.card_bij (fun k _ ↦ Fin.cast hlen.symm k) ?_ ?_ ?_
          · intro k hk
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
            exact ⟨by simpa [hlen] using hk.1, hk.2⟩
          · intro k₁ _ k₂ _ heq
            exact Fin.ext (congrArg (fun x : Fin w₁.length ↦ x.1) heq)
          · intro k hk
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
            exact ⟨Fin.cast hlen k,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [hlen] using hk.1, hk.2⟩,
              by simp⟩
        have hex_j : ∃ j : Fin w₁.length,
            j ∈ M ∧ (j.1, w₁.length - 1 - j.1) ∈ P ∧ w₁[j.1] = a := by
          by_contra hno
          push Not at hno
          let S1 := Finset.univ.filter fun k : Fin w₁.length ↦
            (k.1, w₁.length - 1 - k.1) ∈ P ∧ w₁[k.1] = a
          let S2 := Finset.univ.filter fun k : Fin w₁.length ↦
            (k.1, w₁.length - 1 - k.1) ∈ P ∧ w₂[k.1]'(hlen ▸ k.2) = a
          have hsub : S1 ⊂ S2 := by
            refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
            · intro k hk
              simp only [S1, S2, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
              refine ⟨hk.1, ?_⟩
              by_cases hkM : k ∈ M
              · exact (hno k hkM hk.1 hk.2).elim
              · have heq : w₁[k.1] = w₂[k.1]'(hlen ▸ k.2) := by
                  by_contra hne
                  exact hkM (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
                exact heq ▸ hk.2
            · intro hEq
              have hiS2 : i ∈ S2 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiP, rfl⟩
              rw [← hEq] at hiS2
              exact hi_ne (Finset.mem_filter.mp hiS2).2.2
          have hlt := Finset.card_lt_card hsub
          change S1.card = S2.card at hcnt_eq
          omega
        obtain ⟨j, hjM, hjP, hja⟩ := hex_j
        have hj_ne : w₁[j.1] ≠ w₂[j.1]'(hlen ▸ j.2) := (Finset.mem_filter.mp hjM).2
        have hswap_iff : w₁ ∈ L ↔ swapWord w₁ i.1 j.1 ∈ L := by
          have hrel := hP (i.1, w₁.length - 1 - i.1) hiP (j.1, w₁.length - 1 - j.1) hjP
          rw [mem_swapRel_iff] at hrel
          rcases hrel with hne_sum | hiff
          · exfalso; apply hne_sum; omega
          · exact hiff w₁ (by omega)
        rw [hswap_iff]
        let w₁' := swapWord w₁ i.1 j.1
        have hlen' : w₁'.length = w₂.length := by simp [w₁', hlen]
        have hlen_w : w₁'.length = w₁.length := length_swapWord w₁ i.1 j.1
        have hout' : ∀ k : Fin w₁'.length, (k.1, w₁'.length - 1 - k.1) ∉ P →
            w₁'[k.1] = w₂[k.1]'(hlen' ▸ k.2) := by
          intro k hknotP
          have hkw : k.1 < w₁.length := hlen_w ▸ k.2
          have hknotP' : (k.1, w₁.length - 1 - k.1) ∉ P := by simpa [hlen_w] using hknotP
          have hki : k.1 ≠ i.1 := fun h ↦ hknotP' (h ▸ hiP)
          have hkj : k.1 ≠ j.1 := fun h ↦ hknotP' (h ▸ hjP)
          have hget := getElem_swapWord i.2 j.2 hkw
          simp only [hki, hkj, ↓reduceIte] at hget
          exact hget.trans (hout ⟨k.1, hkw⟩ hknotP')
        have hperm' : (wordSlice w₁' P).Perm (wordSlice w₂ P) :=
          (wordSlice_swapWord_perm w₁ P i.2 j.2 hiP hjP).trans hperm
        -- Mismatch set of `w₁'` embeds strictly into `M` (missing `i`), so card ≤ n!
        have hcard' : (Finset.univ.filter fun k : Fin w₁'.length ↦
            w₁'[k.1] ≠ w₂[k.1]'(hlen' ▸ k.2)).card ≤ n := by
          let M' := Finset.univ.filter fun k : Fin w₁'.length ↦
            w₁'[k.1] ≠ w₂[k.1]'(hlen' ▸ k.2)
          let emb : Fin w₁'.length → Fin w₁.length := fun k ↦ ⟨k.1, hlen_w ▸ k.2⟩
          let img : Finset (Fin w₁.length) := M'.image emb
          have hcard_img : img.card = M'.card :=
            Finset.card_image_of_injective _ fun k₁ k₂ h ↦
              Fin.ext (congrArg (fun x : Fin w₁.length ↦ x.1) h)
          have hsub : img ⊆ M.erase i := by
            intro k hk
            obtain ⟨k', hk'M, rfl⟩ := Finset.mem_image.mp hk
            have hk'ne := (Finset.mem_filter.mp hk'M).2
            have hkw : k'.1 < w₁.length := hlen_w ▸ k'.2
            have hget := getElem_swapWord i.2 j.2 hkw
            refine Finset.mem_erase.mpr ⟨?_, ?_⟩
            · intro hki
              have hval : k'.1 = i.1 := congrArg Fin.val hki
              have hget' : (swapWord w₁ i.1 j.1)[k'.1]'(by simpa using hkw) = w₁[j.1] := by
                rw [hget]; simp [hval]
              have h1 : w₁'[k'.1] = w₂[k'.1]'(hlen' ▸ k'.2) := by
                change (swapWord w₁ i.1 j.1)[k'.1]'(by simpa using hkw) = _
                rw [hget', hja]
                simp [a, hval]
              exact hk'ne h1
            · by_cases hkj : k'.1 = j.1
              · have : emb k' = j := Fin.ext hkj
                rw [this]; exact hjM
              · have hki : k'.1 ≠ i.1 := by
                  intro hval
                  have hget' : (swapWord w₁ i.1 j.1)[k'.1]'(by simpa using hkw) = w₁[j.1] := by
                    rw [hget]; simp [hval]
                  have h1 : w₁'[k'.1] = w₂[k'.1]'(hlen' ▸ k'.2) := by
                    change (swapWord w₁ i.1 j.1)[k'.1]'(by simpa using hkw) = _
                    rw [hget', hja]
                    simp [a, hval]
                  exact hk'ne h1
                simp only [hki, hkj, ↓reduceIte] at hget
                refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
                intro heq
                exact hk'ne (hget.trans heq)
          have hle1 : img.card ≤ (M.erase i).card := Finset.card_le_card hsub
          have her : (M.erase i).card + 1 = M.card := Finset.card_erase_add_one hiM
          change M'.card ≤ n
          change M.card ≤ n + 1 at hcard
          omega
        exact ih w₁' w₂ hlen' hcard' hout' hperm'
  exact hmain _ w₁ w₂ hlen le_rfl hout hperm

end WordSliceAndPerm

end Papers.arxiv_1510_04849
