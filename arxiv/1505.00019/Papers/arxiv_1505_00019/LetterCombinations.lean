module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boris Zolotov, "Another Solution to the
   Thue Problem of Non-Repeating Words", arXiv:1505.00019v1, https://arxiv.org/abs/1505.00019v1.
   Original paper copyright (c) 2015 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Words.SynchronizingMorphism
public import PaperLib.Combinatorics.Words.WeakSquareFree
import Mathlib.Data.Fintype.Card

/-!
# Letter Combinations in Ternary Squarefree Words

This module formalizes Section 10 ("Letter combinations in squarefree words") of Boris Zolotov,
"Another Solution to the Thue Problem of Non-Repeating Words" (`arXiv:1505.00019v1`):
1. **Two-letter combinations (Theorem 12)**: every ternary squarefree word of length greater than
   `13` contains every two-letter factor `ab` with `a ≠ b`, verified via a sound backward-extension
   depth-first search (`noSquarefreeAvoid01`), lifted to arbitrary three-letter alphabets
   (`theorem12`), and accompanied by the sharp length-`13` avoiding witness `theorem12_witness`.
2. **Three-letter distinct combinations (Theorem 13)**: every ternary squarefree word of length
   greater than `29` (and in particular greater than `36`, as bounded in the paper) contains every
   three-letter factor `abc` of pairwise distinct letters, verified via `noSquarefreeAvoid012`,
   lifted to arbitrary three-letter alphabets (`theorem13_sharp`, `theorem13`), and accompanied by
   the sharp length-`29` avoiding witness `theorem13_witness`.
3. **Arbitrary-length ternary squarefree words avoiding `aba` (Proposition)**: constructed via a
   `12`-uniform synchronizing squarefree morphism `psi12` on `Fin 3` whose infinite fixed point
   `psi12.fixedPoint 0` is squarefree and avoids `[0, 1, 0]` (`exists_isSquarefreeInf_avoid_aba`,
   `proposition_avoid_aba`).
4. **Alphabets of size at least `4` (Remarks)**: for `4 ≤ Fintype.card α`, squarefree words of any
   length can avoid any two-letter or three-letter combination (`remark_twoLetter_card_ge_four`,
   `remark_threeLetter_card_ge_four`) by restricting to a three-letter subalphabet omitting the
   initial letter.
5. **Section 10 counterexamples**: explicit Lean verifications showing that Thue's 1912 morphism
   image of `c` already contains `cbc` (`thue1912_c_image_contains_cbc`) and that the `718`-letter
   ternary squarefree word printed in Section 10 avoids `aba` yet contains `bab`
   (`zolotov718Word_contains_bab`).

## Main declarations

- `Papers.arxiv_1505_00019.noSquarefreeAvoid01`, `Papers.arxiv_1505_00019.theorem12_fin3`,
  `Papers.arxiv_1505_00019.theorem12`, `Papers.arxiv_1505_00019.theorem12_witness`,
  `Papers.arxiv_1505_00019.remark_twoLetter_card_ge_four`.
- `Papers.arxiv_1505_00019.noSquarefreeAvoid012`,
  `Papers.arxiv_1505_00019.theorem13_sharp_fin3`, `Papers.arxiv_1505_00019.theorem13_fin3`,
  `Papers.arxiv_1505_00019.theorem13_sharp`, `Papers.arxiv_1505_00019.theorem13`,
  `Papers.arxiv_1505_00019.theorem13_witness`.
- `Papers.arxiv_1505_00019.psi12`, `Papers.arxiv_1505_00019.isSquarefree_psi12`,
  `Papers.arxiv_1505_00019.isSquarefreeInf_fixedPoint_psi12`,
  `Papers.arxiv_1505_00019.exists_isSquarefreeInf_avoid_aba`,
  `Papers.arxiv_1505_00019.proposition_avoid_aba_fin3`,
  `Papers.arxiv_1505_00019.proposition_avoid_aba`,
  `Papers.arxiv_1505_00019.remark_threeLetter_card_ge_four`.
- `Papers.arxiv_1505_00019.thue1912`, `Papers.arxiv_1505_00019.thue1912_c_image_contains_cbc`,
  `Papers.arxiv_1505_00019.zolotov718Word`,
  `Papers.arxiv_1505_00019.zolotov718Word_contains_bab`.

## Source correspondence

Corresponds to Section 10 of `arXiv:1505.00019v1`:
- Theorem 12 and sharp length-13 example — `theorem12_fin3`, `theorem12`, `theorem12_witness`.
- Remarks on alphabets of size `≥ 4` — `remark_twoLetter_card_ge_four`,
  `remark_threeLetter_card_ge_four`.
- Theorem 13 — `theorem13_sharp_fin3`, `theorem13_fin3`, `theorem13_sharp`, `theorem13`,
  `theorem13_witness`.
- Proposition on arbitrary-length ternary squarefree words avoiding `aba` — `psi12`,
  `isSquarefree_psi12`, `isSquarefreeInf_fixedPoint_psi12`, `exists_isSquarefreeInf_avoid_aba`,
  `proposition_avoid_aba_fin3`, `proposition_avoid_aba`.
- Section 10 examples after Proposition — `thue1912_c_image_contains_cbc`,
  `zolotov718Word_contains_bab`.
-/

@[expose] public section

namespace Papers.arxiv_1505_00019

section AlphabetSymmetry

private def permOfDistinct (a b : Fin 3) (hab : a ≠ b) : Fin 3 ≃ Fin 3 where
  toFun x := (b - a) * (x - a)
  invFun y := a + (b - a) * y
  left_inv := (by decide : ∀ u v : Fin 3, u ≠ v → ∀ x : Fin 3,
    u + (v - u) * ((v - u) * (x - u)) = x) a b hab
  right_inv := (by decide : ∀ u v : Fin 3, u ≠ v → ∀ y : Fin 3,
    (v - u) * (u + (v - u) * y - u) = y) a b hab

private lemma permOfDistinct_apply_fst (a b : Fin 3) (hab : a ≠ b) :
    permOfDistinct a b hab a = 0 :=
  (by decide : ∀ u v : Fin 3, u ≠ v → (v - u) * (u - u) = 0) a b hab

private lemma permOfDistinct_apply_snd (a b : Fin 3) (hab : a ≠ b) :
    permOfDistinct a b hab b = 1 :=
  (by decide : ∀ u v : Fin 3, u ≠ v → (v - u) * (v - u) = 1) a b hab

private lemma permOfDistinct_apply_thd (a b c : Fin 3) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    permOfDistinct a b hab c = 2 :=
  (by decide : ∀ u v w : Fin 3, u ≠ v → u ≠ w → v ≠ w → (v - u) * (w - u) = 2)
    a b c hab hac hbc

private lemma false_of_squarefree_hasPrefix {c : Fin 3} {cur pre' : List (Fin 3)}
    (hsq : (pre' ++ (c :: cur)).IsSquarefreeWord)
    (hpref : List.isSquarefreeFast.hasPrefix (c :: cur) = true) : False := by
  have hfast : List.isSquarefreeFast (c :: cur) = true :=
    (List.isSquarefreeFast_eq_true_iff _).mpr
      (hsq.of_infix (List.suffix_append pre' (c :: cur)).isInfix)
  change (!List.isSquarefreeFast.hasPrefix (c :: cur) && List.isSquarefreeFast cur) = true at hfast
  rw [hpref] at hfast
  simp at hfast

end AlphabetSymmetry

/-! ### 1. Two-letter combinations in ternary squarefree words -/

section TwoLetterCombinations

/-- Backward-extension depth-first checker returning `true` when no squarefree word `pre ++ cur`
over `Fin 3` with `pre.length = k` avoids `[0, 1]`. -/
def noSquarefreeAvoid01 : ℕ → List (Fin 3) → Bool
  | 0, _ => false
  | k + 1, cur =>
    (List.finRange 3).all fun c ↦
      if !(c == 0 && cur.head? == some 1) && !List.isSquarefreeFast.hasPrefix (c :: cur) then
        noSquarefreeAvoid01 k (c :: cur)
      else
        true

@[simp, grind =]
lemma noSquarefreeAvoid01_zero (cur : List (Fin 3)) : noSquarefreeAvoid01 0 cur = false := rfl

@[simp, grind =]
lemma noSquarefreeAvoid01_succ (k : ℕ) (cur : List (Fin 3)) :
    noSquarefreeAvoid01 (k + 1) cur =
      (List.finRange 3).all fun c ↦
        if !(c == 0 && cur.head? == some 1) && !List.isSquarefreeFast.hasPrefix (c :: cur) then
          noSquarefreeAvoid01 k (c :: cur)
        else
          true := rfl

/-- Soundness invariant of `noSquarefreeAvoid01`: if `noSquarefreeAvoid01 k cur = true`, then no
length-`k` prefix `pre` yields a squarefree word `pre ++ cur` avoiding `[0, 1]`. -/
theorem noSquarefreeAvoid01_sound :
    ∀ (k : ℕ) (cur : List (Fin 3)), noSquarefreeAvoid01 k cur = true →
      ∀ pre : List (Fin 3), pre.length = k →
        ¬ ((pre ++ cur).IsSquarefreeWord ∧ ¬ ([0, 1] <:+: pre ++ cur))
  | 0, cur, h => by simp at h
  | k + 1, cur, h => by
    intro pre hlen ⟨hsq, havoid⟩
    have hne : pre ≠ [] := List.ne_nil_of_length_pos (by omega)
    let pre' := pre.dropLast
    let c := pre.getLast hne
    have hpre : pre' ++ [c] = pre := List.dropLast_append_getLast hne
    have hlen' : pre'.length = k := by simp [pre', hlen]
    rw [← hpre, List.append_assoc, List.singleton_append] at hsq havoid
    simp only [noSquarefreeAvoid01_succ, List.all_eq_true] at h
    have hc := h c (List.mem_finRange c)
    by_cases h01 : (c == 0 && cur.head? == some 1) = true
    · simp only [Bool.and_eq_true, beq_iff_eq] at h01
      have htake : (c :: cur).take 2 = [0, 1] := by
        rcases cur with _ | ⟨x, xs⟩ <;> simp_all
      exact havoid ((htake ▸ (List.take_prefix 2 (c :: cur)).isInfix).trans
        (List.suffix_append pre' (c :: cur)).isInfix)
    · by_cases hpref : List.isSquarefreeFast.hasPrefix (c :: cur) = true
      · exact false_of_squarefree_hasPrefix hsq hpref
      · have hcond : (!(c == 0 && cur.head? == some 1) &&
            !List.isSquarefreeFast.hasPrefix (c :: cur)) = true := by simp [h01, hpref]
        simp only [hcond, ↓reduceIte] at hc
        exact noSquarefreeAvoid01_sound k (c :: cur) hc pre' hlen' ⟨hsq, havoid⟩

private lemma noSquarefreeAvoid01_14 : noSquarefreeAvoid01 14 [] = true := by decide

/-- Every squarefree word over `Fin 3` of length greater than `13` contains every two-letter
combination `[a, b]` of distinct letters. -/
theorem theorem12_fin3 (w : List (Fin 3)) (hw : w.IsSquarefreeWord) (hlen : 13 < w.length)
    (a b : Fin 3) (hab : a ≠ b) : [a, b] <:+: w := by
  let e := permOfDistinct a b hab
  let pre := (w.map e).take 14
  have hpre_len : pre.length = 14 := List.length_take_of_le (by simp; omega)
  have hpre_inf : pre <:+: w.map e := (List.take_prefix 14 (w.map e)).isInfix
  have hpre_sf : (pre ++ []).IsSquarefreeWord := by
    rw [List.append_nil]
    exact ((List.isSquarefreeWord_map_iff e.injective).mpr hw).of_infix hpre_inf
  have h01_pre : [0, 1] <:+: pre := by
    by_contra hno
    rw [← List.append_nil pre] at hno
    exact noSquarefreeAvoid01_sound 14 [] noSquarefreeAvoid01_14 pre hpre_len ⟨hpre_sf, hno⟩
  have he0 : e.symm 0 = a := by rw [← permOfDistinct_apply_fst a b hab]; exact e.symm_apply_apply a
  have he1 : e.symm 1 = b := by rw [← permOfDistinct_apply_snd a b hab]; exact e.symm_apply_apply b
  simpa [he0, he1, Function.comp_def] using (h01_pre.trans hpre_inf).map e.symm

/-- Every squarefree word over a three-letter alphabet `α` of length greater than `13` contains
every two-letter combination `[a, b]` of distinct letters. -/
theorem theorem12 {α : Type*} [Fintype α] (hcard : Fintype.card α = 3)
    (w : List α) (hw : w.IsSquarefreeWord) (hlen : 13 < w.length)
    (a b : α) (hab : a ≠ b) : [a, b] <:+: w := by
  let e := Fintype.equivFinOfCardEq hcard
  have h01 : [e a, e b] <:+: w.map e :=
    theorem12_fin3 (w.map e) ((List.isSquarefreeWord_map_iff e.injective).mpr hw)
      (by simpa using hlen) (e a) (e b) (e.injective.ne hab)
  simpa [Function.comp_def] using h01.map e.symm

/-- Explicit length-`13` ternary squarefree word `bcbacbcacbaca` (under `a ↦ 0, b ↦ 1, c ↦ 2`)
avoiding `[0, 1]`, showing sharpness of the length bound `13`. -/
theorem theorem12_witness :
    let w : List (Fin 3) := [1, 2, 1, 0, 2, 1, 2, 0, 2, 1, 0, 2, 0]
    w.length = 13 ∧ w.IsSquarefreeWord ∧ ¬ ([0, 1] <:+: w) := by
  intro w; refine ⟨by decide, ?_, by decide⟩; rw [← List.isSquarefreeFast_eq_true_iff]; decide

end TwoLetterCombinations

/-! ### 2. Arbitrary-length avoidance on alphabets of size at least 4 -/

section LargeAlphabetRemarks

private lemma exists_squarefreeWord_avoid_letter {α : Type*} [Fintype α]
    (hcard : 4 ≤ Fintype.card α) (a : α) (n : ℕ) :
    ∃ w : List α, w.length = n ∧ w.IsSquarefreeWord ∧ a ∉ w := by
  classical
  have h1 : Fintype.card {x : α // x = a} = 1 :=
    Fintype.card_eq_one_iff.mpr ⟨⟨a, rfl⟩, fun ⟨y, hy⟩ ↦ Subtype.ext hy⟩
  have hsub_card : Fintype.card (Fin 3) ≤ Fintype.card {x : α // x ≠ a} := by
    rw [Fintype.card_fin, Fintype.card_subtype_compl, h1]; omega
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hsub_card
  have hg_inj : Function.Injective (Subtype.val ∘ f) := Subtype.val_injective.comp f.injective
  let u := List.infPrefix (FreeMonoid.leechMorphism.fixedPoint 0) n
  have hu_sf : u.IsSquarefreeWord := List.isSquarefreeInf_iff_forall_infPrefix.mp
    FreeMonoid.isSquarefreeInf_fixedPoint_leechMorphism n
  refine ⟨u.map (Subtype.val ∘ f), by simp [u], (List.isSquarefreeWord_map_iff hg_inj).mpr hu_sf,
    fun hmem ↦ by obtain ⟨d, _, hd⟩ := List.mem_map.mp hmem; exact (f d).2 hd⟩

/-- Over any finite alphabet with at least `4` letters, there exist squarefree words of every
length avoiding any given two-letter factor `[a, b]`. -/
theorem remark_twoLetter_card_ge_four {α : Type*} [Fintype α]
    (hcard : 4 ≤ Fintype.card α) (a b : α) (n : ℕ) :
    ∃ w : List α, w.length = n ∧ w.IsSquarefreeWord ∧ ¬ ([a, b] <:+: w) := by
  obtain ⟨w, hlen, hsf, ha⟩ := exists_squarefreeWord_avoid_letter hcard a n
  exact ⟨w, hlen, hsf, fun hinf ↦ ha (hinf.mem (by simp))⟩

end LargeAlphabetRemarks

/-! ### 3. Three-letter distinct combinations in ternary squarefree words -/

section ThreeLetterCombinations

/-- Backward-extension depth-first checker returning `true` when no squarefree word `pre ++ cur`
over `Fin 3` with `pre.length = k` avoids `[0, 1, 2]`. -/
def noSquarefreeAvoid012 : ℕ → List (Fin 3) → Bool
  | 0, _ => false
  | k + 1, cur =>
    (List.finRange 3).all fun c ↦
      if ((c :: cur).take 3 != [0, 1, 2]) && !List.isSquarefreeFast.hasPrefix (c :: cur) then
        noSquarefreeAvoid012 k (c :: cur)
      else
        true

@[simp, grind =]
lemma noSquarefreeAvoid012_zero (cur : List (Fin 3)) : noSquarefreeAvoid012 0 cur = false := rfl

@[simp, grind =]
lemma noSquarefreeAvoid012_succ (k : ℕ) (cur : List (Fin 3)) :
    noSquarefreeAvoid012 (k + 1) cur =
      (List.finRange 3).all fun c ↦
        if ((c :: cur).take 3 != [0, 1, 2]) && !List.isSquarefreeFast.hasPrefix (c :: cur) then
          noSquarefreeAvoid012 k (c :: cur)
        else
          true := rfl

/-- Soundness invariant of `noSquarefreeAvoid012`: if `noSquarefreeAvoid012 k cur = true`, then
no length-`k` prefix `pre` yields a squarefree word `pre ++ cur` avoiding `[0, 1, 2]`. -/
theorem noSquarefreeAvoid012_sound :
    ∀ (k : ℕ) (cur : List (Fin 3)), noSquarefreeAvoid012 k cur = true →
      ∀ pre : List (Fin 3), pre.length = k →
        ¬ ((pre ++ cur).IsSquarefreeWord ∧ ¬ ([0, 1, 2] <:+: pre ++ cur))
  | 0, cur, h => by simp at h
  | k + 1, cur, h => by
    intro pre hlen ⟨hsq, havoid⟩
    have hne : pre ≠ [] := List.ne_nil_of_length_pos (by omega)
    let pre' := pre.dropLast
    let c := pre.getLast hne
    have hpre : pre' ++ [c] = pre := List.dropLast_append_getLast hne
    have hlen' : pre'.length = k := by simp [pre', hlen]
    rw [← hpre, List.append_assoc, List.singleton_append] at hsq havoid
    simp only [noSquarefreeAvoid012_succ, List.all_eq_true] at h
    have hc := h c (List.mem_finRange c)
    by_cases h012 : ((c :: cur).take 3 == [0, 1, 2]) = true
    · have htake : (c :: cur).take 3 = [0, 1, 2] := beq_iff_eq.mp h012
      exact havoid ((htake ▸ (List.take_prefix 3 (c :: cur)).isInfix).trans
        (List.suffix_append pre' (c :: cur)).isInfix)
    · by_cases hpref : List.isSquarefreeFast.hasPrefix (c :: cur) = true
      · exact false_of_squarefree_hasPrefix hsq hpref
      · have hb1 : ((c :: cur).take 3 != [0, 1, 2]) = true :=
          bne_iff_ne.mpr fun h ↦ h012 (beq_iff_eq.mpr h)
        have hb2 : (!List.isSquarefreeFast.hasPrefix (c :: cur)) = true := by simp [hpref]
        have hcond : (((c :: cur).take 3 != [0, 1, 2]) &&
            !List.isSquarefreeFast.hasPrefix (c :: cur)) = true := by
          rw [hb1, hb2]
          rfl
        simp only [hcond, ↓reduceIte] at hc
        exact noSquarefreeAvoid012_sound k (c :: cur) hc pre' hlen' ⟨hsq, havoid⟩

private lemma noSquarefreeAvoid012_30 : noSquarefreeAvoid012 30 [] = true := by decide

/-- Sharp form for `Fin 3`: every squarefree word over `Fin 3` of length greater than `29`
contains every three-letter factor `[a, b, c]` of pairwise distinct letters. -/
theorem theorem13_sharp_fin3 (w : List (Fin 3)) (hw : w.IsSquarefreeWord) (hlen : 29 < w.length)
    (a b c : Fin 3) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : [a, b, c] <:+: w := by
  let e := permOfDistinct a b hab
  let pre := (w.map e).take 30
  have hpre_len : pre.length = 30 := List.length_take_of_le (by simp; omega)
  have hpre_inf : pre <:+: w.map e := (List.take_prefix 30 (w.map e)).isInfix
  have hpre_sf : (pre ++ []).IsSquarefreeWord := by
    rw [List.append_nil]
    exact ((List.isSquarefreeWord_map_iff e.injective).mpr hw).of_infix hpre_inf
  have h012_pre : [0, 1, 2] <:+: pre := by
    by_contra hno
    rw [← List.append_nil pre] at hno
    exact noSquarefreeAvoid012_sound 30 [] noSquarefreeAvoid012_30 pre hpre_len ⟨hpre_sf, hno⟩
  have he0 : e.symm 0 = a := by rw [← permOfDistinct_apply_fst a b hab]; exact e.symm_apply_apply a
  have he1 : e.symm 1 = b := by rw [← permOfDistinct_apply_snd a b hab]; exact e.symm_apply_apply b
  have he2 : e.symm 2 = c := by
    rw [← permOfDistinct_apply_thd a b c hab hac hbc]; exact e.symm_apply_apply c
  simpa [he0, he1, he2, Function.comp_def] using (h012_pre.trans hpre_inf).map e.symm

/-- Every squarefree word over `Fin 3` of length greater than `36` contains every three-letter
factor `[a, b, c]` of pairwise distinct letters. -/
theorem theorem13_fin3 (w : List (Fin 3)) (hw : w.IsSquarefreeWord) (hlen : 36 < w.length)
    (a b c : Fin 3) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : [a, b, c] <:+: w :=
  theorem13_sharp_fin3 w hw (by omega) a b c hab hac hbc

/-- Sharp form for arbitrary three-letter alphabets: every squarefree word over `α`
(`Fintype.card α = 3`) of length greater than `29` contains every three-letter factor `[a, b, c]`
of pairwise distinct letters. -/
theorem theorem13_sharp {α : Type*} [Fintype α] (hcard : Fintype.card α = 3)
    (w : List α) (hw : w.IsSquarefreeWord) (hlen : 29 < w.length)
    (a b c : α) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : [a, b, c] <:+: w := by
  let e := Fintype.equivFinOfCardEq hcard
  have h012 : [e a, e b, e c] <:+: w.map e :=
    theorem13_sharp_fin3 (w.map e) ((List.isSquarefreeWord_map_iff e.injective).mpr hw)
      (by simpa using hlen) (e a) (e b) (e c)
      (e.injective.ne hab) (e.injective.ne hac) (e.injective.ne hbc)
  simpa [Function.comp_def] using h012.map e.symm

/-- Every squarefree word over a three-letter alphabet `α` of length greater than `36` contains
every three-letter factor `[a, b, c]` of pairwise distinct letters. -/
theorem theorem13 {α : Type*} [Fintype α] (hcard : Fintype.card α = 3)
    (w : List α) (hw : w.IsSquarefreeWord) (hlen : 36 < w.length)
    (a b c : α) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : [a, b, c] <:+: w :=
  theorem13_sharp hcard w hw (by omega) a b c hab hac hbc

/-- Explicit length-`29` ternary squarefree word `bcacbcabacbcacbacabacbcabacab` (under
`a ↦ 0, b ↦ 1, c ↦ 2`) avoiding `[0, 1, 2]`, showing sharpness of the length bound `29`. -/
theorem theorem13_witness :
    let w : List (Fin 3) :=
      [1, 2, 0, 2, 1, 2, 0, 1, 0, 2, 1, 2, 0, 2, 1, 0, 2, 0, 1, 0, 2, 1, 2, 0, 1, 0, 2, 0, 1]
    w.length = 29 ∧ w.IsSquarefreeWord ∧ ¬ ([0, 1, 2] <:+: w) := by
  intro w; refine ⟨by decide, ?_, by decide⟩; rw [← List.isSquarefreeFast_eq_true_iff]; decide

end ThreeLetterCombinations

/-! ### 4. Arbitrary-length ternary squarefree words avoiding `aba` -/

section AvoidABA

private abbrev psi12Block : Fin 3 → List (Fin 3)
  | 0 => [0, 2, 1, 0, 1, 2, 1, 0, 2, 0, 1, 2]
  | 1 => [0, 2, 1, 0, 2, 0, 1, 2, 1, 0, 1, 2]
  | 2 => [0, 2, 1, 2, 0, 1, 2, 1, 0, 2, 1, 2]

/-- A `12`-uniform synchronizing squarefree morphism on `Fin 3` whose infinite fixed point avoids
`[0, 1, 0]`:
- `0 ↦ [0, 2, 1, 0, 1, 2, 1, 0, 2, 0, 1, 2]`
- `1 ↦ [0, 2, 1, 0, 2, 0, 1, 2, 1, 0, 1, 2]`
- `2 ↦ [0, 2, 1, 2, 0, 1, 2, 1, 0, 2, 1, 2]` -/
def psi12 : TauCeti.UniformMorphism 12 (Fin 3) where
  block
    | 0, d => ([0, 2, 1, 0, 1, 2, 1, 0, 2, 0, 1, 2] : List (Fin 3))[d.1]'d.2
    | 1, d => ([0, 2, 1, 0, 2, 0, 1, 2, 1, 0, 1, 2] : List (Fin 3))[d.1]'d.2
    | 2, d => ([0, 2, 1, 2, 0, 1, 2, 1, 0, 2, 1, 2] : List (Fin 3))[d.1]'d.2

private lemma psi12_block_eq :
    ∀ (a : Fin 3) (j : Fin 12), psi12.block a j = (psi12Block a)[j.1]'(by
      rcases a with ⟨_ | _ | _ | _, ha⟩ <;> first | exact j.2 | omega) := by decide

private lemma wordBlock_psi12 (a : Fin 3) : psi12.wordBlock a = psi12Block a := by
  have hlen : (psi12Block a).length = 12 := by
    rcases a with ⟨_ | _ | _ | _, ha⟩ <;> first | rfl | omega
  refine List.ext_getElem (by simp [hlen]) fun i hi _ ↦ ?_
  rw [TauCeti.UniformMorphism.getElem_wordBlock]
  simp only [TauCeti.UniformMorphism.length_wordBlock] at hi
  exact psi12_block_eq a ⟨i, hi⟩

@[simp, grind =]
lemma wordBlock_psi12_zero :
    psi12.wordBlock 0 = [0, 2, 1, 0, 1, 2, 1, 0, 2, 0, 1, 2] := wordBlock_psi12 0

@[simp, grind =]
lemma wordBlock_psi12_one :
    psi12.wordBlock 1 = [0, 2, 1, 0, 2, 0, 1, 2, 1, 0, 1, 2] := wordBlock_psi12 1

@[simp, grind =]
lemma wordBlock_psi12_two :
    psi12.wordBlock 2 = [0, 2, 1, 2, 0, 1, 2, 1, 0, 2, 1, 2] := wordBlock_psi12 2

private lemma psi12_sync_pref : ∀ a b c : Fin 3, ∀ off : Fin 12,
    ((psi12Block a ++ psi12Block b).drop off.1).take 6 = (psi12Block c).take 6 →
      off.1 = 0 ∧ a = c := by decide

private lemma psi12_sync_suf : ∀ a b c : Fin 3, ∀ off : Fin 12,
    ((psi12Block a ++ psi12Block b).drop (off.1 + 1)).take 8 = (psi12Block c).drop (12 - 8) →
      off.1 + 1 = 12 - 8 ∧ a = c := by decide

private lemma psi12_sep : ∀ a b c : Fin 3, a ≠ b → b ≠ c → ∀ r : Fin 12, 0 < r.1 →
    ¬ ((psi12Block a).drop r.1 = (psi12Block b).drop r.1 ∧
        (psi12Block b).take r.1 = (psi12Block c).take r.1) := by decide

private lemma psi12_sf3_1 : ∀ a : Fin 3, List.isSquarefreeFast (psi12Block a) = true := by decide

private lemma psi12_sf3_2 :
    ∀ a b : Fin 3, a ≠ b → List.isSquarefreeFast (psi12Block a ++ psi12Block b) = true := by decide

private lemma psi12_sf3_3 : ∀ a b c : Fin 3, a ≠ b → b ≠ c →
    List.isSquarefreeFast (psi12Block a ++ psi12Block b ++ psi12Block c) = true := by decide

private lemma psi12_sf3 :
    ∀ u : List (Fin 3), u.length ≤ 3 → u.IsSquarefreeWord →
      (psi12.expandWord u).IsSquarefreeWord := by
  intro u hlen hu
  rcases u with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
  · simp
  · rw [TauCeti.UniformMorphism.expandWord_singleton, wordBlock_psi12]
    exact (List.isSquarefreeFast_eq_true_iff _).mp (psi12_sf3_1 a)
  · have hab : a ≠ b := by rintro rfl; exact hu [a, a] ⟨[], [], rfl⟩ ⟨[a], by simp, rfl⟩
    rw [TauCeti.UniformMorphism.expandWord_cons, TauCeti.UniformMorphism.expandWord_singleton,
      wordBlock_psi12, wordBlock_psi12]
    exact (List.isSquarefreeFast_eq_true_iff _).mp (psi12_sf3_2 a b hab)
  · rcases rest with _ | ⟨_, _⟩
    · have hab : a ≠ b := by rintro rfl; exact hu [a, a] ⟨[], [c], rfl⟩ ⟨[a], by simp, rfl⟩
      have hbc : b ≠ c := by rintro rfl; exact hu [b, b] ⟨[a], [], rfl⟩ ⟨[b], by simp, rfl⟩
      rw [TauCeti.UniformMorphism.expandWord_cons, TauCeti.UniformMorphism.expandWord_cons,
        TauCeti.UniformMorphism.expandWord_singleton, wordBlock_psi12, wordBlock_psi12,
        wordBlock_psi12, ← List.append_assoc]
      exact (List.isSquarefreeFast_eq_true_iff _).mp (psi12_sf3_3 a b c hab hbc)
    · simp at hlen; omega

/-- `psi12` is a squarefree `12`-uniform morphism on `Fin 3`. -/
theorem isSquarefree_psi12 : psi12.IsSquarefree :=
  TauCeti.UniformMorphism.isSquarefree_of_synchronizing psi12 (S₁ := 6) (S₂ := 8)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun a b c off ↦ by simp only [wordBlock_psi12]; exact psi12_sync_pref a b c off)
    (fun a b c off ↦ by simp only [wordBlock_psi12]; exact psi12_sync_suf a b c off)
    (fun a b c hab hbc r hr ↦ by simp only [wordBlock_psi12]; exact psi12_sep a b c hab hbc r hr)
    psi12_sf3

/-- `psi12` is prolongable at `0 : Fin 3`. -/
theorem isProlongable_psi12 : psi12.IsProlongable 0 := by
  rw [TauCeti.UniformMorphism.isProlongable_iff]; decide

/-- The infinite fixed point `psi12.fixedPoint 0` is a squarefree infinite word over `Fin 3`. -/
theorem isSquarefreeInf_fixedPoint_psi12 : List.IsSquarefreeInf (psi12.fixedPoint 0) :=
  TauCeti.UniformMorphism.isSquarefreeInf_fixedPoint psi12 (by decide) isProlongable_psi12
    isSquarefree_psi12

private lemma psi12_two_block_avoid_aba :
    ∀ a b : Fin 3, ¬ ([0, 1, 0] <:+: psi12Block a ++ (psi12Block b).take 2) := by decide

private lemma psi12_one_block_avoid_aba :
    ∀ a : Fin 3, ¬ ([0, 1, 0] <:+: psi12Block a) := by decide

/-- No finite expansion `psi12.expandWord w` contains `[0, 1, 0]` (`aba`) as a contiguous
factor. -/
theorem not_infix_aba_expandWord_psi12 :
    ∀ w : List (Fin 3), ¬ ([0, 1, 0] <:+: psi12.expandWord w)
  | [] => by simp
  | [a] => by
    rw [TauCeti.UniformMorphism.expandWord_singleton, wordBlock_psi12]
    exact psi12_one_block_avoid_aba a
  | a :: b :: u => by
    rintro ⟨s, t, hst⟩
    rw [TauCeti.UniformMorphism.expandWord_cons] at hst
    by_cases hs : s.length < 12
    · have hlen3 : ([0, 1, 0] : List (Fin 3)).length = 3 := rfl
      have hlen_a : (psi12.wordBlock a).length = 12 := psi12.length_wordBlock a
      have hlen_b : (psi12.wordBlock b).length = 12 := psi12.length_wordBlock b
      have htake14 : (psi12.wordBlock a ++ psi12.expandWord (b :: u)).take 14 =
          s ++ ([0, 1, 0] ++ t.take (14 - s.length - 3)) := by
        rw [← hst, List.append_assoc, List.take_append, List.take_of_length_le (by omega),
          List.take_append, hlen3, List.take_of_length_le (by omega)]
      have htake_lhs : (psi12.wordBlock a ++ psi12.expandWord (b :: u)).take 14 =
          psi12.wordBlock a ++ (psi12.wordBlock b).take 2 := by
        rw [List.take_append, hlen_a, List.take_of_length_le (by omega),
          show 14 - 12 = 2 by rfl, TauCeti.UniformMorphism.expandWord_cons,
          List.take_append_of_le_length (by omega)]
      rw [htake_lhs, wordBlock_psi12, wordBlock_psi12] at htake14
      exact psi12_two_block_avoid_aba a b
        ⟨s, t.take (14 - s.length - 3), by simpa [List.append_assoc] using htake14.symm⟩
    · have h12 : 12 ≤ s.length := by omega
      have hdrop := congrArg (List.drop 12) hst
      rw [List.drop_left' (psi12.length_wordBlock a), List.append_assoc,
        List.drop_append_of_le_length h12, ← List.append_assoc] at hdrop
      exact not_infix_aba_expandWord_psi12 (b :: u) ⟨s.drop 12, t, hdrop⟩

/-- There exists an infinite squarefree word over `Fin 3` avoiding `[0, 1, 0]`. -/
theorem exists_isSquarefreeInf_avoid_aba :
    ∃ z : ℕ → Fin 3,
      List.IsSquarefreeInf z ∧ ¬ List.IsFactorOfInf ([0, 1, 0] : List (Fin 3)) z := by
  refine ⟨psi12.fixedPoint 0, isSquarefreeInf_fixedPoint_psi12, ?_⟩
  rintro hfac
  obtain ⟨n, hn⟩ := List.isFactorOfInf_iff_exists_infix_infPrefix.mp hfac
  have hle : n ≤ 12 ^ (n + 1) := by
    have hlt := Nat.lt_pow_self (by decide : 1 < 12) (n := n + 1); omega
  have hpref : List.infPrefix (psi12.fixedPoint 0) (12 ^ (n + 1)) = psi12.iterWord 0 (n + 1) := by
    rw [isProlongable_psi12.iterWord_eq_map_range (by decide) (n + 1)]; rfl
  have hinf : [0, 1, 0] <:+: psi12.expandWord (psi12.iterWord 0 n) := by
    rw [← psi12.iterWord_succ 0 n, ← hpref]
    exact hn.trans (List.infPrefix_prefix_of_le hle).isInfix
  exact not_infix_aba_expandWord_psi12 (psi12.iterWord 0 n) hinf

/-- For any two letters `a, b : Fin 3` and any `n : ℕ`, there exists a squarefree word of length
`n` over `Fin 3` avoiding `[a, b, a]`. -/
theorem proposition_avoid_aba_fin3 (a b : Fin 3) (n : ℕ) :
    ∃ w : List (Fin 3), w.length = n ∧ w.IsSquarefreeWord ∧ ¬ ([a, b, a] <:+: w) := by
  obtain ⟨z, hz_sf, hz_aba⟩ := exists_isSquarefreeInf_avoid_aba
  by_cases hab : a = b
  · subst hab
    refine ⟨List.infPrefix z n, by simp, List.isSquarefreeInf_iff_forall_infPrefix.mp hz_sf n,
      fun hinf ↦ List.isSquarefreeInf_iff_forall_infPrefix.mp hz_sf n
        [a, a] (List.IsInfix.trans ⟨[], [a], rfl⟩ hinf) ⟨[a], List.cons_ne_nil a [], rfl⟩⟩
  · let e := permOfDistinct a b hab
    let w := (List.infPrefix z n).map e.symm
    refine ⟨w, by simp [w],
      (List.isSquarefreeWord_map_iff e.symm.injective).mpr
        (List.isSquarefreeInf_iff_forall_infPrefix.mp hz_sf n), ?_⟩
    rintro hinf
    have hmap := hinf.map e
    have he0 : e a = 0 := permOfDistinct_apply_fst a b hab
    have he1 : e b = 1 := permOfDistinct_apply_snd a b hab
    have hw_map : w.map e = List.infPrefix z n := by simp [w, Function.comp_def]
    rw [List.map_cons, List.map_cons, List.map_singleton, he0, he1, hw_map] at hmap
    exact hz_aba (List.isFactorOfInf_iff_exists_infix_infPrefix.mpr ⟨n, hmap⟩)

/-- Over any three-letter alphabet `α`, for any letters `a, b : α` and any `n : ℕ`, there exists a
squarefree word of length `n` avoiding `[a, b, a]`. -/
theorem proposition_avoid_aba {α : Type*} [Fintype α]
    (hcard : Fintype.card α = 3) (a b : α) (n : ℕ) :
    ∃ w : List α, w.length = n ∧ w.IsSquarefreeWord ∧ ¬ ([a, b, a] <:+: w) := by
  let e := Fintype.equivFinOfCardEq hcard
  obtain ⟨u, hlen, hsf, haba⟩ := proposition_avoid_aba_fin3 (e a) (e b) n
  refine ⟨u.map e.symm, by simpa using hlen,
    (List.isSquarefreeWord_map_iff e.symm.injective).mpr hsf, ?_⟩
  rintro hinf
  have hmap := hinf.map e
  simp only [List.map_cons, List.map_map, Function.comp_def, Equiv.apply_symm_apply,
    List.map_id'] at hmap
  exact haba hmap

/-- Over any finite alphabet with at least `4` letters, there exist squarefree words of every
length avoiding any given three-letter factor `[a, b, c]`. -/
theorem remark_threeLetter_card_ge_four {α : Type*} [Fintype α]
    (hcard : 4 ≤ Fintype.card α) (a b c : α) (n : ℕ) :
    ∃ w : List α, w.length = n ∧ w.IsSquarefreeWord ∧ ¬ ([a, b, c] <:+: w) := by
  obtain ⟨w, hlen, hsf, ha⟩ := exists_squarefreeWord_avoid_letter hcard a n
  exact ⟨w, hlen, hsf, fun hinf ↦ ha (hinf.mem (by simp))⟩

end AvoidABA

/-! ### 5. Section 10 counterexamples -/

section Counterexamples

/-- Thue's 1912 squarefree morphism on `Fin 3` (`0 ↦ 01201`, `1 ↦ 020121`, `2 ↦ 0212021`,
corresponding to `a ↦ abcab, b ↦ acabcb, c ↦ acbcacb`). -/
def thue1912 : Monoid.End (FreeMonoid (Fin 3)) :=
  FreeMonoid.lift fun a : Fin 3 ↦ FreeMonoid.ofList (α := Fin 3) <| match a with
    | 0 => [0, 1, 2, 0, 1]
    | 1 => [0, 2, 0, 1, 2, 1]
    | 2 => [0, 2, 1, 2, 0, 2, 1]

lemma thue1912_def :
    thue1912 = FreeMonoid.lift fun a : Fin 3 ↦ FreeMonoid.ofList (α := Fin 3) <| match a with
      | 0 => [0, 1, 2, 0, 1]
      | 1 => [0, 2, 0, 1, 2, 1]
      | 2 => [0, 2, 1, 2, 0, 2, 1] := rfl

/-- Under `a ↦ 0, b ↦ 1, c ↦ 2`, the image `[0, 2, 1, 2, 0, 2, 1]` of `[2]` under Thue's 1912
morphism already contains `[2, 1, 2]` (`cbc`) as a contiguous factor. -/
theorem thue1912_c_image_contains_cbc :
    FreeMonoid.wordMap thue1912 [2] = [0, 2, 1, 2, 0, 2, 1] ∧
      ([2, 1, 2] : List (Fin 3)) <:+: FreeMonoid.wordMap thue1912 [2] := by
  decide

private def allRange : ℕ → ℕ → (ℕ → Bool) → Bool
  | 0, _, _ => true
  | count + 1, lo, P => P lo && allRange count (lo + 1) P

private lemma allRange_iff :
    ∀ (count lo : ℕ) (P : ℕ → Bool),
      allRange count lo P = true ↔ ∀ i, lo ≤ i → i < lo + count → P i = true
  | 0, lo, P =>
    ⟨fun _ _ h1 h2 ↦ absurd (lt_of_le_of_lt h1 h2) (by omega), fun _ ↦ rfl⟩
  | count + 1, lo, P => by
    rw [allRange, Bool.and_eq_true, allRange_iff count (lo + 1) P]
    refine ⟨fun ⟨h0, hs⟩ i hlo hhi ↦ ?_,
      fun hall ↦ ⟨hall lo le_rfl (by omega),
        fun i hlo hhi ↦ hall i (Nat.le_trans (Nat.le_succ _) hlo) (by omega)⟩⟩
    rcases eq_or_lt_of_le hlo with rfl | hlt
    · exact h0
    · exact hs i hlt (by omega)

private def allRangeBlock (block : ℕ) : ℕ → ℕ → (ℕ → Bool) → Bool
  | 0, _, _ => true
  | chunks + 1, lo, P => allRange block lo P && allRangeBlock block chunks (lo + block) P

private lemma allRangeBlock_iff (block : ℕ) :
    ∀ (chunks lo : ℕ) (P : ℕ → Bool),
      allRangeBlock block chunks lo P = true ↔
        ∀ i, lo ≤ i → i < lo + chunks * block → P i = true
  | 0, lo, P =>
    ⟨fun _ _ h1 h2 ↦ absurd (lt_of_le_of_lt h1 h2) (by omega), fun _ ↦ rfl⟩
  | chunks + 1, lo, P => by
    rw [allRangeBlock, Bool.and_eq_true, allRange_iff,
      allRangeBlock_iff block chunks (lo + block) P, Nat.succ_mul]
    refine ⟨fun ⟨h0, hs⟩ i hlo hhi ↦ ?_, fun hall ↦
      ⟨fun i h1 h2 ↦ hall i h1 (by omega), fun i h1 h2 ↦ hall i (by omega) (by omega)⟩⟩
    rcases Nat.lt_or_ge i (lo + block) with hlt | hge
    · exact h0 i hlo hlt
    · exact hs i hge (by omega)

private inductive WordTree (α : Type)
  | leaf : List α → WordTree α
  | node : ℕ → WordTree α → WordTree α → WordTree α

private def WordTree.toList {α : Type} : WordTree α → List α
  | .leaf xs => xs
  | .node _ l r => l.toList ++ r.toList

private def WordTree.len {α : Type} : WordTree α → ℕ
  | .leaf xs => xs.length
  | .node _ l r => l.len + r.len

private lemma WordTree.len_eq {α : Type} : ∀ t : WordTree α, t.len = t.toList.length
  | .leaf _ => rfl
  | .node _ l r => by simp [WordTree.len, WordTree.toList, WordTree.len_eq l, WordTree.len_eq r]

private def WordTree.wf {α : Type} : WordTree α → Bool
  | .leaf _ => true
  | .node n l r => (l.len == n) && l.wf && r.wf

private def WordTree.get {α : Type} : WordTree α → ℕ → Option α
  | .leaf xs, i => xs[i]?
  | .node n l r, i => if i < n then l.get i else r.get (i - n)

private lemma WordTree.get_eq_getElem? {α : Type} :
    ∀ (t : WordTree α), t.wf = true → ∀ i : ℕ, t.get i = t.toList[i]?
  | .leaf _, _, _ => rfl
  | .node n l r, hwf, i => by
    simp only [WordTree.wf, Bool.and_eq_true, beq_iff_eq, WordTree.len_eq] at hwf
    rcases hwf with ⟨⟨hn, hl⟩, hr⟩
    simp only [WordTree.get, WordTree.toList]
    split_ifs with hi
    · rw [List.getElem?_append_left (hn ▸ hi), WordTree.get_eq_getElem? l hl i]
    · rw [List.getElem?_append_right (by omega), hn, WordTree.get_eq_getElem? r hr (i - n)]

private def checkSquarefreeSlice (t : WordTree (Fin 3)) (lo count lChunks n : ℕ) : Bool :=
  allRange count lo fun i ↦
    let ci := t.get i
    let ci1 := t.get (i + 1)
    allRangeBlock 20 lChunks 1 fun l ↦
      if i + 2 * l ≤ n then
        (ci != t.get (i + l)) ||
          (1 < l && (ci1 != t.get (i + l + 1))) ||
            !(allRange (l - 2) 2 fun j ↦ t.get (i + j) == t.get (i + l + j))
      else true

private lemma not_square_at_of_checkSquarefreeSlice (t : WordTree (Fin 3)) (lo count lChunks n : ℕ)
    (hlc : n - lo < 2 * (lChunks * 20)) (hwf : t.wf = true) (hlen : t.toList.length = n)
    (hchk : checkSquarefreeSlice t lo count lChunks n = true) :
    ∀ i, lo ≤ i → i < lo + count → ∀ l, 0 < l → i + 2 * l ≤ t.toList.length →
      (t.toList.drop i).take l ≠ (t.toList.drop (i + l)).take l := by
  intro i hlo hhi l hl_pos hbound heq
  have hi_chk := (allRange_iff count lo _).mp hchk i hlo hhi
  have hl_chk := (allRangeBlock_iff 20 lChunks 1 _).mp hi_chk l hl_pos (by omega)
  simp only [show i + 2 * l ≤ n from hlen ▸ hbound, ↓reduceIte] at hl_chk
  have hget_eq : ∀ j < l, t.get (i + j) = t.get (i + l + j) := by
    intro j hj
    rw [WordTree.get_eq_getElem? t hwf, WordTree.get_eq_getElem? t hwf]
    have hj1 : ((t.toList.drop i).take l)[j]? = t.toList[i + j]? := by
      rw [List.getElem?_take_of_lt hj, List.getElem?_drop]
    have hj2 : ((t.toList.drop (i + l)).take l)[j]? = t.toList[i + l + j]? := by
      rw [List.getElem?_take_of_lt hj, List.getElem?_drop]
    rw [← hj1, ← hj2, heq]
  rw [Bool.or_eq_true, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    bne_iff_ne, bne_iff_ne, Bool.not_eq_true'] at hl_chk
  rcases hl_chk with (hne0 | ⟨hl1, hne1⟩) | hrest
  · exact hne0 (by simpa using hget_eq 0 hl_pos)
  · exact hne1 (hget_eq 1 hl1)
  · rw [(allRange_iff (l - 2) 2 _).mpr fun j hj2 hjl ↦ beq_iff_eq.mpr (hget_eq j (by omega))]
      at hrest
    simp at hrest

private def checkAvoid3Tree (t : WordTree (Fin 3)) (a b c : Fin 3) : Bool :=
  allRangeBlock 20 36 0 fun i ↦
    !(t.get i == some a && t.get (i + 1) == some b && t.get (i + 2) == some c)

private lemma not_infix3_of_checkAvoid3Tree (t : WordTree (Fin 3)) (a b c : Fin 3)
    (hwf : t.wf = true) (hlen : t.toList.length = 718)
    (hchk : checkAvoid3Tree t a b c = true) : ¬ ([a, b, c] <:+: t.toList) := by
  rintro ⟨s, r, hsr⟩
  have htot : t.toList.length = s.length + 3 + r.length := by
    have := congrArg List.length hsr; simp only [List.length_append] at this; exact this.symm
  have hi_chk := (allRangeBlock_iff 20 36 0 _).mp hchk s.length (Nat.zero_le _) (by omega)
  rw [WordTree.get_eq_getElem? t hwf, WordTree.get_eq_getElem? t hwf,
    WordTree.get_eq_getElem? t hwf] at hi_chk
  have hget : ∀ k < 3, t.toList[s.length + k]? = ([a, b, c] : List (Fin 3))[k]? := by
    intro k hk
    rw [← hsr, List.append_assoc, List.getElem?_append_right (by omega),
      show s.length + k - s.length = k by omega, List.getElem?_append_left hk]
  have h0 := hget 0 (by omega); have h1 := hget 1 (by omega); have h2 := hget 2 (by omega)
  simp only [Nat.add_zero] at h0; rw [h0, h1, h2] at hi_chk; simp at hi_chk

private lemma infix3_of_tree_at (t : WordTree (Fin 3)) (i : ℕ) (a b c : Fin 3)
    (hwf : t.wf = true) (h2 : i + 2 < t.toList.length)
    (hg0 : t.get i = some a) (hg1 : t.get (i + 1) = some b) (hg2 : t.get (i + 2) = some c) :
    [a, b, c] <:+: t.toList := by
  rw [WordTree.get_eq_getElem? t hwf] at hg0 hg1 hg2
  rw [List.getElem?_eq_getElem (by omega), Option.some.injEq] at hg0 hg1 hg2
  have h0 : t.toList[i]'(by omega) = a := hg0
  have h1 : t.toList[i + 1]'(by omega) = b := hg1
  have h2 : t.toList[i + 2]'(by omega) = c := hg2
  refine ⟨t.toList.take i, t.toList.drop (i + 3), ?_⟩
  rw [List.append_assoc]
  conv_rhs =>
    rw [← List.take_append_drop i t.toList, List.drop_eq_getElem_cons (by omega),
      List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons (by omega), h0, h1, h2]
  rfl

private def zolotovTree : WordTree (Fin 3) :=
  .node 480
  (.node 240
   (.node 120
    (.node 60
     (.node 30
      (.node 15 (.leaf [0,1,2,1,0,2,1,2,0,2,1,0,2,0,1]) (.leaf [2,1,0,2,1,2,0,2,1,0,1,2,1,0,2]))
      (.node 15 (.leaf [1,2,0,1,2,1,0,2,0,1,2,0,2,1,2]) (.leaf [0,1,2,1,0,2,1,2,0,2,1,0,2,0,1])))
     (.node 30
      (.node 15 (.leaf [2,1,0,2,1,2,0,1,2,1,0,2,0,1,2]) (.leaf [0,2,1,2,0,1,2,1,0,2,1,2,0,2,1]))
      (.node 15 (.leaf [0,1,2,1,0,2,1,2,0,1,2,1,0,2,0]) (.leaf [1,2,0,2,1,2,0,1,2,1,0,1,2,0,2]))))
    (.node 60
     (.node 30
      (.node 15 (.leaf [1,0,2,0,1,2,1,0,2,1,2,0,2,1,0]) (.leaf [2,0,1,2,1,0,1,2,0,2,1,2,0,1,2]))
      (.node 15 (.leaf [1,0,2,1,2,0,2,1,0,2,0,1,2,1,0]) (.leaf [2,1,2,0,1,2,1,0,2,0,1,2,0,2,1])))
     (.node 30
      (.node 15 (.leaf [2,0,1,2,1,0,2,1,2,0,2,1,0,2,0]) (.leaf [1,2,1,0,2,1,2,0,1,2,1,0,1,2,0]))
      (.node 15 (.leaf [2,1,2,0,1,2,1,0,2,1,2,0,2,1,0]) (.leaf [2,0,1,2,1,0,1,2,0,2,1,2,0,1,2])))))
   (.node 120
    (.node 60
     (.node 30
      (.node 15 (.leaf [1,0,2,0,1,2,0,2,1,2,0,1,2,1,0]) (.leaf [1,2,0,2,1,0,2,0,1,2,1,0,2,1,2]))
      (.node 15 (.leaf [0,2,1,0,2,0,1,2,1,0,1,2,0,2,1]) (.leaf [2,0,1,2,1,0,2,1,2,0,2,1,0,2,0])))
     (.node 30
      (.node 15 (.leaf [1,2,1,0,2,1,2,0,1,2,1,0,2,0,1]) (.leaf [2,0,2,1,2,0,1,2,1,0,2,1,2,0,2]))
      (.node 15 (.leaf [1,0,2,0,1,2,1,0,2,1,2,0,1,2,1]) (.leaf [0,1,2,0,2,1,2,0,1,2,1,0,2,1,2]))))
    (.node 60
     (.node 30
      (.node 15 (.leaf [0,2,1,0,2,0,1,2,0,2,1,2,0,1,2]) (.leaf [1,0,2,1,2,0,2,1,0,1,2,1,0,2,1]))
      (.node 15 (.leaf [2,0,1,2,1,0,2,0,1,2,0,2,1,2,0]) (.leaf [1,2,1,0,2,1,2,0,2,1,0,2,0,1,2])))
     (.node 30
      (.node 15 (.leaf [1,0,2,1,2,0,1,2,1,0,2,0,1,2,0]) (.leaf [2,1,2,0,1,2,1,0,2,1,2,0,2,1,0]))
      (.node 15 (.leaf [1,2,1,0,2,1,2,0,1,2,1,0,2,0,1]) (.leaf [2,0,2,1,2,0,1,2,1,0,1,2,0,2,1]))))))
  (.node 120
   (.node 60
    (.node 30
     (.node 15 (.leaf [0,2,0,1,2,1,0,2,1,2,0,2,1,0,2]) (.leaf [0,1,2,1,0,1,2,0,2,1,2,0,1,2,1]))
     (.node 15 (.leaf [0,2,1,2,0,2,1,0,2,0,1,2,1,0,2]) (.leaf [1,2,0,1,2,1,0,2,0,1,2,0,2,1,2])))
    (.node 30
     (.node 15 (.leaf [0,1,2,1,0,2,1,2,0,2,1,0,2,0,1]) (.leaf [2,1,0,2,1,2,0,1,2,1,0,1,2,0,2]))
     (.node 15 (.leaf [1,2,0,1,2,1,0,2,1,2,0,2,1,0,2]) (.leaf [0,1,2,1,0,1,2,0,2,1,2,0,1,2,1]))))
   (.node 60
    (.node 30
     (.node 15 (.leaf [0,2,0,1,2,0,2,1,2,0,1,2,1,0,1]) (.leaf [2,0,2,1,0,2,0,1,2,1,0,2,1,2,0]))
     (.node 15 (.leaf [2,1,0,2,0,1,2,1,0,1,2,0,2,1,2]) (.leaf [0,1,2,1,0,2,1,2,0,2,1,0,2,0,1])))
    (.node 30
     (.node 15 (.leaf [2,1,0,2,1,2,0,1,2,1,0,2,0,1,2]) (.leaf [0,2,1,2,0,1,2,1,0,2,1,2,0,2,1]))
     (.node 15 (.leaf [0,2,0,1,2,1,0,2,1,2,0,1,2,1,0]) (.leaf [1,2,0,2,1,2,0,1,2,1,0,2,0])))))

/-- The `718`-letter ternary word from Section 10 of `arXiv:1505.00019` under
`a ↦ 0, b ↦ 1, c ↦ 2`. -/
def zolotov718Word : List (Fin 3) :=
  (((((([0,1,2,1,0,2,1,2,0,2,1,0,2,0,1] ++ [2,1,0,2,1,2,0,2,1,0,1,2,1,0,2]) ++
       ([1,2,0,1,2,1,0,2,0,1,2,0,2,1,2] ++ [0,1,2,1,0,2,1,2,0,2,1,0,2,0,1])) ++
      (([2,1,0,2,1,2,0,1,2,1,0,2,0,1,2] ++ [0,2,1,2,0,1,2,1,0,2,1,2,0,2,1]) ++
       ([0,1,2,1,0,2,1,2,0,1,2,1,0,2,0] ++ [1,2,0,2,1,2,0,1,2,1,0,1,2,0,2]))) ++
     ((([1,0,2,0,1,2,1,0,2,1,2,0,2,1,0] ++ [2,0,1,2,1,0,1,2,0,2,1,2,0,1,2]) ++
       ([1,0,2,1,2,0,2,1,0,2,0,1,2,1,0] ++ [2,1,2,0,1,2,1,0,2,0,1,2,0,2,1])) ++
      (([2,0,1,2,1,0,2,1,2,0,2,1,0,2,0] ++ [1,2,1,0,2,1,2,0,1,2,1,0,1,2,0]) ++
       ([2,1,2,0,1,2,1,0,2,1,2,0,2,1,0] ++ [2,0,1,2,1,0,1,2,0,2,1,2,0,1,2])))) ++
    (((([1,0,2,0,1,2,0,2,1,2,0,1,2,1,0] ++ [1,2,0,2,1,0,2,0,1,2,1,0,2,1,2]) ++
       ([0,2,1,0,2,0,1,2,1,0,1,2,0,2,1] ++ [2,0,1,2,1,0,2,1,2,0,2,1,0,2,0])) ++
      (([1,2,1,0,2,1,2,0,1,2,1,0,2,0,1] ++ [2,0,2,1,2,0,1,2,1,0,2,1,2,0,2]) ++
       ([1,0,2,0,1,2,1,0,2,1,2,0,1,2,1] ++ [0,1,2,0,2,1,2,0,1,2,1,0,2,1,2]))) ++
     ((([0,2,1,0,2,0,1,2,0,2,1,2,0,1,2] ++ [1,0,2,1,2,0,2,1,0,1,2,1,0,2,1]) ++
       ([2,0,1,2,1,0,2,0,1,2,0,2,1,2,0] ++ [1,2,1,0,2,1,2,0,2,1,0,2,0,1,2])) ++
      (([1,0,2,1,2,0,1,2,1,0,2,0,1,2,0] ++ [2,1,2,0,1,2,1,0,2,1,2,0,2,1,0]) ++
       ([1,2,1,0,2,1,2,0,1,2,1,0,2,0,1] ++ [2,0,2,1,2,0,1,2,1,0,1,2,0,2,1]))))) ++
   (((([0,2,0,1,2,1,0,2,1,2,0,2,1,0,2] ++ [0,1,2,1,0,1,2,0,2,1,2,0,1,2,1]) ++
      ([0,2,1,2,0,2,1,0,2,0,1,2,1,0,2] ++ [1,2,0,1,2,1,0,2,0,1,2,0,2,1,2])) ++
     (([0,1,2,1,0,2,1,2,0,2,1,0,2,0,1] ++ [2,1,0,2,1,2,0,1,2,1,0,1,2,0,2]) ++
      ([1,2,0,1,2,1,0,2,1,2,0,2,1,0,2] ++ [0,1,2,1,0,1,2,0,2,1,2,0,1,2,1]))) ++
    ((([0,2,0,1,2,0,2,1,2,0,1,2,1,0,1] ++ [2,0,2,1,0,2,0,1,2,1,0,2,1,2,0]) ++
      ([2,1,0,2,0,1,2,1,0,1,2,0,2,1,2] ++ [0,1,2,1,0,2,1,2,0,2,1,0,2,0,1])) ++
     (([2,1,0,2,1,2,0,1,2,1,0,2,0,1,2] ++ [0,2,1,2,0,1,2,1,0,2,1,2,0,2,1]) ++
      ([0,2,0,1,2,1,0,2,1,2,0,1,2,1,0] ++ [1,2,0,2,1,2,0,1,2,1,0,2,0])))))

private lemma zolotovTree_wf : zolotovTree.wf = true := by decide
private lemma zolotovTree_len : zolotovTree.len = 718 := by decide
private lemma zolotov_sf_0 : checkSquarefreeSlice zolotovTree 0 18 18 718 = true := by decide
private lemma zolotov_sf_1 : checkSquarefreeSlice zolotovTree 18 18 18 718 = true := by decide
private lemma zolotov_sf_2 : checkSquarefreeSlice zolotovTree 36 18 18 718 = true := by decide
private lemma zolotov_sf_3 : checkSquarefreeSlice zolotovTree 54 18 17 718 = true := by decide
private lemma zolotov_sf_4 : checkSquarefreeSlice zolotovTree 72 18 17 718 = true := by decide
private lemma zolotov_sf_5 : checkSquarefreeSlice zolotovTree 90 18 16 718 = true := by decide
private lemma zolotov_sf_6 : checkSquarefreeSlice zolotovTree 108 18 16 718 = true := by decide
private lemma zolotov_sf_7 : checkSquarefreeSlice zolotovTree 126 18 15 718 = true := by decide
private lemma zolotov_sf_8 : checkSquarefreeSlice zolotovTree 144 20 15 718 = true := by decide
private lemma zolotov_sf_9 : checkSquarefreeSlice zolotovTree 164 20 14 718 = true := by decide
private lemma zolotov_sf_10 : checkSquarefreeSlice zolotovTree 184 22 14 718 = true := by decide
private lemma zolotov_sf_11 : checkSquarefreeSlice zolotovTree 206 24 13 718 = true := by decide
private lemma zolotov_sf_12 : checkSquarefreeSlice zolotovTree 230 25 13 718 = true := by decide
private lemma zolotov_sf_13 : checkSquarefreeSlice zolotovTree 255 30 12 718 = true := by decide
private lemma zolotov_sf_14 : checkSquarefreeSlice zolotovTree 285 45 11 718 = true := by decide
private lemma zolotov_sf_15 : checkSquarefreeSlice zolotovTree 330 55 10 718 = true := by decide
private lemma zolotov_sf_16 : checkSquarefreeSlice zolotovTree 385 70 9 718 = true := by decide
private lemma zolotov_sf_17 : checkSquarefreeSlice zolotovTree 455 95 7 718 = true := by decide
private lemma zolotov_sf_18 : checkSquarefreeSlice zolotovTree 550 168 5 718 = true := by decide
private lemma zolotovTree_avoid_aba : checkAvoid3Tree zolotovTree 0 1 0 = true := by decide

private lemma zolotovTree_bab_at_23 :
    zolotovTree.get 23 = some 1 ∧ zolotovTree.get 24 = some 0 ∧ zolotovTree.get 25 = some 1 := by
  decide

/-- The `718`-letter word printed in Section 10 of `arXiv:1505.00019` has length `718`, is
squarefree, avoids `[0, 1, 0]` (`aba`), and contains `[1, 0, 1]` (`bab`) as a contiguous
factor. -/
theorem zolotov718Word_contains_bab :
    zolotov718Word.length = 718 ∧
      zolotov718Word.IsSquarefreeWord ∧
      ¬ ([0, 1, 0] <:+: zolotov718Word) ∧
      ([1, 0, 1] <:+: zolotov718Word) := by
  have htree : zolotovTree.toList = zolotov718Word := by
    simp only [zolotovTree, zolotov718Word, WordTree.toList]
  have hlen : zolotovTree.toList.length = 718 := by rw [← WordTree.len_eq]; exact zolotovTree_len
  rw [← htree]
  refine ⟨hlen, ?_,
    not_infix3_of_checkAvoid3Tree zolotovTree 0 1 0 zolotovTree_wf hlen zolotovTree_avoid_aba,
    infix3_of_tree_at zolotovTree 23 1 0 1 zolotovTree_wf (by omega)
      zolotovTree_bab_at_23.1 zolotovTree_bab_at_23.2.1 zolotovTree_bab_at_23.2.2⟩
  rw [← List.isSquareFree_iff_isSquarefreeWord, List.isSquareFree_iff_forall_indices]
  have h : ∀ (lo count lChunks : ℕ),
      checkSquarefreeSlice zolotovTree lo count lChunks 718 = true →
      718 - lo < 2 * (lChunks * 20) →
      ∀ i, lo ≤ i → i < lo + count → ∀ l, 0 < l → i + 2 * l ≤ zolotovTree.toList.length →
        (zolotovTree.toList.drop i).take l ≠ (zolotovTree.toList.drop (i + l)).take l :=
    fun lo count lChunks hchk hlc ↦ not_square_at_of_checkSquarefreeSlice zolotovTree
      lo count lChunks 718 hlc zolotovTree_wf hlen hchk
  intro i hi l _ hl hbound
  obtain h0 | h0 := Nat.lt_or_ge i 18
  · exact h 0 18 18 zolotov_sf_0 (by omega) i (Nat.zero_le _) h0 l hl hbound
  obtain h1 | h1 := Nat.lt_or_ge i 36
  · exact h 18 18 18 zolotov_sf_1 (by omega) i h0 h1 l hl hbound
  obtain h2 | h2 := Nat.lt_or_ge i 54
  · exact h 36 18 18 zolotov_sf_2 (by omega) i h1 h2 l hl hbound
  obtain h3 | h3 := Nat.lt_or_ge i 72
  · exact h 54 18 17 zolotov_sf_3 (by omega) i h2 h3 l hl hbound
  obtain h4 | h4 := Nat.lt_or_ge i 90
  · exact h 72 18 17 zolotov_sf_4 (by omega) i h3 h4 l hl hbound
  obtain h5 | h5 := Nat.lt_or_ge i 108
  · exact h 90 18 16 zolotov_sf_5 (by omega) i h4 h5 l hl hbound
  obtain h6 | h6 := Nat.lt_or_ge i 126
  · exact h 108 18 16 zolotov_sf_6 (by omega) i h5 h6 l hl hbound
  obtain h7 | h7 := Nat.lt_or_ge i 144
  · exact h 126 18 15 zolotov_sf_7 (by omega) i h6 h7 l hl hbound
  obtain h8 | h8 := Nat.lt_or_ge i 164
  · exact h 144 20 15 zolotov_sf_8 (by omega) i h7 h8 l hl hbound
  obtain h9 | h9 := Nat.lt_or_ge i 184
  · exact h 164 20 14 zolotov_sf_9 (by omega) i h8 h9 l hl hbound
  obtain h10 | h10 := Nat.lt_or_ge i 206
  · exact h 184 22 14 zolotov_sf_10 (by omega) i h9 h10 l hl hbound
  obtain h11 | h11 := Nat.lt_or_ge i 230
  · exact h 206 24 13 zolotov_sf_11 (by omega) i h10 h11 l hl hbound
  obtain h12 | h12 := Nat.lt_or_ge i 255
  · exact h 230 25 13 zolotov_sf_12 (by omega) i h11 h12 l hl hbound
  obtain h13 | h13 := Nat.lt_or_ge i 285
  · exact h 255 30 12 zolotov_sf_13 (by omega) i h12 h13 l hl hbound
  obtain h14 | h14 := Nat.lt_or_ge i 330
  · exact h 285 45 11 zolotov_sf_14 (by omega) i h13 h14 l hl hbound
  obtain h15 | h15 := Nat.lt_or_ge i 385
  · exact h 330 55 10 zolotov_sf_15 (by omega) i h14 h15 l hl hbound
  obtain h16 | h16 := Nat.lt_or_ge i 455
  · exact h 385 70 9 zolotov_sf_16 (by omega) i h15 h16 l hl hbound
  obtain h17 | h17 := Nat.lt_or_ge i 550
  · exact h 455 95 7 zolotov_sf_17 (by omega) i h16 h17 l hl hbound
  exact h 550 168 5 zolotov_sf_18 (by omega) i h17 (by omega) l hl hbound

end Counterexamples

end Papers.arxiv_1505_00019
