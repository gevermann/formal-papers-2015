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

public import Papers.arxiv_1505_00019.WeakSquarefreeness
import Mathlib.Tactic.Ring

/-!
# Leech's Morphism and Binary Weak-Squarefreeness Examples

This module formalizes the Section 8 Corollary and Remark of Boris Zolotov,
*"Another Solution to the Thue Problem of Non-Repeating Words"* (`arXiv:1505.00019v1`):

1. **Section 8 Corollary (`corollary_leechMorphism`)**: Leech's `13`-uniform morphism
   (`FreeMonoid.leechMorphism`) is cyclic (`isCyclic_leechMorphism`), overlap-free
   (`isOverlapFree_leechMorphism`), cubefree (`isCubefree_leechMorphism`), squarefree, weakly
   squarefree (`isWeaklySquarefree_leechMorphism`), and a Thue morphism (`isThue_leechMorphism`),
   and its infinite fixed point avoids cubes (`isCubefreeInf_fixedPoint_leechMorphism`), overlaps
   (`isOverlapFreeInf_fixedPoint_leechMorphism`), squares, and weak squares
   (`isWeaklySquarefreeInf_fixedPoint_leechMorphism`).
2. **Section 8 Remark (`const01`, `thueMorseMorphism`)**: over `Fin 2`, the constant `2`-uniform
   morphism `const01` (`0, 1 ↦ 01`) is weakly squarefree (`isWeaklySquarefree_const01`), whereas
   `thueMorseMorphism` (`0 ↦ 01`, `1 ↦ 10`) is not (`not_isWeaklySquarefree_thueMorseMorphism`).

## Main declarations

- `isCyclic_leechMorphism`, `isOverlapFree_leechMorphism`, `isCubefree_leechMorphism`,
  `isWeaklySquarefree_leechMorphism`, `isThue_leechMorphism`,
  `isCubefreeInf_fixedPoint_leechMorphism`, `isOverlapFreeInf_fixedPoint_leechMorphism`,
  `isWeaklySquarefreeInf_fixedPoint_leechMorphism`, `corollary_leechMorphism`.
- `const01`, `const01_def`, `wordBlock_const01`, `isWeaklySquarefree_const01`.
- `thueMorseMorphism`, `thueMorseMorphism_def`, `wordBlock_thueMorseMorphism_zero`,
  `wordBlock_thueMorseMorphism_one`, `not_isWeaklySquarefree_thueMorseMorphism`.

## Source correspondence

- **Section 8, Corollary** — `isCyclic_leechMorphism`, `isOverlapFree_leechMorphism`,
  `isCubefree_leechMorphism`, `isWeaklySquarefree_leechMorphism`, `isThue_leechMorphism`,
  `isCubefreeInf_fixedPoint_leechMorphism`, `isOverlapFreeInf_fixedPoint_leechMorphism`,
  `isWeaklySquarefreeInf_fixedPoint_leechMorphism`, `corollary_leechMorphism`.
- **Section 8, Remark** — `const01`, `isWeaklySquarefree_const01`, `thueMorseMorphism`,
  `not_isWeaklySquarefree_thueMorseMorphism`.
-/

@[expose] public section

namespace Papers.arxiv_1505_00019

section Section8CorollaryAndRemark

/-- **Section 8 Corollary (part 1)**: Leech's `13`-uniform morphism is cyclic on `Fin 3`. -/
theorem isCyclic_leechMorphism : IsCyclic FreeMonoid.leechMorphism := by
  decide

private def leechBlk : Fin 3 → List (Fin 3)
  | 0 => [0, 1, 2, 1, 0, 2, 1, 2, 0, 1, 2, 1, 0]
  | 1 => [1, 2, 0, 2, 1, 0, 2, 0, 1, 2, 0, 2, 1]
  | 2 => [2, 0, 1, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2]

private lemma wordBlock_leechMorphism_eq (a : Fin 3) :
    FreeMonoid.leechMorphism.wordBlock a = leechBlk a := by
  rw [FreeMonoid.wordBlock_leechMorphism]
  fin_cases a <;> decide

private lemma leech_sync_pref_fast :
    ∀ a b c : Fin 3, ∀ off : Fin 13,
      ((leechBlk a ++ leechBlk b).drop off.1).take 7 = (leechBlk c).take 7 →
        off.1 = 0 ∧ a = c := by
  decide

private lemma leech_sync_suf_fast :
    ∀ a b c : Fin 3, ∀ off : Fin 13,
      ((leechBlk a ++ leechBlk b).drop (off.1 + 1)).take 7 =
        (leechBlk c).drop (13 - 7) → off.1 + 1 = 13 - 7 ∧ a = c := by
  decide

private lemma length_leechBlk (a : Fin 3) : (leechBlk a).length = 13 := by
  fin_cases a <;> rfl

private lemma leech_step_dvd_13 {w : List (Fin 3)} {i l : ℕ} (hl : 14 ≤ l)
    (hbound : i + 2 * l ≤ 13 * w.length)
    (heq : ((FreeMonoid.leechMorphism.expandWord w).drop i).take l =
      ((FreeMonoid.leechMorphism.expandWord w).drop (i + l)).take l) :
    13 ∣ l := by
  let φ := FreeMonoid.leechMorphism
  have hslice_two : ∀ (k off len : ℕ) (hk : k < w.length) (hoff : off ≤ 13)
      (hlen : off + len ≤ 26) (hb : 13 * k + off + len ≤ 13 * w.length),
      ((φ.expandWord w).drop (13 * k + off)).take len =
        ((leechBlk w[k] ++
          leechBlk (if h : k + 1 < w.length then w[k + 1] else w[k])).drop off).take len := by
    intro k off len hk hoff hlen hb
    by_cases hs : off + len ≤ 13
    · have h1 := drop_take_expandWord φ w k 1
      rw [mul_one, List.drop_eq_getElem_cons hk, List.take_one, List.head?_cons,
        Option.toList_some, φ.expandWord_singleton, wordBlock_leechMorphism_eq] at h1
      have h1' := congrArg (fun u ↦ (u.drop off).take len) h1
      rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega), List.drop_drop] at h1'
      have hlen_b : (leechBlk w[k]).length = 13 := length_leechBlk w[k]
      rw [h1', List.drop_append_of_le_length (by omega),
        List.take_append_of_le_length (by rw [List.length_drop, hlen_b]; omega)]
    · have hk1 : k + 1 < w.length := by
        by_contra hle
        have : w.length = k + 1 := by omega
        omega
      have htwo := drop_take_expandWord φ w k 2
      rw [List.drop_eq_getElem_cons hk, List.take_succ_cons, List.drop_eq_getElem_cons hk1,
        List.take_one, List.head?_cons, Option.toList_some, φ.expandWord_cons,
        φ.expandWord_singleton, wordBlock_leechMorphism_eq, wordBlock_leechMorphism_eq] at htwo
      have h1' := congrArg (fun u ↦ (u.drop off).take len) htwo
      rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega), List.drop_drop] at h1'
      simpa [hk1] using h1'
  let k := i / 13
  let r := i % 13
  have hr : r < 13 := Nat.mod_lt i (by decide)
  have hk : k < w.length := by omega
  rcases eq_or_ne r 0 with hr0 | hr_pos
  · have hL : ((φ.expandWord w).drop (13 * k)).take 7 = (leechBlk w[k]).take 7 := by
      have h1 := drop_take_expandWord φ w k 1
      rw [mul_one, List.drop_eq_getElem_cons hk, List.take_one, List.head?_cons,
        Option.toList_some, φ.expandWord_singleton, wordBlock_leechMorphism_eq] at h1
      have h1' := congrArg (List.take 7) h1
      rwa [List.take_take, Nat.min_eq_left (by decide)] at h1'
    have hR : ((φ.expandWord w).drop (13 * k)).take 7 =
        ((φ.expandWord w).drop (13 * k + l)).take 7 := by
      have h1 := congrArg (List.take 7) heq
      rwa [List.take_take, List.take_take, Nat.min_eq_left (by omega),
        show i = 13 * k by omega] at h1
    let m := (13 * k + l) / 13
    let off := (13 * k + l) % 13
    have hoff : off < 13 := Nat.mod_lt _ (by decide)
    have hsl := hslice_two m off 7 (by omega) hoff.le (by omega) (by omega)
    rw [show 13 * m + off = 13 * k + l by omega, ← hR, hL] at hsl
    have hoff0 : off = 0 := (leech_sync_pref_fast w[m] _ w[k] ⟨off, hoff⟩ hsl.symm).1
    exact ⟨m - k, by omega⟩
  · by_cases hr6 : r ≤ 6
    · have hwin : ((φ.expandWord w).drop (13 * k + 6)).take 7 =
          ((φ.expandWord w).drop (13 * k + 6 + l)).take 7 := by
        have hd := congrArg (fun u ↦ (u.drop (13 * k + 6 - i)).take 7) heq
        rwa [List.drop_take, List.drop_drop, List.drop_take, List.drop_drop,
          List.take_take, List.take_take, Nat.min_eq_left (by omega),
          show i + (13 * k + 6 - i) = 13 * k + 6 by omega,
          show i + l + (13 * k + 6 - i) = 13 * k + 6 + l by omega] at hd
      have hsuf : ((φ.expandWord w).drop (13 * k + 6)).take 7 =
          (leechBlk w[k]).drop (13 - 7) := by
        have h1 := drop_take_expandWord φ w k 1
        rw [mul_one, List.drop_eq_getElem_cons hk, List.take_one, List.head?_cons,
          Option.toList_some, φ.expandWord_singleton, wordBlock_leechMorphism_eq] at h1
        have h1' := congrArg (List.drop 6) h1
        rwa [List.drop_take, List.drop_drop] at h1'
      let pos := 13 * k + 6 + l
      let m := (pos - 1) / 13
      let off := (pos - 1) % 13
      have hoff : off < 13 := Nat.mod_lt _ (by decide)
      have hsl := hslice_two m (off + 1) 7 (by omega) (by omega) (by omega) (by omega)
      rw [show 13 * m + (off + 1) = pos by omega, ← hwin, hsuf] at hsl
      have hoff_eq : off + 1 = 13 - 7 := (leech_sync_suf_fast w[m] _ w[k] ⟨off, hoff⟩ hsl.symm).1
      exact ⟨m - k, by omega⟩
    · have hk1 : k + 1 < w.length := by omega
      have hwin : ((φ.expandWord w).drop (13 * (k + 1))).take 7 =
          ((φ.expandWord w).drop (13 * (k + 1) + l)).take 7 := by
        have hd := congrArg (fun u ↦ (u.drop (13 * (k + 1) - i)).take 7) heq
        rwa [List.drop_take, List.drop_drop, List.drop_take, List.drop_drop,
          List.take_take, List.take_take, Nat.min_eq_left (by omega),
          show i + (13 * (k + 1) - i) = 13 * (k + 1) by omega,
          show i + l + (13 * (k + 1) - i) = 13 * (k + 1) + l by omega] at hd
      have hpref : ((φ.expandWord w).drop (13 * (k + 1))).take 7 =
          (leechBlk w[k + 1]).take 7 := by
        have h1 := drop_take_expandWord φ w (k + 1) 1
        rw [mul_one, List.drop_eq_getElem_cons hk1, List.take_one, List.head?_cons,
          Option.toList_some, φ.expandWord_singleton, wordBlock_leechMorphism_eq] at h1
        have h1' := congrArg (List.take 7) h1
        rwa [List.take_take, Nat.min_eq_left (by decide)] at h1'
      let pos := 13 * (k + 1) + l
      let m := pos / 13
      let off := pos % 13
      have hoff : off < 13 := Nat.mod_lt _ (by decide)
      have hsl := hslice_two m off 7 (by omega) hoff.le (by omega) (by omega)
      rw [show 13 * m + off = pos by omega, ← hwin, hpref] at hsl
      have hoff0 : off = 0 := (leech_sync_pref_fast w[m] _ w[k + 1] ⟨off, hoff⟩ hsl.symm).1
      exact ⟨m - (k + 1), by omega⟩

private def shiftFin3WordL (a : Fin 3) (w : List (Fin 3)) : List (Fin 3) :=
  match a with | 0 => w | 1 => wordSubOne w | 2 => wordAddOne w

private lemma shiftFin3WordL_head (a : Fin 3) (rest : List (Fin 3)) :
    ∃ rest' : List (Fin 3), shiftFin3WordL a (a :: rest) = 0 :: rest' := by
  fin_cases a <;> first | exact ⟨rest, rfl⟩ | exact ⟨wordSubOne rest, rfl⟩ |
    exact ⟨wordAddOne rest, rfl⟩

private lemma expandWord_shiftFin3WordL {L : ℕ} {φ : TauCeti.UniformMorphism L (Fin 3)}
    (hcyc : IsCyclic φ) (a : Fin 3) (w : List (Fin 3)) :
    φ.expandWord (shiftFin3WordL a w) = shiftFin3WordL a (φ.expandWord w) := by
  fin_cases a <;>
    first | rfl | exact hcyc.expandWord_wordSubOne w | exact hcyc.expandWord_wordAddOne w

private lemma isOverlapFreeWord_shiftFin3WordL_iff (a : Fin 3) (w : List (Fin 3)) :
    (shiftFin3WordL a w).IsOverlapFreeWord ↔ w.IsOverlapFreeWord := by
  fin_cases a <;> first | rfl | exact isOverlapFreeWord_wordSubOne_iff |
    exact isOverlapFreeWord_wordAddOne_iff

private lemma isCubefreeWord_shiftFin3WordL_iff (a : Fin 3) (w : List (Fin 3)) :
    (shiftFin3WordL a w).IsCubefreeWord ↔ w.IsCubefreeWord := by
  fin_cases a <;> first | rfl |
    exact List.isCubefreeWord_map_iff cycSub1_injective |
    exact List.isCubefreeWord_map_iff cycAdd1_injective

private lemma leech_of_1 : List.isOverlapFreeFast (leechBlk 0) = true := by decide
private lemma leech_of_2 :
    ∀ b : Fin 3, List.isOverlapFreeFast (leechBlk 0 ++ leechBlk b) = true := by decide
private lemma leech_of_3 :
    ∀ b c : Fin 3, List.isOverlapFreeFast [0, b, c] = true →
      List.isOverlapFreeFast (leechBlk 0 ++ leechBlk b ++ leechBlk c) = true := by
  decide

private lemma leech_of3 (u : List (Fin 3)) (hlen : u.length ≤ 3) (hu : u.IsOverlapFreeWord) :
    (FreeMonoid.leechMorphism.expandWord u).IsOverlapFreeWord := by
  rcases u with _ | ⟨a, rest⟩
  · simp
  · obtain ⟨rest', hsh⟩ := shiftFin3WordL_head a rest
    have hu' : (0 :: rest').IsOverlapFreeWord :=
      hsh ▸ (isOverlapFreeWord_shiftFin3WordL_iff a (a :: rest)).mpr hu
    have hlen' : rest'.length ≤ 2 := by
      have := congrArg List.length hsh
      fin_cases a <;> simp [shiftFin3WordL] at this hlen ⊢ <;> omega
    suffices h0 :
        (FreeMonoid.leechMorphism.expandWord (0 :: rest')).IsOverlapFreeWord by
      rw [← hsh, expandWord_shiftFin3WordL isCyclic_leechMorphism,
        isOverlapFreeWord_shiftFin3WordL_iff] at h0
      exact h0
    have hfast : List.isOverlapFreeFast (0 :: rest') = true :=
      (List.isOverlapFreeFast_eq_true_iff _).mpr hu'
    rcases rest' with _ | ⟨b, _ | ⟨c, tail⟩⟩
    · rw [TauCeti.UniformMorphism.expandWord_singleton, wordBlock_leechMorphism_eq]
      exact (List.isOverlapFreeFast_eq_true_iff _).mp leech_of_1
    · rw [TauCeti.UniformMorphism.expandWord_cons, TauCeti.UniformMorphism.expandWord_singleton,
        wordBlock_leechMorphism_eq, wordBlock_leechMorphism_eq]
      exact (List.isOverlapFreeFast_eq_true_iff _).mp (leech_of_2 b)
    · rcases tail with _ | ⟨_, _⟩
      · rw [TauCeti.UniformMorphism.expandWord_cons, TauCeti.UniformMorphism.expandWord_cons,
          TauCeti.UniformMorphism.expandWord_singleton, wordBlock_leechMorphism_eq,
          wordBlock_leechMorphism_eq, wordBlock_leechMorphism_eq, ← List.append_assoc]
        exact (List.isOverlapFreeFast_eq_true_iff _).mp (leech_of_3 b c hfast)
      · exfalso; simp at hlen'

private lemma leech_cf_1 : List.isCubefreeFast (leechBlk 0) = true := by decide
private lemma leech_cf_2 :
    ∀ b : Fin 3, List.isCubefreeFast (leechBlk 0 ++ leechBlk b) = true := by decide
private lemma leech_cf_3 :
    ∀ b c : Fin 3, List.isCubefreeFast [0, b, c] = true →
      List.isCubefreeFast (leechBlk 0 ++ leechBlk b ++ leechBlk c) = true := by
  decide
private lemma leech_cf_4 :
    ∀ b c d : Fin 3, List.isCubefreeFast [0, b, c, d] = true →
      List.isCubefreeFast (leechBlk 0 ++ leechBlk b ++ leechBlk c ++ leechBlk d) = true := by
  decide

private lemma leech_cf4 (u : List (Fin 3)) (hlen : u.length ≤ 4) (hu : u.IsCubefreeWord) :
    (FreeMonoid.leechMorphism.expandWord u).IsCubefreeWord := by
  rcases u with _ | ⟨a, rest⟩
  · simp
  · obtain ⟨rest', hsh⟩ := shiftFin3WordL_head a rest
    have hu' : (0 :: rest').IsCubefreeWord :=
      hsh ▸ (isCubefreeWord_shiftFin3WordL_iff a (a :: rest)).mpr hu
    have hlen' : rest'.length ≤ 3 := by
      have := congrArg List.length hsh
      fin_cases a <;> simp [shiftFin3WordL] at this hlen ⊢ <;> omega
    suffices h0 : (FreeMonoid.leechMorphism.expandWord (0 :: rest')).IsCubefreeWord by
      rw [← hsh, expandWord_shiftFin3WordL isCyclic_leechMorphism,
        isCubefreeWord_shiftFin3WordL_iff] at h0
      exact h0
    have hfast : List.isCubefreeFast (0 :: rest') = true :=
      (List.isCubefreeFast_eq_true_iff _).mpr hu'
    rcases rest' with _ | ⟨b, _ | ⟨c, _ | ⟨d, tail⟩⟩⟩
    · rw [TauCeti.UniformMorphism.expandWord_singleton, wordBlock_leechMorphism_eq]
      exact (List.isCubefreeFast_eq_true_iff _).mp leech_cf_1
    · rw [TauCeti.UniformMorphism.expandWord_cons, TauCeti.UniformMorphism.expandWord_singleton,
        wordBlock_leechMorphism_eq, wordBlock_leechMorphism_eq]
      exact (List.isCubefreeFast_eq_true_iff _).mp (leech_cf_2 b)
    · rw [TauCeti.UniformMorphism.expandWord_cons, TauCeti.UniformMorphism.expandWord_cons,
        TauCeti.UniformMorphism.expandWord_singleton, wordBlock_leechMorphism_eq,
        wordBlock_leechMorphism_eq, wordBlock_leechMorphism_eq, ← List.append_assoc]
      exact (List.isCubefreeFast_eq_true_iff _).mp (leech_cf_3 b c hfast)
    · rcases tail with _ | ⟨_, _⟩
      · rw [TauCeti.UniformMorphism.expandWord_cons, TauCeti.UniformMorphism.expandWord_cons,
          TauCeti.UniformMorphism.expandWord_cons, TauCeti.UniformMorphism.expandWord_singleton,
          wordBlock_leechMorphism_eq, wordBlock_leechMorphism_eq, wordBlock_leechMorphism_eq,
          wordBlock_leechMorphism_eq, ← List.append_assoc, ← List.append_assoc]
        exact (List.isCubefreeFast_eq_true_iff _).mp (leech_cf_4 b c d hfast)
      · simp at hlen'; omega

private lemma leech_block_eq {w : List (Fin 3)} {m₁ m₂ q₁ q₂ r : ℕ}
    (hm1 : m₁ < (FreeMonoid.leechMorphism.expandWord w).length)
    (hm2 : m₂ < (FreeMonoid.leechMorphism.expandWord w).length)
    (hr : r < 13) (h1 : m₁ = 13 * q₁ + r) (h2 : m₂ = 13 * q₂ + r)
    (heq : (FreeMonoid.leechMorphism.expandWord w)[m₁] =
      (FreeMonoid.leechMorphism.expandWord w)[m₂]) :
    w[q₁]'(by rw [FreeMonoid.leechMorphism.length_expandWord] at hm1; omega) =
      w[q₂]'(by rw [FreeMonoid.leechMorphism.length_expandWord] at hm2; omega) := by
  let φ := FreeMonoid.leechMorphism
  rw [getElem_expandWord_block φ w hm1 hr h1, getElem_expandWord_block φ w hm2 hr h2] at heq
  exact add_left_cancel heq

/-- **Section 8 Corollary (part 2)**: Leech's morphism is overlap-free on `Fin 3`. -/
theorem isOverlapFree_leechMorphism : FreeMonoid.leechMorphism.IsOverlapFree := by
  let φ := FreeMonoid.leechMorphism
  intro w hw
  by_contra hnot
  obtain ⟨i, l, hl, hbound, heq⟩ := not_isOverlapFreeWord_iff_exists_period.mp hnot
  have hlen_w : (φ.expandWord w).length = 13 * w.length := φ.length_expandWord w
  by_cases hl13 : l ≤ 13
  · exact false_of_overlap_small_period (by decide) φ leech_of3 hw hl hbound heq (by omega)
  · have hbound_len : i + 2 * l < 13 * w.length := by rw [← hlen_w]; exact hbound
    have htake_eq : ((φ.expandWord w).drop i).take l =
        ((φ.expandWord w).drop (i + l)).take l := by
      have hl_le1 : l ≤ ((φ.expandWord w).drop i).length := by rw [List.length_drop, hlen_w]; omega
      have hl_le2 : l ≤ ((φ.expandWord w).drop (i + l)).length := by
        rw [List.length_drop, hlen_w]; omega
      refine List.ext_getElem (by rw [List.length_take_of_le hl_le1, List.length_take_of_le hl_le2])
        fun r hr _ ↦ ?_
      rw [List.length_take_of_le hl_le1] at hr
      rw [List.getElem_take, List.getElem_drop, List.getElem_take, List.getElem_drop]
      exact heq r hr.le
    obtain ⟨d, rfl⟩ := leech_step_dvd_13 (by omega) (by omega) htake_eq
    have hd2 : 2 ≤ d := by omega
    let k := i / 13
    have hkd_lt : k + 2 * d < w.length := by
      have : 13 * (k + 2 * d) < 13 * w.length := by
        rw [Nat.mul_add, show 13 * (2 * d) = 2 * (13 * d) by ring]
        omega
      exact (Nat.mul_lt_mul_left (by decide)).mp this
    refine absurd hw
      (not_isOverlapFreeWord_iff_exists_period.mpr ⟨k, d, by omega, hkd_lt, fun j hj ↦ ?_⟩)
    rcases eq_or_ne j 0 with rfl | hj_pos
    · exact leech_block_eq (by rw [hlen_w]; omega) (by rw [hlen_w]; omega) (by decide : 12 < 13)
        (by omega : i + (13 * k + 12 - i) = 13 * k + 12)
        (by omega : i + 13 * d + (13 * k + 12 - i) = 13 * (k + d) + 12)
        (heq (13 * k + 12 - i) (by omega))
    · have hkjd_lt : k + d + j < w.length := by omega
      exact leech_block_eq (by rw [hlen_w]; omega) (by rw [hlen_w]; omega) (by decide : 0 < 13)
        (by omega : i + (13 * (k + j) - i) = 13 * (k + j) + 0)
        (by omega : i + 13 * d + (13 * (k + j) - i) = 13 * (k + d + j) + 0)
        (heq (13 * (k + j) - i) (by omega))

/-- **Section 8 Corollary (part 3)**: Leech's morphism is cubefree on `Fin 3`. -/
theorem isCubefree_leechMorphism : FreeMonoid.leechMorphism.IsCubefree := by
  let φ := FreeMonoid.leechMorphism
  intro w hw
  by_contra hcb
  rw [List.isCubefreeWord_iff] at hcb
  push Not at hcb
  obtain ⟨u, ⟨pre, post, hpp⟩, x, hx_ne, rfl⟩ := hcb
  have hlen_w : (φ.expandWord w).length = 13 * w.length := φ.length_expandWord w
  have hx_pos : 0 < x.length := List.length_pos_of_ne_nil hx_ne
  by_cases hx13 : x.length ≤ 13
  · let k := pre.length / 13
    let m := min 4 (w.length - k)
    let u_w := (w.drop k).take m
    have hu_cf : u_w.IsCubefreeWord :=
      hw.of_infix ((List.take_prefix m _).isInfix.trans (List.drop_suffix k w).isInfix)
    have himg_cf : (φ.expandWord u_w).IsCubefreeWord := leech_cf4 u_w (by simp [u_w, m]) hu_cf
    have hu_len : u_w.length = m := by
      rw [List.length_take, List.length_drop, Nat.min_eq_left (Nat.min_le_right 4 (w.length - k))]
    have hbound : pre.length + 3 * x.length ≤ 13 * w.length := by
      have := congrArg List.length hpp
      simp only [List.length_append] at this
      rw [hlen_w] at this
      omega
    have hk_le : k ≤ w.length :=
      Nat.le_of_mul_le_mul_left (by omega : 13 * k ≤ 13 * w.length) (by decide)
    have hr_bound : pre.length % 13 + 3 * x.length ≤ 13 * m := by
      have h1 : pre.length % 13 + 3 * x.length ≤ 52 := by omega
      have h2 : pre.length % 13 + 3 * x.length ≤ 13 * (w.length - k) := by
        rw [Nat.mul_sub_left_distrib]; omega
      rcases le_total 4 (w.length - k) with h4 | h4
      · rw [show m = 4 from Nat.min_eq_left h4]; omega
      · rw [show m = w.length - k from Nat.min_eq_right h4]; exact h2
    have hslice := drop_take_expandWord φ w k m
    have hxxx : x ++ x ++ x = ((φ.expandWord u_w).drop (pre.length % 13)).take (3 * x.length) := by
      rw [← hslice, List.drop_take, List.take_take,
        Nat.min_eq_left (by omega : 3 * x.length ≤ 13 * m - pre.length % 13), List.drop_drop,
        show 13 * k + pre.length % 13 = pre.length by omega, ← hpp,
        List.append_assoc pre (x ++ x ++ x) post, List.drop_left' rfl,
        show 3 * x.length = (x ++ x ++ x).length by simp only [List.length_append]; omega,
        List.take_left' rfl]
    exact himg_cf (x ++ x ++ x)
      (hxxx ▸ (List.take_prefix _ _).isInfix.trans (List.drop_suffix _ _).isInfix)
      ⟨x, hx_ne, rfl⟩
  · have hbound : pre.length + 3 * x.length ≤ 13 * w.length := by
      have := congrArg List.length hpp
      simp only [List.length_append] at this
      rw [hlen_w] at this
      omega
    have htake12 : ((φ.expandWord w).drop pre.length).take x.length =
        ((φ.expandWord w).drop (pre.length + x.length)).take x.length := by
      have h1 : (φ.expandWord w).drop pre.length = x ++ (x ++ x ++ post) := by
        rw [← hpp, List.append_assoc, List.drop_left' rfl]
        simp only [List.append_assoc]
      have h2 : (φ.expandWord w).drop (pre.length + x.length) = x ++ (x ++ post) := by
        rw [← List.drop_drop, h1, List.drop_left' rfl, List.append_assoc]
      rw [h1, h2, List.take_left' rfl, List.take_left' rfl]
    obtain ⟨d, hd⟩ := leech_step_dvd_13 (by omega) (by omega) htake12
    have hd2 : 2 ≤ d := by omega
    have heq_triple : ∀ (t : ℕ) (ht : t < 13 * d),
        (φ.expandWord w)[pre.length + t]'(by rw [hlen_w]; omega) =
          (φ.expandWord w)[pre.length + 13 * d + t]'(by rw [hlen_w]; omega) ∧
        (φ.expandWord w)[pre.length + t]'(by rw [hlen_w]; omega) =
          (φ.expandWord w)[pre.length + 2 * (13 * d) + t]'(by rw [hlen_w]; omega) := by
      intro t ht
      have htx : t < x.length := by omega
      have hpp' := hpp.symm
      have g1 := getElem_of_eq_append hpp' t (by simp only [List.length_append]; omega)
      have g2 := getElem_of_eq_append hpp' (13 * d + t) (by simp only [List.length_append]; omega)
      have g3 := getElem_of_eq_append hpp' (2 * (13 * d) + t)
        (by simp only [List.length_append]; omega)
      have hrhs1 : (x ++ x ++ x)[t]'(by simp only [List.length_append]; omega) = x[t]'htx := by
        rw [List.getElem_append_left (by simp only [List.length_append]; omega),
          List.getElem_append_left htx]
      have hrhs2 : (x ++ x ++ x)[13 * d + t]'(by simp only [List.length_append]; omega) =
          x[t]'htx := by
        rw [List.getElem_append_left (by simp only [List.length_append]; omega),
          List.getElem_append_right (by omega)]
        congr 1; omega
      have hrhs3 : (x ++ x ++ x)[2 * (13 * d) + t]'(by simp only [List.length_append]; omega) =
          x[t]'htx := by
        rw [List.getElem_append_right (by simp only [List.length_append]; omega)]
        congr 1
        simp only [List.length_append]
        omega
      have ha2 : (φ.expandWord w)[pre.length + 13 * d + t]'(by rw [hlen_w]; omega) =
          x[t]'htx := by
        calc
          (φ.expandWord w)[pre.length + 13 * d + t]'(by rw [hlen_w]; omega) =
              (φ.expandWord w)[pre.length + (13 * d + t)]'(by rw [hlen_w]; omega) := by
            congr 1; omega
          _ = (x ++ x ++ x)[13 * d + t]'(by simp only [List.length_append]; omega) := g2
          _ = x[t]'htx := hrhs2
      have ha3 : (φ.expandWord w)[pre.length + 2 * (13 * d) + t]'(by rw [hlen_w]; omega) =
          x[t]'htx := by
        calc
          (φ.expandWord w)[pre.length + 2 * (13 * d) + t]'(by rw [hlen_w]; omega) =
              (φ.expandWord w)[pre.length + (2 * (13 * d) + t)]'(by rw [hlen_w]; omega) := by
            congr 1; omega
          _ = (x ++ x ++ x)[2 * (13 * d) + t]'(by simp only [List.length_append]; omega) := g3
          _ = x[t]'htx := hrhs3
      exact ⟨(g1.trans hrhs1).trans ha2.symm, (g1.trans hrhs1).trans ha3.symm⟩
    let k := pre.length / 13
    have hbound_w : k + 3 * d ≤ w.length := by
      have : 13 * (k + 3 * d) ≤ 13 * w.length := by
        rw [Nat.mul_add, show 13 * (3 * d) = 3 * (13 * d) by ring]
        omega
      exact Nat.le_of_mul_le_mul_left this (by decide)
    have hblk : ∀ (j : ℕ) (hj : j < d),
        w[k + j]'(by omega) = w[k + d + j]'(by omega) ∧
          w[k + j]'(by omega) = w[k + 2 * d + j]'(by omega) := by
      intro j hj
      rcases eq_or_ne j 0 with rfl | hj_pos
      · have ht_lt : 13 * k + 12 - pre.length < 13 * d := by omega
        obtain ⟨e1, e2⟩ := heq_triple (13 * k + 12 - pre.length) ht_lt
        exact ⟨leech_block_eq (by rw [hlen_w]; omega) (by rw [hlen_w]; omega) (by decide : 12 < 13)
            (by omega : pre.length + (13 * k + 12 - pre.length) = 13 * k + 12)
            (by omega : pre.length + 13 * d + (13 * k + 12 - pre.length) = 13 * (k + d) + 12) e1,
          leech_block_eq (by rw [hlen_w]; omega) (by rw [hlen_w]; omega) (by decide : 12 < 13)
            (by omega : pre.length + (13 * k + 12 - pre.length) = 13 * k + 12)
            (by omega : pre.length + 2 * (13 * d) + (13 * k + 12 - pre.length) =
              13 * (k + 2 * d) + 12) e2⟩
      · have ht_lt : 13 * (k + j) - pre.length < 13 * d := by
          have : 13 * j < 13 * d := (Nat.mul_lt_mul_left (by decide)).mpr hj
          omega
        obtain ⟨e1, e2⟩ := heq_triple (13 * (k + j) - pre.length) ht_lt
        exact ⟨leech_block_eq (by rw [hlen_w]; omega) (by rw [hlen_w]; omega) (by decide : 0 < 13)
            (by omega : pre.length + (13 * (k + j) - pre.length) = 13 * (k + j) + 0)
            (by omega : pre.length + 13 * d + (13 * (k + j) - pre.length) =
              13 * (k + d + j) + 0) e1,
          leech_block_eq (by rw [hlen_w]; omega) (by rw [hlen_w]; omega) (by decide : 0 < 13)
            (by omega : pre.length + (13 * (k + j) - pre.length) = 13 * (k + j) + 0)
            (by omega : pre.length + 2 * (13 * d) + (13 * (k + j) - pre.length) =
              13 * (k + 2 * d + j) + 0) e2⟩
    let uw := (w.drop k).take d
    have huw_len : uw.length = d := List.length_take_of_le (by rw [List.length_drop]; omega)
    have h12 : (w.drop k).take d = (w.drop (k + d)).take d := by
      refine List.ext_getElem (by simp; omega) fun j hj _ ↦ ?_
      rw [List.length_take, List.length_drop] at hj
      rw [List.getElem_take, List.getElem_drop, List.getElem_take, List.getElem_drop]
      exact (hblk j (by omega)).1
    have h13 : (w.drop k).take d = (w.drop (k + 2 * d)).take d := by
      refine List.ext_getElem (by simp; omega) fun j hj _ ↦ ?_
      rw [List.length_take, List.length_drop] at hj
      rw [List.getElem_take, List.getElem_drop, List.getElem_take, List.getElem_drop]
      exact (hblk j (by omega)).2
    have hcube : uw ++ uw ++ uw <:+: w := by
      refine ⟨w.take k, w.drop (k + 3 * d), ?_⟩
      have hs1 : w = w.take k ++ w.drop k := (List.take_append_drop k w).symm
      have hs2 : w.drop k = (w.drop k).take d ++ w.drop (k + d) := by
        have ht := (List.take_append_drop d (w.drop k)).symm
        rwa [List.drop_drop] at ht
      have hs3 : w.drop (k + d) =
          (w.drop (k + d)).take d ++ w.drop (k + 2 * d) := by
        have ht := (List.take_append_drop d (w.drop (k + d))).symm
        rwa [List.drop_drop, show k + d + d = k + 2 * d by omega] at ht
      have hs4 : w.drop (k + 2 * d) =
          (w.drop (k + 2 * d)).take d ++ w.drop (k + 3 * d) := by
        have ht := (List.take_append_drop d (w.drop (k + 2 * d))).symm
        rwa [List.drop_drop, show k + 2 * d + d = k + 3 * d by omega] at ht
      rw [← h12] at hs3
      rw [← h13] at hs4
      conv_rhs => rw [hs1, hs2, hs3, hs4]
      simp only [uw, List.append_assoc]
    exact hw (uw ++ uw ++ uw) hcube ⟨uw, List.ne_nil_of_length_pos (by omega), rfl⟩

/-- **Section 8 Corollary (part 4)**: Leech's morphism is weakly squarefree on `Fin 3`. -/
theorem isWeaklySquarefree_leechMorphism :
    FreeMonoid.leechMorphism.IsWeaklySquarefree :=
  theorem8_cyclic_squarefree_isWeaklySquarefree FreeMonoid.leechMorphism
    isCyclic_leechMorphism FreeMonoid.isSquarefree_leechMorphism

/-- **Section 8 Corollary (part 5)**: Leech's morphism is a Thue morphism on `Fin 3`. -/
theorem isThue_leechMorphism : FreeMonoid.leechMorphism.IsThue :=
  ⟨by decide, isCubefree_leechMorphism, isOverlapFree_leechMorphism,
    ⟨0, FreeMonoid.isProlongable_leechMorphism⟩⟩

private lemma isInf_fixedPoint_of_preserves {L : ℕ} [NeZero L] {α : Type*}
    (hL : 2 ≤ L) (φ : TauCeti.UniformMorphism L α) {a₀ : α} (hprol : φ.IsProlongable a₀)
    (P : List α → Prop) (hpref : ∀ {u v : List α}, u <+: v → P v → P u)
    (h0 : P [a₀]) (hstep : ∀ u : List α, P u → P (φ.expandWord u)) :
    ∀ n : ℕ, P (List.infPrefix (φ.fixedPoint a₀) n) := by
  have hiter : ∀ m : ℕ, P (φ.iterWord a₀ m) := fun m ↦ by
    induction m with
    | zero => simpa using h0
    | succ m ih => rw [φ.iterWord_succ]; exact hstep _ ih
  intro n
  have hle : n ≤ L ^ n := (Nat.lt_pow_self (by omega : 1 < L)).le
  have hp : List.infPrefix (φ.fixedPoint a₀) (L ^ n) = φ.iterWord a₀ n := by
    rw [hprol.iterWord_eq_map_range hL n]
    exact List.ext_getElem (by simp) fun i hi _ ↦ by simp
  exact hpref (hp ▸ List.infPrefix_prefix_of_le hle) (hiter n)

/-- The infinite fixed point `leechMorphism.fixedPoint 0` is cubefree. -/
theorem isCubefreeInf_fixedPoint_leechMorphism :
    List.IsCubefreeInf (FreeMonoid.leechMorphism.fixedPoint 0) :=
  List.isCubefreeInf_iff_forall_infPrefix.mpr <|
    isInf_fixedPoint_of_preserves (by decide) FreeMonoid.leechMorphism
      FreeMonoid.isProlongable_leechMorphism List.IsCubefreeWord
      (fun h hv ↦ hv.of_prefix h) (List.isCubefreeWord_singleton 0) isCubefree_leechMorphism

/-- The infinite fixed point `leechMorphism.fixedPoint 0` is overlap-free. -/
theorem isOverlapFreeInf_fixedPoint_leechMorphism :
    List.IsOverlapFreeInf (FreeMonoid.leechMorphism.fixedPoint 0) :=
  List.isOverlapFreeInf_iff_forall_infPrefix.mpr <|
    isInf_fixedPoint_of_preserves (by decide) FreeMonoid.leechMorphism
      FreeMonoid.isProlongable_leechMorphism List.IsOverlapFreeWord
      (fun h hv ↦ hv.of_prefix h) (List.isOverlapFreeWord_singleton 0) isOverlapFree_leechMorphism

/-- The infinite fixed point `leechMorphism.fixedPoint 0` is weakly squarefree. -/
theorem isWeaklySquarefreeInf_fixedPoint_leechMorphism :
    List.IsWeaklySquarefreeInf (FreeMonoid.leechMorphism.fixedPoint 0) :=
  List.isWeaklySquarefreeInf_iff_forall_infPrefix.mpr <|
    isInf_fixedPoint_of_preserves (by decide) FreeMonoid.leechMorphism
      FreeMonoid.isProlongable_leechMorphism List.IsWeaklySquarefreeWord
      (fun h hv ↦ hv.of_prefix h) (List.isWeaklySquarefreeWord_singleton 0)
      isWeaklySquarefree_leechMorphism

/-- **Section 8 Corollary**: Leech's `13`-uniform morphism is cubefree, overlap-free, squarefree,
weakly squarefree, cyclic, and a Thue morphism, and its infinite fixed point avoids cubes,
overlaps, squares, and weak squares. -/
theorem corollary_leechMorphism :
    FreeMonoid.leechMorphism.IsCubefree ∧
      FreeMonoid.leechMorphism.IsOverlapFree ∧
      FreeMonoid.leechMorphism.IsSquarefree ∧
      FreeMonoid.leechMorphism.IsWeaklySquarefree ∧
      IsCyclic FreeMonoid.leechMorphism ∧
      FreeMonoid.leechMorphism.IsThue :=
  ⟨isCubefree_leechMorphism, isOverlapFree_leechMorphism,
    FreeMonoid.isSquarefree_leechMorphism, isWeaklySquarefree_leechMorphism,
    isCyclic_leechMorphism, isThue_leechMorphism⟩

/-- The constant binary `2`-uniform morphism `0 ↦ 01, 1 ↦ 01` over `Fin 2`. -/
def const01 : TauCeti.UniformMorphism 2 (Fin 2) where
  block _ d := if d.1 = 0 then 0 else 1

lemma const01_def : const01 = ⟨fun _ d ↦ if d.1 = 0 then 0 else 1⟩ := rfl

/-- Explicit single-letter block formula for `const01`. -/
@[simp, grind =]
lemma wordBlock_const01 (a : Fin 2) : const01.wordBlock a = [0, 1] := by
  refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
  rw [const01.getElem_wordBlock]
  rcases i with _ | _ | i <;> first | rfl | (exfalso; simp at hi)

private lemma getElem_const01 (w : List (Fin 2)) (m : ℕ)
    (hm : m < (const01.expandWord w).length) :
    (const01.expandWord w)[m] = ⟨m % 2, Nat.mod_lt m (by decide)⟩ := by
  rw [const01.getElem_expandWord w m hm]
  rcases Nat.mod_two_eq_zero_or_one m with hm0 | hm1
  · simp [const01, hm0]
  · simp [const01, hm1]

/-- **Section 8 Remark (part 1)**: The constant morphism `const01 : 0 ↦ 01, 1 ↦ 01` over `Fin 2`
is weakly squarefree. -/
theorem isWeaklySquarefree_const01 : const01.IsWeaklySquarefree := by
  rintro w _ u ⟨pre, post, hpp⟩ ⟨a, x, rfl⟩
  have hlen : (const01.expandWord w).length = 2 * w.length := const01.length_expandWord w
  have hbound : pre.length + 2 * x.length + 1 < (const01.expandWord w).length := by
    have := congrArg List.length hpp
    simp only [List.length_append, List.length_singleton] at this
    omega
  have hpp' := hpp.symm
  have h1 : (const01.expandWord w)[pre.length]'(by omega) = a := by
    have h := getElem_of_eq_append hpp' 0 (by simp)
    simpa only [add_zero, List.cons_append, List.nil_append, List.getElem_cons_zero] using h
  have h2 : (const01.expandWord w)[pre.length + 2 * x.length + 1]'(by omega) = a := by
    have h := getElem_of_eq_append hpp' (2 * x.length + 1)
      (by simp only [List.length_append, List.length_singleton]; omega)
    have hrhs : ([a] ++ x ++ x ++ [a])[2 * x.length + 1]'(by
        simp only [List.length_append, List.length_singleton]; omega) = a := by
      have hlen1 : ([a] ++ x ++ x).length = 2 * x.length + 1 := by
        simp only [List.length_append, List.length_singleton]; omega
      rw [List.getElem_append_right (by rw [hlen1])]
      simp
    have hidx : (const01.expandWord w)[pre.length + 2 * x.length + 1]'(by omega) =
        (const01.expandWord w)[pre.length + (2 * x.length + 1)]'(by omega) := by
      congr 1
    exact hidx.trans (h.trans hrhs)
  rw [getElem_const01 w pre.length (by omega)] at h1
  rw [getElem_const01 w (pre.length + 2 * x.length + 1) (by omega)] at h2
  have hmod := congrArg Fin.val (h1.trans h2.symm)
  dsimp only at hmod
  omega

/-- The binary `2`-uniform Thue–Morse morphism `0 ↦ 01, 1 ↦ 10` over `Fin 2`. -/
def thueMorseMorphism : TauCeti.UniformMorphism 2 (Fin 2) where
  block a d := if d.1 = 0 then a else a + 1

lemma thueMorseMorphism_def :
    thueMorseMorphism = ⟨fun a d ↦ if d.1 = 0 then a else a + 1⟩ := rfl

/-- Single-letter block formula for `thueMorseMorphism` at `0`. -/
@[simp, grind =]
lemma wordBlock_thueMorseMorphism_zero : thueMorseMorphism.wordBlock 0 = [0, 1] := by
  refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
  rw [thueMorseMorphism.getElem_wordBlock]
  rcases i with _ | _ | i <;> first | rfl | (exfalso; simp at hi)

/-- Single-letter block formula for `thueMorseMorphism` at `1`. -/
@[simp, grind =]
lemma wordBlock_thueMorseMorphism_one : thueMorseMorphism.wordBlock 1 = [1, 0] := by
  refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
  rw [thueMorseMorphism.getElem_wordBlock]
  rcases i with _ | _ | i <;> first | rfl | (exfalso; simp at hi)

/-- **Section 8 Remark (part 2)**: The Thue–Morse morphism `thueMorseMorphism : 0 ↦ 01, 1 ↦ 10`
over `Fin 2` is not weakly squarefree, since `thueMorseMorphism.expandWord [1, 0] = [1, 0, 0, 1]`
is a weak square. -/
theorem not_isWeaklySquarefree_thueMorseMorphism : ¬ thueMorseMorphism.IsWeaklySquarefree := by
  intro hws
  have hw : ([1, 0] : List (Fin 2)).IsWeaklySquarefreeWord := by decide
  have hexp : thueMorseMorphism.expandWord [1, 0] = [1, 0, 0, 1] := by
    rw [thueMorseMorphism.expandWord_cons, thueMorseMorphism.expandWord_singleton,
      wordBlock_thueMorseMorphism_one, wordBlock_thueMorseMorphism_zero]
    rfl
  exact (by decide : ¬ ([1, 0, 0, 1] : List (Fin 2)).IsWeaklySquarefreeWord)
    (hexp ▸ hws [1, 0] hw)

end Section8CorollaryAndRemark

end Papers.arxiv_1505_00019
