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

public import Papers.arxiv_1505_00019.LowRankStructure
public import Papers.arxiv_1505_00019.NewlyCreatedMorphisms
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Ring

/-!
# Low-Rank Nonexistence Theorems for Ternary and Binary Morphisms

This module formalizes Propositions 1–3, Theorem 6, Lemma (26), and Theorem 7 from Section 7
("Low-rank morphisms") of Boris Zolotov, *"Another Solution to the Thue Problem of Non-Repeating
Words"* (`arXiv:1505.00019v1`), together with counterexamples and repaired statements for
Propositions 2 and 3:

1. **Rank `2` (Proposition 1)**: over any three-letter alphabet `α`, no `2`-uniform morphism is
   overlap-free (`proposition1_rank2_fin3`, `proposition1_rank2`).
2. **Rank `3` (Proposition 2 counterexample and repair)**: `cyclicShiftRank3`
   (`0 ↦ 012`, `1 ↦ 120`, `2 ↦ 201`) is `3`-uniform, overlap-free, and a Thue morphism
   (`proposition2_counterexample_rank3`), refuting the literal statement omitting weak
   squarefreeness; assuming weak squarefreeness yields `proposition2_repaired_rank3_fin3` and
   `proposition2_repaired_rank3`.
3. **Rank `4` (Proposition 3 counterexample and repair)**: `phi4`
   (`0 ↦ 0110`, `1 ↦ 1221`, `2 ↦ 2002`) is `4`-uniform, overlap-free, and a Thue morphism
   (`proposition3_counterexample_rank4`), refuting the literal statement omitting weak
   squarefreeness; assuming weak squarefreeness yields `proposition3_repaired_rank4_fin3` and
   `proposition3_repaired_rank4`.
4. **Ternary rank `< 5` bound (Theorem 6)**: no ternary uniform morphism of positive rank `< 5` is
   both weakly squarefree and a Thue morphism (`theorem6_no_rank_lt_five`,
   `theorem6_uniform_no_rank_lt_five`).
5. **Binary bound and impossibility (Lemma (26), Theorem 7)**: over any alphabet with at most `2`
   letters, every cubefree and weakly squarefree word has length at most `5`
   (`lemma26_binary_bound`), and no binary endomorphism is both weakly squarefree and a Thue
   morphism (`theorem7_binary_no_weakly_squarefree_thue`).

## Main declarations

- `proposition1_rank2_fin3`, `proposition1_rank2`.
- `cyclicShiftRank3`, `cyclicShiftRank3_def`, `wordBlock_cyclicShiftRank3`,
  `isProlongable_cyclicShiftRank3_zero`, `not_isWeaklySquarefree_cyclicShiftRank3`,
  `isOverlapFree_cyclicShiftRank3`, `isCubefree_cyclicShiftRank3`, `isThue_cyclicShiftRank3`,
  `proposition2_counterexample_rank3`, `proposition2_repaired_rank3_fin3`,
  `proposition2_repaired_rank3`.
- `not_isWeaklySquarefree_phi4`, `proposition3_counterexample_rank4`,
  `proposition3_repaired_rank4_fin3`, `proposition3_repaired_rank4`.
- `theorem6_no_rank_lt_five`, `theorem6_uniform_no_rank_lt_five`.
- `lemma26_binary_bound`, `theorem7_binary_no_weakly_squarefree_thue`.

## Source correspondence

- **Section 7, Proposition 1** — `proposition1_rank2_fin3`, `proposition1_rank2`.
- **Section 7, Proposition 2** — counterexample `cyclicShiftRank3` /
  `proposition2_counterexample_rank3`; repaired `proposition2_repaired_rank3_fin3`,
  `proposition2_repaired_rank3`.
- **Section 7, Proposition 3** — counterexample `phi4` / `proposition3_counterexample_rank4`;
  repaired `proposition3_repaired_rank4_fin3`, `proposition3_repaired_rank4`.
- **Section 7, Theorem 6** — `theorem6_no_rank_lt_five`, `theorem6_uniform_no_rank_lt_five`.
- **Section 7, Lemma (26) & Theorem 7** — `lemma26_binary_bound`,
  `theorem7_binary_no_weakly_squarefree_thue`.
-/

public section

namespace Papers.arxiv_1505_00019

section Section7LowRankMorphisms

private def mapUniformMorphism {L : ℕ} {α β : Type*} (e : α ≃ β)
    (φ : TauCeti.UniformMorphism L α) : TauCeti.UniformMorphism L β where
  block b d := e (φ.block (e.symm b) d)

@[simp]
private lemma expandWord_mapUniformMorphism {L : ℕ} {α β : Type*} (e : α ≃ β)
    (φ : TauCeti.UniformMorphism L α) (w : List β) :
    (mapUniformMorphism e φ).expandWord w = (φ.expandWord (w.map e.symm)).map e := by
  induction w with
  | nil => simp
  | cons b u ih =>
    have hwb : (mapUniformMorphism e φ).wordBlock b = (φ.wordBlock (e.symm b)).map e :=
      List.ext_getElem (by simp) fun i hi _ ↦ by simp [mapUniformMorphism]
    simp [hwb, ih, List.map_append]

private lemma isOverlapFree_mapUniformMorphism {L : ℕ} {α β : Type*} (e : α ≃ β)
    (φ : TauCeti.UniformMorphism L α) :
    (mapUniformMorphism e φ).IsOverlapFree ↔ φ.IsOverlapFree := by
  simp only [TauCeti.UniformMorphism.isOverlapFree_iff, expandWord_mapUniformMorphism,
    List.isOverlapFreeWord_map_iff e.injective]
  refine ⟨fun h w hw ↦ ?_, fun h w hw ↦
    h (w.map e.symm) ((List.isOverlapFreeWord_map_iff e.symm.injective).mpr hw)⟩
  have h1 := h (w.map e) ((List.isOverlapFreeWord_map_iff e.injective).mpr hw)
  have hcomp : (w.map e).map e.symm = w := by simp [List.map_map]
  rwa [hcomp] at h1

private lemma isWeaklySquarefree_mapUniformMorphism {L : ℕ} {α β : Type*} (e : α ≃ β)
    (φ : TauCeti.UniformMorphism L α) :
    (mapUniformMorphism e φ).IsWeaklySquarefree ↔ φ.IsWeaklySquarefree := by
  simp only [TauCeti.UniformMorphism.isWeaklySquarefree_iff, expandWord_mapUniformMorphism,
    List.isWeaklySquarefreeWord_map_iff e.injective]
  refine ⟨fun h w hw ↦ ?_, fun h w hw ↦
    h (w.map e.symm) ((List.isWeaklySquarefreeWord_map_iff e.symm.injective).mpr hw)⟩
  have h1 := h (w.map e) ((List.isWeaklySquarefreeWord_map_iff e.injective).mpr hw)
  have hcomp : (w.map e).map e.symm = w := by simp [List.map_map]
  rwa [hcomp] at h1

private lemma isCubefree_mapUniformMorphism {L : ℕ} {α β : Type*} (e : α ≃ β)
    (φ : TauCeti.UniformMorphism L α) :
    (mapUniformMorphism e φ).IsCubefree ↔ φ.IsCubefree := by
  simp only [TauCeti.UniformMorphism.isCubefree_iff, expandWord_mapUniformMorphism,
    List.isCubefreeWord_map_iff e.injective]
  refine ⟨fun h w hw ↦ ?_, fun h w hw ↦
    h (w.map e.symm) ((List.isCubefreeWord_map_iff e.symm.injective).mpr hw)⟩
  have h1 := h (w.map e) ((List.isCubefreeWord_map_iff e.injective).mpr hw)
  have hcomp : (w.map e).map e.symm = w := by simp [List.map_map]
  rwa [hcomp] at h1

private lemma wordBlock_two_eq (ψ : TauCeti.UniformMorphism 2 (Fin 3)) (a : Fin 3) :
    ψ.wordBlock a = [ψ.block a 0, ψ.block a 1] := by
  refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
  rw [ψ.length_wordBlock] at hi
  rw [ψ.getElem_wordBlock]
  rcases i with _ | _ | i
  · rfl
  · rfl
  · omega

private lemma wordBlock_three_eq (ψ : TauCeti.UniformMorphism 3 (Fin 3)) (a : Fin 3) :
    ψ.wordBlock a = [ψ.block a 0, ψ.block a 1, ψ.block a 2] := by
  refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
  rw [ψ.length_wordBlock] at hi
  rw [ψ.getElem_wordBlock]
  rcases i with _ | _ | _ | i
  · rfl
  · rfl
  · rfl
  · omega

private lemma wordBlock_four_eq (ψ : TauCeti.UniformMorphism 4 (Fin 3)) (a : Fin 3) :
    ψ.wordBlock a = [ψ.block a 0, ψ.block a 1, ψ.block a 2, ψ.block a 3] := by
  refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
  rw [ψ.length_wordBlock] at hi
  rw [ψ.getElem_wordBlock]
  rcases i with _ | _ | _ | _ | i
  · rfl
  · rfl
  · rfl
  · rfl
  · omega

private def shiftFin3Word (a : Fin 3) (w : List (Fin 3)) : List (Fin 3) :=
  match a with | 0 => w | 1 => wordSubOne w | 2 => wordAddOne w

private lemma shiftFin3Word_head (a : Fin 3) (rest : List (Fin 3)) :
    ∃ rest' : List (Fin 3), shiftFin3Word a (a :: rest) = 0 :: rest' := by
  rcases a with ⟨_ | _ | _ | a, ha⟩
  · exact ⟨rest, rfl⟩
  · exact ⟨wordSubOne rest, rfl⟩
  · exact ⟨wordAddOne rest, rfl⟩
  · omega

private lemma expandWord_shiftFin3Word {L : ℕ} {φ : TauCeti.UniformMorphism L (Fin 3)}
    (hcyc : IsCyclic φ) (a : Fin 3) (w : List (Fin 3)) :
    φ.expandWord (shiftFin3Word a w) = shiftFin3Word a (φ.expandWord w) := by
  rcases a with ⟨_ | _ | _ | a, ha⟩
  · rfl
  · exact hcyc.expandWord_wordSubOne w
  · exact hcyc.expandWord_wordAddOne w
  · omega

private lemma isOverlapFreeWord_shiftFin3Word_iff (a : Fin 3) (w : List (Fin 3)) :
    (shiftFin3Word a w).IsOverlapFreeWord ↔ w.IsOverlapFreeWord := by
  rcases a with ⟨_ | _ | _ | a, ha⟩
  · rfl
  · exact isOverlapFreeWord_wordSubOne_iff
  · exact isOverlapFreeWord_wordAddOne_iff
  · omega

private def f3i : Fin 3 → Int
  | 0 => 0
  | 1 => 1
  | 2 => 2

private lemma f3i_injective : Function.Injective f3i := by decide

private def eqPrefI : ℕ → List Int → List Int → Bool
  | 0, _, _ => true
  | _ + 1, [], _ => false
  | _ + 1, _ :: _, [] => false
  | m + 1, x :: xs, y :: ys => (x == y) && eqPrefI m xs ys

private lemma eqPrefI_eq_true_iff :
    ∀ (m : ℕ) (u v : List Int),
      eqPrefI m u v = true ↔ m ≤ u.length ∧ m ≤ v.length ∧ u.take m = v.take m
  | 0, _, _ => by simp [eqPrefI]
  | _ + 1, [], _ => by simp [eqPrefI]
  | _ + 1, _ :: _, [] => by simp [eqPrefI]
  | m + 1, x :: xs, y :: ys => by
    simp only [eqPrefI, Bool.and_eq_true, beq_iff_eq, eqPrefI_eq_true_iff m xs ys,
      List.length_cons, List.take_succ_cons, List.cons.injEq]
    exact ⟨fun ⟨rfl, h1, h2, h3⟩ ↦ ⟨Nat.succ_le_succ h1, Nat.succ_le_succ h2, rfl, h3⟩,
      fun ⟨h1, h2, rfl, h3⟩ ↦ ⟨rfl, Nat.le_of_succ_le_succ h1, Nat.le_of_succ_le_succ h2, h3⟩⟩

private def hasPrefOvI (xs : List Int) : Bool :=
  (List.range xs.length).any fun k ↦
    decide (1 ≤ k ∧ 2 * k + 1 ≤ xs.length) && eqPrefI (k + 1) xs (xs.drop k)

private def isOFI : List Int → Bool
  | [] => true
  | x :: xs => !hasPrefOvI (x :: xs) && isOFI xs

private lemma isOverlapFreeWord_of_isOFI :
    ∀ {w : List (Fin 3)}, isOFI (w.map f3i) = true → w.IsOverlapFreeWord
  | [], _ => List.isOverlapFreeWord_nil
  | x :: xs, h => by
    simp only [List.map_cons, isOFI, Bool.and_eq_true, Bool.not_eq_true'] at h
    rcases h with ⟨hno, htl⟩
    have ih := isOverlapFreeWord_of_isOFI htl
    rintro u ⟨pre, post, hdecomp⟩ ⟨c, y, rfl⟩
    cases pre with
    | cons p ps =>
      exact ih _ ⟨ps, post, by simpa using List.cons.inj hdecomp |>.2⟩ ⟨c, y, rfl⟩
    | nil =>
      simp only [List.nil_append] at hdecomp
      let k := y.length + 1
      have hk1 : 1 ≤ k := by omega
      have hlen : 2 * k + 1 ≤ (x :: xs).length := by
        rw [← hdecomp]; simp [k]; omega
      have htake : (x :: xs).take (k + 1) = ((x :: xs).drop k).take (k + 1) := by
        rw [← hdecomp]
        have h1 : ([c] ++ y ++ [c] ++ y ++ [c] ++ post) =
            ([c] ++ y ++ [c]) ++ (y ++ ([c] ++ post)) := by simp [List.append_assoc]
        have h2 : ([c] ++ y ++ [c] ++ y ++ [c] ++ post) =
            ([c] ++ y) ++ (([c] ++ y ++ [c]) ++ post) := by simp [List.append_assoc]
        have hk_len : ([c] ++ y ++ [c]).length = k + 1 := by simp [k]
        have hcy_len : ([c] ++ y).length = k := by simp [k]
        have hdrop : (([c] ++ y) ++ (([c] ++ y ++ [c]) ++ post)).drop k =
            ([c] ++ y ++ [c]) ++ post := by
          rw [← hcy_len, List.drop_left]
        calc
          ([c] ++ y ++ [c] ++ y ++ [c] ++ post).take (k + 1)
              = (([c] ++ y ++ [c]) ++ (y ++ ([c] ++ post))).take (k + 1) := by rw [h1]
          _ = [c] ++ y ++ [c] := by rw [← hk_len, List.take_left]
          _ = (([c] ++ y ++ [c]) ++ post).take (k + 1) := by rw [← hk_len, List.take_left]
          _ = (([c] ++ y ++ [c] ++ y ++ [c] ++ post).drop k).take (k + 1) := by rw [h2, hdrop]
      have hmem : k ∈ List.range ((x :: xs).map f3i).length := by
        rw [List.mem_range, List.length_map]; omega
      have hany : hasPrefOvI ((x :: xs).map f3i) = true := by
        rw [hasPrefOvI, List.any_eq_true]
        refine ⟨k, hmem, ?_⟩
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.length_map, eqPrefI_eq_true_iff,
          List.length_drop, ← List.map_take, ← List.map_drop]
        exact ⟨⟨hk1, hlen⟩, by omega, by omega, congrArg (List.map f3i) htake⟩
      rw [List.map_cons] at hany
      exact Bool.false_ne_true (hno.symm.trans hany)

private lemma isOFI_eq_true_iff (w : List (Fin 3)) :
    isOFI (w.map f3i) = true ↔ w.IsOverlapFreeWord := by
  refine ⟨isOverlapFreeWord_of_isOFI, ?_⟩
  induction w with
  | nil => intro _; rfl
  | cons x xs ih =>
    intro hw
    simp only [List.map_cons, isOFI, Bool.and_eq_true, Bool.not_eq_true',
      ih (hw.of_infix (List.suffix_cons x xs).isInfix), and_true]
    by_contra htrue
    have hp : hasPrefOvI ((x :: xs).map f3i) = true := by
      simpa using Bool.eq_true_of_not_eq_false htrue
    rw [hasPrefOvI, List.any_eq_true] at hp
    rcases hp with ⟨k, _, hk⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.length_map, eqPrefI_eq_true_iff,
      List.length_drop, ← List.map_take, ← List.map_drop] at hk
    rcases hk with ⟨⟨hk1, hlen⟩, _, _, hmap_eq⟩
    have hlen' : 2 * k + 1 ≤ xs.length + 1 := by simpa using hlen
    have htake := List.map_injective_iff.mpr f3i_injective hmap_eq
    let c := x
    let y := xs.take (k - 1)
    have hcy : [c] ++ y = (x :: xs).take k := by
      rcases k with _ | k'
      · omega
      · simp [c, y]
    have hcy1 : [c] ++ y ++ [c] = ((x :: xs).drop k).take (k + 1) := by
      have hc0 : ((x :: xs).drop k)[0]'(by simp; omega) = c := by
        have := congrArg (fun l ↦ l[0]?) htake
        simp only [List.getElem?_take, Nat.zero_lt_succ, ↓reduceIte,
          List.getElem?_eq_getElem (by simp : 0 < (x :: xs).length),
          List.getElem?_eq_getElem (by simp; omega : 0 < ((x :: xs).drop k).length)] at this
        exact Option.some.inj this.symm
      rw [← htake, List.take_add, ← hcy]
      have htk1 : ((x :: xs).drop k).take 1 = [c] := by
        refine List.ext_getElem (by simp; omega) fun i _ hi2 ↦ ?_
        have hi0 : i = 0 := by simp at hi2; omega
        subst hi0; simp [hc0]
      rw [htk1]
    have hpre : ([c] ++ y ++ [c] ++ y ++ [c]) <+: x :: xs := by
      refine ⟨(x :: xs).drop (2 * k + 1), ?_⟩
      calc
        ([c] ++ y ++ [c] ++ y ++ [c]) ++ (x :: xs).drop (2 * k + 1)
            = ([c] ++ y) ++ (([c] ++ y ++ [c]) ++ ((x :: xs).drop k).drop (k + 1)) := by
              rw [List.drop_drop, show k + (k + 1) = 2 * k + 1 by omega]
              simp [List.append_assoc]
        _ = (x :: xs).take k ++ (((x :: xs).drop k).take (k + 1) ++
              ((x :: xs).drop k).drop (k + 1)) := by rw [hcy1, hcy]
        _ = x :: xs := by rw [List.take_append_drop, List.take_append_drop]
    exact hw _ hpre.isInfix ⟨c, y, rfl⟩

private def hasPrefCbI (xs : List Int) : Bool :=
  (List.range xs.length).any fun k ↦
    decide (1 ≤ k ∧ 3 * k ≤ xs.length) && eqPrefI (2 * k) xs (xs.drop k)

private def isCFI : List Int → Bool
  | [] => true
  | x :: xs => !hasPrefCbI (x :: xs) && isCFI xs

private lemma isCFI_eq_true_iff (w : List (Fin 3)) :
    isCFI (w.map f3i) = true ↔ w.IsCubefreeWord := by
  induction w with
  | nil => simp [isCFI]
  | cons x xs ih =>
    simp only [List.map_cons, isCFI, Bool.and_eq_true, Bool.not_eq_true', ih]
    constructor
    · rintro ⟨hno, htl⟩ u ⟨pre, post, hdecomp⟩ ⟨y, hy, rfl⟩
      cases pre with
      | cons p ps =>
        exact htl _ ⟨ps, post, by simpa using List.cons.inj hdecomp |>.2⟩ ⟨y, hy, rfl⟩
      | nil =>
        simp only [List.nil_append] at hdecomp
        let k := y.length
        have hk1 : 1 ≤ k := List.length_pos_iff.mpr hy
        have hlen : 3 * k ≤ (x :: xs).length := by
          rw [← hdecomp]; simp [k]; omega
        have htake : (x :: xs).take (2 * k) = ((x :: xs).drop k).take (2 * k) := by
          rw [← hdecomp]
          have h1 : y ++ y ++ y ++ post = (y ++ y) ++ (y ++ post) := by simp [List.append_assoc]
          have h2 : y ++ y ++ y ++ post = y ++ ((y ++ y) ++ post) := by simp [List.append_assoc]
          have hk2 : (y ++ y).length = 2 * k := by simp [k]; omega
          calc
            (y ++ y ++ y ++ post).take (2 * k) = ((y ++ y) ++ (y ++ post)).take (2 * k) := by
              rw [h1]
            _ = y ++ y := by rw [← hk2, List.take_left]
            _ = ((y ++ y) ++ post).take (2 * k) := by rw [← hk2, List.take_left]
            _ = ((y ++ ((y ++ y) ++ post)).drop k).take (2 * k) := by
              dsimp [k]; rw [List.drop_left]
            _ = ((y ++ y ++ y ++ post).drop k).take (2 * k) := by rw [← h2]
        have hany : hasPrefCbI ((x :: xs).map f3i) = true := by
          rw [hasPrefCbI, List.any_eq_true]
          refine ⟨k, List.mem_range.mpr (by rw [List.length_map]; omega), ?_⟩
          simp only [Bool.and_eq_true, decide_eq_true_eq, List.length_map, eqPrefI_eq_true_iff,
            List.length_drop, ← List.map_take, ← List.map_drop]
          exact ⟨⟨hk1, hlen⟩, by omega, by omega, congrArg (List.map f3i) htake⟩
        rw [List.map_cons] at hany
        exact Bool.false_ne_true (hno.symm.trans hany)
    · intro hw
      refine ⟨?_, hw.of_infix (List.suffix_cons x xs).isInfix⟩
      by_contra htrue
      have hp : hasPrefCbI ((x :: xs).map f3i) = true := by
        simpa using Bool.eq_true_of_not_eq_false htrue
      rw [hasPrefCbI, List.any_eq_true] at hp
      rcases hp with ⟨k, _, hk⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.length_map, eqPrefI_eq_true_iff,
        List.length_drop, ← List.map_take, ← List.map_drop] at hk
      rcases hk with ⟨⟨hk1, hlen⟩, _, _, hmap_eq⟩
      have htake := List.map_injective_iff.mpr f3i_injective hmap_eq
      let y := (x :: xs).take k
      have hy_ne : y ≠ [] := List.ne_nil_of_length_pos (by simp [y]; omega)
      have hy1 : ((x :: xs).drop k).take k = y := by
        have htk := (congrArg (List.take k) htake).symm
        rwa [List.take_take, List.take_take, Nat.min_eq_left (by omega)] at htk
      have hy2 : ((x :: xs).drop (2 * k)).take k = y := by
        have hdp := congrArg (List.drop k) htake
        have hsplit : ∀ l : List (Fin 3), 2 * k ≤ l.length →
            (l.take (2 * k)).drop k = (l.drop k).take k := fun l _ ↦ by
          rw [List.drop_take, show 2 * k - k = k by omega]
        rw [hsplit _ (by omega), hsplit _ (by simp; omega), List.drop_drop,
          show k + k = 2 * k by omega, hy1] at hdp
        exact hdp.symm
      have hpre : (y ++ y ++ y) <+: x :: xs := by
        refine ⟨(x :: xs).drop (3 * k), ?_⟩
        have hd2 : (x :: xs).drop (2 * k) = ((x :: xs).drop k).drop k := by
          rw [List.drop_drop, show k + k = 2 * k by omega]
        calc
          y ++ y ++ y ++ (x :: xs).drop (3 * k)
              = (x :: xs).take k ++ (((x :: xs).drop k).take k ++
                (((x :: xs).drop (2 * k)).take k ++
                  (((x :: xs).drop (2 * k)).drop k))) := by
                rw [hy1, hy2, List.drop_drop, show 2 * k + k = 3 * k by omega]
                simp [y, List.append_assoc]
          _ = (x :: xs).take k ++ (((x :: xs).drop k).take k ++ (x :: xs).drop (2 * k)) := by
                rw [List.take_append_drop]
          _ = (x :: xs).take k ++ (x :: xs).drop k := by
                rw [hd2, List.take_append_drop]
          _ = x :: xs := List.take_append_drop k (x :: xs)
      exact hw _ hpre.isInfix ⟨y, hy_ne, rfl⟩

private def hasPrefWSI (xs : List Int) : Bool :=
  (List.range xs.length).any fun k ↦
    decide (2 * k + 2 ≤ xs.length) &&
      (xs.take 1 == (xs.drop (2 * k + 1)).take 1) &&
      eqPrefI k (xs.drop 1) (xs.drop (1 + k))

private def isWSFI : List Int → Bool
  | [] => true
  | x :: xs => !hasPrefWSI (x :: xs) && isWSFI xs

private lemma isWSFI_eq_true_iff (w : List (Fin 3)) :
    isWSFI (w.map f3i) = true ↔ w.IsWeaklySquarefreeWord := by
  induction w with
  | nil => simp [isWSFI]
  | cons x xs ih =>
    simp only [List.map_cons, isWSFI, Bool.and_eq_true, Bool.not_eq_true', ih]
    constructor
    · rintro ⟨hno, htl⟩ u ⟨pre, post, hdecomp⟩ hws
      cases pre with
      | cons p ps =>
        exact htl _ ⟨ps, post, by simpa using List.cons.inj hdecomp |>.2⟩ hws
      | nil =>
        simp only [List.nil_append] at hdecomp
        rcases hws with ⟨c, y, rfl⟩
        let k := y.length
        have hlen : 2 * k + 2 ≤ (x :: xs).length := by
          rw [← hdecomp]; simp [k]; omega
        have htk_c1 : (x :: xs).take 1 = [c] := by
          rw [← hdecomp]; simp
        have htk_c2 : ((x :: xs).drop (2 * k + 1)).take 1 = [c] := by
          rw [← hdecomp]
          have h1 : ([c] ++ y ++ y ++ [c] ++ post) =
              ([c] ++ y ++ y) ++ ([c] ++ post) := by simp [List.append_assoc]
          have hk2 : ([c] ++ y ++ y).length = 2 * k + 1 := by simp [k]; omega
          rw [h1, ← hk2, List.drop_left]
          simp
        have htk_y1 : ((x :: xs).drop 1).take k = y := by
          rw [← hdecomp]
          have h1 : ([c] ++ y ++ y ++ [c] ++ post) =
              [c] ++ (y ++ (y ++ [c] ++ post)) := by simp [List.append_assoc]
          rw [h1]; dsimp [k]; simp
        have htk_y2 : ((x :: xs).drop (1 + k)).take k = y := by
          rw [← hdecomp]
          have h1 : ([c] ++ y ++ y ++ [c] ++ post) =
              ([c] ++ y) ++ (y ++ ([c] ++ post)) := by simp [List.append_assoc]
          have hk1 : ([c] ++ y).length = 1 + k := by simp [k]; omega
          rw [h1, ← hk1, List.drop_left]; dsimp [k]; rw [List.take_left]
        have hany : hasPrefWSI ((x :: xs).map f3i) = true := by
          rw [hasPrefWSI, List.any_eq_true]
          refine ⟨k, List.mem_range.mpr (by rw [List.length_map]; omega), ?_⟩
          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.length_map,
            eqPrefI_eq_true_iff, List.length_drop, ← List.map_take, ← List.map_drop,
            htk_c1, htk_c2, htk_y1, htk_y2]
          exact ⟨⟨hlen, trivial⟩, by dsimp only [k]; omega, by dsimp only [k]; omega, trivial⟩
        rw [List.map_cons] at hany
        exact Bool.false_ne_true (hno.symm.trans hany)
    · intro hw
      refine ⟨?_, hw.of_infix (List.suffix_cons x xs).isInfix⟩
      by_contra htrue
      have hp : hasPrefWSI ((x :: xs).map f3i) = true := by
        simpa using Bool.eq_true_of_not_eq_false htrue
      rw [hasPrefWSI, List.any_eq_true] at hp
      rcases hp with ⟨k, _, hk⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.length_map,
        eqPrefI_eq_true_iff, List.length_drop, ← List.map_take, ← List.map_drop] at hk
      rcases hk with ⟨⟨hlen, hc_map⟩, _, _, hy_map⟩
      have hc_eq := List.map_injective_iff.mpr f3i_injective hc_map
      have hy_eq := List.map_injective_iff.mpr f3i_injective hy_map
      let c := x
      let y := ((x :: xs).drop 1).take k
      have htk1 : (x :: xs).take 1 = [c] := rfl
      have htk2 : ((x :: xs).drop (2 * k + 1)).take 1 = [c] := hc_eq.symm
      have hpre : ([c] ++ y ++ y ++ [c]) <+: x :: xs := by
        refine ⟨(x :: xs).drop (2 * k + 2), ?_⟩
        calc
          [c] ++ y ++ y ++ [c] ++ (x :: xs).drop (2 * k + 2)
              = (x :: xs).take 1 ++ (((x :: xs).drop 1).take k ++
                (((x :: xs).drop (1 + k)).take k ++
                  (((x :: xs).drop (2 * k + 1)).take 1 ++
                    ((x :: xs).drop (2 * k + 1)).drop 1))) := by
                rw [htk1, ← hy_eq, htk2, List.drop_drop,
                  show 2 * k + 1 + 1 = 2 * k + 2 by omega]
                simp [y, List.append_assoc]
          _ = x :: xs := by
                rw [List.take_append_drop]
                rw [show (x :: xs).drop (2 * k + 1) = ((x :: xs).drop (1 + k)).drop k by
                  rw [List.drop_drop, show 1 + k + k = 2 * k + 1 by omega]]
                rw [List.take_append_drop]
                rw [show (x :: xs).drop (1 + k) = ((x :: xs).drop 1).drop k by
                  rw [List.drop_drop]]
                rw [List.take_append_drop, List.take_append_drop]
      exact hw ([c] ++ y ++ y ++ [c]) hpre.isInfix ⟨c, y, rfl⟩

private def bitShiftFin3 (a : Fin 3) (b : Bool) : Fin 3 := if b then a + 2 else a + 1

private lemma eq_bitShiftFin3_of_ne :
    ∀ a x : Fin 3, x ≠ a → x = bitShiftFin3 a (decide (x = a + 2)) := by decide

private lemma isOFI_aa :
    ∀ a : Fin 3, isOFI ([a, a].map f3i) = true := by decide

private def checkNorm2 (b0 b1 b2 : Bool) : Bool :=
  let d0 := bitShiftFin3 0 b0
  let d1 := bitShiftFin3 1 b1
  let d2 := bitShiftFin3 2 b2
  let r0 : List (Fin 3) := [0, d0]
  let r1 : List (Fin 3) := [1, d1]
  let r2 : List (Fin 3) := [2, d2]
  (d0 != d1) && (d0 != d2) && (d1 != d2) &&
    isOFI ((r0 ++ r1 ++ r2 ++ r0 ++ r1 ++ r2).map f3i) &&
    isOFI ((r0 ++ r2 ++ r1 ++ r0 ++ r2 ++ r1).map f3i)

private lemma checkNorm2_false : ∀ b0 b1 b2 : Bool, checkNorm2 b0 b1 b2 = false := by decide

/-- Over `Fin 3`, no `2`-uniform morphism is overlap-free. -/
theorem proposition1_rank2_fin3 (φ : TauCeti.UniformMorphism 2 (Fin 3)) : ¬ φ.IsOverlapFree := by
  intro hov
  obtain ⟨hbij, _⟩ := lemma23_uniform φ hov
  let σ : Equiv.Perm (Fin 3) := Equiv.ofBijective (fun a ↦ φ.block a 0) hbij
  let ψ := permLeft σ.symm φ
  have hψ_ov : ψ.IsOverlapFree := isOverlapFree_permLeft σ.symm hov
  obtain ⟨_, hψ_last⟩ := lemma23_uniform ψ hψ_ov
  have hψ0 : ∀ a : Fin 3, ψ.block a 0 = a := fun a ↦ σ.symm_apply_apply a
  have hψ1 : ∀ a : Fin 3, ψ.block a 1 ≠ a := by
    intro a heq
    have haa : ([a, a] : List (Fin 3)).IsOverlapFreeWord :=
      (isOFI_eq_true_iff _).mp (isOFI_aa a)
    have himg := hψ_ov [a, a] haa
    rw [ψ.expandWord_cons, ψ.expandWord_singleton, wordBlock_two_eq, hψ0, heq] at himg
    exact himg [a, a, a] ⟨[], [a], rfl⟩ ⟨a, [], rfl⟩
  let b0 := decide (ψ.block 0 1 = 0 + 2)
  let b1 := decide (ψ.block 1 1 = 1 + 2)
  let b2 := decide (ψ.block 2 1 = 2 + 2)
  have hd0 : ψ.block 0 1 = bitShiftFin3 0 b0 := eq_bitShiftFin3_of_ne 0 _ (hψ1 0)
  have hd1 : ψ.block 1 1 = bitShiftFin3 1 b1 := eq_bitShiftFin3_of_ne 1 _ (hψ1 1)
  have hd2 : ψ.block 2 1 = bitShiftFin3 2 b2 := eq_bitShiftFin3_of_ne 2 _ (hψ1 2)
  have hwb0 : ψ.wordBlock 0 = [0, bitShiftFin3 0 b0] := by rw [wordBlock_two_eq, hψ0 0, ← hd0]
  have hwb1 : ψ.wordBlock 1 = [1, bitShiftFin3 1 b1] := by rw [wordBlock_two_eq, hψ0 1, ← hd1]
  have hwb2 : ψ.wordBlock 2 = [2, bitShiftFin3 2 b2] := by rw [wordBlock_two_eq, hψ0 2, ← hd2]
  have hexp1 : ψ.expandWord [0, 1, 2, 0, 1, 2] =
      [0, bitShiftFin3 0 b0] ++ [1, bitShiftFin3 1 b1] ++ [2, bitShiftFin3 2 b2] ++
        [0, bitShiftFin3 0 b0] ++ [1, bitShiftFin3 1 b1] ++ [2, bitShiftFin3 2 b2] := by
    simp only [ψ.expandWord_cons, ψ.expandWord_nil, List.append_nil, hwb0, hwb1, hwb2,
      List.append_assoc]
  have hexp2 : ψ.expandWord [0, 2, 1, 0, 2, 1] =
      [0, bitShiftFin3 0 b0] ++ [2, bitShiftFin3 2 b2] ++ [1, bitShiftFin3 1 b1] ++
        [0, bitShiftFin3 0 b0] ++ [2, bitShiftFin3 2 b2] ++ [1, bitShiftFin3 1 b1] := by
    simp only [ψ.expandWord_cons, ψ.expandWord_nil, List.append_nil, hwb0, hwb1, hwb2,
      List.append_assoc]
  have hw1 : ([0, 1, 2, 0, 1, 2] : List (Fin 3)).IsOverlapFreeWord :=
    (isOFI_eq_true_iff [0, 1, 2, 0, 1, 2]).mp (by decide)
  have hw2 : ([0, 2, 1, 0, 2, 1] : List (Fin 3)).IsOverlapFreeWord :=
    (isOFI_eq_true_iff [0, 2, 1, 0, 2, 1]).mp (by decide)
  have hne01 : bitShiftFin3 0 b0 ≠ bitShiftFin3 1 b1 := by
    rw [← hd0, ← hd1]; exact hψ_last.1.ne (by decide)
  have hne02 : bitShiftFin3 0 b0 ≠ bitShiftFin3 2 b2 := by
    rw [← hd0, ← hd2]; exact hψ_last.1.ne (by decide)
  have hne12 : bitShiftFin3 1 b1 ≠ bitShiftFin3 2 b2 := by
    rw [← hd1, ← hd2]; exact hψ_last.1.ne (by decide)
  have htrue : checkNorm2 b0 b1 b2 = true := by
    simp only [checkNorm2, Bool.and_eq_true, bne_iff_ne, isOFI_eq_true_iff, ← hexp1, ← hexp2]
    exact ⟨⟨⟨⟨hne01, hne02⟩, hne12⟩, hψ_ov _ hw1⟩, hψ_ov _ hw2⟩
  exact Bool.false_ne_true ((checkNorm2_false b0 b1 b2).symm.trans htrue)

/-- Over any three-letter alphabet `α`, no `2`-uniform morphism is overlap-free. -/
theorem proposition1_rank2 {α : Type*} [Fintype α] (hcard : Fintype.card α = 3)
    (φ : TauCeti.UniformMorphism 2 α) : ¬ φ.IsOverlapFree := by
  classical
  let e := Fintype.equivFinOfCardEq hcard
  intro hov
  exact proposition1_rank2_fin3 (mapUniformMorphism e φ)
    ((isOverlapFree_mapUniformMorphism e φ).mpr hov)

/-- The `3`-uniform cyclic shift morphism on `Fin 3` (`0 ↦ 012`, `1 ↦ 120`, `2 ↦ 201`),
serving as a counterexample to the unguarded rank-`3` overlap-free nonexistence claim when weak
squarefreeness is omitted. -/
@[expose]
def cyclicShiftRank3 : TauCeti.UniformMorphism 3 (Fin 3) where
  block a d := a + ⟨d.1, by omega⟩

lemma cyclicShiftRank3_def : cyclicShiftRank3 = ⟨fun a d ↦ a + ⟨d.1, by omega⟩⟩ := rfl

/-- Explicit single-letter block formula for `cyclicShiftRank3`. -/
@[simp, grind =]
lemma wordBlock_cyclicShiftRank3 (a : Fin 3) :
    cyclicShiftRank3.wordBlock a = [a, a + 1, a + 2] := by
  refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
  rw [cyclicShiftRank3.length_wordBlock] at hi
  rw [cyclicShiftRank3.getElem_wordBlock]
  rcases i with _ | _ | _ | i
  · simp [cyclicShiftRank3]
  · rfl
  · rfl
  · omega

private lemma isCyclic_cyclicShiftRank3 : IsCyclic cyclicShiftRank3 :=
  isCyclic_iff_block.mpr (by decide)

/-- `cyclicShiftRank3` is prolongable at `0 : Fin 3`. -/
lemma isProlongable_cyclicShiftRank3_zero : cyclicShiftRank3.IsProlongable 0 := by
  rw [TauCeti.UniformMorphism.isProlongable_iff]; rfl

/-- `cyclicShiftRank3` is not weakly squarefree since `cyclicShiftRank3.expandWord [0, 1]`
contains `[1, 2, 1, 2]` inside `[0, 1, 2, 1, 2, 0]`. -/
theorem not_isWeaklySquarefree_cyclicShiftRank3 : ¬ cyclicShiftRank3.IsWeaklySquarefree := by
  intro hws
  have hw : ([0, 1] : List (Fin 3)).IsWeaklySquarefreeWord :=
    (isWSFI_eq_true_iff [0, 1]).mp (by decide)
  have hexp : cyclicShiftRank3.expandWord [0, 1] = [0, 1, 2, 1, 2, 0] := by
    rw [cyclicShiftRank3.expandWord_cons, cyclicShiftRank3.expandWord_singleton,
      wordBlock_cyclicShiftRank3, wordBlock_cyclicShiftRank3]
    rfl
  have himg := hws [0, 1] hw
  rw [hexp, ← isWSFI_eq_true_iff [0, 1, 2, 1, 2, 0]] at himg
  exact absurd himg (by decide)

private def cycBlkI : Int → List Int
  | 0 => [0, 1, 2]
  | 1 => [1, 2, 0]
  | _ => [2, 0, 1]

private lemma wordBlock_cyclicShiftRank3_map_f3i (a : Fin 3) :
    (cyclicShiftRank3.wordBlock a).map f3i = cycBlkI (f3i a) := by
  rw [wordBlock_cyclicShiftRank3]
  fin_cases a <;> rfl

private def wordsLenI : ℕ → List (List Int)
  | 0 => [[]]
  | k + 1 => ([0, 1, 2] : List Int).flatMap fun c ↦ (wordsLenI k).map (c :: ·)

private lemma cyc_of_check_n (n : ℕ) (hn : n < 6) :
    ∀ u ∈ (wordsLenI n).filter (fun w ↦ (w.head? == some 0) && isOFI w),
      isOFI (u.flatMap cycBlkI) = true := by
  rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5) with
    rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private lemma mem_wordsLenI :
    ∀ (n : ℕ) (w : List (Fin 3)), w.length = n → w.map f3i ∈ wordsLenI n
  | 0, [], _ => by simp [wordsLenI]
  | k + 1, x :: xs, hlen => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
    have ih := mem_wordsLenI k xs hlen
    simp only [List.map_cons, wordsLenI, List.mem_flatMap, List.mem_map]
    refine ⟨f3i x, ?_, xs.map f3i, ih, rfl⟩
    exact (by decide : ∀ z : Fin 3, f3i z ∈ ([0, 1, 2] : List Int)) x

private lemma expandWord_map_f3i_cyc :
    ∀ v : List (Fin 3),
      (cyclicShiftRank3.expandWord v).map f3i = (v.map f3i).flatMap cycBlkI
  | [] => by simp
  | x :: xs => by
    rw [cyclicShiftRank3.expandWord_cons, List.map_append, wordBlock_cyclicShiftRank3_map_f3i,
      expandWord_map_f3i_cyc xs, List.map_cons, List.flatMap_cons]

private lemma cyclicShiftRank3_of5 (u : List (Fin 3)) (hlen : u.length ≤ 5)
    (hu : u.IsOverlapFreeWord) : (cyclicShiftRank3.expandWord u).IsOverlapFreeWord := by
  rcases u with _ | ⟨a, rest⟩
  · simp
  · obtain ⟨rest', hsh⟩ := shiftFin3Word_head a rest
    have hu' : (0 :: rest').IsOverlapFreeWord :=
      hsh ▸ (isOverlapFreeWord_shiftFin3Word_iff a (a :: rest)).mpr hu
    have hlen' : (0 :: rest').length < 6 := by
      have := congrArg List.length hsh
      rcases a with ⟨_ | _ | _ | a, ha⟩ <;> simp [shiftFin3Word] at this hlen ⊢ <;> omega
    suffices h0 : (cyclicShiftRank3.expandWord (0 :: rest')).IsOverlapFreeWord by
      rw [← hsh, expandWord_shiftFin3Word isCyclic_cyclicShiftRank3,
        isOverlapFreeWord_shiftFin3Word_iff] at h0
      exact h0
    rw [← isOFI_eq_true_iff, expandWord_map_f3i_cyc]
    refine cyc_of_check_n (0 :: rest').length hlen' ((0 :: rest').map f3i) ?_
    rw [List.mem_filter]
    refine ⟨mem_wordsLenI _ _ rfl, ?_⟩
    simp only [Bool.and_eq_true, beq_iff_eq, isOFI_eq_true_iff]
    exact ⟨rfl, hu'⟩

private def fin3AddNat (x : Fin 3) : ℕ → Fin 3
  | 0 => x
  | 1 => x + 1
  | 2 => x + 2
  | _ => x

private lemma cyclicShiftRank3_getElem_eq {w : List (Fin 3)} {m₁ m₂ q₁ q₂ r₁ r₂ : ℕ}
    (hq1 : q₁ < w.length) (hq2 : q₂ < w.length)
    (hr1 : r₁ < 3) (hr2 : r₂ < 3) (h1 : m₁ = 3 * q₁ + r₁) (h2 : m₂ = 3 * q₂ + r₂)
    (heq : (cyclicShiftRank3.expandWord w)[m₁]'(by rw [cyclicShiftRank3.length_expandWord]; omega) =
      (cyclicShiftRank3.expandWord w)[m₂]'(by rw [cyclicShiftRank3.length_expandWord]; omega)) :
    fin3AddNat w[q₁] r₁ = fin3AddNat w[q₂] r₂ := by
  have hm1 : m₁ < (cyclicShiftRank3.expandWord w).length := by
    rw [cyclicShiftRank3.length_expandWord]; omega
  have hm2 : m₂ < (cyclicShiftRank3.expandWord w).length := by
    rw [cyclicShiftRank3.length_expandWord]; omega
  rw [getElem_expandWord_block cyclicShiftRank3 w hm1 hr1 h1,
    getElem_expandWord_block cyclicShiftRank3 w hm2 hr2 h2] at heq
  have hf : ∀ (a : Fin 3) (r : ℕ) (hr : r < 3),
      cyclicShiftRank3.block a ⟨r, hr⟩ = fin3AddNat a r := by
    intro a r hr
    rcases r with _ | _ | _ | r
    · simp [cyclicShiftRank3, fin3AddNat]
    · rfl
    · rfl
    · omega
  rwa [hf _ r₁ hr1, hf _ r₂ hr2] at heq

private lemma fin3AddNat_1_2 :
    ∀ x y : Fin 3, fin3AddNat x 1 = fin3AddNat y 2 → fin3AddNat x 2 = y := by decide

private lemma fin3AddNat_2_0 :
    ∀ x y : Fin 3, fin3AddNat x 2 = fin3AddNat y 0 → fin3AddNat x 2 = y := by decide

private lemma fin3AddNat_0_2 :
    ∀ x y : Fin 3, fin3AddNat x 0 = fin3AddNat y 2 → x = fin3AddNat y 2 := by decide

private lemma fin3AddNat_1_0 :
    ∀ x y : Fin 3, fin3AddNat x 1 = fin3AddNat y 0 → fin3AddNat x 1 = y := by decide

private lemma fin3_pair_eq_of_cyclic_shift :
    ∀ u v z : Fin 3, u = fin3AddNat v 2 → fin3AddNat u 1 = z → v = z := by decide

private lemma cyclicShiftRank3_triple_eq {w : List (Fin 3)} {s p : ℕ}
    (hp3 : p % 3 ≠ 0) (hp4 : 4 ≤ p)
    (hlen : s + p + 7 ≤ 3 * w.length)
    (heq : ∀ (t : ℕ) (ht : t ≤ 6),
      (cyclicShiftRank3.expandWord w)[s + t]'(by rw [cyclicShiftRank3.length_expandWord]; omega) =
        (cyclicShiftRank3.expandWord w)[s + p + t]'(by
          rw [cyclicShiftRank3.length_expandWord]; omega)) :
    ∃ (k : ℕ) (_ : 1 ≤ k) (_ : k + 1 < w.length),
      w[k - 1]'(by omega) = w[k]'(by omega) ∧ w[k]'(by omega) = w[k + 1]'(by omega) := by
  have hex : ∃ j : ℕ, s + 3 ≤ j ∧ j ≤ s + 5 ∧ (j + p) % 3 = 2 := by
    rcases (by omega : (s + 3 + p) % 3 = 0 ∨ (s + 3 + p) % 3 = 1 ∨
      (s + 3 + p) % 3 = 2) with h0 | h1 | h2
    · exact ⟨s + 5, by omega, by omega, by omega⟩
    · exact ⟨s + 4, by omega, by omega, by omega⟩
    · exact ⟨s + 3, by omega, by omega, by omega⟩
  rcases hex with ⟨j, hj1, hj2, hjp⟩
  let k := (j + p) / 3
  have hk_div : 3 * k + 2 = j + p := by
    have := Nat.div_add_mod (j + p) 3
    dsimp only [k]
    omega
  have hk1 : 1 ≤ k := by omega
  have hk_lt : k + 1 < w.length := by omega
  refine ⟨k, hk1, hk_lt, ?_⟩
  have step : ∀ (d : ℕ) (_ : s ≤ d) (_ : d ≤ j + 1),
      (cyclicShiftRank3.expandWord w)[d]'(by rw [cyclicShiftRank3.length_expandWord]; omega) =
        (cyclicShiftRank3.expandWord w)[d + p]'(by
          rw [cyclicShiftRank3.length_expandWord]; omega) := by
    intro d hd1 hd2
    have h1 : s + (d - s) = d := by omega
    have h2 : s + p + (d - s) = d + p := by omega
    simpa [h1, h2] using heq (d - s) (by omega)
  rcases (by omega : p % 3 = 1 ∨ p % 3 = 2) with hp1 | hp2
  · have hm1 : 1 ≤ j / 3 := by omega
    have e_m3 := cyclicShiftRank3_getElem_eq (w := w) (m₁ := j - 3) (m₂ := j - 3 + p)
      (q₁ := j / 3 - 1) (q₂ := k - 1) (r₁ := 1) (r₂ := 2)
      (by omega) (by omega) (by decide) (by decide) (by omega) (by omega)
      (step (j - 3) (by omega) (by omega))
    have e_m2 := cyclicShiftRank3_getElem_eq (w := w) (m₁ := j - 2) (m₂ := j - 2 + p)
      (q₁ := j / 3 - 1) (q₂ := k) (r₁ := 2) (r₂ := 0)
      (by omega) (by omega) (by decide) (by decide) (by omega) (by omega)
      (step (j - 2) (by omega) (by omega))
    have e_0 := cyclicShiftRank3_getElem_eq (w := w) (m₁ := j) (m₂ := j + p)
      (q₁ := j / 3) (q₂ := k) (r₁ := 1) (r₂ := 2)
      (by omega) (by omega) (by decide) (by decide) (by omega) (by omega)
      (step j (by omega) (by omega))
    have e_p1 := cyclicShiftRank3_getElem_eq (w := w) (m₁ := j + 1) (m₂ := j + 1 + p)
      (q₁ := j / 3) (q₂ := k + 1) (r₁ := 2) (r₂ := 0)
      (by omega) (by omega) (by decide) (by decide) (by omega) (by omega)
      (step (j + 1) (by omega) (by omega))
    exact ⟨(fin3AddNat_1_2 _ _ e_m3).symm.trans (fin3AddNat_2_0 _ _ e_m2),
      (fin3AddNat_1_2 _ _ e_0).symm.trans (fin3AddNat_2_0 _ _ e_p1)⟩
  · have hm1 : 1 ≤ j / 3 := by omega
    have e_m3 := cyclicShiftRank3_getElem_eq (w := w) (m₁ := j - 3) (m₂ := j - 3 + p)
      (q₁ := j / 3 - 1) (q₂ := k - 1) (r₁ := 0) (r₂ := 2)
      (by omega) (by omega) (by decide) (by decide) (by omega) (by omega)
      (step (j - 3) (by omega) (by omega))
    have e_m2 := cyclicShiftRank3_getElem_eq (w := w) (m₁ := j - 2) (m₂ := j - 2 + p)
      (q₁ := j / 3 - 1) (q₂ := k) (r₁ := 1) (r₂ := 0)
      (by omega) (by omega) (by decide) (by decide) (by omega) (by omega)
      (step (j - 2) (by omega) (by omega))
    have e_0 := cyclicShiftRank3_getElem_eq (w := w) (m₁ := j) (m₂ := j + p)
      (q₁ := j / 3) (q₂ := k) (r₁ := 0) (r₂ := 2)
      (by omega) (by omega) (by decide) (by decide) (by omega) (by omega)
      (step j (by omega) (by omega))
    have e_p1 := cyclicShiftRank3_getElem_eq (w := w) (m₁ := j + 1) (m₂ := j + 1 + p)
      (q₁ := j / 3) (q₂ := k + 1) (r₁ := 1) (r₂ := 0)
      (by omega) (by omega) (by decide) (by decide) (by omega) (by omega)
      (step (j + 1) (by omega) (by omega))
    exact ⟨fin3_pair_eq_of_cyclic_shift _ _ _ (fin3AddNat_0_2 _ _ e_m3) (fin3AddNat_1_0 _ _ e_m2),
      fin3_pair_eq_of_cyclic_shift _ _ _ (fin3AddNat_0_2 _ _ e_0) (fin3AddNat_1_0 _ _ e_p1)⟩

/-- `cyclicShiftRank3` is overlap-free on `Fin 3`. -/
theorem isOverlapFree_cyclicShiftRank3 : cyclicShiftRank3.IsOverlapFree := by
  intro w hw
  by_contra hnot
  obtain ⟨s, p, hp, hbound, heq⟩ := not_isOverlapFreeWord_iff_exists_period.mp hnot
  have hlen_w : (cyclicShiftRank3.expandWord w).length = 3 * w.length :=
    cyclicShiftRank3.length_expandWord w
  have hbound' : s + 2 * p < 3 * w.length := by rwa [hlen_w] at hbound
  by_cases hp3 : p % 3 = 0
  · obtain ⟨q, rfl⟩ := Nat.dvd_of_mod_eq_zero hp3
    have hq_pos : 1 ≤ q := by omega
    have hs_div : 3 * (s / 3) + s % 3 = s := Nat.div_add_mod s 3
    refine absurd hw (not_isOverlapFreeWord_iff_exists_period.mpr
      ⟨s / 3, q, hq_pos, by omega, fun t ht ↦ ?_⟩)
    have hr := heq (3 * t) (Nat.mul_le_mul_left 3 ht)
    rw [getElem_expandWord_block cyclicShiftRank3 w (by omega) (Nat.mod_lt s (by decide))
        (by omega : s + 3 * t = 3 * (s / 3 + t) + s % 3),
      getElem_expandWord_block cyclicShiftRank3 w (by omega) (Nat.mod_lt s (by decide))
        (by omega : s + 3 * q + 3 * t = 3 * (s / 3 + q + t) + s % 3)] at hr
    exact add_right_cancel hr
  · by_cases hp5 : p ≤ 5
    · exact false_of_overlap_small_period (by decide) cyclicShiftRank3 cyclicShiftRank3_of5
        hw hp hbound heq (by omega)
    · obtain ⟨k, hk1, hk_lt, hwk1, hwk2⟩ :=
        cyclicShiftRank3_triple_eq hp3 (by omega) (by omega) (fun t ht ↦ heq t (by omega))
      refine absurd hw (not_isOverlapFreeWord_iff_exists_period.mpr
        ⟨k - 1, 1, le_rfl, by omega, fun r hr ↦ ?_⟩)
      rcases (by omega : r = 0 ∨ r = 1) with rfl | rfl
      · simpa [show k - 1 + 1 = k by omega] using hwk1
      · simpa [show k - 1 + 1 = k by omega, show k - 1 + 1 + 1 = k + 1 by omega] using hwk2

private lemma cyc_cf_check_n (n : ℕ) (hn : n < 5) :
    ∀ u ∈ (wordsLenI n).filter (fun w ↦ (w.head? == some 0) && isCFI w),
      isCFI (u.flatMap cycBlkI) = true := by
  rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4) with
    rfl | rfl | rfl | rfl | rfl <;> decide

private lemma cyclicShiftRank3_cf4 (u : List (Fin 3)) (hlen : u.length ≤ 4)
    (hu : u.IsCubefreeWord) : (cyclicShiftRank3.expandWord u).IsCubefreeWord := by
  rcases u with _ | ⟨a, rest⟩
  · simp
  · obtain ⟨rest', hsh⟩ := shiftFin3Word_head a rest
    have hu' : (0 :: rest').IsCubefreeWord := by
      rcases a with ⟨_ | _ | _ | a, ha⟩
      · exact hsh ▸ hu
      · exact hsh ▸ (List.isCubefreeWord_map_iff cycSub1_injective).mpr hu
      · exact hsh ▸ (List.isCubefreeWord_map_iff cycAdd1_injective).mpr hu
      · omega
    have hlen' : (0 :: rest').length < 5 := by
      have := congrArg List.length hsh
      rcases a with ⟨_ | _ | _ | a, ha⟩ <;> simp [shiftFin3Word] at this hlen ⊢ <;> omega
    suffices h0 : (cyclicShiftRank3.expandWord (0 :: rest')).IsCubefreeWord by
      rw [← hsh, expandWord_shiftFin3Word isCyclic_cyclicShiftRank3] at h0
      rcases a with ⟨_ | _ | _ | a, ha⟩
      · exact h0
      · exact (List.isCubefreeWord_map_iff cycSub1_injective).mp h0
      · exact (List.isCubefreeWord_map_iff cycAdd1_injective).mp h0
      · omega
    rw [← isCFI_eq_true_iff, expandWord_map_f3i_cyc]
    refine cyc_cf_check_n (0 :: rest').length hlen' ((0 :: rest').map f3i) ?_
    rw [List.mem_filter]
    refine ⟨mem_wordsLenI _ _ rfl, ?_⟩
    simp only [Bool.and_eq_true, beq_iff_eq, isCFI_eq_true_iff]
    exact ⟨rfl, hu'⟩

/-- `cyclicShiftRank3` is cubefree on `Fin 3`. -/
theorem isCubefree_cyclicShiftRank3 : cyclicShiftRank3.IsCubefree := by
  intro w hw
  by_contra hnot
  rw [List.isCubefreeWord_iff] at hnot
  push Not at hnot
  obtain ⟨u, ⟨pre, post, hdecomp⟩, x, hx, rfl⟩ := hnot
  let s₀ := pre.length
  let p₀ := x.length
  have hp₀_pos : 0 < p₀ := List.length_pos_iff.mpr hx
  have hlen_w : (cyclicShiftRank3.expandWord w).length = 3 * w.length :=
    cyclicShiftRank3.length_expandWord w
  have hbound3 : s₀ + 3 * p₀ ≤ 3 * w.length := by
    rw [← hlen_w, ← hdecomp]
    simp only [List.length_append, s₀, p₀]
    omega
  have heq₀ : ∀ (r : ℕ) (hr : r < 2 * p₀),
      (cyclicShiftRank3.expandWord w)[s₀ + r]'(by rw [hlen_w]; omega) =
        (cyclicShiftRank3.expandWord w)[s₀ + p₀ + r]'(by rw [hlen_w]; omega) := by
    intro r hr
    let mid := x ++ x ++ x
    have hmid_len : mid.length = 3 * p₀ := by simp [mid, p₀]; omega
    have hdecomp' : cyclicShiftRank3.expandWord w = pre ++ mid ++ post := by
      simpa [mid, List.append_assoc] using hdecomp.symm
    have hidx : (cyclicShiftRank3.expandWord w)[s₀ + p₀ + r]'(by rw [hlen_w]; omega) =
        (cyclicShiftRank3.expandWord w)[pre.length + (p₀ + r)]'(by rw [hlen_w]; omega) := by
      congr 1; dsimp [s₀]; omega
    rw [getElem_of_eq_append hdecomp' r (by omega), hidx,
      getElem_of_eq_append hdecomp' (p₀ + r) (by omega)]
    have hmid_eq : mid = x ++ (x ++ x) := by simp [mid, List.append_assoc]
    simp only [hmid_eq]
    have hx_len : x.length = p₀ := rfl
    by_cases hr_lt : r < p₀
    · rw [List.getElem_append_left (by omega),
        List.getElem_append_right (by omega),
        List.getElem_append_left (by rw [hx_len]; omega)]
      congr 1; rw [hx_len]; omega
    · rw [List.getElem_append_right (by omega),
        List.getElem_append_left (by rw [hx_len]; omega),
        List.getElem_append_right (by omega),
        List.getElem_append_right (by rw [hx_len]; omega)]
      congr 1; rw [hx_len]; omega
  by_cases hx3 : p₀ % 3 = 0
  · obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero hx3
    have hq_pos : 0 < q := by omega
    let k := s₀ / 3
    have hk_div : 3 * k + s₀ % 3 = s₀ := Nat.div_add_mod s₀ 3
    have hk3q : k + 3 * q ≤ w.length := by omega
    let y := (w.drop k).take q
    have hy_len : y.length = q := by
      rw [List.length_take, List.length_drop, Nat.min_eq_left (by omega)]
    have hy_ne : y ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hsub_eq : (w.drop k).take (3 * q) = y ++ y ++ y := by
      refine List.ext_getElem (by
        rw [List.length_take, List.length_drop, Nat.min_eq_left (by omega)]
        simp [hy_len]; omega) fun t ht _ ↦ ?_
      rw [List.length_take, List.length_drop, Nat.min_eq_left (by omega)] at ht
      have hblk : ∀ (a b : ℕ) (_ : a < q) (_ : b < 3 * q) (_ : a = b % q),
          w[k + a]'(by omega) = w[k + b]'(by omega) := by
        intro a b ha hb hab
        rcases (by omega : b < q ∨ (q ≤ b ∧ b < 2 * q) ∨ 2 * q ≤ b) with hb0 | ⟨hb1, hb2⟩ | hb3
        · have : a = b := by rw [hab, Nat.mod_eq_of_lt hb0]
          subst this; rfl
        · have : a = b - q := by
            have hb' : b = q + (b - q) := by omega
            have hmod : b % q = (b - q) % q := by
              conv_lhs => rw [hb', Nat.add_mod_left]
            rw [hab, hmod, Nat.mod_eq_of_lt (by omega)]
          subst this
          have hr := heq₀ (3 * (b - q)) (by omega)
          rw [getElem_expandWord_block cyclicShiftRank3 w (by rw [hlen_w]; omega)
              (Nat.mod_lt s₀ (by decide))
              (by omega : s₀ + 3 * (b - q) = 3 * (k + (b - q)) + s₀ % 3),
            getElem_expandWord_block cyclicShiftRank3 w (by rw [hlen_w]; omega)
              (Nat.mod_lt s₀ (by decide))
              (by omega : s₀ + p₀ + 3 * (b - q) = 3 * (k + b) + s₀ % 3)] at hr
          exact add_right_cancel hr
        · have : a = b - 2 * q := by
            have hb' : b = q * 2 + (b - 2 * q) := by omega
            have hmod : b % q = (b - 2 * q) % q := by
              conv_lhs => rw [hb', Nat.mul_add_mod]
            rw [hab, hmod, Nat.mod_eq_of_lt (by omega)]
          subst this
          have hr1 := heq₀ (3 * (b - 2 * q)) (by omega)
          have hr2 := heq₀ (3 * (b - q)) (by omega)
          rw [getElem_expandWord_block cyclicShiftRank3 w (by rw [hlen_w]; omega)
              (Nat.mod_lt s₀ (by decide))
              (by omega : s₀ + 3 * (b - 2 * q) = 3 * (k + (b - 2 * q)) + s₀ % 3),
            getElem_expandWord_block cyclicShiftRank3 w (by rw [hlen_w]; omega)
              (Nat.mod_lt s₀ (by decide))
              (by omega : s₀ + p₀ + 3 * (b - 2 * q) = 3 * (k + (b - q)) + s₀ % 3)] at hr1
          rw [getElem_expandWord_block cyclicShiftRank3 w (by rw [hlen_w]; omega)
              (Nat.mod_lt s₀ (by decide))
              (by omega : s₀ + 3 * (b - q) = 3 * (k + (b - q)) + s₀ % 3),
            getElem_expandWord_block cyclicShiftRank3 w (by rw [hlen_w]; omega)
              (Nat.mod_lt s₀ (by decide))
              (by omega : s₀ + p₀ + 3 * (b - q) = 3 * (k + b) + s₀ % 3)] at hr2
          exact (add_right_cancel hr1).trans (add_right_cancel hr2)
      rw [List.getElem_take, List.getElem_drop]
      by_cases ht1 : t < q
      · rw [List.getElem_append_left (by simp [hy_len]; omega),
          List.getElem_append_left (by simp [hy_len]; omega)]
        simp [y]
      · by_cases ht2 : t < 2 * q
        · rw [List.getElem_append_left (by simp [hy_len]; omega),
            List.getElem_append_right (by simp [hy_len]; omega)]
          simp only [hy_len, y, List.getElem_take, List.getElem_drop]
          exact (hblk (t - q) t (by omega) ht (by
            have ht' : t = q + (t - q) := by omega
            have hmod : t % q = (t - q) % q := by conv_lhs => rw [ht', Nat.add_mod_left]
            rw [hmod, Nat.mod_eq_of_lt (by omega)])).symm
        · rw [List.getElem_append_right (by simp [hy_len]; omega)]
          simp only [List.length_append, hy_len, y, List.getElem_take, List.getElem_drop]
          exact (hblk (t - (q + q)) t (by omega) ht (by
            have ht' : t = q * 2 + (t - (q + q)) := by omega
            have hmod : t % q = (t - (q + q)) % q := by conv_lhs => rw [ht', Nat.mul_add_mod]
            rw [hmod, Nat.mod_eq_of_lt (by omega)])).symm
    exact hw (y ++ y ++ y)
      (hsub_eq ▸ (List.take_prefix _ _).isInfix.trans (List.drop_suffix _ _).isInfix)
      ⟨y, hy_ne, rfl⟩
  · by_cases hp2 : p₀ ≤ 2
    · let k := s₀ / 3
      let m := min 4 (w.length - k)
      let u_sub := (w.drop k).take m
      have hdiv : 3 * k + s₀ % 3 = s₀ := Nat.div_add_mod s₀ 3
      have hu_cf : u_sub.IsCubefreeWord :=
        hw.of_infix ((List.take_prefix m _).isInfix.trans (List.drop_suffix k w).isInfix)
      have himg_cf := cyclicShiftRank3_cf4 u_sub (by simp [u_sub, m]) hu_cf
      have hu_len : u_sub.length = m := by
        rw [List.length_take, List.length_drop, Nat.min_eq_left (Nat.min_le_right 4 _)]
      have hslice := drop_take_expandWord cyclicShiftRank3 w k m
      have hsub_len : s₀ % 3 + 3 * p₀ ≤ 3 * m := by
        rcases le_total 4 (w.length - k) with h4 | h4
        · dsimp only [m]; rw [Nat.min_eq_left h4]; omega
        · dsimp only [m]; rw [Nat.min_eq_right h4, Nat.mul_sub_left_distrib]; omega
      have hcube_eq : ((cyclicShiftRank3.expandWord u_sub).drop (s₀ % 3)).take (3 * p₀) =
          x ++ x ++ x := by
        rw [← hslice, List.drop_take, List.drop_drop, hdiv,
          List.take_take, Nat.min_eq_left (by omega), ← hdecomp]
        have h1 : (pre ++ (x ++ x ++ x ++ post)).drop s₀ = (x ++ x ++ x) ++ post := by
          dsimp [s₀]; rw [List.drop_left, List.append_assoc]
        have h2 : (pre ++ (x ++ x ++ x) ++ post).drop s₀ = (x ++ x ++ x) ++ post := by
          simpa [List.append_assoc] using h1
        rw [h2, show 3 * p₀ = (x ++ x ++ x).length by simp [p₀]; omega, List.take_left]
      exact himg_cf (x ++ x ++ x)
        (hcube_eq ▸ (List.take_prefix _ _).isInfix.trans (List.drop_suffix _ _).isInfix)
        ⟨x, hx, rfl⟩
    · obtain ⟨k, hk1, hk_lt, hwk1, hwk2⟩ :=
        cyclicShiftRank3_triple_eq hx3 (by omega) (by omega) (fun t ht ↦ heq₀ t (by omega))
      let c := w[k]'(by omega)
      have h3_eq : (w.drop (k - 1)).take 3 = [c] ++ [c] ++ [c] := by
        refine List.ext_getElem (by
          rw [List.length_take, List.length_drop, Nat.min_eq_left (by omega)]; rfl) fun r hr _ ↦ ?_
        rw [List.length_take, List.length_drop, Nat.min_eq_left (by omega)] at hr
        rw [List.getElem_take, List.getElem_drop]
        rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2) with rfl | rfl | rfl
        · simpa [c] using hwk1
        · simp [c, show k - 1 + 1 = k by omega]
        · simpa [c, show k - 1 + 2 = k + 1 by omega] using hwk2.symm
      exact hw ([c] ++ [c] ++ [c])
        (h3_eq ▸ (List.take_prefix _ _).isInfix.trans (List.drop_suffix _ _).isInfix)
        ⟨[c], by simp, rfl⟩

/-- `cyclicShiftRank3` is a Thue morphism on `Fin 3`. -/
theorem isThue_cyclicShiftRank3 : cyclicShiftRank3.IsThue :=
  ⟨by decide, isCubefree_cyclicShiftRank3, isOverlapFree_cyclicShiftRank3,
    ⟨0, isProlongable_cyclicShiftRank3_zero⟩⟩

/-- Counterexample to the literal rank-`3` overlap-free nonexistence claim: `cyclicShiftRank3`
is a `3`-uniform overlap-free Thue morphism on `Fin 3` (which fails only weak squarefreeness). -/
theorem proposition2_counterexample_rank3 :
    cyclicShiftRank3.IsOverlapFree ∧ cyclicShiftRank3.IsThue :=
  ⟨isOverlapFree_cyclicShiftRank3, isThue_cyclicShiftRank3⟩

private def checkNorm3 (b0 b1 b2 : Bool) : Bool :=
  let r0 : List (Fin 3) := [0, bitShiftFin3 0 b0, 0]
  let r1 : List (Fin 3) := [1, bitShiftFin3 1 b1, 1]
  let r2 : List (Fin 3) := [2, bitShiftFin3 2 b2, 2]
  let i1 := (r0 ++ r1 ++ r2).map f3i
  let i2 := (r0 ++ r2 ++ r1).map f3i
  let i3 := (r2 ++ r0 ++ r1).map f3i
  let i4 := (r1 ++ r2 ++ r0).map f3i
  (isOFI i1 && isWSFI i1) && (isOFI i2 && isWSFI i2) &&
    (isOFI i3 && isWSFI i3) && (isOFI i4 && isWSFI i4)

private lemma checkNorm3_false : ∀ b0 b1 b2 : Bool, checkNorm3 b0 b1 b2 = false := by decide

/-- Repaired rank-`3` theorem over `Fin 3`: no `3`-uniform morphism is both weakly squarefree and
overlap-free. -/
theorem proposition2_repaired_rank3_fin3 (φ : TauCeti.UniformMorphism 3 (Fin 3)) :
    ¬ (φ.IsWeaklySquarefree ∧ φ.IsOverlapFree) := by
  rintro ⟨hws, hov⟩
  obtain ⟨hbij, _⟩ := lemma23_uniform φ hov
  let σ : Equiv.Perm (Fin 3) := Equiv.ofBijective (fun a ↦ φ.block a 0) hbij
  let ψ := permLeft σ.symm φ
  have hψ_ws : ψ.IsWeaklySquarefree := isWeaklySquarefree_permLeft σ.symm hws
  have hψ_ov : ψ.IsOverlapFree := isOverlapFree_permLeft σ.symm hov
  have hψ0 : ∀ a : Fin 3, ψ.block a 0 = a := fun a ↦ σ.symm_apply_apply a
  have hψ2 : ∀ a : Fin 3, ψ.block a 2 = a := fun a ↦
    (lemma25_uniform ψ hψ_ws hψ_ov a).symm.trans (hψ0 a)
  have hψ1 : ∀ a : Fin 3, ψ.block a 1 ≠ a := by
    intro a heq
    have hw_aa : ([a] : List (Fin 3)).IsWeaklySquarefreeWord :=
      List.isWeaklySquarefreeWord_singleton a
    have himg := hψ_ws [a] hw_aa
    rw [ψ.expandWord_singleton, wordBlock_three_eq, hψ0, heq, hψ2] at himg
    exact himg [a, a] ⟨[], [a], rfl⟩ ⟨a, [], rfl⟩
  let b0 := decide (ψ.block 0 1 = 0 + 2)
  let b1 := decide (ψ.block 1 1 = 1 + 2)
  let b2 := decide (ψ.block 2 1 = 2 + 2)
  have hwb0 : ψ.wordBlock 0 = [0, bitShiftFin3 0 b0, 0] := by
    rw [wordBlock_three_eq, hψ0 0, ← eq_bitShiftFin3_of_ne 0 _ (hψ1 0), hψ2 0]
  have hwb1 : ψ.wordBlock 1 = [1, bitShiftFin3 1 b1, 1] := by
    rw [wordBlock_three_eq, hψ0 1, ← eq_bitShiftFin3_of_ne 1 _ (hψ1 1), hψ2 1]
  have hwb2 : ψ.wordBlock 2 = [2, bitShiftFin3 2 b2, 2] := by
    rw [wordBlock_three_eq, hψ0 2, ← eq_bitShiftFin3_of_ne 2 _ (hψ1 2), hψ2 2]
  have hexp1 : ψ.expandWord [0, 1, 2] =
      [0, bitShiftFin3 0 b0, 0] ++ [1, bitShiftFin3 1 b1, 1] ++ [2, bitShiftFin3 2 b2, 2] := by
    simp only [ψ.expandWord_cons, ψ.expandWord_nil, List.append_nil, hwb0, hwb1, hwb2,
      List.append_assoc]
  have hexp2 : ψ.expandWord [0, 2, 1] =
      [0, bitShiftFin3 0 b0, 0] ++ [2, bitShiftFin3 2 b2, 2] ++ [1, bitShiftFin3 1 b1, 1] := by
    simp only [ψ.expandWord_cons, ψ.expandWord_nil, List.append_nil, hwb0, hwb1, hwb2,
      List.append_assoc]
  have hexp3 : ψ.expandWord [2, 0, 1] =
      [2, bitShiftFin3 2 b2, 2] ++ [0, bitShiftFin3 0 b0, 0] ++ [1, bitShiftFin3 1 b1, 1] := by
    simp only [ψ.expandWord_cons, ψ.expandWord_nil, List.append_nil, hwb0, hwb1, hwb2,
      List.append_assoc]
  have hexp4 : ψ.expandWord [1, 2, 0] =
      [1, bitShiftFin3 1 b1, 1] ++ [2, bitShiftFin3 2 b2, 2] ++ [0, bitShiftFin3 0 b0, 0] := by
    simp only [ψ.expandWord_cons, ψ.expandWord_nil, List.append_nil, hwb0, hwb1, hwb2,
      List.append_assoc]
  have htrue : checkNorm3 b0 b1 b2 = true := by
    simp only [checkNorm3, Bool.and_eq_true, isOFI_eq_true_iff, isWSFI_eq_true_iff,
      ← hexp1, ← hexp2, ← hexp3, ← hexp4]
    exact ⟨⟨⟨⟨hψ_ov [0, 1, 2] ((isOFI_eq_true_iff [0, 1, 2]).mp (by decide)),
      hψ_ws [0, 1, 2] ((isWSFI_eq_true_iff [0, 1, 2]).mp (by decide))⟩,
      hψ_ov [0, 2, 1] ((isOFI_eq_true_iff [0, 2, 1]).mp (by decide)),
      hψ_ws [0, 2, 1] ((isWSFI_eq_true_iff [0, 2, 1]).mp (by decide))⟩,
      hψ_ov [2, 0, 1] ((isOFI_eq_true_iff [2, 0, 1]).mp (by decide)),
      hψ_ws [2, 0, 1] ((isWSFI_eq_true_iff [2, 0, 1]).mp (by decide))⟩,
      hψ_ov [1, 2, 0] ((isOFI_eq_true_iff [1, 2, 0]).mp (by decide)),
      hψ_ws [1, 2, 0] ((isWSFI_eq_true_iff [1, 2, 0]).mp (by decide))⟩
  exact Bool.false_ne_true ((checkNorm3_false b0 b1 b2).symm.trans htrue)

/-- Repaired rank-`3` theorem over any three-letter alphabet `α`: no `3`-uniform morphism is both
weakly squarefree and overlap-free. -/
theorem proposition2_repaired_rank3 {α : Type*} [Fintype α]
    (hcard : Fintype.card α = 3) (φ : TauCeti.UniformMorphism 3 α) :
    ¬ (φ.IsWeaklySquarefree ∧ φ.IsOverlapFree) := by
  classical
  let e := Fintype.equivFinOfCardEq hcard
  rintro ⟨hws, hov⟩
  exact proposition2_repaired_rank3_fin3 (mapUniformMorphism e φ)
    ⟨(isWeaklySquarefree_mapUniformMorphism e φ).mpr hws,
     (isOverlapFree_mapUniformMorphism e φ).mpr hov⟩

/-- `phi4` is not weakly squarefree since `phi4.wordBlock 0 = [0, 1, 1, 0]` is a weak square. -/
theorem not_isWeaklySquarefree_phi4 : ¬ phi4.IsWeaklySquarefree :=
  remark_phi4_not_squarefree_not_weaklySquarefree.2

/-- Counterexample to the literal rank-`4` overlap-free nonexistence claim: `phi4` is a
`4`-uniform overlap-free Thue morphism on `Fin 3` (failing only weak squarefreeness). -/
theorem proposition3_counterexample_rank4 : phi4.IsOverlapFree ∧ phi4.IsThue :=
  ⟨isOverlapFree_phi4, theorem4_phi4⟩

private def checkNorm4 (b0 c0 b1 c1 b2 c2 : Bool) : Bool :=
  let r0 : List (Fin 3) := [0, bitShiftFin3 0 b0, bitShiftFin3 0 c0, 0]
  let r1 : List (Fin 3) := [1, bitShiftFin3 1 b1, bitShiftFin3 1 c1, 1]
  let r2 : List (Fin 3) := [2, bitShiftFin3 2 b2, bitShiftFin3 2 c2, 2]
  let checkPair (u v : List (Fin 3)) :=
    let uv := (u ++ v).map f3i
    isOFI uv && isWSFI uv
  checkPair r0 r1 && checkPair r1 r0 && checkPair r0 r2 &&
    checkPair r2 r0 && checkPair r1 r2 && checkPair r2 r1

private lemma checkNorm4_false :
    ∀ b0 c0 b1 c1 b2 c2 : Bool, checkNorm4 b0 c0 b1 c1 b2 c2 = false := by decide

/-- Repaired rank-`4` theorem over `Fin 3`: no `4`-uniform morphism is both weakly squarefree and
overlap-free. -/
theorem proposition3_repaired_rank4_fin3 (φ : TauCeti.UniformMorphism 4 (Fin 3)) :
    ¬ (φ.IsWeaklySquarefree ∧ φ.IsOverlapFree) := by
  rintro ⟨hws, hov⟩
  obtain ⟨hbij, _⟩ := lemma23_uniform φ hov
  let σ : Equiv.Perm (Fin 3) := Equiv.ofBijective (fun a ↦ φ.block a 0) hbij
  let ψ := permLeft σ.symm φ
  have hψ_ws : ψ.IsWeaklySquarefree := isWeaklySquarefree_permLeft σ.symm hws
  have hψ_ov : ψ.IsOverlapFree := isOverlapFree_permLeft σ.symm hov
  have hψ0 : ∀ a : Fin 3, ψ.block a 0 = a := fun a ↦ σ.symm_apply_apply a
  have hψ3 : ∀ a : Fin 3, ψ.block a 3 = a := fun a ↦
    (lemma25_uniform ψ hψ_ws hψ_ov a).symm.trans (hψ0 a)
  have hψ1 : ∀ a : Fin 3, ψ.block a 1 ≠ a := by
    intro a heq
    have himg := hψ_ws [a] (List.isWeaklySquarefreeWord_singleton a)
    rw [ψ.expandWord_singleton, wordBlock_four_eq, hψ0, heq] at himg
    exact himg [a, a] ⟨[], [ψ.block a 2, ψ.block a 3], rfl⟩ ⟨a, [], rfl⟩
  have hψ2 : ∀ a : Fin 3, ψ.block a 2 ≠ a := by
    intro a heq
    have himg := hψ_ws [a] (List.isWeaklySquarefreeWord_singleton a)
    rw [ψ.expandWord_singleton, wordBlock_four_eq, heq, hψ3] at himg
    exact himg [a, a] ⟨[ψ.block a 0, ψ.block a 1], [], rfl⟩ ⟨a, [], rfl⟩
  let b0 := decide (ψ.block 0 1 = 0 + 2)
  let c0 := decide (ψ.block 0 2 = 0 + 2)
  let b1 := decide (ψ.block 1 1 = 1 + 2)
  let c1 := decide (ψ.block 1 2 = 1 + 2)
  let b2 := decide (ψ.block 2 1 = 2 + 2)
  let c2 := decide (ψ.block 2 2 = 2 + 2)
  have hwb0 : ψ.wordBlock 0 = [0, bitShiftFin3 0 b0, bitShiftFin3 0 c0, 0] := by
    rw [wordBlock_four_eq, hψ0 0, ← eq_bitShiftFin3_of_ne 0 _ (hψ1 0),
      ← eq_bitShiftFin3_of_ne 0 _ (hψ2 0), hψ3 0]
  have hwb1 : ψ.wordBlock 1 = [1, bitShiftFin3 1 b1, bitShiftFin3 1 c1, 1] := by
    rw [wordBlock_four_eq, hψ0 1, ← eq_bitShiftFin3_of_ne 1 _ (hψ1 1),
      ← eq_bitShiftFin3_of_ne 1 _ (hψ2 1), hψ3 1]
  have hwb2 : ψ.wordBlock 2 = [2, bitShiftFin3 2 b2, bitShiftFin3 2 c2, 2] := by
    rw [wordBlock_four_eq, hψ0 2, ← eq_bitShiftFin3_of_ne 2 _ (hψ1 2),
      ← eq_bitShiftFin3_of_ne 2 _ (hψ2 2), hψ3 2]
  have hp : ∀ (x y : Fin 3), x ≠ y →
      isOFI ((ψ.wordBlock x ++ ψ.wordBlock y).map f3i) = true ∧
        isWSFI ((ψ.wordBlock x ++ ψ.wordBlock y).map f3i) = true := by
    intro x y hxy
    have hof : ([x, y] : List (Fin 3)).IsOverlapFreeWord := by
      rw [← isOFI_eq_true_iff [x, y]]; revert x y hxy; decide
    have hws_xy : ([x, y] : List (Fin 3)).IsWeaklySquarefreeWord := by
      rw [← isWSFI_eq_true_iff [x, y]]; revert x y hxy; decide
    rw [isOFI_eq_true_iff, isWSFI_eq_true_iff]
    have h1 := hψ_ov [x, y] hof
    have h2 := hψ_ws [x, y] hws_xy
    rw [ψ.expandWord_cons, ψ.expandWord_singleton] at h1 h2
    exact ⟨h1, h2⟩
  have htrue : checkNorm4 b0 c0 b1 c1 b2 c2 = true := by
    simp only [checkNorm4, Bool.and_eq_true, ← hwb0, ← hwb1, ← hwb2]
    exact ⟨⟨⟨⟨⟨hp 0 1 (by decide), hp 1 0 (by decide)⟩, hp 0 2 (by decide)⟩,
      hp 2 0 (by decide)⟩, hp 1 2 (by decide)⟩, hp 2 1 (by decide)⟩
  exact Bool.false_ne_true ((checkNorm4_false b0 c0 b1 c1 b2 c2).symm.trans htrue)

/-- Repaired rank-`4` theorem over any three-letter alphabet `α`: no `4`-uniform morphism is both
weakly squarefree and overlap-free. -/
theorem proposition3_repaired_rank4 {α : Type*} [Fintype α]
    (hcard : Fintype.card α = 3) (φ : TauCeti.UniformMorphism 4 α) :
    ¬ (φ.IsWeaklySquarefree ∧ φ.IsOverlapFree) := by
  classical
  let e := Fintype.equivFinOfCardEq hcard
  rintro ⟨hws, hov⟩
  exact proposition3_repaired_rank4_fin3 (mapUniformMorphism e φ)
    ⟨(isWeaklySquarefree_mapUniformMorphism e φ).mpr hws,
     (isOverlapFree_mapUniformMorphism e φ).mpr hov⟩

private lemma toList_pow_toEnd_length {L : ℕ} {α : Type*} (φ : TauCeti.UniformMorphism L α)
    (a : α) (n : ℕ) : ((φ.toEnd ^ n) (.of a)).toList.length = L ^ n := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', Monoid.End.coe_mul, Function.comp_apply,
      ← FreeMonoid.ofList_toList ((φ.toEnd ^ m) (.of a))]
    change (FreeMonoid.wordMap φ.toEnd ((φ.toEnd ^ m) (.of a)).toList).length = L ^ (m + 1)
    rw [φ.wordMap_toEnd, φ.length_expandWord, ih, pow_succ']

/-- No ternary uniform morphism of positive rank `< 5` is both weakly squarefree and a Thue
morphism (covering rank `1` via unbounded iterate length and ranks `2, 3, 4` via Propositions
1–3). -/
theorem theorem6_no_rank_lt_five {α : Type*} [Fintype α]
    (hcard : Fintype.card α = 3) (L : ℕ) [NeZero L] (hL : L < 5)
    (φ : TauCeti.UniformMorphism L α) :
    ¬ (FreeMonoid.IsWeaklySquarefreeMorphism φ.toEnd ∧ FreeMonoid.IsThueMorphism φ.toEnd) := by
  rcases L with _ | _ | _ | _ | _ | L
  · exact absurd rfl (NeZero.ne 0)
  · rintro ⟨_, _, _, a, ha⟩
    obtain ⟨n, hn⟩ := ha.2 2
    rw [toList_pow_toEnd_length] at hn
    simp at hn
  · rintro ⟨_, _, hov, _⟩
    exact proposition1_rank2 hcard φ (φ.isOverlapFree_iff_toEnd.mpr hov)
  · rintro ⟨hws, _, hov, _⟩
    exact proposition2_repaired_rank3 hcard φ
      ⟨φ.isWeaklySquarefree_iff_toEnd.mpr hws, φ.isOverlapFree_iff_toEnd.mpr hov⟩
  · rintro ⟨hws, _, hov, _⟩
    exact proposition3_repaired_rank4 hcard φ
      ⟨φ.isWeaklySquarefree_iff_toEnd.mpr hws, φ.isOverlapFree_iff_toEnd.mpr hov⟩
  · omega

/-- Uniform-morphism form of `theorem6_no_rank_lt_five` for all positive ranks `L < 5`. -/
theorem theorem6_uniform_no_rank_lt_five {α : Type*} [Fintype α]
    (hcard : Fintype.card α = 3) (L : ℕ) [NeZero L] (hL5 : L < 5)
    (φ : TauCeti.UniformMorphism L α) : ¬ (φ.IsWeaklySquarefree ∧ φ.IsThue) := by
  rintro ⟨hws, hth⟩
  exact theorem6_no_rank_lt_five hcard L hL5 φ
    ⟨φ.isWeaklySquarefree_iff_toEnd.mp hws, φ.isThue_iff_toEnd.mp hth⟩

/-- Over any alphabet with at most `2` letters, every cubefree and weakly squarefree word has
length at most `5`. -/
theorem lemma26_binary_bound {α : Type*} [Fintype α] (hcard : Fintype.card α ≤ 2)
    {w : List α} (hc : w.IsCubefreeWord) (hws : w.IsWeaklySquarefreeWord) : w.length ≤ 5 :=
  List.length_le_five_of_isCubefreeWord_of_isWeaklySquarefreeWord hcard hc hws

/-- Over any alphabet with at most `2` letters, no free-monoid endomorphism is both weakly
squarefree and a Thue morphism. -/
theorem theorem7_binary_no_weakly_squarefree_thue {α : Type*} [Fintype α]
    (hcard : Fintype.card α ≤ 2) (σ : Monoid.End (FreeMonoid α)) :
    ¬ (FreeMonoid.IsWeaklySquarefreeMorphism σ ∧ FreeMonoid.IsThueMorphism σ) := by
  rintro ⟨hws, hcb, _, a, hprol⟩
  have hiter : ∀ m : ℕ,
      ((σ ^ m) (.of a)).toList.IsCubefreeWord ∧
        ((σ ^ m) (.of a)).toList.IsWeaklySquarefreeWord := by
    intro m
    induction m with
    | zero =>
      simpa using And.intro (List.isCubefreeWord_singleton a)
        (List.isWeaklySquarefreeWord_singleton a)
    | succ m ih =>
      have hstep : ((σ ^ (m + 1)) (.of a)).toList =
          FreeMonoid.wordMap σ ((σ ^ m) (.of a)).toList := by
        rw [pow_succ', Monoid.End.coe_mul, Function.comp_apply,
          ← FreeMonoid.ofList_toList ((σ ^ m) (.of a))]
        rfl
      rw [hstep]
      exact ⟨hcb _ ih.1, hws _ ih.2⟩
  obtain ⟨n, hn⟩ := hprol.2 6
  have hle := lemma26_binary_bound hcard (hiter n).1 (hiter n).2
  omega

end Section7LowRankMorphisms

end Papers.arxiv_1505_00019
