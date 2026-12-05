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
public import Papers.arxiv_1505_00019.Rank11Classification

/-!
# Optimal Ranks of Ternary Repetition-Avoiding Uniform Morphisms

This module formalizes Theorems 9, 10, and 11 from Section 9 ("Leech's morphism and optimal
ranks") of Boris Zolotov, *"Another Solution to the Thue Problem of Non-Repeating Words"*
(`arXiv:1505.00019v1`), together with rank-`1` counterexamples and alphabet-polymorphic
three-letter lifts:

1. **Rank-`1` counterexample (`idMorphism1_counterexample_rank1`)**: under Section 3's definition
   of `L`-uniform morphisms for all positive integers `L ≥ 1`, the `1`-uniform identity morphism
   `idMorphism1` (`0 ↦ 0`, `1 ↦ 1`, `2 ↦ 2`) is squarefree, cubefree, overlap-free, and cyclic
   (though not a Thue morphism, as it lacks an infinite fixed point), refuting the literal `< 11`
   and `< 13` rank claims in Theorems 9–11 unless `2 ≤ L` (or `IsThueMorphism`) is assumed.
2. **Theorem 9 (`theorem9_no_squarefree_lt_11`, `theorem9_iff_mem_appendixBRank11`,
   `theorem9_card_rank11`, `theorem9_card_rank11_fin3`)**:
   - for `2 ≤ L < 11`, no `L`-uniform morphism on a three-letter alphabet is squarefree;
   - at `L = 11` on `Fin 3`, `φ.IsSquarefree ↔ blockTriple φ ∈ appendixBRank11`, so every rank-`11`
     squarefree ternary morphism lies in the two-generator symmetry orbit of `rank11Gen1` and
     `rank11Gen2` (`proposition_rank11_classification`);
   - over any three-letter alphabet `α`, there are `144` squarefree `11`-uniform morphisms.
3. **Theorem 10 (`theorem10_no_cyclic_squarefree_lt_13`,
   `theorem10_thue_no_cyclic_squarefree_lt_13`)**: for `2 ≤ L < 13` (and for all positive `L < 13`
   when `IsThueMorphism` is also required), no `L`-uniform ternary morphism is both cyclic and
   squarefree, establishing optimality of Leech's rank `13`.
4. **Theorem 11 (`theorem11_no_sf_cf_of_lt_13`, `theorem11_thue_no_sf_cf_of_lt_13`)**: for
   `2 ≤ L < 13` (and for all positive `L < 13` when `IsThueMorphism` is also required), no
   `L`-uniform morphism on a three-letter alphabet is simultaneously squarefree, cubefree, and
   overlap-free (or even simultaneously squarefree and overlap-free).

## Main declarations

- `idMorphism1_isSquarefree`, `idMorphism1_isCubefree`, `idMorphism1_isOverlapFree`,
  `idMorphism1_isCyclic`, `idMorphism1_counterexample_rank1`.
- `theorem9_no_squarefree_lt_11_fin3`, `theorem9_no_squarefree_lt_11`,
  `theorem9_thue_no_squarefree_lt_11`, `theorem9_iff_mem_appendixBRank11`,
  `proposition_rank11_classification`, `theorem9_card_rank11_fin3`, `theorem9_card_rank11`.
- `theorem10_no_cyclic_squarefree_lt_13`, `theorem10_thue_no_cyclic_squarefree_lt_13`.
- `theorem11_no_sf_of_lt_13_fin3`, `theorem11_no_sf_cf_of_lt_13_fin3`,
  `theorem11_no_sf_cf_of_lt_13`, `theorem11_thue_no_sf_cf_of_lt_13`.

## Source correspondence

- **Section 9, Theorem 9** — `idMorphism1_counterexample_rank1`, `theorem9_no_squarefree_lt_11`,
  `theorem9_iff_mem_appendixBRank11`, `theorem9_card_rank11_fin3`, `theorem9_card_rank11`.
- **Section 9, Proposition** — `proposition_rank11_classification`.
- **Section 9, Theorem 10** — `theorem10_no_cyclic_squarefree_lt_13`,
  `theorem10_thue_no_cyclic_squarefree_lt_13`.
- **Section 9, Theorem 11** — `theorem11_no_sf_cf_of_lt_13`, `theorem11_thue_no_sf_cf_of_lt_13`.
-/

public section

namespace Papers.arxiv_1505_00019

open scoped Papers.arxiv_1505_00019

/-! ### 1. Rank-`1` counterexample (`idMorphism1`) -/

section Rank1Counterexample

private lemma expandWord_idMorphism1 (w : List (Fin 3)) : idMorphism1.expandWord w = w := by
  induction w with
  | nil => simp
  | cons a u ih => simp [ih]

/-- `idMorphism1` (`L = 1`) is squarefree on `Fin 3`. -/
theorem idMorphism1_isSquarefree : idMorphism1.IsSquarefree := by
  intro w hw; rwa [expandWord_idMorphism1]

/-- `idMorphism1` (`L = 1`) is cubefree on `Fin 3`. -/
theorem idMorphism1_isCubefree : idMorphism1.IsCubefree := by
  intro w hw; rwa [expandWord_idMorphism1]

/-- `idMorphism1` (`L = 1`) is overlap-free on `Fin 3`. -/
theorem idMorphism1_isOverlapFree : idMorphism1.IsOverlapFree := by
  intro w hw; rwa [expandWord_idMorphism1]

/-- `idMorphism1` (`L = 1`) is cyclic on `Fin 3`. -/
theorem idMorphism1_isCyclic : IsCyclic idMorphism1 :=
  isCyclic_iff_block.mpr (by decide)

/-- Counterexample at rank `L = 1` to the literal `< 11` / `< 13` lower bounds in Section 9
Theorems 9–11 when `2 ≤ L` (or `IsThue` / `IsThueMorphism`) is omitted: `idMorphism1` is
`1`-uniform, squarefree, cubefree, overlap-free, and cyclic, yet neither `idMorphism1` nor
`idMorphism1.toEnd` is a Thue morphism. -/
theorem idMorphism1_counterexample_rank1 :
    idMorphism1.IsSquarefree ∧ idMorphism1.IsCubefree ∧ idMorphism1.IsOverlapFree ∧
      IsCyclic idMorphism1 ∧ ¬ idMorphism1.IsThue ∧
      ¬ FreeMonoid.IsThueMorphism idMorphism1.toEnd := by
  refine ⟨idMorphism1_isSquarefree, idMorphism1_isCubefree, idMorphism1_isOverlapFree,
    idMorphism1_isCyclic, fun h ↦ absurd h.1 (by decide), ?_⟩
  intro hth
  exact absurd (idMorphism1.isThue_iff_toEnd.mpr hth).1 (by decide)

end Rank1Counterexample

/-! ### 2. Sound squarefree word and triple enumerators -/

section SquarefreeEnumerators

private def fin3ToInt : Fin 3 → Int
  | 0 => 0
  | 1 => 1
  | 2 => 2

private def intToFin3 : Int → Fin 3
  | 0 => 0
  | 1 => 1
  | _ => 2

private lemma fin3ToInt_injective : Function.Injective fin3ToInt := by decide

private lemma intToFin3_fin3ToInt : ∀ a : Fin 3, intToFin3 (fin3ToInt a) = a := by decide

private def eqPrefInt : ℕ → List Int → List Int → Bool
  | 0, _, _ => true
  | _ + 1, [], _ => false
  | _ + 1, _, [] => false
  | m + 1, x :: xs, y :: ys => (x == y) && eqPrefInt m xs ys

private lemma eqPrefInt_eq_true_iff :
    ∀ (m : ℕ) (u v : List Int),
      eqPrefInt m u v = true ↔ m ≤ u.length ∧ m ≤ v.length ∧ u.take m = v.take m
  | 0, u, v => by simp [eqPrefInt]
  | m + 1, [], v => by simp [eqPrefInt]
  | m + 1, x :: xs, [] => by simp [eqPrefInt]
  | m + 1, x :: xs, y :: ys => by
    simp only [eqPrefInt, Bool.and_eq_true, beq_iff_eq, eqPrefInt_eq_true_iff m xs ys,
      List.length_cons, List.take_succ_cons, List.cons.injEq]
    constructor
    · rintro ⟨rfl, h1, h2, h3⟩
      exact ⟨Nat.succ_le_succ h1, Nat.succ_le_succ h2, rfl, h3⟩
    · rintro ⟨h1, h2, rfl, h3⟩
      exact ⟨rfl, Nat.le_of_succ_le_succ h1, Nat.le_of_succ_le_succ h2, h3⟩

private def hasPrefSqGo (xs : List Int) (k : ℕ) (mid oddTail : List Int) : Bool :=
  match oddTail with
  | [] => false
  | [_] => eqPrefInt k xs mid
  | _ :: _ :: zs => eqPrefInt k xs mid || hasPrefSqGo xs (k + 1) mid.tail zs

private def hasPrefSq : List Int → Bool
  | [] => false
  | x :: ys => hasPrefSqGo (x :: ys) 1 ys ys

private def isSFInt : List Int → Bool
  | [] => true
  | x :: xs => !hasPrefSq (x :: xs) && isSFInt xs

/-- Check only prefixes of `u ++ v` starting inside `u`, assuming `v` is already squarefree! -/
private def isSFAppendInt : List Int → List Int → Bool
  | [], _ => true
  | x :: xs, v => !hasPrefSq ((x :: xs) ++ v) && isSFAppendInt xs v

private lemma hasPrefSqGo_converse (xs : List Int) :
    ∀ (oddTail mid : List Int) (k : ℕ),
      0 < k → mid = xs.drop k → oddTail = xs.drop (2 * k - 1) →
      hasPrefSqGo xs k mid oddTail = true →
      ∃ m : ℕ, k ≤ m ∧ 2 * m ≤ xs.length ∧ xs.take m = (xs.drop m).take m
  | [], _, _, _, _, _, h => by simp [hasPrefSqGo] at h
  | [_], mid, k, hk, hmid, hodd, h => by
    have hlen : xs.length = 2 * k := by
      have := congrArg List.length hodd
      simp only [List.length_cons, List.length_nil, List.length_drop] at this; omega
    rw [hasPrefSqGo, eqPrefInt_eq_true_iff, hmid] at h
    exact ⟨k, le_rfl, by omega, h.2.2⟩
  | _ :: _ :: zs, mid, k, hk, hmid, hodd, h => by
    rw [hasPrefSqGo, Bool.or_eq_true] at h
    rcases h with h1 | h2
    · rw [eqPrefInt_eq_true_iff, hmid, List.length_drop] at h1
      exact ⟨k, le_rfl, by omega, h1.2.2⟩
    · have hzs : zs = xs.drop (2 * (k + 1) - 1) := by
        have hd := congrArg (List.drop 2) hodd
        rwa [List.drop_drop, show 2 * k - 1 + 2 = 2 * (k + 1) - 1 by omega] at hd
      have hmt : mid.tail = xs.drop (k + 1) := by
        rw [← List.drop_one, hmid, List.drop_drop, add_comm k 1]
      obtain ⟨m, hkm, hm2, heq⟩ :=
        hasPrefSqGo_converse xs zs mid.tail (k + 1) (by omega) hmt hzs h2
      exact ⟨m, by omega, hm2, heq⟩

private lemma hasPrefSq_false_of_isSquarefreeWord {w : List (Fin 3)} (hw : w.IsSquarefreeWord) :
    hasPrefSq (w.map fin3ToInt) = false := by
  by_contra htrue
  have ht : hasPrefSq (w.map fin3ToInt) = true := Bool.eq_true_of_not_eq_false htrue
  cases w with
  | nil => simp [hasPrefSq] at ht
  | cons x ys =>
    obtain ⟨m, hm1, hm2, heq⟩ :=
      hasPrefSqGo_converse ((x :: ys).map fin3ToInt) (ys.map fin3ToInt) (ys.map fin3ToInt)
        1 Nat.one_pos rfl rfl ht
    rw [List.length_map] at hm2
    rw [← List.map_take, ← List.map_drop, ← List.map_take] at heq
    have heq' : (x :: ys).take m = ((x :: ys).drop m).take m :=
      List.map_injective_iff.mpr fin3ToInt_injective heq
    let u := (x :: ys).take m
    have hu_ne : u ≠ [] := List.ne_nil_of_length_pos (by simp [u]; omega)
    have hpre : u ++ u <+: x :: ys := by
      refine ⟨(x :: ys).drop (2 * m), ?_⟩
      conv_rhs =>
        rw [← List.take_append_drop m (x :: ys), ← List.take_append_drop m ((x :: ys).drop m),
          List.drop_drop, show m + m = 2 * m by omega, ← heq', ← List.append_assoc]
    exact hw (u ++ u) hpre.isInfix ⟨u, hu_ne, rfl⟩

private lemma isSFAppendInt_of_isSquarefreeWord :
    ∀ {u v : List (Fin 3)}, (u ++ v).IsSquarefreeWord →
      isSFAppendInt (u.map fin3ToInt) (v.map fin3ToInt) = true
  | [], _, _ => rfl
  | x :: xs, v, hw => by
    simp only [List.map_cons, isSFAppendInt, Bool.and_eq_true]
    have hp := hasPrefSq_false_of_isSquarefreeWord hw
    rw [List.cons_append, List.map_cons, List.map_append] at hp
    exact ⟨by simp [hp], isSFAppendInt_of_isSquarefreeWord
      (hw.of_infix (List.suffix_cons x (xs ++ v)).isInfix)⟩

private def sfWordsInt : ℕ → List Int → List (List Int)
  | 0, cur => [cur]
  | k + 1, cur =>
    ([0, 1, 2] : List Int).flatMap fun c ↦
      if hasPrefSq (c :: cur) then [] else sfWordsInt k (c :: cur)

private lemma mem_sfWordsInt_of_isSquarefreeWord :
    ∀ (k : ℕ) (pre cur : List (Fin 3)),
      pre.length = k → (pre ++ cur).IsSquarefreeWord →
        (pre ++ cur).map fin3ToInt ∈ sfWordsInt k (cur.map fin3ToInt)
  | 0, pre, cur, hlen, _ => by
    rw [List.length_eq_zero_iff.mp hlen, List.nil_append, sfWordsInt]
    exact List.mem_singleton_self _
  | k + 1, pre, cur, hlen, hsq => by
    have hdrop : pre.take k ++ [pre[k]'(by omega)] = pre := by
      have h1 := List.take_append_drop k pre
      rw [List.drop_eq_getElem_cons (by omega),
        List.drop_eq_nil_of_le (by omega : pre.length ≤ k + 1)] at h1
      exact h1
    let c := pre[k]'(by omega)
    have hassoc : pre ++ cur = pre.take k ++ (c :: cur) := by
      calc
        pre ++ cur = (pre.take k ++ [c]) ++ cur := by rw [hdrop]
        _ = pre.take k ++ (c :: cur) := by simp
    have hsq' : (pre.take k ++ (c :: cur)).IsSquarefreeWord := hassoc ▸ hsq
    have hnp : hasPrefSq (fin3ToInt c :: cur.map fin3ToInt) = false := by
      have := hasPrefSq_false_of_isSquarefreeWord (hsq'.of_infix (List.suffix_append _ _).isInfix)
      simpa using this
    have ih := mem_sfWordsInt_of_isSquarefreeWord k (pre.take k) (c :: cur)
      (List.length_take_of_le (by omega)) hsq'
    rw [← hassoc] at ih
    rw [sfWordsInt, List.mem_flatMap]
    refine ⟨fin3ToInt c, ?_, ?_⟩
    · exact (by decide : ∀ z : Fin 3, fin3ToInt z ∈ ([0, 1, 2] : List Int)) c
    · rw [hnp]
      simpa using ih

private lemma mem_sfWordsInt_nil {L : ℕ} {w : List (Fin 3)} (hlen : w.length = L)
    (hw : w.IsSquarefreeWord) : w.map fin3ToInt ∈ sfWordsInt L [] := by
  simpa using mem_sfWordsInt_of_isSquarefreeWord L w [] hlen (by simpa using hw)

/-- Fast 2-block check assuming `u` and `v` are already squarefree. -/
private def pair2SFInt (u v : List Int) : Bool :=
  (u.getLast? != v.head?) && (v.getLast? != u.head?) &&
    isSFAppendInt u v && isSFAppendInt v u

/-- Fast 3-block check `u ++ v ++ u` and `v ++ u ++ v` assuming 2-blocks are already squarefree. -/
private def pair3SFInt (u v : List Int) : Bool :=
  isSFAppendInt u (v ++ u) && isSFAppendInt v (u ++ v)

private def tripleSFInt (b0 b1 b2 : List Int) : Bool :=
  pair2SFInt b1 b2 && pair3SFInt b1 b2 &&
    isSFAppendInt b0 (b1 ++ b2) && isSFAppendInt b0 (b2 ++ b1) &&
    isSFAppendInt b1 (b0 ++ b2) && isSFAppendInt b1 (b2 ++ b0) &&
    isSFAppendInt b2 (b0 ++ b1) && isSFAppendInt b2 (b1 ++ b0)

private lemma isSquarefreeWord_aba :
    ∀ x y : Fin 3, x ≠ y → ([x, y, x] : List (Fin 3)).IsSquarefreeWord := by
  intro x y hxy
  rw [← List.isSquarefreeFast_eq_true_iff]
  revert x y hxy
  decide

private lemma isSquarefreeWord_abc :
    ∀ x y z : Fin 3, x ≠ y → y ≠ z → ([x, y, z] : List (Fin 3)).IsSquarefreeWord := by
  intro x y z hxy hyz
  rw [← List.isSquarefreeFast_eq_true_iff]
  revert x y z hxy hyz
  decide

private lemma getLast?_ne_head?_int {u v : List (Fin 3)}
    (hu : u ≠ []) (hv : v ≠ []) (hsf : (u ++ v).IsSquarefreeWord) :
    (u.map fin3ToInt).getLast? ≠ (v.map fin3ToInt).head? := by
  rw [List.getLast?_map, List.head?_map, List.getLast?_eq_some_getLast hu,
    List.head?_eq_some_head hv, Option.map_some, Option.map_some, ne_eq, Option.some.injEq,
    fin3ToInt_injective.eq_iff]
  intro heq
  let c := u.getLast hu
  have hu_eq : u = u.dropLast ++ [c] := (List.dropLast_append_getLast hu).symm
  have hv_eq : v = c :: v.tail := by
    conv_lhs => rw [← List.cons_head_tail hv, ← heq]
  have hinf : [c, c] <:+: u ++ v := by
    refine ⟨u.dropLast, v.tail, ?_⟩
    conv_rhs => rw [hu_eq, hv_eq]
    simp
  exact hsf [c, c] hinf ⟨[c], by simp, rfl⟩

private lemma pair2SFInt_of_isSquarefree {L : ℕ} [NeZero L]
    {φ : TauCeti.UniformMorphism L (Fin 3)} (hsf : φ.IsSquarefree) {a b : Fin 3} (hab : a ≠ b) :
    pair2SFInt ((φ.wordBlock a).map fin3ToInt) ((φ.wordBlock b).map fin3ToInt) = true := by
  have hne : ∀ x : Fin 3, φ.wordBlock x ≠ [] := fun x ↦
    List.ne_nil_of_length_pos (by rw [φ.length_wordBlock]; exact NeZero.pos L)
  have h2 : ∀ x y : Fin 3, x ≠ y → (φ.wordBlock x ++ φ.wordBlock y).IsSquarefreeWord := by
    intro x y hxy
    have := hsf [x, y] (isSquarefreeWord_pair hxy)
    rwa [φ.expandWord_cons, φ.expandWord_singleton] at this
  simp only [pair2SFInt, Bool.and_eq_true, bne_iff_ne]
  exact ⟨⟨⟨getLast?_ne_head?_int (hne a) (hne b) (h2 a b hab),
    getLast?_ne_head?_int (hne b) (hne a) (h2 b a hab.symm)⟩,
    isSFAppendInt_of_isSquarefreeWord (h2 a b hab)⟩,
    isSFAppendInt_of_isSquarefreeWord (h2 b a hab.symm)⟩

private lemma pair3SFInt_of_isSquarefree {L : ℕ}
    {φ : TauCeti.UniformMorphism L (Fin 3)} (hsf : φ.IsSquarefree) {a b : Fin 3} (hab : a ≠ b) :
    pair3SFInt ((φ.wordBlock a).map fin3ToInt) ((φ.wordBlock b).map fin3ToInt) = true := by
  have h3 : ∀ x y : Fin 3, x ≠ y →
      (φ.wordBlock x ++ (φ.wordBlock y ++ φ.wordBlock x)).IsSquarefreeWord := by
    intro x y hxy
    have := hsf [x, y, x] (isSquarefreeWord_aba x y hxy)
    rwa [φ.expandWord_cons, φ.expandWord_cons, φ.expandWord_singleton] at this
  simp only [pair3SFInt, Bool.and_eq_true, ← List.map_append]
  exact ⟨isSFAppendInt_of_isSquarefreeWord (h3 a b hab),
    isSFAppendInt_of_isSquarefreeWord (h3 b a hab.symm)⟩

private lemma tripleSFInt_of_isSquarefree {L : ℕ} [NeZero L] {φ : TauCeti.UniformMorphism L (Fin 3)}
    (hsf : φ.IsSquarefree) :
    tripleSFInt ((φ.wordBlock 0).map fin3ToInt) ((φ.wordBlock 1).map fin3ToInt)
      ((φ.wordBlock 2).map fin3ToInt) = true := by
  have hp2 := pair2SFInt_of_isSquarefree hsf (a := 1) (b := 2) (by decide)
  have hp3 := pair3SFInt_of_isSquarefree hsf (a := 1) (b := 2) (by decide)
  have h3d : ∀ x y z : Fin 3, x ≠ y → y ≠ z →
      isSFAppendInt ((φ.wordBlock x).map fin3ToInt)
        ((φ.wordBlock y).map fin3ToInt ++ (φ.wordBlock z).map fin3ToInt) = true := by
    intro x y z hxy hyz
    rw [← List.map_append]
    apply isSFAppendInt_of_isSquarefreeWord
    have := hsf [x, y, z] (isSquarefreeWord_abc x y z hxy hyz)
    rwa [φ.expandWord_cons, φ.expandWord_cons, φ.expandWord_singleton] at this
  simp only [tripleSFInt, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨hp2, hp3⟩,
    h3d 0 1 2 (by decide) (by decide)⟩, h3d 0 2 1 (by decide) (by decide)⟩,
    h3d 1 0 2 (by decide) (by decide)⟩, h3d 1 2 0 (by decide) (by decide)⟩,
    h3d 2 0 1 (by decide) (by decide)⟩, h3d 2 1 0 (by decide) (by decide)⟩

private def normTriplesPrefInt (L : ℕ) (pref : List Int) :
    List (List Int × List Int × List Int) :=
  let allW := sfWordsInt L []
  let w01 := allW.filter fun w ↦ w.take pref.length == pref
  w01.flatMap fun b0 ↦
    let c2 := allW.filter fun b ↦ pair2SFInt b0 b
    let cands := c2.filter fun b ↦ pair3SFInt b0 b
    cands.flatMap fun b1 ↦
      (cands.filter fun b2 ↦ tripleSFInt b0 b1 b2).map fun b2 ↦ (b0, b1, b2)

private def normTriplesInt (L : ℕ) : List (List Int × List Int × List Int) :=
  normTriplesPrefInt L [0, 1]

private def tripleToInt (t : List (Fin 3) × List (Fin 3) × List (Fin 3)) :
    List Int × List Int × List Int :=
  (t.1.map fin3ToInt, t.2.1.map fin3ToInt, t.2.2.map fin3ToInt)

private lemma mem_normTriplesPrefInt_of_isSquarefree {L : ℕ} [NeZero L]
    {φ : TauCeti.UniformMorphism L (Fin 3)} (hsf : φ.IsSquarefree) (pref : List Int)
    (htake : ((φ.wordBlock 0).map fin3ToInt).take pref.length = pref) :
    tripleToInt (blockTriple φ) ∈ normTriplesPrefInt L pref := by
  have hb : ∀ a : Fin 3, (φ.wordBlock a).map fin3ToInt ∈ sfWordsInt L [] := fun a ↦
    mem_sfWordsInt_nil (φ.length_wordBlock a)
      (by simpa [φ.expandWord_singleton] using hsf [a] (List.isSquarefreeWord_singleton a))
  have htake_int : (((φ.wordBlock 0).map fin3ToInt).take pref.length == pref) = true :=
    beq_iff_eq.mpr htake
  simp only [normTriplesPrefInt, List.mem_flatMap, List.mem_map, List.mem_filter]
  refine ⟨(φ.wordBlock 0).map fin3ToInt, ⟨hb 0, htake_int⟩,
    (φ.wordBlock 1).map fin3ToInt,
    ⟨⟨hb 1, pair2SFInt_of_isSquarefree hsf (by decide)⟩,
      pair3SFInt_of_isSquarefree hsf (by decide)⟩,
    (φ.wordBlock 2).map fin3ToInt,
    ⟨⟨⟨hb 2, pair2SFInt_of_isSquarefree hsf (by decide)⟩,
      pair3SFInt_of_isSquarefree hsf (by decide)⟩, tripleSFInt_of_isSquarefree hsf⟩, ?_⟩
  rw [blockTriple_def, tripleToInt]

private lemma mem_normTriplesInt_of_isSquarefree {L : ℕ} [NeZero L]
    {φ : TauCeti.UniformMorphism L (Fin 3)} (hsf : φ.IsSquarefree)
    (htake : (φ.wordBlock 0).take 2 = [0, 1]) :
    tripleToInt (blockTriple φ) ∈ normTriplesInt L := by
  refine mem_normTriplesPrefInt_of_isSquarefree hsf [0, 1] ?_
  change ((φ.wordBlock 0).map fin3ToInt).take 2 = [0, 1]
  rw [← List.map_take, htake]
  rfl

private lemma take4_cases_of_take2_01 {L : ℕ} (hL : 4 ≤ L) {w : List (Fin 3)}
    (hlen : w.length = L) (hsf : w.IsSquarefreeWord) (ht2 : w.take 2 = [0, 1]) :
    (w.map fin3ToInt).take 4 = [0, 1, 0, 2] ∨
      (w.map fin3ToInt).take 4 = [0, 1, 2, 0] ∨
      (w.map fin3ToInt).take 4 = [0, 1, 2, 1] := by
  have h4 : (w.take 4).IsSquarefreeWord := hsf.of_infix (List.take_prefix 4 w).isInfix
  have hlen4 : (w.take 4).length = 4 := List.length_take_of_le (by omega)
  let a0 := w[0]'(by omega)
  let a1 := w[1]'(by omega)
  let a2 := w[2]'(by omega)
  let a3 := w[3]'(by omega)
  have htk4 : w.take 4 = [a0, a1, a2, a3] := by
    refine List.ext_getElem (by simp [hlen4]) fun i hi _ ↦ ?_
    rw [hlen4] at hi
    rcases i with _ | _ | _ | _ | i
    · simp [a0]
    · simp [a1]
    · simp [a2]
    · simp [a3]
    · omega
  have h01 : [a0, a1] = [0, 1] := by
    have h := (congrArg (List.take 2) htk4).symm
    rwa [List.take_take, Nat.min_eq_left (by decide), ht2] at h
  have hfast : List.isSquarefreeFast [a0, a1, a2, a3] = true :=
    (List.isSquarefreeFast_eq_true_iff _).mpr (htk4 ▸ h4)
  rw [← List.map_take, htk4]
  exact (by decide : ∀ x0 x1 x2 x3 : Fin 3, [x0, x1] = [0, 1] →
    List.isSquarefreeFast [x0, x1, x2, x3] = true →
      ([x0, x1, x2, x3].map fin3ToInt = [0, 1, 0, 2] ∨
        [x0, x1, x2, x3].map fin3ToInt = [0, 1, 2, 0] ∨
        [x0, x1, x2, x3].map fin3ToInt = [0, 1, 2, 1])) a0 a1 a2 a3 h01 hfast

private lemma take5_cases_of_take2_01 {L : ℕ} (hL : 5 ≤ L) {w : List (Fin 3)}
    (hlen : w.length = L) (hsf : w.IsSquarefreeWord) (ht2 : w.take 2 = [0, 1]) :
    (w.map fin3ToInt).take 5 = [0, 1, 0, 2, 0] ∨
      (w.map fin3ToInt).take 5 = [0, 1, 0, 2, 1] ∨
      (w.map fin3ToInt).take 5 = [0, 1, 2, 0, 1] ∨
      (w.map fin3ToInt).take 5 = [0, 1, 2, 0, 2] ∨
      (w.map fin3ToInt).take 5 = [0, 1, 2, 1, 0] := by
  have h5 : (w.take 5).IsSquarefreeWord := hsf.of_infix (List.take_prefix 5 w).isInfix
  have hlen5 : (w.take 5).length = 5 := List.length_take_of_le (by omega)
  let a0 := w[0]'(by omega)
  let a1 := w[1]'(by omega)
  let a2 := w[2]'(by omega)
  let a3 := w[3]'(by omega)
  let a4 := w[4]'(by omega)
  have htk5 : w.take 5 = [a0, a1, a2, a3, a4] := by
    refine List.ext_getElem (by simp [hlen5]) fun i hi _ ↦ ?_
    rw [hlen5] at hi
    rcases i with _ | _ | _ | _ | _ | i
    · simp [a0]
    · simp [a1]
    · simp [a2]
    · simp [a3]
    · simp [a4]
    · omega
  have h01 : [a0, a1] = [0, 1] := by
    have h := (congrArg (List.take 2) htk5).symm
    rwa [List.take_take, Nat.min_eq_left (by decide), ht2] at h
  have hfast : List.isSquarefreeFast [a0, a1, a2, a3, a4] = true :=
    (List.isSquarefreeFast_eq_true_iff _).mpr (htk5 ▸ h5)
  rw [← List.map_take, htk5]
  exact (by decide : ∀ x0 x1 x2 x3 x4 : Fin 3, [x0, x1] = [0, 1] →
    List.isSquarefreeFast [x0, x1, x2, x3, x4] = true →
      ([x0, x1, x2, x3, x4].map fin3ToInt = [0, 1, 0, 2, 0] ∨
        [x0, x1, x2, x3, x4].map fin3ToInt = [0, 1, 0, 2, 1] ∨
        [x0, x1, x2, x3, x4].map fin3ToInt = [0, 1, 2, 0, 1] ∨
        [x0, x1, x2, x3, x4].map fin3ToInt = [0, 1, 2, 0, 2] ∨
        [x0, x1, x2, x3, x4].map fin3ToInt = [0, 1, 2, 1, 0])) a0 a1 a2 a3 a4 h01 hfast

private def permMap01 (a b : Fin 3) (hab : a ≠ b) : Equiv.Perm (Fin 3) where
  toFun x := (b - a) * (x - a)
  invFun y := a + (b - a) * y
  left_inv := (by decide : ∀ u v : Fin 3, u ≠ v → ∀ x : Fin 3,
    u + (v - u) * ((v - u) * (x - u)) = x) a b hab
  right_inv := (by decide : ∀ u v : Fin 3, u ≠ v → ∀ y : Fin 3,
    (v - u) * (u + (v - u) * y - u) = y) a b hab

private lemma permMap01_fst (a b : Fin 3) (hab : a ≠ b) : permMap01 a b hab a = 0 :=
  (by decide : ∀ u v : Fin 3, u ≠ v → (v - u) * (u - u) = 0) a b hab

private lemma permMap01_snd (a b : Fin 3) (hab : a ≠ b) : permMap01 a b hab b = 1 :=
  (by decide : ∀ u v : Fin 3, u ≠ v → (v - u) * (v - u) = 1) a b hab

private lemma exists_permLeft_take2_01 {L : ℕ} (hL : 2 ≤ L)
    (φ : TauCeti.UniformMorphism L (Fin 3)) (hsf : φ.IsSquarefree) :
    ∃ σ : Equiv.Perm (Fin 3), ((permLeft σ φ).wordBlock 0).take 2 = [0, 1] := by
  have : NeZero L := ⟨by omega⟩
  have hwb_sf : (φ.wordBlock 0).IsSquarefreeWord := by
    simpa [φ.expandWord_singleton] using hsf [0] (List.isSquarefreeWord_singleton 0)
  have hlen : (φ.wordBlock 0).length = L := φ.length_wordBlock 0
  let x := (φ.wordBlock 0)[0]'(by omega)
  let y := (φ.wordBlock 0)[1]'(by omega)
  have ht2 : (φ.wordBlock 0).take 2 = [x, y] := by
    refine List.ext_getElem (by simp; omega) fun i hi _ ↦ ?_
    rw [List.length_take, Nat.min_eq_left (by omega)] at hi
    rcases i with _ | _ | i
    · simp [x]
    · simp [y]
    · omega
  have hxy : x ≠ y := by
    intro h
    have ht2' : (φ.wordBlock 0).take 2 = [x, x] := h ▸ ht2
    have hinf : [x, x] <:+: φ.wordBlock 0 := by
      refine ⟨[], (φ.wordBlock 0).drop 2, ?_⟩
      simp only [List.nil_append, ← ht2']
      exact List.take_append_drop 2 (φ.wordBlock 0)
    exact hwb_sf [x, x] hinf ⟨[x], by simp, rfl⟩
  refine ⟨permMap01 x y hxy, ?_⟩
  rw [wordBlock_permLeft, ← List.map_take, ht2, List.map_cons, List.map_singleton,
    permMap01_fst, permMap01_snd]

end SquarefreeEnumerators

/-! ### 3. Section 9 Theorem 9 and Proposition: rank-`11` optimality and exact count `144` -/

section Theorem9Rank11

private lemma normTriplesInt_2 : normTriplesInt 2 = [] := by decide
private lemma normTriplesInt_3 : normTriplesInt 3 = [] := by decide
private lemma normTriplesInt_4 : normTriplesInt 4 = [] := by decide
private lemma normTriplesInt_5 : normTriplesInt 5 = [] := by decide
private lemma normTriplesInt_6 : normTriplesInt 6 = [] := by decide
private lemma normTriplesInt_7 : normTriplesInt 7 = [] := by decide
private lemma normTriplesInt_8 : normTriplesInt 8 = [] := by decide
private lemma normTriplesInt_9 : normTriplesInt 9 = [] := by decide
private lemma normTriplesPrefInt_10_a : normTriplesPrefInt 10 [0, 1, 0, 2] = [] := by decide
private lemma normTriplesPrefInt_10_b : normTriplesPrefInt 10 [0, 1, 2, 0] = [] := by decide
private lemma normTriplesPrefInt_10_c : normTriplesPrefInt 10 [0, 1, 2, 1] = [] := by decide

private def localPermFun : Fin 6 → Fin 3 → Fin 3
  | 0 => fun | 0 => 0 | 1 => 1 | 2 => 2
  | 1 => fun | 0 => 1 | 1 => 0 | 2 => 2
  | 2 => fun | 0 => 2 | 1 => 1 | 2 => 0
  | 3 => fun | 0 => 0 | 1 => 2 | 2 => 1
  | 4 => fun | 0 => 1 | 1 => 2 | 2 => 0
  | 5 => fun | 0 => 2 | 1 => 0 | 2 => 1

private def localPermInv : Fin 6 → Fin 6
  | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 5 | 5 => 4

private def localPermEquiv (k : Fin 6) : Equiv.Perm (Fin 3) where
  toFun := localPermFun k
  invFun := localPermFun (localPermInv k)
  left_inv := (by decide : ∀ k : Fin 6, ∀ x : Fin 3,
    localPermFun (localPermInv k) (localPermFun k x) = x) k
  right_inv := (by decide : ∀ k : Fin 6, ∀ x : Fin 3,
    localPermFun k (localPermFun (localPermInv k) x) = x) k

private def localGen1 : Fin 3 → List (Fin 3)
  | 0 => [0, 1, 0, 2, 0, 1, 2, 1, 0, 1, 2]
  | 1 => [0, 2, 1, 0, 1, 2, 1, 0, 2, 1, 2]
  | 2 => [0, 2, 1, 0, 2, 0, 1, 0, 2, 1, 2]

private def localGen2 : Fin 3 → List (Fin 3)
  | 0 => [0, 1, 2, 0, 2, 1, 2, 0, 1, 0, 2]
  | 1 => [0, 1, 2, 1, 0, 1, 2, 0, 1, 0, 2]
  | 2 => [1, 2, 0, 2, 1, 0, 1, 2, 1, 0, 2]

private def localOrbitInt (blk : Fin 3 → List (Fin 3)) :
    List (List Int × List Int × List Int) :=
  (List.finRange 6).flatMap fun k₁ ↦
    (List.finRange 6).flatMap fun k₂ ↦
      [false, true].map fun rev ↦
        let f := fun a : Fin 3 ↦
          let w := ((blk (localPermFun k₂ a)).map (localPermFun k₁)).map fin3ToInt
          if rev then w.reverse else w
        (f 0, f 1, f 2)

private lemma normTriplesPrefInt_11_a1 :
    ∀ t ∈ normTriplesPrefInt 11 [0, 1, 0, 2, 0],
      t ∈ localOrbitInt localGen1 ∨ t ∈ localOrbitInt localGen2 := by decide

private lemma normTriplesPrefInt_11_a2 :
    ∀ t ∈ normTriplesPrefInt 11 [0, 1, 0, 2, 1],
      t ∈ localOrbitInt localGen1 ∨ t ∈ localOrbitInt localGen2 := by decide

private lemma normTriplesPrefInt_11_b1 :
    ∀ t ∈ normTriplesPrefInt 11 [0, 1, 2, 0, 1],
      t ∈ localOrbitInt localGen1 ∨ t ∈ localOrbitInt localGen2 := by decide

private lemma normTriplesPrefInt_11_b2 :
    ∀ t ∈ normTriplesPrefInt 11 [0, 1, 2, 0, 2],
      t ∈ localOrbitInt localGen1 ∨ t ∈ localOrbitInt localGen2 := by decide

private lemma normTriplesPrefInt_11_c :
    ∀ t ∈ normTriplesPrefInt 11 [0, 1, 2, 1, 0],
      t ∈ localOrbitInt localGen1 ∨ t ∈ localOrbitInt localGen2 := by decide

private lemma tripleToInt_injective : Function.Injective tripleToInt := by
  rintro ⟨a1, b1, c1⟩ ⟨a2, b2, c2⟩ h
  simp only [tripleToInt, Prod.mk.injEq] at h
  exact Prod.ext (List.map_injective_iff.mpr fin3ToInt_injective h.1)
    (Prod.ext (List.map_injective_iff.mpr fin3ToInt_injective h.2.1)
      (List.map_injective_iff.mpr fin3ToInt_injective h.2.2))

private lemma inSymmetryOrbit_of_mem_localOrbitInt {φ ψ : TauCeti.UniformMorphism 11 (Fin 3)}
    {blk : Fin 3 → List (Fin 3)} (hwb : ∀ a, φ.wordBlock a = blk a)
    (hmem : tripleToInt (blockTriple ψ) ∈ localOrbitInt blk) : InSymmetryOrbit φ ψ := by
  simp only [localOrbitInt, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at hmem
  rcases hmem with ⟨k₁, k₂, rev, _, heq⟩
  rw [inSymmetryOrbit_def]
  refine ⟨localPermEquiv k₁, localPermEquiv k₂, rev,
    blockTriple_injective (tripleToInt_injective ?_)⟩
  have hcoe : ∀ k : Fin 6, ⇑(localPermEquiv k) = localPermFun k := fun _ ↦ rfl
  have h1 : ∀ a : Fin 3,
      ((applySymmetry (localPermEquiv k₁) (localPermEquiv k₂) rev φ).wordBlock a).map fin3ToInt =
        (if rev then (((blk (localPermFun k₂ a)).map (localPermFun k₁)).map fin3ToInt).reverse
         else ((blk (localPermFun k₂ a)).map (localPermFun k₁)).map fin3ToInt) := by
    intro a
    cases rev with
    | false =>
      rw [applySymmetry_def]
      simp only [Bool.false_eq_true, ↓reduceIte, wordBlock_permRight, wordBlock_permLeft, hcoe, hwb]
    | true =>
      rw [applySymmetry_def]
      simp only [↓reduceIte, wordBlock_revMorphism, wordBlock_permRight, wordBlock_permLeft,
        hcoe, hwb, List.map_reverse]
  rw [← heq, tripleToInt, blockTriple_def, h1 0, h1 1, h1 2]

/-- **Theorem 9 (lower bound on `Fin 3`)**: for `2 ≤ L < 11`, there is no squarefree `L`-uniform
morphism on `Fin 3`. -/
theorem theorem9_no_squarefree_lt_11_fin3 (L : ℕ) (hL2 : 2 ≤ L) (hL11 : L < 11)
    (φ : TauCeti.UniformMorphism L (Fin 3)) : ¬ φ.IsSquarefree := by
  have : NeZero L := ⟨by omega⟩
  intro hsf
  obtain ⟨σ, htake⟩ := exists_permLeft_take2_01 hL2 φ hsf
  have hψ_sf := isSquarefree_permLeft σ hsf
  rcases (by omega :
      L = 2 ∨ L = 3 ∨ L = 4 ∨ L = 5 ∨ L = 6 ∨ L = 7 ∨ L = 8 ∨ L = 9 ∨ L = 10) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hmem := mem_normTriplesInt_of_isSquarefree hψ_sf htake
    rw [normTriplesInt_2] at hmem; exact List.not_mem_nil hmem
  · have hmem := mem_normTriplesInt_of_isSquarefree hψ_sf htake
    rw [normTriplesInt_3] at hmem; exact List.not_mem_nil hmem
  · have hmem := mem_normTriplesInt_of_isSquarefree hψ_sf htake
    rw [normTriplesInt_4] at hmem; exact List.not_mem_nil hmem
  · have hmem := mem_normTriplesInt_of_isSquarefree hψ_sf htake
    rw [normTriplesInt_5] at hmem; exact List.not_mem_nil hmem
  · have hmem := mem_normTriplesInt_of_isSquarefree hψ_sf htake
    rw [normTriplesInt_6] at hmem; exact List.not_mem_nil hmem
  · have hmem := mem_normTriplesInt_of_isSquarefree hψ_sf htake
    rw [normTriplesInt_7] at hmem; exact List.not_mem_nil hmem
  · have hmem := mem_normTriplesInt_of_isSquarefree hψ_sf htake
    rw [normTriplesInt_8] at hmem; exact List.not_mem_nil hmem
  · have hmem := mem_normTriplesInt_of_isSquarefree hψ_sf htake
    rw [normTriplesInt_9] at hmem; exact List.not_mem_nil hmem
  · have hwb0 : ((permLeft σ φ).wordBlock 0).IsSquarefreeWord := by
      simpa [(permLeft σ φ).expandWord_singleton] using
        hψ_sf [0] (List.isSquarefreeWord_singleton 0)
    rcases take4_cases_of_take2_01 (by decide) ((permLeft σ φ).length_wordBlock 0) hwb0 htake with
      ht4 | ht4 | ht4
    · have hmem := mem_normTriplesPrefInt_of_isSquarefree hψ_sf [0, 1, 0, 2] ht4
      rw [normTriplesPrefInt_10_a] at hmem; exact List.not_mem_nil hmem
    · have hmem := mem_normTriplesPrefInt_of_isSquarefree hψ_sf [0, 1, 2, 0] ht4
      rw [normTriplesPrefInt_10_b] at hmem; exact List.not_mem_nil hmem
    · have hmem := mem_normTriplesPrefInt_of_isSquarefree hψ_sf [0, 1, 2, 1] ht4
      rw [normTriplesPrefInt_10_c] at hmem; exact List.not_mem_nil hmem

private def mapUniform {L : ℕ} {α β : Type*} (e : α ≃ β)
    (φ : TauCeti.UniformMorphism L α) : TauCeti.UniformMorphism L β where
  block b d := e (φ.block (e.symm b) d)

private lemma expandWord_mapUniform {L : ℕ} {α β : Type*} (e : α ≃ β)
    (φ : TauCeti.UniformMorphism L α) (w : List β) :
    (mapUniform e φ).expandWord w = (φ.expandWord (w.map e.symm)).map e := by
  induction w with
  | nil => simp
  | cons b u ih =>
    have hwb : (mapUniform e φ).wordBlock b = (φ.wordBlock (e.symm b)).map e :=
      List.ext_getElem (by simp) fun i hi _ ↦ by simp [mapUniform]
    simp [hwb, ih, List.map_append]

private lemma isSquarefree_mapUniform_iff {L : ℕ} {α β : Type*} (e : α ≃ β)
    (φ : TauCeti.UniformMorphism L α) :
    (mapUniform e φ).IsSquarefree ↔ φ.IsSquarefree := by
  simp only [TauCeti.UniformMorphism.isSquarefree_iff, expandWord_mapUniform,
    List.isSquarefreeWord_map_iff e.injective]
  refine ⟨fun h w hw ↦ ?_, fun h w hw ↦
    h (w.map e.symm) ((List.isSquarefreeWord_map_iff e.symm.injective).mpr hw)⟩
  have h1 := h (w.map e) ((List.isSquarefreeWord_map_iff e.injective).mpr hw)
  have hcomp : (w.map e).map e.symm = w := by simp [List.map_map]
  rwa [hcomp] at h1

private lemma isOverlapFree_mapUniform_iff {L : ℕ} {α β : Type*} (e : α ≃ β)
    (φ : TauCeti.UniformMorphism L α) :
    (mapUniform e φ).IsOverlapFree ↔ φ.IsOverlapFree := by
  simp only [TauCeti.UniformMorphism.isOverlapFree_iff, expandWord_mapUniform,
    List.isOverlapFreeWord_map_iff e.injective]
  refine ⟨fun h w hw ↦ ?_, fun h w hw ↦
    h (w.map e.symm) ((List.isOverlapFreeWord_map_iff e.symm.injective).mpr hw)⟩
  have h1 := h (w.map e) ((List.isOverlapFreeWord_map_iff e.injective).mpr hw)
  have hcomp : (w.map e).map e.symm = w := by simp [List.map_map]
  rwa [hcomp] at h1

/-- **Theorem 9 (lower bound)**: over any three-letter alphabet `α`, for `2 ≤ L < 11`, no
`L`-uniform morphism is squarefree. -/
theorem theorem9_no_squarefree_lt_11 {α : Type*} [Fintype α]
    (hcard : Fintype.card α = 3) (L : ℕ) (hL2 : 2 ≤ L) (hL11 : L < 11)
    (φ : TauCeti.UniformMorphism L α) : ¬ φ.IsSquarefree := by
  classical
  let e := Fintype.equivFinOfCardEq hcard
  intro hsf
  exact theorem9_no_squarefree_lt_11_fin3 L hL2 hL11 (mapUniform e φ)
    ((isSquarefree_mapUniform_iff e φ).mpr hsf)

private lemma rank_ge_two_of_isThueMorphism_toEnd {L : ℕ} [NeZero L] {α : Type*}
    (φ : TauCeti.UniformMorphism L α) (hth : FreeMonoid.IsThueMorphism φ.toEnd) : 2 ≤ L := by
  rcases L with _ | _ | L
  · exact absurd rfl (NeZero.ne 0)
  · exfalso
    rcases hth with ⟨_, _, a, ha⟩
    obtain ⟨n, hn⟩ := ha.2 2
    have hpow : ∀ m : ℕ, ((φ.toEnd ^ m) (.of a)).toList.length = 1 := by
      intro m
      induction m with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', Monoid.End.coe_mul, Function.comp_apply,
          ← FreeMonoid.ofList_toList ((φ.toEnd ^ k) (.of a))]
        change (FreeMonoid.wordMap φ.toEnd ((φ.toEnd ^ k) (.of a)).toList).length = 1
        rw [φ.wordMap_toEnd, φ.length_expandWord, ih]
    rw [hpow n] at hn
    omega
  · omega

/-- **Theorem 9 (Thue-morphism lower bound for all positive `L < 11`)**: over any three-letter
alphabet `α`, no positive-rank `L`-uniform morphism with `L < 11` has a squarefree Thue
free-monoid endomorphism `φ.toEnd`. -/
theorem theorem9_thue_no_squarefree_lt_11 {α : Type*} [Fintype α]
    (hcard : Fintype.card α = 3) (L : ℕ) [NeZero L] (hL11 : L < 11)
    (φ : TauCeti.UniformMorphism L α) :
    ¬ (FreeMonoid.IsSquarefreeMorphism φ.toEnd ∧ FreeMonoid.IsThueMorphism φ.toEnd) := by
  rintro ⟨hsf, hth⟩
  exact theorem9_no_squarefree_lt_11 hcard L (rank_ge_two_of_isThueMorphism_toEnd φ hth) hL11 φ
    (φ.isSquarefree_iff_toEnd.mpr hsf)

private lemma permLeft_symm_cancel {L : ℕ} {α : Type*} (σ : Equiv.Perm α)
    (φ : TauCeti.UniformMorphism L α) : permLeft σ.symm (permLeft σ φ) = φ := by
  refine TauCeti.UniformMorphism.ext (funext fun a ↦ funext fun d ↦ ?_)
  simp

private lemma inSymmetryOrbit_permLeft {L : ℕ} {α : Type*} (σ : Equiv.Perm α)
    {g ψ : TauCeti.UniformMorphism L α} (h : InSymmetryOrbit g (permLeft σ ψ)) :
    InSymmetryOrbit g ψ := by
  rw [inSymmetryOrbit_def] at h ⊢
  rcases h with ⟨σ₁, σ₂, rev, heq⟩
  have h1 := congrArg (permLeft σ.symm) heq
  rw [permLeft_symm_cancel] at h1
  cases rev with
  | false =>
    refine ⟨σ.symm * σ₁, σ₂, false, ?_⟩
    rw [h1, applySymmetry_def, applySymmetry_def]
    refine TauCeti.UniformMorphism.ext (funext fun a ↦ funext fun d ↦ ?_)
    simp
  | true =>
    refine ⟨σ.symm * σ₁, σ₂, true, ?_⟩
    rw [h1, applySymmetry_def, applySymmetry_def]
    refine TauCeti.UniformMorphism.ext (funext fun a ↦ funext fun d ↦ ?_)
    simp

/-- **Theorem 9 (exact Appendix (B) characterization at rank `11`)**: a `11`-uniform morphism `φ`
on `Fin 3` is squarefree if and only if `blockTriple φ ∈ appendixBRank11`. -/
theorem theorem9_iff_mem_appendixBRank11 (φ : TauCeti.UniformMorphism 11 (Fin 3)) :
    φ.IsSquarefree ↔ blockTriple φ ∈ appendixBRank11 := by
  refine ⟨fun hsf ↦ ?_, isSquarefree_of_mem_appendixBRank11⟩
  obtain ⟨σ, htake⟩ := exists_permLeft_take2_01 (by decide) φ hsf
  have hψ_sf := isSquarefree_permLeft σ hsf
  have hwb0 : ((permLeft σ φ).wordBlock 0).IsSquarefreeWord := by
    simpa [(permLeft σ φ).expandWord_singleton] using hψ_sf [0] (List.isSquarefreeWord_singleton 0)
  have hwb1 : ∀ a, rank11Gen1.wordBlock a = localGen1 a := fun a ↦ by
    rw [wordBlock_rank11Gen1]; fin_cases a <;> rfl
  have hwb2 : ∀ a, rank11Gen2.wordBlock a = localGen2 a := fun a ↦ by
    rw [wordBlock_rank11Gen2]; fin_cases a <;> rfl
  rw [mem_appendixBRank11_iff_orbits]
  have horb : tripleToInt (blockTriple (permLeft σ φ)) ∈ localOrbitInt localGen1 ∨
      tripleToInt (blockTriple (permLeft σ φ)) ∈ localOrbitInt localGen2 := by
    rcases take5_cases_of_take2_01 (by decide) ((permLeft σ φ).length_wordBlock 0) hwb0 htake with
      ht5 | ht5 | ht5 | ht5 | ht5
    · exact normTriplesPrefInt_11_a1 _
        (mem_normTriplesPrefInt_of_isSquarefree hψ_sf [0, 1, 0, 2, 0] ht5)
    · exact normTriplesPrefInt_11_a2 _
        (mem_normTriplesPrefInt_of_isSquarefree hψ_sf [0, 1, 0, 2, 1] ht5)
    · exact normTriplesPrefInt_11_b1 _
        (mem_normTriplesPrefInt_of_isSquarefree hψ_sf [0, 1, 2, 0, 1] ht5)
    · exact normTriplesPrefInt_11_b2 _
        (mem_normTriplesPrefInt_of_isSquarefree hψ_sf [0, 1, 2, 0, 2] ht5)
    · exact normTriplesPrefInt_11_c _
        (mem_normTriplesPrefInt_of_isSquarefree hψ_sf [0, 1, 2, 1, 0] ht5)
  rcases horb with h1 | h2
  · exact Or.inl (inSymmetryOrbit_permLeft σ (inSymmetryOrbit_of_mem_localOrbitInt hwb1 h1))
  · exact Or.inr (inSymmetryOrbit_permLeft σ (inSymmetryOrbit_of_mem_localOrbitInt hwb2 h2))

/-- **Section 9 Proposition (full two-orbit classification of rank-`11` squarefree morphisms)**:
a `11`-uniform morphism `φ` on `Fin 3` is squarefree if and only if `φ` lies in the symmetry orbit
of `rank11Gen1` or `rank11Gen2`. -/
theorem proposition_rank11_classification (φ : TauCeti.UniformMorphism 11 (Fin 3)) :
    φ.IsSquarefree ↔ InSymmetryOrbit rank11Gen1 φ ∨ InSymmetryOrbit rank11Gen2 φ :=
  (theorem9_iff_mem_appendixBRank11 φ).trans (mem_appendixBRank11_iff_orbits φ)

/-- Decidable-predicate instance for `TauCeti.UniformMorphism.IsSquarefree` at rank `11` on
`Fin 3`, derived from `theorem9_iff_mem_appendixBRank11`. -/
scoped instance instDecidablePredIsSquarefreeRank11Fin3 :
    DecidablePred (TauCeti.UniformMorphism.IsSquarefree (L := 11) (α := Fin 3)) :=
  fun φ ↦ decidable_of_iff (blockTriple φ ∈ appendixBRank11)
    (theorem9_iff_mem_appendixBRank11 φ).symm

/-- **Theorem 9 (exact count `144` on `Fin 3`)**: there are `144` squarefree `11`-uniform morphisms
on `Fin 3`. -/
theorem theorem9_card_rank11_fin3 :
    (Finset.univ.filter
      (TauCeti.UniformMorphism.IsSquarefree (L := 11) (α := Fin 3))).card = 144 := by
  have heq : Finset.univ.filter (TauCeti.UniformMorphism.IsSquarefree (L := 11) (α := Fin 3)) =
      Finset.univ.filter (fun φ ↦ InSymmetryOrbit rank11Gen1 φ) ∪
        Finset.univ.filter (fun φ ↦ InSymmetryOrbit rank11Gen2 φ) := by
    ext φ
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    exact proposition_rank11_classification φ
  have hdisj : Disjoint
      (Finset.univ.filter (InSymmetryOrbit rank11Gen1))
      (Finset.univ.filter (InSymmetryOrbit rank11Gen2)) := by
    rw [Finset.disjoint_filter]
    exact fun φ _ h1 h2 ↦ disjoint_orbits_rank11Gen φ ⟨h1, h2⟩
  rw [heq, Finset.card_union_of_disjoint hdisj, card_orbit_rank11Gen1, card_orbit_rank11Gen2]

/-- **Theorem 9 (exact count `144` over any three-letter alphabet)**: over any three-letter
alphabet `α` (using `DecidablePred` for `Finset.filter`), there are `144` squarefree `11`-uniform
morphisms. -/
theorem theorem9_card_rank11 {α : Type*} [Fintype α] [DecidableEq α]
    (hcard : Fintype.card α = 3)
    [DecidablePred (TauCeti.UniformMorphism.IsSquarefree (L := 11) (α := α))] :
    (Finset.univ.filter (TauCeti.UniformMorphism.IsSquarefree (L := 11) (α := α))).card = 144 := by
  let e := Fintype.equivFinOfCardEq hcard
  let f : TauCeti.UniformMorphism 11 α ≃ TauCeti.UniformMorphism 11 (Fin 3) :=
    { toFun := mapUniform e
      invFun := mapUniform e.symm
      left_inv := fun φ ↦ TauCeti.UniformMorphism.ext (funext fun a ↦ funext fun d ↦ by
        simp [mapUniform])
      right_inv := fun ψ ↦ TauCeti.UniformMorphism.ext (funext fun a ↦ funext fun d ↦ by
        simp [mapUniform]) }
  have himg : (Finset.univ.filter
      (TauCeti.UniformMorphism.IsSquarefree (L := 11) (α := α))).map f.toEmbedding =
      Finset.univ.filter (TauCeti.UniformMorphism.IsSquarefree (L := 11) (α := Fin 3)) := by
    ext ψ
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Equiv.coe_toEmbedding]
    refine ⟨fun ⟨φ, hφ, h⟩ ↦ h ▸ (isSquarefree_mapUniform_iff e φ).mpr hφ, fun hψ ↦ ?_⟩
    refine ⟨f.symm ψ, ?_, f.apply_symm_apply ψ⟩
    have hf : mapUniform e (f.symm ψ) = ψ := f.apply_symm_apply ψ
    exact (isSquarefree_mapUniform_iff e (f.symm ψ)).mp (hf.symm ▸ hψ)
  rw [← Finset.card_map f.toEmbedding, himg, theorem9_card_rank11_fin3]

end Theorem9Rank11

/-! ### 4. Section 9 Theorem 10: no cyclic squarefree uniform morphisms of rank `2 ≤ L < 13` -/

section Theorem10CyclicRank13

private def addOneInt (w : List Int) : List Int :=
  w.map fun x ↦ if x == 0 then 1 else if x == 1 then 2 else 0

private lemma addOneInt_map_fin3ToInt (w : List (Fin 3)) :
    addOneInt (w.map fin3ToInt) = (wordAddOne w).map fin3ToInt := by
  induction w with
  | nil => rfl
  | cons a u ih =>
    have ha : (if fin3ToInt a == 0 then (1 : Int) else if fin3ToInt a == 1 then 2 else 0) =
        fin3ToInt (cycAdd1 a) := by
      fin_cases a <;> rfl
    simp only [List.map_cons, addOneInt, wordAddOne_cons, ha]
    exact congrArg _ ih

private def cyclicCandidatesPrefInt12 (pref : List Int) : List (List Int) :=
  let w0 := (sfWordsInt 12 []).filter fun w ↦ w.take pref.length == pref
  w0.filter fun b0 ↦
    let b1 := addOneInt b0
    let b2 := addOneInt b1
    pair2SFInt b0 b1 && pair2SFInt b0 b2 && pair3SFInt b0 b1 &&
      pair3SFInt b0 b2 && tripleSFInt b0 b1 b2

private lemma cyclicCandidatesPrefInt12_a : cyclicCandidatesPrefInt12 [0, 1] = [] := by decide
private lemma cyclicCandidatesPrefInt12_b : cyclicCandidatesPrefInt12 [0, 2] = [] := by decide

private def cycShiftPerm : Fin 3 → Equiv.Perm (Fin 3)
  | 0 => 1
  | 1 =>
    { toFun := cycSub1
      invFun := cycAdd1
      left_inv := cycAdd1_cycSub1
      right_inv := cycSub1_cycAdd1 }
  | 2 =>
    { toFun := cycAdd1
      invFun := cycSub1
      left_inv := cycSub1_cycAdd1
      right_inv := cycAdd1_cycSub1 }

private lemma isCyclic_permLeft_cycShiftPerm {L : ℕ} {φ : TauCeti.UniformMorphism L (Fin 3)}
    (hcyc : IsCyclic φ) (c : Fin 3) : IsCyclic (permLeft (cycShiftPerm c) φ) := by
  rw [isCyclic_iff_block] at hcyc ⊢
  intro a d
  fin_cases c
  · simpa [cycShiftPerm] using hcyc a d
  · simp only [permLeft_block, cycShiftPerm, Equiv.coe_fn_mk, hcyc a d, cycSub1_cycAdd1,
      cycAdd1_cycSub1]
  · simp only [permLeft_block, cycShiftPerm, Equiv.coe_fn_mk, hcyc a d]

private lemma cycShiftPerm_self (c : Fin 3) : cycShiftPerm c c = 0 := by
  fin_cases c <;> rfl

private lemma head_permLeft_cycShiftPerm {L : ℕ} [NeZero L]
    (φ : TauCeti.UniformMorphism L (Fin 3)) :
    (permLeft (cycShiftPerm (φ.block 0 0)) φ).block 0 0 = 0 := by
  rw [permLeft_block, cycShiftPerm_self]

/-- **Theorem 10**: for `2 ≤ L < 13`, there is no cyclic squarefree `L`-uniform morphism on
`Fin 3` (establishing optimality of Leech's rank `13`). -/
theorem theorem10_no_cyclic_squarefree_lt_13 (L : ℕ) (hL2 : 2 ≤ L) (hL13 : L < 13)
    (φ : TauCeti.UniformMorphism L (Fin 3)) : ¬ (IsCyclic φ ∧ φ.IsSquarefree) := by
  rintro ⟨hcyc, hsf⟩
  by_cases hL11 : L < 11
  · exact theorem9_no_squarefree_lt_11_fin3 L hL2 hL11 φ hsf
  · rcases (by omega : L = 11 ∨ L = 12) with rfl | rfl
    · exact not_isCyclic_of_mem_appendixBRank11
        ((theorem9_iff_mem_appendixBRank11 φ).mp hsf) hcyc
    · let ψ := permLeft (cycShiftPerm (φ.block 0 0)) φ
      have hψ_cyc : IsCyclic ψ := isCyclic_permLeft_cycShiftPerm hcyc (φ.block 0 0)
      have hψ_sf : ψ.IsSquarefree := isSquarefree_permLeft _ hsf
      have h0 : ψ.block 0 0 = 0 := head_permLeft_cycShiftPerm φ
      have hwb0_sf : (ψ.wordBlock 0).IsSquarefreeWord := by
        simpa [ψ.expandWord_singleton] using hψ_sf [0] (List.isSquarefreeWord_singleton 0)
      have ht2_cases :
          ((ψ.wordBlock 0).map fin3ToInt).take 2 = [0, 1] ∨
            ((ψ.wordBlock 0).map fin3ToInt).take 2 = [0, 2] := by
        let a1 := ψ.block 0 1
        have htk2 : (ψ.wordBlock 0).take 2 = [0, a1] := by
          refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
          rw [List.length_take, ψ.length_wordBlock] at hi
          rcases i with _ | _ | i
          · rw [List.getElem_take, ψ.getElem_wordBlock]; exact h0
          · rw [List.getElem_take, ψ.getElem_wordBlock]; rfl
          · omega
        have ha1_ne : a1 ≠ 0 := by
          intro heq
          have htk00 : (ψ.wordBlock 0).take 2 = [0, 0] := heq ▸ htk2
          have hpre : [0, 0] <+: ψ.wordBlock 0 := by
            refine ⟨(ψ.wordBlock 0).drop 2, ?_⟩
            rw [← htk00, List.take_append_drop]
          exact hwb0_sf [0, 0] hpre.isInfix ⟨[0], by simp, rfl⟩
        rw [← List.map_take, htk2]
        exact (by decide : ∀ z : Fin 3, z ≠ 0 →
          [0, z].map fin3ToInt = [0, 1] ∨ [0, z].map fin3ToInt = [0, 2]) a1 ha1_ne
      have hb0_sf : (ψ.wordBlock 0).map fin3ToInt ∈ sfWordsInt 12 [] :=
        mem_sfWordsInt_nil (ψ.length_wordBlock 0) hwb0_sf
      have hb1 : addOneInt ((ψ.wordBlock 0).map fin3ToInt) = (ψ.wordBlock 1).map fin3ToInt := by
        rw [addOneInt_map_fin3ToInt, show (1 : Fin 3) = cycAdd1 0 from rfl, hψ_cyc 0]
      have hb2 : addOneInt ((ψ.wordBlock 1).map fin3ToInt) = (ψ.wordBlock 2).map fin3ToInt := by
        rw [addOneInt_map_fin3ToInt, show (2 : Fin 3) = cycAdd1 1 from rfl, hψ_cyc 1]
      have hmem_pref : ∀ (pref : List Int), pref.length = 2 →
          ((ψ.wordBlock 0).map fin3ToInt).take 2 = pref →
            (ψ.wordBlock 0).map fin3ToInt ∈ cyclicCandidatesPrefInt12 pref := by
        intro pref hplen htk
        simp only [cyclicCandidatesPrefInt12, List.mem_filter, Bool.and_eq_true, beq_iff_eq, hplen]
        refine ⟨⟨hb0_sf, htk⟩, ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩⟩
        · rw [hb1]; exact pair2SFInt_of_isSquarefree hψ_sf (by decide)
        · rw [hb1, hb2]; exact pair2SFInt_of_isSquarefree hψ_sf (by decide)
        · rw [hb1]; exact pair3SFInt_of_isSquarefree hψ_sf (by decide)
        · rw [hb1, hb2]; exact pair3SFInt_of_isSquarefree hψ_sf (by decide)
        · rw [hb1, hb2]; exact tripleSFInt_of_isSquarefree hψ_sf
      rcases ht2_cases with ht2 | ht2
      · have hmem := hmem_pref [0, 1] rfl ht2
        rw [cyclicCandidatesPrefInt12_a] at hmem; exact List.not_mem_nil hmem
      · have hmem := hmem_pref [0, 2] rfl ht2
        rw [cyclicCandidatesPrefInt12_b] at hmem; exact List.not_mem_nil hmem

/-- **Theorem 10 (Thue-morphism variant for all positive `L < 13`)**: no positive-rank `L`-uniform
cyclic morphism on `Fin 3` with `L < 13` is both squarefree and a Thue morphism. -/
theorem theorem10_thue_no_cyclic_squarefree_lt_13 (L : ℕ) [NeZero L] (hL13 : L < 13)
    (φ : TauCeti.UniformMorphism L (Fin 3)) :
    ¬ (IsCyclic φ ∧ FreeMonoid.IsSquarefreeMorphism φ.toEnd ∧
      FreeMonoid.IsThueMorphism φ.toEnd) := by
  rintro ⟨hcyc, hsf, hth⟩
  exact theorem10_no_cyclic_squarefree_lt_13 L (rank_ge_two_of_isThueMorphism_toEnd φ hth) hL13 φ
    ⟨hcyc, φ.isSquarefree_iff_toEnd.mpr hsf⟩

end Theorem10CyclicRank13

/-! ### 5. Section 9 Theorem 11: no squarefree, cubefree, overlap-free morphisms of rank `< 13` -/

section Theorem11SfCfOfRank13

private def sfOfCandidatesPrefInt12 (pref : List Int) :
    List (List Int × List Int × List Int) :=
  let allW := sfWordsInt 12 []
  let o0 := allW.filter fun w ↦ w.take pref.length == pref && w.getLast? == some 0
  let o1 := allW.filter fun w ↦ w.head? == some 1 && w.getLast? == some 1
  let o2 := allW.filter fun w ↦ w.head? == some 2 && w.getLast? == some 2
  o0.flatMap fun b0 ↦
    let c1 := (o1.filter fun b1 ↦ pair2SFInt b0 b1).filter fun b1 ↦ pair3SFInt b0 b1
    let c2 := (o2.filter fun b2 ↦ pair2SFInt b0 b2).filter fun b2 ↦ pair3SFInt b0 b2
    c1.flatMap fun b1 ↦
      (c2.filter fun b2 ↦ tripleSFInt b0 b1 b2).map fun b2 ↦ (b0, b1, b2)

private lemma sfOfCandidatesPrefInt12_a : sfOfCandidatesPrefInt12 [0, 1] = [] := by decide
private lemma sfOfCandidatesPrefInt12_b : sfOfCandidatesPrefInt12 [0, 2] = [] := by decide

private lemma block_last_eq_of_sf_first_id {L : ℕ} [NeZero L]
    {ψ : TauCeti.UniformMorphism L (Fin 3)} (hsf : ψ.IsSquarefree)
    (h0 : ∀ a : Fin 3, ψ.block a 0 = a) (a : Fin 3) :
    ψ.block a ⟨L - 1, Nat.sub_lt (NeZero.pos L) Nat.one_pos⟩ = a := by
  by_contra hne
  have hL : 1 ≤ L := NeZero.pos L
  let y := ψ.block a ⟨L - 1, Nat.sub_lt hL Nat.one_pos⟩
  have hay : a ≠ y := Ne.symm hne
  have hsq : ([y] ++ [y]) <:+: ψ.expandWord [a, y] := by
    refine ⟨(ψ.wordBlock a).take (L - 1), (ψ.wordBlock y).drop 1, ?_⟩
    rw [ψ.expandWord_cons, ψ.expandWord_singleton]
    have ha_eq : ψ.wordBlock a = (ψ.wordBlock a).take (L - 1) ++ [y] := by
      refine List.ext_getElem (by simp; omega) fun i hi _ ↦ ?_
      by_cases hi1 : i < L - 1
      · rw [List.getElem_append_left (by simp; omega), List.getElem_take]
      · have hi_eq : i = L - 1 := by simp at hi; omega
        subst hi_eq
        rw [List.getElem_append_right (by simp)]
        simp [y]
    have hy_eq : ψ.wordBlock y = [y] ++ (ψ.wordBlock y).drop 1 := by
      refine List.ext_getElem (by simp; omega) fun i hi _ ↦ ?_
      cases i with
      | zero =>
        rw [List.getElem_append_left (by simp), ψ.getElem_wordBlock]
        simpa using h0 y
      | succ i =>
        rw [List.getElem_append_right (by simp)]
        simp
    conv_rhs => rw [ha_eq, hy_eq]
    simp only [List.append_assoc]
  exact hsf [a, y] (isSquarefreeWord_pair hay) ([y] ++ [y]) hsq ⟨[y], by simp, rfl⟩

/-- **Theorem 11 (strong `Fin 3` form: `IsSquarefree ∧ IsOverlapFree`)**: for `2 ≤ L < 13`, no
`L`-uniform morphism on `Fin 3` is simultaneously squarefree and overlap-free. -/
theorem theorem11_no_sf_of_lt_13_fin3 (L : ℕ) (hL2 : 2 ≤ L) (hL13 : L < 13)
    (φ : TauCeti.UniformMorphism L (Fin 3)) : ¬ (φ.IsSquarefree ∧ φ.IsOverlapFree) := by
  rintro ⟨hsf, hov⟩
  by_cases hL11 : L < 11
  · exact theorem9_no_squarefree_lt_11_fin3 L hL2 hL11 φ hsf
  · rcases (by omega : L = 11 ∨ L = 12) with rfl | rfl
    · obtain ⟨hbij, _⟩ := lemma23_uniform φ hov
      have hmem := (theorem9_iff_mem_appendixBRank11 φ).mp hsf
      have hhd : ∀ a : Fin 3, (φ.wordBlock a).head? = some (φ.block a 0) := fun a ↦ by
        have hpos : 0 < (φ.wordBlock a).length := by simp
        rw [List.head?_eq_some_head (List.ne_nil_of_length_pos hpos),
          List.head_eq_getElem_zero, φ.getElem_wordBlock]
        rfl
      refine not_first_bijective_of_mem_appendixBRank11 (blockTriple φ) hmem ?_
      rw [blockTriple_def]
      dsimp only
      rw [hhd 0, hhd 1, hhd 2]
      exact ⟨(Option.some_injective _).ne (hbij.1.ne (by decide)),
        (Option.some_injective _).ne (hbij.1.ne (by decide)),
        (Option.some_injective _).ne (hbij.1.ne (by decide))⟩
    · obtain ⟨hbij, _⟩ := lemma23_uniform φ hov
      let σ : Equiv.Perm (Fin 3) := Equiv.ofBijective (fun a ↦ φ.block a 0) hbij
      let ψ := permLeft σ.symm φ
      have hψ_sf : ψ.IsSquarefree := isSquarefree_permLeft σ.symm hsf
      have h0 : ∀ a : Fin 3, ψ.block a 0 = a := fun a ↦ σ.symm_apply_apply a
      have hlast : ∀ a : Fin 3, ψ.block a 11 = a := fun a ↦
        block_last_eq_of_sf_first_id hψ_sf h0 a
      have hhd : ∀ a : Fin 3, ((ψ.wordBlock a).map fin3ToInt).head? = some (fin3ToInt a) :=
        fun a ↦ by
          have hpos : 0 < (ψ.wordBlock a).length := by simp
          rw [List.head?_map, List.head?_eq_some_head (List.ne_nil_of_length_pos hpos),
            List.head_eq_getElem_zero, ψ.getElem_wordBlock]
          change Option.map fin3ToInt (some (ψ.block a 0)) = some (fin3ToInt a)
          rw [h0 a, Option.map_some]
      have hgl : ∀ a : Fin 3, ((ψ.wordBlock a).map fin3ToInt).getLast? = some (fin3ToInt a) :=
        fun a ↦ by
          have hpos : 0 < (ψ.wordBlock a).length := by simp
          have hne : ψ.wordBlock a ≠ [] := List.ne_nil_of_length_pos hpos
          rw [List.getLast?_map, List.getLast?_eq_some_getLast hne, List.getLast_eq_getElem hne]
          simp only [ψ.length_wordBlock, Nat.reduceSub, ψ.getElem_wordBlock, Option.map_some]
          exact congrArg (some ∘ fin3ToInt) (hlast a)
      have hb : ∀ a : Fin 3, (ψ.wordBlock a).map fin3ToInt ∈ sfWordsInt 12 [] := fun a ↦
        mem_sfWordsInt_nil (ψ.length_wordBlock a)
          (by simpa [ψ.expandWord_singleton] using hψ_sf [a] (List.isSquarefreeWord_singleton a))
      have ht2_cases :
          ((ψ.wordBlock 0).map fin3ToInt).take 2 = [0, 1] ∨
            ((ψ.wordBlock 0).map fin3ToInt).take 2 = [0, 2] := by
        have hwb0_sf : (ψ.wordBlock 0).IsSquarefreeWord := by
          simpa [ψ.expandWord_singleton] using hψ_sf [0] (List.isSquarefreeWord_singleton 0)
        let a1 := ψ.block 0 1
        have htk2 : (ψ.wordBlock 0).take 2 = [0, a1] := by
          refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
          rw [List.length_take, ψ.length_wordBlock] at hi
          rcases i with _ | _ | i
          · rw [List.getElem_take, ψ.getElem_wordBlock]; exact h0 0
          · rw [List.getElem_take, ψ.getElem_wordBlock]; rfl
          · omega
        have ha1_ne : a1 ≠ 0 := by
          intro heq
          have htk00 : (ψ.wordBlock 0).take 2 = [0, 0] := heq ▸ htk2
          have hpre : [0, 0] <+: ψ.wordBlock 0 := by
            refine ⟨(ψ.wordBlock 0).drop 2, ?_⟩
            rw [← htk00, List.take_append_drop]
          exact hwb0_sf [0, 0] hpre.isInfix ⟨[0], by simp, rfl⟩
        rw [← List.map_take, htk2]
        exact (by decide : ∀ z : Fin 3, z ≠ 0 →
          [0, z].map fin3ToInt = [0, 1] ∨ [0, z].map fin3ToInt = [0, 2]) a1 ha1_ne
      have hmem_pref : ∀ {pref : List Int}, pref.length = 2 →
          ((ψ.wordBlock 0).map fin3ToInt).take 2 = pref →
            tripleToInt (blockTriple ψ) ∈ sfOfCandidatesPrefInt12 pref := by
        intro pref hplen htk
        simp only [sfOfCandidatesPrefInt12, List.mem_flatMap, List.mem_map, List.mem_filter,
          Bool.and_eq_true, beq_iff_eq, hplen]
        refine ⟨(ψ.wordBlock 0).map fin3ToInt, ⟨hb 0, htk, hgl 0⟩,
          (ψ.wordBlock 1).map fin3ToInt,
          ⟨⟨⟨hb 1, hhd 1, hgl 1⟩, pair2SFInt_of_isSquarefree hψ_sf (by decide)⟩,
            pair3SFInt_of_isSquarefree hψ_sf (by decide)⟩,
          (ψ.wordBlock 2).map fin3ToInt,
          ⟨⟨⟨⟨hb 2, hhd 2, hgl 2⟩, pair2SFInt_of_isSquarefree hψ_sf (by decide)⟩,
            pair3SFInt_of_isSquarefree hψ_sf (by decide)⟩,
            tripleSFInt_of_isSquarefree hψ_sf⟩, ?_⟩
        rw [blockTriple_def, tripleToInt]
      rcases ht2_cases with ht2 | ht2
      · have hmem := hmem_pref rfl ht2
        rw [sfOfCandidatesPrefInt12_a] at hmem
        exact List.not_mem_nil hmem
      · have hmem := hmem_pref rfl ht2
        rw [sfOfCandidatesPrefInt12_b] at hmem
        exact List.not_mem_nil hmem

/-- **Theorem 11 (`Fin 3`)**: for `2 ≤ L < 13`, no `L`-uniform morphism on `Fin 3` is
simultaneously squarefree, cubefree, and overlap-free. -/
theorem theorem11_no_sf_cf_of_lt_13_fin3 (L : ℕ) (hL2 : 2 ≤ L) (hL13 : L < 13)
    (φ : TauCeti.UniformMorphism L (Fin 3)) :
    ¬ (φ.IsSquarefree ∧ φ.IsCubefree ∧ φ.IsOverlapFree) :=
  fun ⟨hsf, _, hov⟩ ↦ theorem11_no_sf_of_lt_13_fin3 L hL2 hL13 φ ⟨hsf, hov⟩

/-- **Theorem 11**: over any three-letter alphabet `α`, for `2 ≤ L < 13`, no `L`-uniform morphism
is simultaneously squarefree, cubefree, and overlap-free. -/
theorem theorem11_no_sf_cf_of_lt_13 {α : Type*} [Fintype α]
    (hcard : Fintype.card α = 3) (L : ℕ) (hL2 : 2 ≤ L) (hL13 : L < 13)
    (φ : TauCeti.UniformMorphism L α) :
    ¬ (φ.IsSquarefree ∧ φ.IsCubefree ∧ φ.IsOverlapFree) := by
  classical
  let e := Fintype.equivFinOfCardEq hcard
  rintro ⟨hsf, _, hov⟩
  exact theorem11_no_sf_of_lt_13_fin3 L hL2 hL13 (mapUniform e φ)
    ⟨(isSquarefree_mapUniform_iff e φ).mpr hsf, (isOverlapFree_mapUniform_iff e φ).mpr hov⟩

/-- **Theorem 11 (Thue-morphism variant for all positive `L < 13`)**: over any three-letter
alphabet `α`, no positive-rank `L`-uniform morphism with `L < 13` has a squarefree Thue
free-monoid endomorphism `φ.toEnd`. -/
theorem theorem11_thue_no_sf_cf_of_lt_13 {α : Type*} [Fintype α]
    (hcard : Fintype.card α = 3) (L : ℕ) [NeZero L] (hL13 : L < 13)
    (φ : TauCeti.UniformMorphism L α) :
    ¬ (FreeMonoid.IsSquarefreeMorphism φ.toEnd ∧ FreeMonoid.IsThueMorphism φ.toEnd) := by
  rintro ⟨hsf, hth⟩
  have hth_u := φ.isThue_iff_toEnd.mpr hth
  exact theorem11_no_sf_cf_of_lt_13 hcard L hth_u.1 hL13 φ
    ⟨φ.isSquarefree_iff_toEnd.mpr hsf, hth_u.2.1, hth_u.2.2.1⟩

end Theorem11SfCfOfRank13

end Papers.arxiv_1505_00019
