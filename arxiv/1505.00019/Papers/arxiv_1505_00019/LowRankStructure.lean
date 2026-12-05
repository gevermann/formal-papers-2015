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

public import Papers.arxiv_1505_00019.Defs
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Ring

/-!
# Structural First/Last-Letter and Boundary Lemmas for Finite-Alphabet Morphisms

This module formalizes shared block-indexing and overlap-period helpers together with the three
structural lemmas (Lemmas (23)–(25)) from Section 7 ("Low-rank morphisms") of Boris Zolotov,
*"Another Solution to the Thue Problem of Non-Repeating Words"* (`arXiv:1505.00019v1`), proved in
full generality over any finite alphabet `[Finite α]`:

1. **Lemma (23) (`lemma23_of_isOverlapFreeMorphism`, `lemma23`, `lemma23_uniform`)**: for any
   non-erasing overlap-free (and in particular Thue) morphism on a finite alphabet `α`, the
   first letters of the images of `α` are pairwise distinct (bijective) and the last letters are
   pairwise distinct (bijective).
2. **Lemma (24) (`lemma24_of_isCubefree_of_isOverlapFree`, `lemma24`, `lemma24_uniform`)**: for any
   cubefree and overlap-free morphism on a finite alphabet `α` whose letter images have length at
   least `2`, the first two letters of each image are distinct and the last two letters are
   distinct.
3. **Lemma (25) (`lemma25_of_isWeaklySquarefree_of_isOverlapFree`, `lemma25`, `lemma25_uniform`)**:
   for any non-erasing weakly squarefree and overlap-free morphism on a finite alphabet `α`, the
   first and last letters of each letter image coincide.

## Main declarations

- `drop_take_expandWord`, `getElem_expandWord_block`, `getElem_of_eq_append`,
  `not_isOverlapFreeWord_iff_exists_period`, `false_of_overlap_small_period`,
  `isSquarefreeWord_pair`.
- `lemma23_of_isOverlapFreeMorphism`, `ne_nil_of_isThueMorphism`, `lemma23`, `lemma23_uniform`.
- `lemma24_of_isCubefree_of_isOverlapFree`, `lemma24`, `lemma24_uniform`.
- `lemma25_of_isWeaklySquarefree_of_isOverlapFree`, `lemma25`, `lemma25_uniform`.

## Source correspondence

- **Section 7, Lemma (23)** — `lemma23_of_isOverlapFreeMorphism`, `lemma23`, `lemma23_uniform`.
- **Section 7, Lemma (24)** — `lemma24_of_isCubefree_of_isOverlapFree`, `lemma24`,
  `lemma24_uniform`.
- **Section 7, Lemma (25)** — `lemma25_of_isWeaklySquarefree_of_isOverlapFree`, `lemma25`,
  `lemma25_uniform`.
-/

@[expose] public section

namespace Papers.arxiv_1505_00019

/-! ### 1. Shared word-indexing, period, and short-factor helpers -/

section WordSlicingHelpers

/-- Slice of `φ.expandWord w` starting at block `k` and spanning `m` blocks. -/
lemma drop_take_expandWord {L : ℕ} {α : Type*} (φ : TauCeti.UniformMorphism L α)
    (w : List α) (k m : ℕ) :
    ((φ.expandWord w).drop (L * k)).take (L * m) = φ.expandWord ((w.drop k).take m) := by
  by_cases hk : k ≤ w.length
  · rcases le_total m (w.length - k) with hm | hm
    · have hlen1 : (φ.expandWord (w.take k)).length = L * k := by
        rw [φ.length_expandWord, List.length_take, Nat.min_eq_left hk]
      have hlen2 : (φ.expandWord ((w.drop k).take m)).length = L * m := by
        rw [φ.length_expandWord, List.length_take, List.length_drop, Nat.min_eq_left hm]
      conv_lhs =>
        rw [← List.take_append_drop k w, φ.expandWord_append, List.drop_left' hlen1,
          ← List.take_append_drop m (w.drop k), φ.expandWord_append, List.take_left' hlen2]
    · have h1 : (w.drop k).take m = w.drop k :=
        List.take_of_length_le (by rw [List.length_drop]; exact hm)
      have h2 : ((φ.expandWord w).drop (L * k)).take (L * m) = (φ.expandWord w).drop (L * k) :=
        List.take_of_length_le
          (by rw [List.length_drop, φ.length_expandWord, ← Nat.mul_sub_left_distrib]
              exact Nat.mul_le_mul_left L hm)
      rw [h1, h2]
      have hlen1 : (φ.expandWord (w.take k)).length = L * k := by
        rw [φ.length_expandWord, List.length_take, Nat.min_eq_left hk]
      conv_lhs =>
        rw [← List.take_append_drop k w, φ.expandWord_append, List.drop_left' hlen1]
  · have hk' : w.length ≤ k := Nat.le_of_not_ge hk
    have h1 : (φ.expandWord w).length ≤ L * k := by
      rw [φ.length_expandWord]; exact Nat.mul_le_mul_left L hk'
    rw [List.drop_eq_nil_of_le h1, List.take_nil, List.drop_eq_nil_of_le hk', List.take_nil,
      φ.expandWord_nil]

/-- Indexing into `φ.expandWord w` at `L * q + r` (`r < L`) yields `φ.block w[q] ⟨r, hr⟩`. -/
lemma getElem_expandWord_block {L : ℕ} [NeZero L] {α : Type*}
    (φ : TauCeti.UniformMorphism L α) (w : List α) {m q r : ℕ}
    (hm : m < (φ.expandWord w).length) (hr : r < L) (hm_eq : m = L * q + r) :
    (φ.expandWord w)[m] =
      φ.block (w[q]'(by rw [φ.length_expandWord] at hm; nlinarith)) ⟨r, hr⟩ := by
  rw [φ.getElem_expandWord w m hm]
  have hL : 0 < L := NeZero.pos L
  have hd : m / L = q := by
    rw [hm_eq, Nat.add_comm (L * q) r, Nat.add_mul_div_left r q hL, Nat.div_eq_of_lt hr, zero_add]
  have hmod : m % L = r := by
    rw [hm_eq, Nat.add_comm (L * q) r, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
  congr 1
  · congr 1
  · exact Fin.ext hmod

/-- Indexing into a word decomposed as `pre ++ mid ++ post` within `mid`. -/
lemma getElem_of_eq_append {α : Type*} {z pre mid post : List α}
    (h : z = pre ++ mid ++ post) (i : ℕ) (hi : i < mid.length) :
    z[pre.length + i]'(by rw [h]; simp only [List.length_append]; omega) = mid[i]'hi := by
  subst z
  rw [List.getElem_append_left (by simp only [List.length_append]; omega),
    List.getElem_append_right (Nat.le_add_right _ _)]
  simp only [Nat.add_sub_cancel_left]

/-- Characterization of non-overlap-free finite words via a start index `s` and period `p ≥ 1`. -/
lemma not_isOverlapFreeWord_iff_exists_period {α : Type*} {z : List α} :
    ¬ z.IsOverlapFreeWord ↔
      ∃ (s p : ℕ) (_ : 1 ≤ p) (hbound : s + 2 * p < z.length),
        ∀ (r : ℕ) (hr : r ≤ p), z[s + r]'(by omega) = z[s + p + r]'(by omega) := by
  refine ⟨fun hz ↦ ?_, fun ⟨s, p, hp, hbound, heq⟩ hz ↦ ?_⟩
  · rw [List.isOverlapFreeWord_iff] at hz
    push Not at hz
    rcases hz with ⟨u, ⟨pre, post, hpp⟩, a, x, rfl⟩
    let p := ([a] ++ x).length
    have hp_eq : p = x.length + 1 := by simp [p]; omega
    have hbound : pre.length + 2 * p < z.length := by
      have := congrArg List.length hpp
      simp only [List.length_append, List.length_singleton, hp_eq] at this ⊢
      omega
    have hlen_ov : ([a] ++ x ++ [a] ++ x ++ [a]).length = 2 * p + 1 := by
      simp only [List.length_append, List.length_singleton, hp_eq]; omega
    refine ⟨pre.length, p, by omega, hbound, fun r hr ↦ ?_⟩
    have hpr_idx : z[pre.length + p + r]'(by omega) = z[pre.length + (p + r)]'(by omega) := by
      congr 1; omega
    rw [getElem_of_eq_append hpp.symm r (by rw [hlen_ov]; omega),
      hpr_idx, getElem_of_eq_append hpp.symm (p + r) (by rw [hlen_ov]; omega)]
    let u := [a] ++ x
    have hu_len : u.length = p := rfl
    have hv1 : [a] ++ x ++ [a] ++ x ++ [a] = u ++ (u ++ [a]) := by
      simp only [u, List.append_assoc]
    have hv2 : [a] ++ x ++ [a] ++ x ++ [a] = (u ++ u) ++ [a] := by
      simp only [u, List.append_assoc]
    rcases lt_or_eq_of_le hr with hr_lt | rfl
    · have h1 : ([a] ++ x ++ [a] ++ x ++ [a])[r]'(by omega) = u[r]'hr_lt := by
        have hc : ([a] ++ x ++ [a] ++ x ++ [a])[r]'(by omega) =
            (u ++ (u ++ [a]))[r]'(by rw [← hv1, hlen_ov]; omega) := by congr 1
        rw [hc, List.getElem_append_left hr_lt]
      have h2 : ([a] ++ x ++ [a] ++ x ++ [a])[p + r]'(by omega) = u[r]'hr_lt := by
        have hc : ([a] ++ x ++ [a] ++ x ++ [a])[p + r]'(by omega) =
            (u ++ (u ++ [a]))[u.length + r]'(by rw [← hv1, hlen_ov, hu_len]; omega) := by
          congr 1
        rw [hc, List.getElem_append_right (Nat.le_add_right _ _)]
        simp only [Nat.add_sub_cancel_left]
        exact List.getElem_append_left hr_lt
      exact h1.trans h2.symm
    · have h1 : ([a] ++ x ++ [a] ++ x ++ [a])[p]'(by omega) = a := by
        have hc : ([a] ++ x ++ [a] ++ x ++ [a])[p]'(by omega) =
            (u ++ (u ++ [a]))[u.length]'(by rw [← hv1, hlen_ov, hu_len]; omega) := by
          congr 1
        rw [hc, List.getElem_append_right (le_refl _)]
        simp only [Nat.sub_self]
        rfl
      have h2 : ([a] ++ x ++ [a] ++ x ++ [a])[p + p]'(by omega) = a := by
        have hlen2 : (u ++ u).length = p + p := by simp [hu_len]
        have hc : ([a] ++ x ++ [a] ++ x ++ [a])[p + p]'(by omega) =
            ((u ++ u) ++ [a])[(u ++ u).length]'(by rw [← hv2, hlen_ov, hlen2]; omega) := by
          congr 1; exact hlen2.symm
        rw [hc, List.getElem_append_right (le_refl _)]
        simp only [Nat.sub_self]
        rfl
      exact h1.trans h2.symm
  · let u := (z.drop s).take (2 * p + 1)
    have hu_len : u.length = 2 * p + 1 := by simp [u]; omega
    refine hz u ((List.take_prefix _ _).isInfix.trans (List.drop_suffix _ _).isInfix)
      (List.isWordOverlap_iff_take_eq_drop.mpr ⟨by omega, by omega, ?_⟩)
    rw [show (u.length + 1) / 2 = p + 1 by omega, show u.length / 2 = p by omega]
    refine List.ext_getElem (by simp [u, hu_len]; omega) fun r hr1 _ ↦ ?_
    have hrp : r ≤ p := by simp [u, hu_len] at hr1; omega
    simp only [u, List.getElem_take, List.getElem_drop]
    simpa only [Nat.add_assoc] using heq r hrp

/-- Small-period overlap impossibility in `φ.expandWord w` from bounded-length overlap-freeness. -/
lemma false_of_overlap_small_period {L B : ℕ} (hL : 0 < L)
    (φ : TauCeti.UniformMorphism L (Fin 3))
    (hsmall : ∀ u : List (Fin 3),
      u.length ≤ B → u.IsOverlapFreeWord → (φ.expandWord u).IsOverlapFreeWord)
    {w : List (Fin 3)} (hw : w.IsOverlapFreeWord) {s p : ℕ} (hp : 1 ≤ p)
    (hbound : s + 2 * p < (φ.expandWord w).length)
    (heq : ∀ (r : ℕ) (hr : r ≤ p),
      (φ.expandWord w)[s + r]'(by omega) = (φ.expandWord w)[s + p + r]'(by omega))
    (hsm : s % L + 2 * p < L * B) : False := by
  let k := s / L
  let m := min B (w.length - k)
  let u := (w.drop k).take m
  have hdiv : L * k + s % L = s := Nat.div_add_mod s L
  have hk_le : k ≤ w.length := by
    rw [φ.length_expandWord] at hbound
    have : L * k < L * w.length := by omega
    exact le_of_lt ((Nat.mul_lt_mul_left hL).mp this)
  have hu_of : u.IsOverlapFreeWord :=
    hw.of_infix ((List.take_prefix m _).isInfix.trans (List.drop_suffix k w).isInfix)
  have himg_of : (φ.expandWord u).IsOverlapFreeWord := hsmall u (by simp [u, m]) hu_of
  have hlen_w : (φ.expandWord w).length = L * w.length := φ.length_expandWord w
  have hu_len : u.length = m := by
    rw [List.length_take, List.length_drop, Nat.min_eq_left (Nat.min_le_right B (w.length - k))]
  have hr_lt : s % L + 2 * p < L * m := by
    rcases le_total B (w.length - k) with hB | hB
    · dsimp only [m]; rwa [Nat.min_eq_left hB]
    · dsimp only [m]
      rw [Nat.min_eq_right hB, Nat.mul_sub_left_distrib]
      omega
  have hslice := drop_take_expandWord φ w k m
  refine absurd himg_of (not_isOverlapFreeWord_iff_exists_period.mpr
    ⟨s % L, p, hp, by rw [φ.length_expandWord, hu_len]; exact hr_lt, fun r hr ↦ ?_⟩)
  have hget_u : ∀ (idx : ℕ) (hidx : idx < L * m),
      (φ.expandWord u)[idx]'(by rw [φ.length_expandWord, hu_len]; exact hidx) =
        (φ.expandWord w)[L * k + idx]'(by
          have : L * k + L * m ≤ L * w.length := by
            rw [← Nat.mul_add]
            exact Nat.mul_le_mul_left L (by dsimp only [m]; omega)
          omega) := fun idx hidx ↦ by
    have h1 : (φ.expandWord u)[idx]'(by rw [φ.length_expandWord, hu_len]; exact hidx) =
        (((φ.expandWord w).drop (L * k)).take (L * m))[idx]'(by
          rw [hslice]; change idx < (φ.expandWord u).length
          rw [φ.length_expandWord, hu_len]; exact hidx) := by
      congr 1; exact hslice.symm
    rw [h1, List.getElem_take, List.getElem_drop]
  rw [hget_u (s % L + r) (by omega), hget_u (s % L + p + r) (by omega)]
  have ha1 : L * k + (s % L + r) = s + r := by omega
  have ha2 : L * k + (s % L + p + r) = s + p + r := by omega
  simp only [ha1, ha2]
  exact heq r hr

private lemma isOverlapFreeWord_of_map {α β : Type*} {f : α → β} {w : List α}
    (hw : (w.map f).IsOverlapFreeWord) : w.IsOverlapFreeWord := by
  rintro u hu ⟨a, x, rfl⟩
  exact hw (([a] ++ x ++ [a] ++ x ++ [a]).map f)
    (List.infix_map_iff.mpr ⟨[a] ++ x ++ [a] ++ x ++ [a], hu, rfl⟩)
    ⟨f a, x.map f, by simp only [List.map_append, List.map_singleton]⟩

private lemma isOverlapFreeWord_pair_left {α : Type*} {a b : α} (hab : a ≠ b) :
    ([a, a, b] : List α).IsOverlapFreeWord := by
  classical
  have h01 : ([0, 0, 1] : List (Fin 2)).IsOverlapFreeWord := by decide
  have hm : ([a, a, b].map fun x ↦ if x = a then (0 : Fin 2) else 1) = [0, 0, 1] := by
    simp [hab.symm]
  exact isOverlapFreeWord_of_map (hm ▸ h01)

private lemma isOverlapFreeWord_pair_right {α : Type*} {a b : α} (hab : a ≠ b) :
    ([a, b, b] : List α).IsOverlapFreeWord := by
  classical
  have h01 : ([0, 1, 1] : List (Fin 2)).IsOverlapFreeWord := by decide
  have hm : ([a, b, b].map fun x ↦ if x = a then (0 : Fin 2) else 1) = [0, 1, 1] := by
    simp [hab.symm]
  exact isOverlapFreeWord_of_map (hm ▸ h01)

private lemma isOverlapFreeWord_babb {α : Type*} {a b : α} (hab : a ≠ b) :
    ([b, a, b, b] : List α).IsOverlapFreeWord := by
  classical
  have h01 : ([1, 0, 1, 1] : List (Fin 2)).IsOverlapFreeWord := by decide
  have hm : ([b, a, b, b].map fun x ↦ if x = a then (0 : Fin 2) else 1) = [1, 0, 1, 1] := by
    simp [hab.symm]
  exact isOverlapFreeWord_of_map (hm ▸ h01)

private lemma isCubefreeWord_pair {α : Type*} (a b : α) :
    ([a, b] : List α).IsCubefreeWord := fun u hu hcb ↦ by
  have h3 := hcb.three_dvd_length
  have hpos : 0 < u.length := List.length_pos_of_ne_nil hcb.ne_nil
  have hle := hu.length_le
  simp only [List.length_cons, List.length_nil] at hle
  rcases h3 with ⟨k, hk⟩
  omega

private lemma isWeaklySquarefreeWord_pair {α : Type*} {a b : α} (hab : a ≠ b) :
    ([a, b] : List α).IsWeaklySquarefreeWord := by
  classical
  have h01 : ([0, 1] : List (Fin 2)).IsWeaklySquarefreeWord := by decide
  have hm : ([a, b].map fun x ↦ if x = a then (0 : Fin 2) else 1) = [0, 1] := by
    simp [hab.symm]
  exact List.IsWeaklySquarefreeWord.of_map (hm ▸ h01)

/-- Every two-letter word `[a, b]` with `a ≠ b` is squarefree. -/
lemma isSquarefreeWord_pair {α : Type*} {a b : α} (hab : a ≠ b) :
    ([a, b] : List α).IsSquarefreeWord :=
  (isWeaklySquarefreeWord_pair hab).isSquarefreeWord_of_length_le_three (by simp)

end WordSlicingHelpers

/-! ### 2. Section 7: Structural lemmas for ternary morphisms (Lemmas 23–25) -/

section Section7StructuralLemmas

private lemma ne_nil_of_isProlongableAt {α : Type*} {σ : Monoid.End (FreeMonoid α)} {a : α}
    (h : FreeMonoid.IsProlongableAt σ a) : (σ (.of a)).toList ≠ [] := by
  intro hnil
  have hσa : σ (.of a) = 1 := FreeMonoid.ext hnil
  have hpow : ∀ n : ℕ, ((σ ^ n) (.of a)).toList.length ≤ 1 := by
    intro n
    cases n with
    | zero => simp
    | succ m =>
      have hm : (σ ^ (m + 1)) (.of a) = 1 := by
        induction m with
        | zero => simpa using hσa
        | succ k ih => rw [pow_succ', Monoid.End.coe_mul, Function.comp_apply, ih, map_one]
      simp [hm]
  obtain ⟨n, hn⟩ := h.2 2
  have := hpow n
  omega

private lemma ne_nil_of_isOverlapFreeMorphism {α : Type*}
    {σ : Monoid.End (FreeMonoid α)} (hσ : FreeMonoid.IsOverlapFreeMorphism σ)
    {a₀ : α} (ha₀ : (σ (.of a₀)).toList ≠ []) : ∀ a : α, (σ (.of a)).toList ≠ [] := by
  intro a ha
  have hab : a ≠ a₀ := fun h ↦ ha₀ (h ▸ ha)
  have hof := hσ [a₀, a, a₀, a₀] (isOverlapFreeWord_babb hab)
  set u := (σ (.of a₀)).toList
  have hmap : FreeMonoid.wordMap σ [a₀, a, a₀, a₀] = u ++ u ++ u := by
    rw [FreeMonoid.wordMap_cons, FreeMonoid.wordMap_cons, FreeMonoid.wordMap_cons,
      FreeMonoid.wordMap_singleton, ha, List.nil_append, List.append_assoc]
  rw [hmap] at hof
  have hcb : List.IsWordCube (u ++ u ++ u) := ⟨u, ha₀, rfl⟩
  obtain ⟨v, hvu, hov⟩ := hcb.exists_isWordOverlap
  exact hof v hvu hov

/-- For a non-erasing overlap-free endomorphism `σ` over any finite alphabet `α`, the first
letters of `(σ (.of a)).toList` are pairwise distinct (and bijective), and the last letters are
pairwise distinct (and bijective). -/
theorem lemma23_of_isOverlapFreeMorphism {α : Type*} [Finite α]
    (σ : Monoid.End (FreeMonoid α))
    (hσ : FreeMonoid.IsOverlapFreeMorphism σ) (hne : ∀ a : α, (σ (.of a)).toList ≠ []) :
    Function.Bijective (fun a : α ↦ (σ (.of a)).toList.head (hne a)) ∧
      Function.Bijective (fun a : α ↦ (σ (.of a)).toList.getLast (hne a)) := by
  have hinj_head : Function.Injective (fun a : α ↦ (σ (.of a)).toList.head (hne a)) := by
    intro a b hab
    by_contra hne_ab
    obtain ⟨x, U, ha_eq⟩ := List.exists_cons_of_ne_nil (hne a)
    obtain ⟨y, W, hb_eq⟩ := List.exists_cons_of_ne_nil (hne b)
    have hxy : x = y := by simpa [ha_eq, hb_eq] using hab
    have ha_eq' : (σ (.of a)).toList = [x] ++ U := by simpa using ha_eq
    have hb_eq' : (σ (.of b)).toList = [x] ++ W := by simpa [hxy] using hb_eq
    have hof := hσ [a, a, b] (isOverlapFreeWord_pair_left hne_ab)
    have hmap : FreeMonoid.wordMap σ [a, a, b] = ([x] ++ U ++ [x] ++ U ++ [x]) ++ W := by
      rw [FreeMonoid.wordMap_cons, FreeMonoid.wordMap_cons, FreeMonoid.wordMap_singleton,
        ha_eq', hb_eq']
      simp only [List.append_assoc]
    exact hof ([x] ++ U ++ [x] ++ U ++ [x])
      ⟨[], W, by rw [hmap, List.nil_append]⟩ ⟨x, U, rfl⟩
  have hinj_last : Function.Injective (fun a : α ↦ (σ (.of a)).toList.getLast (hne a)) := by
    intro a b hab
    by_contra hne_ab
    set U := (σ (.of a)).toList.dropLast
    set W := (σ (.of b)).toList.dropLast
    set x := (σ (.of a)).toList.getLast (hne a)
    have ha_eq : (σ (.of a)).toList = U ++ [x] := (List.dropLast_append_getLast (hne a)).symm
    have hb_eq : (σ (.of b)).toList = W ++ [x] := by
      have hlast_eq : (σ (.of b)).toList.getLast (hne b) = x := hab.symm
      rw [← hlast_eq]
      exact (List.dropLast_append_getLast (hne b)).symm
    have hof := hσ [a, b, b] (isOverlapFreeWord_pair_right hne_ab)
    have hmap : FreeMonoid.wordMap σ [a, b, b] = U ++ ([x] ++ W ++ [x] ++ W ++ [x]) := by
      rw [FreeMonoid.wordMap_cons, FreeMonoid.wordMap_cons, FreeMonoid.wordMap_singleton,
        ha_eq, hb_eq]
      simp only [List.append_assoc]
    exact hof ([x] ++ W ++ [x] ++ W ++ [x])
      ⟨U, [], by rw [hmap, List.append_nil]⟩ ⟨x, W, rfl⟩
  exact ⟨Finite.injective_iff_bijective.mp hinj_head,
    Finite.injective_iff_bijective.mp hinj_last⟩

/-- Every Thue endomorphism has non-empty images on all letters. -/
lemma ne_nil_of_isThueMorphism {α : Type*} {σ : Monoid.End (FreeMonoid α)}
    (hσ : FreeMonoid.IsThueMorphism σ) : ∀ a : α, (σ (.of a)).toList ≠ [] := by
  obtain ⟨a₀, ha₀⟩ := hσ.2.2
  exact ne_nil_of_isOverlapFreeMorphism hσ.2.1 (ne_nil_of_isProlongableAt ha₀)

/-- For any Thue endomorphism `σ` over a finite alphabet `α`, the first letters of
`(σ (.of a)).toList` are pairwise distinct (and bijective), and the last letters are pairwise
distinct (and bijective). -/
theorem lemma23 {α : Type*} [Finite α]
    (σ : Monoid.End (FreeMonoid α)) (hσ : FreeMonoid.IsThueMorphism σ) :
    let hne := ne_nil_of_isThueMorphism hσ
    Function.Bijective (fun a : α ↦ (σ (.of a)).toList.head (hne a)) ∧
      Function.Bijective (fun a : α ↦ (σ (.of a)).toList.getLast (hne a)) :=
  lemma23_of_isOverlapFreeMorphism σ hσ.2.1 (ne_nil_of_isThueMorphism hσ)

/-- Uniform-morphism form of the first/last letter bijectivity property for overlap-free morphisms
of positive rank over a finite alphabet `α`. -/
theorem lemma23_uniform {L : ℕ} [NeZero L] {α : Type*} [Finite α]
    (φ : TauCeti.UniformMorphism L α) (hφ : φ.IsOverlapFree) :
    Function.Bijective (fun a : α ↦ φ.block a 0) ∧
      Function.Bijective
        (fun a : α ↦ φ.block a ⟨L - 1, Nat.sub_lt (NeZero.pos L) Nat.one_pos⟩) := by
  have hne : ∀ a : α, (φ.toEnd (.of a)).toList ≠ [] := fun a ↦ by
    rw [φ.toEnd_of, FreeMonoid.toList_ofList]
    exact List.ne_nil_of_length_pos (by simp [NeZero.pos L])
  obtain ⟨h1, h2⟩ := lemma23_of_isOverlapFreeMorphism φ.toEnd
    (φ.isOverlapFree_iff_toEnd.mp hφ) hne
  have hhead : (fun a : α ↦ (φ.toEnd (.of a)).toList.head (hne a)) =
      fun a : α ↦ φ.block a 0 := by
    ext a; simp [List.head_eq_getElem]
  have hlast : (fun a : α ↦ (φ.toEnd (.of a)).toList.getLast (hne a)) =
      fun a : α ↦ φ.block a ⟨L - 1, Nat.sub_lt (NeZero.pos L) Nat.one_pos⟩ := by
    ext a; simp [List.getLast_eq_getElem]
  exact ⟨hhead ▸ h1, hlast ▸ h2⟩

/-- For any cubefree and overlap-free endomorphism `σ` over a finite alphabet `α` and any letter
`a : α` whose block image has length at least `2`, the first two letters of `(σ (.of a)).toList`
are distinct and the last two letters are distinct. -/
theorem lemma24_of_isCubefree_of_isOverlapFree {α : Type*} [Finite α]
    (σ : Monoid.End (FreeMonoid α))
    (hcb : FreeMonoid.IsCubefreeMorphism σ) (hov : FreeMonoid.IsOverlapFreeMorphism σ)
    (a : α) (ha : 2 ≤ (σ (.of a)).toList.length) :
    (σ (.of a)).toList[0] ≠ (σ (.of a)).toList[1] ∧
      (σ (.of a)).toList[(σ (.of a)).toList.length - 2] ≠
        (σ (.of a)).toList[(σ (.of a)).toList.length - 1] := by
  have ha_ne : (σ (.of a)).toList ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hne : ∀ x : α, (σ (.of x)).toList ≠ [] := ne_nil_of_isOverlapFreeMorphism hov ha_ne
  obtain ⟨hhead_bij, hlast_bij⟩ := lemma23_of_isOverlapFreeMorphism σ hov hne
  constructor
  · intro heq
    set x := (σ (.of a)).toList[0]
    obtain ⟨b, hb⟩ := hlast_bij.2 x
    set U := (σ (.of b)).toList.dropLast
    set V := (σ (.of a)).toList.drop 2
    have hb_eq : (σ (.of b)).toList = U ++ [x] :=
      hb ▸ (List.dropLast_append_getLast (hne b)).symm
    have ha_eq : (σ (.of a)).toList = x :: x :: V := by
      refine List.ext_getElem (by simp [V]; omega) fun i hi _ ↦ ?_
      rcases i with _ | _ | i
      · rfl
      · exact heq.symm
      · rw [List.getElem_cons_succ, List.getElem_cons_succ, List.getElem_drop]
        congr 1; omega
    have hx2 : (x :: x :: V) = [x] ++ [x] ++ V := rfl
    have hcf := hcb [b, a] (isCubefreeWord_pair b a)
    have hmap : FreeMonoid.wordMap σ [b, a] = U ++ ([x] ++ [x] ++ [x]) ++ V := by
      rw [FreeMonoid.wordMap_cons, FreeMonoid.wordMap_singleton, hb_eq, ha_eq, hx2]
      simp only [List.append_assoc]
    exact hcf ([x] ++ [x] ++ [x]) ⟨U, V, hmap.symm⟩ ⟨[x], by simp, rfl⟩
  · intro heq
    set n := (σ (.of a)).toList.length
    set x := (σ (.of a)).toList[n - 1]
    obtain ⟨b, hb⟩ := hhead_bij.2 x
    obtain ⟨y, W, hb_eq⟩ := List.exists_cons_of_ne_nil (hne b)
    have hyx : y = x := by simpa [hb_eq] using hb
    have hb_eq' : (σ (.of b)).toList = [x] ++ W := by simpa [hyx] using hb_eq
    set P := (σ (.of a)).toList.take (n - 2)
    have ha_eq : (σ (.of a)).toList = P ++ [x, x] := by
      refine List.ext_getElem (by simp [P, n]; omega) fun i hi _ ↦ ?_
      by_cases hi2 : i < n - 2
      · rw [List.getElem_append_left (by simp [P, n]; omega), List.getElem_take]
      · have hlen_take : P.length = n - 2 := List.length_take_of_le (by omega)
        have hi_ge : P.length ≤ i := by omega
        rw [List.getElem_append_right hi_ge]
        rcases (by omega : i = n - 2 ∨ i = n - 1) with rfl | rfl
        · simp only [hlen_take, Nat.sub_self, List.getElem_cons_zero]
          dsimp only [n]; exact heq
        · have hsub1 : n - 1 - (n - 2) = 1 := by omega
          simp [hlen_take, hsub1, x]
    have hx2 : ([x, x] : List α) = [x] ++ [x] := rfl
    have hcf := hcb [a, b] (isCubefreeWord_pair a b)
    have hmap : FreeMonoid.wordMap σ [a, b] = P ++ ([x] ++ [x] ++ [x]) ++ W := by
      rw [FreeMonoid.wordMap_cons, FreeMonoid.wordMap_singleton, ha_eq, hb_eq', hx2]
      simp only [List.append_assoc]
    exact hcf ([x] ++ [x] ++ [x]) ⟨P, W, hmap.symm⟩ ⟨[x], by simp, rfl⟩

/-- Thue-morphism specialization of `lemma24_of_isCubefree_of_isOverlapFree`. -/
theorem lemma24 {α : Type*} [Finite α]
    (σ : Monoid.End (FreeMonoid α)) (hσ : FreeMonoid.IsThueMorphism σ)
    (a : α) (ha : 2 ≤ (σ (.of a)).toList.length) :
    (σ (.of a)).toList[0] ≠ (σ (.of a)).toList[1] ∧
      (σ (.of a)).toList[(σ (.of a)).toList.length - 2] ≠
        (σ (.of a)).toList[(σ (.of a)).toList.length - 1] :=
  lemma24_of_isCubefree_of_isOverlapFree σ hσ.1 hσ.2.1 a ha

/-- Uniform-morphism specialization of `lemma24_of_isCubefree_of_isOverlapFree` for rank `2 ≤ L`. -/
theorem lemma24_uniform {L : ℕ} (hL : 2 ≤ L) {α : Type*} [Finite α]
    (φ : TauCeti.UniformMorphism L α)
    (hcb : φ.IsCubefree) (hov : φ.IsOverlapFree) (a : α) :
    φ.block a ⟨0, by omega⟩ ≠ φ.block a ⟨1, by omega⟩ ∧
      φ.block a ⟨L - 2, by omega⟩ ≠ φ.block a ⟨L - 1, by omega⟩ := by
  have ha : 2 ≤ (φ.toEnd (.of a)).toList.length := by simp [hL]
  obtain ⟨h1, h2⟩ := lemma24_of_isCubefree_of_isOverlapFree φ.toEnd
    (φ.isCubefree_iff_toEnd.mp hcb) (φ.isOverlapFree_iff_toEnd.mp hov) a ha
  simpa using And.intro h1 h2

/-- For any non-erasing weakly squarefree and overlap-free endomorphism `σ` over a finite alphabet
`α`, the first and last letters of `(σ (.of a)).toList` are equal for every `a : α`. -/
theorem lemma25_of_isWeaklySquarefree_of_isOverlapFree {α : Type*} [Finite α]
    (σ : Monoid.End (FreeMonoid α))
    (hws : FreeMonoid.IsWeaklySquarefreeMorphism σ) (hov : FreeMonoid.IsOverlapFreeMorphism σ)
    (hne : ∀ a : α, (σ (.of a)).toList ≠ []) (a : α) :
    (σ (.of a)).toList.head (hne a) = (σ (.of a)).toList.getLast (hne a) := by
  obtain ⟨hhead_bij, _⟩ := lemma23_of_isOverlapFreeMorphism σ hov hne
  by_contra hne_hl
  set y := (σ (.of a)).toList.getLast (hne a)
  obtain ⟨b, hb⟩ := hhead_bij.2 y
  have hab : a ≠ b := fun h ↦ hne_hl (hb ▸ h ▸ rfl)
  set P := (σ (.of a)).toList.dropLast
  have ha_eq : (σ (.of a)).toList = P ++ [y] :=
    (List.dropLast_append_getLast (hne a)).symm
  obtain ⟨z, W, hb_eq⟩ := List.exists_cons_of_ne_nil (hne b)
  have hzy : z = y := by simpa [hb_eq] using hb
  have hb_eq' : (σ (.of b)).toList = [y] ++ W := by simpa [hzy] using hb_eq
  have hws_ab := hws [a, b] (isWeaklySquarefreeWord_pair hab)
  have hmap : FreeMonoid.wordMap σ [a, b] = P ++ ([y] ++ [] ++ [] ++ [y]) ++ W := by
    rw [FreeMonoid.wordMap_cons, FreeMonoid.wordMap_singleton, ha_eq, hb_eq']
    simp only [List.append_assoc, List.nil_append]
  exact hws_ab ([y] ++ [] ++ [] ++ [y]) ⟨P, W, hmap.symm⟩ ⟨y, [], rfl⟩

/-- Weakly squarefree Thue-morphism specialization of
`lemma25_of_isWeaklySquarefree_of_isOverlapFree`. -/
theorem lemma25 {α : Type*} [Finite α]
    (σ : Monoid.End (FreeMonoid α)) (hws : FreeMonoid.IsWeaklySquarefreeMorphism σ)
    (hth : FreeMonoid.IsThueMorphism σ) (a : α) :
    let hne := ne_nil_of_isThueMorphism hth
    (σ (.of a)).toList.head (hne a) = (σ (.of a)).toList.getLast (hne a) :=
  lemma25_of_isWeaklySquarefree_of_isOverlapFree σ hws hth.2.1
    (ne_nil_of_isThueMorphism hth) a

/-- Uniform-morphism specialization of `lemma25_of_isWeaklySquarefree_of_isOverlapFree`. -/
theorem lemma25_uniform {L : ℕ} [NeZero L] {α : Type*} [Finite α]
    (φ : TauCeti.UniformMorphism L α)
    (hws : φ.IsWeaklySquarefree) (hov : φ.IsOverlapFree) (a : α) :
    φ.block a 0 = φ.block a ⟨L - 1, Nat.sub_lt (NeZero.pos L) Nat.one_pos⟩ := by
  have hne : ∀ x : α, (φ.toEnd (.of x)).toList ≠ [] := fun x ↦ by
    rw [φ.toEnd_of, FreeMonoid.toList_ofList]
    exact List.ne_nil_of_length_pos (by simp [NeZero.pos L])
  have h := lemma25_of_isWeaklySquarefree_of_isOverlapFree φ.toEnd
    (φ.isWeaklySquarefree_iff_toEnd.mp hws) (φ.isOverlapFree_iff_toEnd.mp hov) hne a
  simpa [List.head_eq_getElem, List.getLast_eq_getElem] using h

end Section7StructuralLemmas

end Papers.arxiv_1505_00019
