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
import Mathlib.Tactic.Ring

/-!
# Newly Created Ternary Morphisms

This module formalizes Section 6 ("Proofs of the main results. Newly created morphisms") of
Boris Zolotov, *"Another Solution to the Thue Problem of Non-Repeating Words"*
(`arXiv:1505.00019v1`),
analyzing three uniform cyclic morphisms on the ternary alphabet `Fin 3` (`0, 1, 2` representing
`1, 2, 3`):

1. **The `5`-uniform morphism `phi5` (`0 ↦ 01210`, `1 ↦ 12021`, `2 ↦ 20102`)**:
   - **Theorem 1 (`theorem1_phi5`)**: `phi5.IsCubefree`, proved via short-factor bounds
     (`lemma1_phi5`–`lemma4_phi5`), cyclic pullback for lengths divisible by `5` (`lemma5_phi5`),
     and adjacent-difference separation for non-divisible lengths exceeding `5` (`lemma6_phi5`).
   - **Theorem 2 (`theorem2_phi5`)**: `phi5.IsWeaklySquarefree`, proved via short-factor weak-square
     bounds (`lemma7_phi5`–`lemma11_phi5`), cyclic pullback for lengths divisible by `5`
     (`lemma12_phi5`), and `lemma6_phi5`.
   - **Theorem 3 & Remark (`theorem3_phi5`, `remark_phi5_not_squarefree_not_overlapFree`)**:
     `phi5` generates an infinite fixed point `phi5.fixedPoint 0` (which is both cubefree and
     weakly squarefree), while `phi5` is neither squarefree nor overlap-free (witnessed by
     `[1, 0, 1]`).

2. **The `4`-uniform Thue morphism `phi4` (`0 ↦ 0110`, `1 ↦ 1221`, `2 ↦ 2002`)**:
   - **Theorem 4 (`theorem4_phi4`)**: `phi4.IsThue` (cubefree, overlap-free, and prolongable),
     proved via short-overlap bounds (`lemma13_phi4`–`lemma15_phi4`), the repaired divisible-length
     overlap and cube pullbacks (`lemma16_repaired_overlap`, `lemma16_repaired_cube`), and
     adjacent-difference separation (`lemma17_phi4`), together with the explicit counterexample
     `lemma16_counterexample` (`w = [0, 1, 0, 1, 0]`) to the unguarded statement of Lemma (16).
   - **Remark (`remark_phi4_not_squarefree_not_weaklySquarefree`)**: `phi4` is neither squarefree
     nor weakly squarefree (witnessed by `[0]`).

3. **The `3`-uniform cubefree morphism `phi3Prime` (`0 ↦ 010`, `1 ↦ 121`, `2 ↦ 202`)**:
   - **Theorem 5 & Lemma (22) (`theorem5_phi3Prime`, `lemma22_phi3Prime`)**: `phi3Prime.IsCubefree`
     and `phi3Prime` generates an infinite cubefree fixed point `phi3Prime.fixedPoint 0`, proved via
     `lemma18_phi3Prime`–`lemma22_phi3Prime`.
   - **Remark (`remark_phi3Prime_not_sf_wsf_of`)**: `phi3Prime` is neither squarefree (witnessed by
     `[0, 1]`), nor weakly squarefree (witnessed by `[0, 1, 2]`), nor overlap-free (witnessed by
     `[1, 0, 1]`).

## Main declarations

- `Papers.arxiv_1505_00019.lemma1_phi5` – `Papers.arxiv_1505_00019.lemma12_phi5`,
  `Papers.arxiv_1505_00019.theorem1_phi5`, `Papers.arxiv_1505_00019.theorem2_phi5`,
  `Papers.arxiv_1505_00019.theorem3_phi5`,
  `Papers.arxiv_1505_00019.remark_phi5_not_squarefree_not_overlapFree`.
- `Papers.arxiv_1505_00019.lemma13_phi4` – `Papers.arxiv_1505_00019.lemma15_phi4`,
  `Papers.arxiv_1505_00019.lemma16_counterexample`,
  `Papers.arxiv_1505_00019.lemma16_repaired_overlap`,
  `Papers.arxiv_1505_00019.lemma16_repaired_cube`,
  `Papers.arxiv_1505_00019.lemma17_phi4`, `Papers.arxiv_1505_00019.theorem4_phi4`,
  `Papers.arxiv_1505_00019.remark_phi4_not_squarefree_not_weaklySquarefree`.
- `Papers.arxiv_1505_00019.lemma18_phi3Prime` – `Papers.arxiv_1505_00019.lemma22_phi3Prime`,
  `Papers.arxiv_1505_00019.theorem5_phi3Prime`,
  `Papers.arxiv_1505_00019.remark_phi3Prime_not_sf_wsf_of`.

## Source correspondence

Corresponds to Section 6 of `arXiv:1505.00019v1`:
- Lemmas (1)–(6) and Theorem 1 — `lemma1_phi5`–`lemma6_phi5`, `theorem1_phi5`.
- Lemmas (7)–(12) and Theorem 2 — `lemma7_phi5`–`lemma12_phi5`, `theorem2_phi5`.
- Theorem 3 and Remark — `theorem3_phi5`, `remark_phi5_not_squarefree_not_overlapFree`.
- Lemmas (13)–(17), Theorem 4, and Remark — `lemma13_phi4`–`lemma15_phi4`,
  `lemma16_counterexample`, `lemma16_repaired_overlap`, `lemma16_repaired_cube`, `lemma17_phi4`,
  `theorem4_phi4`, `remark_phi4_not_squarefree_not_weaklySquarefree`.
- Lemmas (18)–(22), Theorem 5, and Remark — `lemma18_phi3Prime`–`lemma22_phi3Prime`,
  `theorem5_phi3Prime`, `remark_phi3Prime_not_sf_wsf_of`.
-/

@[expose] public section

namespace Papers.arxiv_1505_00019

/-! ### 1. General factor-covering, cyclic pullback, and fixed-point helpers -/

section GeneralHelpers

private lemma exists_drop_take_of_infix_expandWord {L : ℕ} [NeZero L] {α : Type*}
    (φ : TauCeti.UniformMorphism L α) {w u : List α}
    (hu : u <:+: φ.expandWord w) (hne : u ≠ []) :
    ∃ k r : ℕ, k < w.length ∧ r < L ∧ L * k + r + u.length ≤ L * w.length ∧
      u = ((φ.expandWord w).drop (L * k + r)).take u.length := by
  rcases hu with ⟨s, t, hst⟩; have hL := NeZero.pos L
  have hlen : s.length + u.length + t.length = L * w.length := by
    have h1 := congrArg List.length hst
    simp only [List.length_append, φ.length_expandWord] at h1; exact h1
  have hupos : 0 < u.length := List.length_pos_iff.mpr hne
  have hslt : s.length < L * w.length := by omega
  have hdm : L * (s.length / L) + s.length % L = s.length := Nat.div_add_mod s.length L
  refine ⟨s.length / L, s.length % L, (Nat.div_lt_iff_lt_mul hL).2 (mul_comm L w.length ▸ hslt),
    Nat.mod_lt s.length hL, by omega, ?_⟩
  rw [hdm, (by rw [← hst, List.append_assoc, List.drop_left] :
    (φ.expandWord w).drop s.length = u ++ t), List.take_left]

private lemma drop_take_expandWord_eq {L : ℕ} {α : Type*}
    (φ : TauCeti.UniformMorphism L α) (w : List α) {k m : ℕ} (hkm : k + m ≤ w.length) :
    ((φ.expandWord w).drop (L * k)).take (L * m) = φ.expandWord ((w.drop k).take m) := by
  have h1 : (φ.expandWord w).drop (L * k) = φ.expandWord (w.drop k) := by
    conv_lhs => rw [← List.take_append_drop k w, φ.expandWord_append]
    rw [List.drop_left' (by rw [φ.length_expandWord, List.length_take, Nat.min_eq_left (by omega)])]
  rw [h1]; conv_lhs => rw [← List.take_append_drop m (w.drop k), φ.expandWord_append]
  rw [List.take_left' (by
    rw [φ.length_expandWord, List.length_take, List.length_drop, Nat.min_eq_left (by omega)])]

private lemma infix_expandWord_take_of_bound {L : ℕ} {α : Type*}
    (φ : TauCeti.UniformMorphism L α) {w u : List α} {k r m : ℕ}
    (hkm : k + m ≤ w.length) (hrm : r + u.length ≤ L * m)
    (hu : u = ((φ.expandWord w).drop (L * k + r)).take u.length) :
    u <:+: φ.expandWord ((w.drop k).take m) := by
  rw [← drop_take_expandWord_eq φ w hkm]
  have hsub : List.take u.length ((((φ.expandWord w).drop (L * k)).take (L * m)).drop r) = u := by
    rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega), List.drop_drop, ← hu]
  rw [← hsub]; exact (List.take_prefix _ _).isInfix.trans (List.drop_suffix _ _).isInfix

private lemma take_one_drop_eq {α : Type*} (w : List α) {k : ℕ} (hk : k + 1 ≤ w.length) :
    (w.drop k).take 1 = [w[k]'(by omega)] := by
  rw [List.drop_eq_getElem_cons (by omega), List.take_one, List.head?_cons, Option.toList_some]

private lemma take_two_drop_eq {α : Type*} (w : List α) {k : ℕ} (hk : k + 2 ≤ w.length) :
    (w.drop k).take 2 = [w[k]'(by omega), w[k + 1]'(by omega)] := by
  rw [List.drop_eq_getElem_cons (by omega), List.take_succ_cons, take_one_drop_eq w (by omega)]

private lemma take_three_drop_eq {α : Type*} (w : List α) {k : ℕ} (hk : k + 3 ≤ w.length) :
    (w.drop k).take 3 = [w[k]'(by omega), w[k + 1]'(by omega), w[k + 2]'(by omega)] := by
  rw [List.drop_eq_getElem_cons (by omega), List.take_succ_cons, take_two_drop_eq w (by omega)]

private lemma take_four_drop_eq {α : Type*} (w : List α) {k : ℕ} (hk : k + 4 ≤ w.length) :
    (w.drop k).take 4 =
      [w[k]'(by omega), w[k + 1]'(by omega), w[k + 2]'(by omega), w[k + 3]'(by omega)] := by
  rw [List.drop_eq_getElem_cons (by omega), List.take_succ_cons, take_three_drop_eq w (by omega)]

private lemma infix_expandWord_one_or_two_blocks {L : ℕ} [NeZero L] {α : Type*}
    (φ : TauCeti.UniformMorphism L α) {w u : List α} (hu : u <:+: φ.expandWord w)
    (hne : u ≠ []) (hlen : u.length ≤ L + 1) :
    (∃ (k : ℕ) (hk : k < w.length), u <:+: φ.wordBlock w[k]) ∨
      (∃ (k : ℕ) (hk : k + 1 < w.length), u <:+: φ.wordBlock w[k] ++ φ.wordBlock w[k + 1]) := by
  obtain ⟨k, r, hk, hr, hbound, hu_eq⟩ := exists_drop_take_of_infix_expandWord φ hu hne
  by_cases hk2 : k + 2 ≤ w.length
  · have hinf := infix_expandWord_take_of_bound φ hk2 (by omega) hu_eq
    rw [take_two_drop_eq w hk2, φ.expandWord_cons, φ.expandWord_singleton] at hinf
    exact Or.inr ⟨k, by omega, hinf⟩
  · have hlen1 : w.length = k + 1 := by omega
    have hinf := infix_expandWord_take_of_bound φ (m := 1) (by omega)
      (by rw [hlen1, Nat.mul_add, Nat.mul_one] at hbound; omega) hu_eq
    rw [take_one_drop_eq w (by omega), φ.expandWord_singleton] at hinf
    exact Or.inl ⟨k, hk, hinf⟩

private lemma infix_expandWord_two_blocks {L : ℕ} [NeZero L] {α : Type*}
    (φ : TauCeti.UniformMorphism L α) {w u : List α} (hu : u <:+: φ.expandWord w)
    (hne : u ≠ []) (hlen : u.length ≤ L + 1) :
    ∃ a b : α, u <:+: φ.wordBlock a ++ φ.wordBlock b := by
  rcases infix_expandWord_one_or_two_blocks φ hu hne hlen with ⟨k, _, hk⟩ | ⟨k, _, hk⟩
  · exact ⟨w[k], w[k], hk.trans (List.prefix_append _ _).isInfix⟩
  · exact ⟨w[k], w[k + 1], hk⟩

private lemma infix_expandWord_three_blocks {L : ℕ} [NeZero L] {α : Type*}
    (φ : TauCeti.UniformMorphism L α) {w u : List α} (hu : u <:+: φ.expandWord w)
    (hne : u ≠ []) (hlen : u.length ≤ 2 * L + 1) :
    ∃ a b c : α, u <:+: φ.wordBlock a ++ φ.wordBlock b ++ φ.wordBlock c := by
  obtain ⟨k, r, hk, hr, hbound, hu_eq⟩ := exists_drop_take_of_infix_expandWord φ hu hne
  by_cases hk3 : k + 3 ≤ w.length
  · have hinf := infix_expandWord_take_of_bound φ hk3 (by omega) hu_eq
    rw [take_three_drop_eq w hk3, φ.expandWord_cons, φ.expandWord_cons,
      φ.expandWord_singleton, ← List.append_assoc] at hinf
    exact ⟨w[k], w[k + 1], w[k + 2], hinf⟩
  · by_cases hk2 : k + 2 ≤ w.length
    · have hlen2 : w.length = k + 2 := by omega
      have hinf := infix_expandWord_take_of_bound φ hk2
        (by rw [hlen2, Nat.mul_add] at hbound; omega) hu_eq
      rw [take_two_drop_eq w hk2, φ.expandWord_cons, φ.expandWord_singleton] at hinf
      exact ⟨w[k], w[k + 1], w[k + 1], hinf.trans (List.prefix_append _ _).isInfix⟩
    · have hlen1 : w.length = k + 1 := by omega
      have hinf := infix_expandWord_take_of_bound φ (m := 1) (by omega)
        (by rw [hlen1, Nat.mul_add, Nat.mul_one] at hbound; omega) hu_eq
      rw [take_one_drop_eq w (by omega), φ.expandWord_singleton] at hinf
      exact ⟨w[k], w[k], w[k],
        hinf.trans ((List.prefix_append _ _).isInfix.trans (List.prefix_append _ _).isInfix)⟩

private lemma infix_eq_drop_take {α : Type*} {u v : List α} (hu : u <:+: v)
    {M N : ℕ} (hM : u.length = M) (hN : v.length = N) (hMN : M ≤ N) :
    ∃ r : Fin (N - M + 1), u = (v.drop r.1).take M := by
  rcases hu with ⟨s, t, hst⟩
  have hlen : s.length + M + t.length = N := by
    have h1 := congrArg List.length hst; simp only [List.length_append, hM] at h1; omega
  refine ⟨⟨s.length, by omega⟩, ?_⟩
  rw [(by rw [← hst, List.append_assoc, List.drop_left] : v.drop s.length = u ++ t),
    ← hM, List.take_left]

private lemma getElem_append_left_eq {α : Type*} (l₁ l₂ : List α) (i j : ℕ)
    (hj : j < l₁.length) (hij : i = j) :
    (l₁ ++ l₂)[i]'(by simp only [List.length_append]; omega) = l₁[j] := by
  subst hij; exact List.getElem_append_left hj

private lemma getElem_append_right_eq {α : Type*} (l₁ l₂ : List α) (i j : ℕ)
    (hi : l₁.length ≤ i) (hj : j < l₂.length) (hij : i = l₁.length + j) :
    (l₁ ++ l₂)[i]'(by simp only [List.length_append]; omega) = l₂[j] := by
  subst hij; rw [List.getElem_append_right hi]; congr 1; exact Nat.add_sub_cancel_left l₁.length j

private lemma getElem_add_of_infix {α : Type*} {u v : List α} (hu : u <:+: v) :
    ∃ i : ℕ, ∃ (hi : i + u.length ≤ v.length),
      ∀ (m : ℕ) (hm : m < u.length), v[i + m]'(by omega) = u[m] := by
  rcases hu with ⟨s, t, hst⟩
  have hlen : s.length + u.length + t.length = v.length := by
    have h1 := congrArg List.length hst; simp only [List.length_append] at h1; omega
  refine ⟨s.length, by omega, fun m hm ↦ ?_⟩
  have hv : v = s ++ (u ++ t) := by simpa [List.append_assoc] using hst.symm
  calc v[s.length + m]'(by omega)
      = (s ++ (u ++ t))[s.length + m]'(by simp only [List.length_append]; omega) := by congr 1
    _ = (u ++ t)[s.length + m - s.length]'(by simp only [List.length_append]; omega) :=
          List.getElem_append_right (Nat.le_add_right _ _)
    _ = (u ++ t)[m]'(by simp only [List.length_append]; omega) := by
          congr 1; exact Nat.add_sub_cancel_left _ _
    _ = u[m] := List.getElem_append_left hm

private lemma getElem_expandWord_mul_add {L : ℕ} (hL : 0 < L) {α : Type*}
    (φ : TauCeti.UniformMorphism L α) (w : List α) {k : ℕ} (hk : k < w.length) (d : Fin L) :
    (φ.expandWord w)[L * k + d.1]'(by rw [φ.length_expandWord]; nlinarith [d.isLt]) =
      φ.block w[k] d := by
  have hlt : L * k + d.1 < (φ.expandWord w).length := by
    rw [φ.length_expandWord]; nlinarith [d.isLt]
  rw [φ.getElem_expandWord w (L * k + d.1) hlt]
  have hdiv : (L * k + d.1) / L = k := by
    rw [Nat.mul_add_div hL, Nat.div_eq_of_lt d.isLt, add_zero]
  have hmod : (L * k + d.1) % L = d.1 := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt d.isLt]
  have hw1 :
      w[(L * k + d.1) / L]'(TauCeti.UniformMorphism.div_lt_length_of_lt_length_expandWord hlt) =
        w[k] := by
    congr 1
  exact congrArg₂ φ.block hw1 (Fin.ext hmod)

private lemma block_eq_of_infix_expandWord {L : ℕ} [NeZero L] {α : Type*}
    (φ : TauCeti.UniformMorphism L α) {w u : List α} (hu : u <:+: φ.expandWord w) :
    ∃ i : ℕ, i + u.length ≤ L * w.length ∧
      ∀ {k : ℕ} (hk : k < w.length) (d : Fin L) (m : ℕ) (hm : m < u.length),
        L * k + d.1 = i + m → φ.block w[k] d = u[m] := by
  obtain ⟨i, hi, hget⟩ := getElem_add_of_infix hu; rw [φ.length_expandWord] at hi
  refine ⟨i, hi, fun {k} hk d m hm hidx ↦ ?_⟩
  calc φ.block w[k] d
      = (φ.expandWord w)[L * k + d.1]'(by rw [φ.length_expandWord]; nlinarith [d.isLt]) :=
          (getElem_expandWord_mul_add (NeZero.pos L) φ w hk d).symm
    _ = (φ.expandWord w)[i + m]'(by rw [φ.length_expandWord]; omega) := by congr 1
    _ = u[m] := hget m hm

private lemma not_isCubefreeWord_of_getElem_eq {α : Type*} (w : List α) {k q : ℕ}
    (hq : 0 < q) (hkq : k + 3 * q ≤ w.length)
    (h12 : ∀ (t : ℕ) (ht : t < q), w[k + t]'(by omega) = w[k + q + t]'(by omega))
    (h13 : ∀ (t : ℕ) (ht : t < q), w[k + t]'(by omega) = w[k + 2 * q + t]'(by omega)) :
    ¬ w.IsCubefreeWord := by
  intro hw; let u := (w.drop k).take q
  have hulen : u.length = q := by
    rw [List.length_take, List.length_drop, Nat.min_eq_left (by omega)]
  have hu_get : ∀ (t : ℕ) (ht : t < q), u[t]'(by omega) = w[k + t]'(by omega) :=
    fun t ht ↦ by simp [u]
  have heq : (w.drop k).take (3 * q) = u ++ u ++ u := by
    rw [List.append_assoc]
    refine List.ext_getElem (by simp [hulen]; omega) fun j hj₁ hj₂ ↦ ?_
    rw [List.length_take, List.length_drop, Nat.min_eq_left (by omega)] at hj₁
    rw [List.getElem_take, List.getElem_drop]
    by_cases hjq : j < q
    · rw [getElem_append_left_eq u (u ++ u) j j (hulen ▸ hjq) rfl, hu_get j hjq]
    · by_cases hj2q : j < 2 * q
      · have ht : j - q < q := by omega
        rw [getElem_append_right_eq u (u ++ u) j (j - q) (hulen ▸ by omega)
            (by simp only [List.length_append, hulen]; omega) (hulen ▸ by omega),
          getElem_append_left_eq u u (j - q) (j - q) (hulen ▸ ht) rfl,
          hu_get (j - q) ht, h12 (j - q) ht]
        congr 1; omega
      · have ht : j - 2 * q < q := by omega
        rw [getElem_append_right_eq u (u ++ u) j (j - q) (hulen ▸ by omega)
            (by simp only [List.length_append, hulen]; omega) (hulen ▸ by omega),
          getElem_append_right_eq u u (j - q) (j - 2 * q) (hulen ▸ by omega)
            (hulen ▸ ht) (hulen ▸ by omega),
          hu_get (j - 2 * q) ht, h13 (j - 2 * q) ht]
        congr 1; omega
  exact hw (u ++ u ++ u)
    (heq ▸ (List.take_prefix _ _).isInfix.trans (List.drop_suffix _ _).isInfix)
    ⟨u, List.ne_nil_of_length_pos (by omega), rfl⟩

private lemma divisible_cube_pullback {L : ℕ} [NeZero L]
    {φ : TauCeti.UniformMorphism L (Fin 3)} (hφ : IsCyclic φ)
    {w : List (Fin 3)} (hw : w.IsCubefreeWord)
    {x : List (Fin 3)} (hx : x ≠ []) (hdvd : L ∣ x.length) :
    ¬ (x ++ x ++ x <:+: φ.expandWord w) := by
  intro hinf; have hL := NeZero.pos L; rcases hdvd with ⟨q, hq_eq⟩
  have hq : 0 < q := by
    have hxpos : 0 < x.length := List.length_pos_iff.mpr hx
    by_contra hq0; have hq_zero : q = 0 := by omega
    rw [hq_zero, mul_zero] at hq_eq; omega
  rw [List.append_assoc] at hinf
  obtain ⟨i, hi_bound, hblk⟩ := block_eq_of_infix_expandWord φ hinf
  have hlen3 : (x ++ (x ++ x)).length = 3 * (L * q) := by
    simp only [List.length_append, hq_eq]; ring
  obtain ⟨k, r, hik, hr⟩ : ∃ k r : ℕ, i = L * k + r ∧ r < L :=
    ⟨i / L, i % L, (Nat.div_add_mod i L).symm, Nat.mod_lt i hL⟩
  have hkq : k + 3 * q ≤ w.length := by
    have h1 : L * (k + 3 * q) + r ≤ L * w.length := by
      calc L * (k + 3 * q) + r = (L * k + r) + 3 * (L * q) := by ring
        _ = i + (x ++ (x ++ x)).length := by rw [← hik, ← hlen3]
        _ ≤ L * w.length := hi_bound
    have h2 : L * (k + 3 * q) < L * w.length + L := by omega
    rw [← Nat.mul_succ] at h2
    exact Nat.lt_succ_iff.mp ((Nat.mul_lt_mul_left hL).mp h2)
  have hLt : ∀ {a b : ℕ}, a < b → L * a < L * b := fun h ↦ Nat.mul_lt_mul_left hL |>.mpr h
  have hstep : ∀ (s : ℕ) (hs : s < 3) (t : ℕ) (ht : t < q),
      φ.block (w[k + s * q + t]'(by have := Nat.mul_le_mul_right q (by omega : s ≤ 2); omega))
        ⟨r, hr⟩ = x[L * t]'(by rw [hq_eq]; exact hLt ht) := by
    intro s hs t ht
    have hsq : s * q ≤ 2 * q := Nat.mul_le_mul_right q (by omega)
    have hlt1 : L * t < L * q := hLt ht
    refine (hblk (by omega : k + s * q + t < w.length) ⟨r, hr⟩ (s * (L * q) + L * t)
      (by rw [hlen3]; nlinarith) (by rw [hik]; ring)).trans ?_
    rcases s with _ | _ | _ | s
    · exact getElem_append_left_eq x (x ++ x) (0 * (L * q) + L * t) (L * t)
        (hq_eq ▸ hlt1) (by ring)
    · rw [getElem_append_right_eq x (x ++ x) (1 * (L * q) + L * t) (L * t)
        (hq_eq ▸ by omega) (by simp only [List.length_append, hq_eq]; omega) (by rw [hq_eq]; ring)]
      exact getElem_append_left_eq x x (L * t) (L * t) (hq_eq ▸ hlt1) rfl
    · rw [getElem_append_right_eq x (x ++ x) (2 * (L * q) + L * t) (L * q + L * t)
        (hq_eq ▸ by omega) (by simp only [List.length_append, hq_eq]; omega) (by rw [hq_eq]; ring)]
      exact getElem_append_right_eq x x (L * q + L * t) (L * t)
        (hq_eq ▸ Nat.le_add_right _ _) (hq_eq ▸ hlt1) (by rw [hq_eq])
    · omega
  refine not_isCubefreeWord_of_getElem_eq w hq hkq (fun t ht ↦ ?_) (fun t ht ↦ ?_) hw
  · have e0 := hstep 0 (by decide) t ht; have e1 := hstep 1 (by decide) t ht
    simp only [Nat.zero_mul, Nat.add_zero, Nat.one_mul] at e0 e1
    exact (hφ.unique_letter_at ⟨r, hr⟩ _).unique (e0.trans e1.symm) rfl
  · have e0 := hstep 0 (by decide) t ht; have e2 := hstep 2 (by decide) t ht
    simp only [Nat.zero_mul, Nat.add_zero] at e0
    exact (hφ.unique_letter_at ⟨r, hr⟩ _).unique (e0.trans e2.symm) rfl

private def stepDiff {L : ℕ} [NeZero L] (φ : TauCeti.UniformMorphism L (Fin 3))
    (r : Fin L) : Fin 3 :=
  φ.block 0 ⟨(r.1 + 1) % L, Nat.mod_lt _ (NeZero.pos L)⟩ - φ.block 0 r

private lemma stepDiff_eq_list {L : ℕ} [NeZero L] (φ : TauCeti.UniformMorphism L (Fin 3))
    (l : List (Fin 3)) (hl : φ.wordBlock 0 = l) (hlen : l.length = L)
    (u : Fin L) (hu : u.1 < L - 1) :
    stepDiff φ u = l[u.1 + 1]'(by omega) - l[u.1]'(by omega) := by
  subst hl; have hL := NeZero.pos L
  have hmod : (u.1 + 1) % L = u.1 + 1 := Nat.mod_eq_of_lt (by omega)
  have h1 : φ.block 0 ⟨(u.1 + 1) % L, Nat.mod_lt _ hL⟩ = (φ.wordBlock 0)[u.1 + 1]'(by omega) := by
    rw [φ.getElem_wordBlock 0 (u.1 + 1) (by omega)]; congr 1; exact Fin.ext hmod
  have h2 : φ.block 0 u = (φ.wordBlock 0)[u.1]'(by omega) := by
    rw [φ.getElem_wordBlock 0 u.1 (by omega)]
  exact congrArg₂ (· - ·) h1 h2

private lemma stepDiff_sep_of_list {L : ℕ} [NeZero L]
    (φ : TauCeti.UniformMorphism L (Fin 3)) (l : List (Fin 3))
    (hl : φ.wordBlock 0 = l) (hlen : l.length = L)
    (haux : ∀ s r : Fin L, r ≠ 0 → ∃ t : Fin L,
      ∃ (h1 : (s + t).1 + 1 < l.length) (h2 : (s + t + r).1 + 1 < l.length),
        l[(s + t).1 + 1] - l[(s + t).1]'(Nat.lt_of_succ_lt h1) ≠
          l[(s + t + r).1 + 1] - l[(s + t + r).1]'(Nat.lt_of_succ_lt h2)) :
    ∀ s r : Fin L, r ≠ 0 → ∃ t : Fin L,
      (s + t).1 < L - 1 ∧ (s + t + r).1 < L - 1 ∧
        stepDiff φ (s + t) ≠ stepDiff φ (s + t + r) := by
  intro s r hr; obtain ⟨t, h1, h2, hne⟩ := haux s r hr
  have hs1 : (s + t).1 < L - 1 := by omega
  have hs2 : (s + t + r).1 < L - 1 := by omega
  refine ⟨t, hs1, hs2, ?_⟩
  rw [stepDiff_eq_list φ l hl hlen (s + t) hs1, stepDiff_eq_list φ l hl hlen (s + t + r) hs2]
  exact hne

private lemma getElem_add_one_sub_of_isCyclic {L : ℕ} [NeZero L]
    {φ : TauCeti.UniformMorphism L (Fin 3)} (hφ : IsCyclic φ)
    (w : List (Fin 3)) {n : ℕ} (hn : n + 1 < (φ.expandWord w).length) (hr : n % L + 1 < L) :
    (φ.expandWord w)[n + 1] - (φ.expandWord w)[n] =
      stepDiff φ ⟨n % L, Nat.mod_lt n (NeZero.pos L)⟩ := by
  have hL := NeZero.pos L; have hdm : L * (n / L) + n % L = n := Nat.div_add_mod n L
  have hn1_eq : n + 1 = L * (n / L) + (n % L + 1) := by omega
  have hdiv : (n + 1) / L = n / L := by
    rw [hn1_eq, Nat.mul_add_div hL, Nat.div_eq_of_lt hr, add_zero]
  have hmod : (n + 1) % L = n % L + 1 := by rw [hn1_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
  have hmod2 : (n % L + 1) % L = n % L + 1 := Nat.mod_eq_of_lt hr
  have hn0 : n < (φ.expandWord w).length := Nat.lt_of_succ_lt hn
  rw [φ.getElem_expandWord w (n + 1) hn, φ.getElem_expandWord w n hn0]
  have hw_idx :
      w[(n + 1) / L]'(TauCeti.UniformMorphism.div_lt_length_of_lt_length_expandWord hn) =
        w[n / L]'(TauCeti.UniformMorphism.div_lt_length_of_lt_length_expandWord hn0) := by
    simp only [hdiv]
  have hd1 :
      (⟨(n + 1) % L, TauCeti.UniformMorphism.mod_lt_of_lt_length_expandWord hn⟩ : Fin L) =
        ⟨(n % L + 1) % L, Nat.mod_lt _ hL⟩ := Fin.ext (hmod.trans hmod2.symm)
  rw [hw_idx, hd1]
  set c := w[n / L]'(TauCeti.UniformMorphism.div_lt_length_of_lt_length_expandWord hn0)
  rw [hφ.block_eq_add c _, hφ.block_eq_add c _, add_sub_add_right_eq_sub]; rfl

private lemma no_nondiv_long_square_of_stepDiff {L : ℕ} [NeZero L] (hL : 2 ≤ L)
    {φ : TauCeti.UniformMorphism L (Fin 3)} (hφ : IsCyclic φ)
    (hstep : ∀ s r : Fin L, r ≠ 0 → ∃ t : Fin L,
      (s + t).1 < L - 1 ∧ (s + t + r).1 < L - 1 ∧
        stepDiff φ (s + t) ≠ stepDiff φ (s + t + r))
    (w x : List (Fin 3)) (hxlen : L < x.length) (hndvd : ¬ L ∣ x.length) :
    ¬ (x ++ x <:+: φ.expandWord w) := by
  intro hinf; have hLpos := NeZero.pos L
  obtain ⟨i, hi_bound, hget⟩ := getElem_add_of_infix hinf
  have hlen2 : (x ++ x).length = 2 * x.length := by simp only [List.length_append]; omega
  let s : Fin L := ⟨i % L, Nat.mod_lt i hLpos⟩
  let r : Fin L := ⟨x.length % L, Nat.mod_lt x.length hLpos⟩
  obtain ⟨t, hst1, hst2, hdiff⟩ :=
    hstep s r (fun heq ↦ hndvd (Nat.dvd_of_mod_eq_zero (congrArg Fin.val heq)))
  have ht_lt : t.1 < x.length := lt_trans t.isLt hxlen
  have ht1_lt : t.1 + 1 < x.length := by have := t.isLt; omega
  let n₁ := i + t.1; let n₂ := i + x.length + t.1
  have hn₁ : n₁ + 1 < (φ.expandWord w).length := by omega
  have hn₂ : n₂ + 1 < (φ.expandWord w).length := by omega
  have hm₁ : n₁ % L = (s + t).1 := by
    change (i + t.1) % L = (i % L + t.1) % L; rw [Nat.mod_add_mod]
  have hm₂ : n₂ % L = (s + t + r).1 := by
    change (i + x.length + t.1) % L = ((i % L + t.1) % L + x.length % L) % L
    rw [Nat.add_right_comm i x.length t.1, Nat.add_mod (i + t.1) x.length L,
      Nat.add_mod i t.1 L, Nat.mod_eq_of_lt t.isLt]
  have hs₁ := getElem_add_one_sub_of_isCyclic hφ w hn₁ (by omega)
  have hs₂ := getElem_add_one_sub_of_isCyclic hφ w hn₂ (by omega)
  rw [(Fin.ext hm₁ : (⟨n₁ % L, Nat.mod_lt n₁ hLpos⟩ : Fin L) = s + t)] at hs₁
  rw [(Fin.ext hm₂ : (⟨n₂ % L, Nat.mod_lt n₂ hLpos⟩ : Fin L) = s + t + r)] at hs₂
  have ha1 := (hget t.1 (by omega)).trans (getElem_append_left_eq x x t.1 t.1 ht_lt rfl)
  have ha2 := (hget (t.1 + 1) (by omega)).trans
    (getElem_append_left_eq x x (t.1 + 1) (t.1 + 1) ht1_lt rfl)
  have hb1 : (φ.expandWord w)[n₂]'(by omega) = x[t.1] := by
    have h1 := hget (x.length + t.1) (by omega)
    have h2 := getElem_append_right_eq x x (x.length + t.1) t.1 (Nat.le_add_right _ _) ht_lt rfl
    have hidx : i + (x.length + t.1) = n₂ := (Nat.add_assoc i x.length t.1).symm
    rw [← h2, ← h1]
    congr 1
    exact hidx.symm
  have hb2 : (φ.expandWord w)[n₂ + 1]'(by omega) = x[t.1 + 1] := by
    have h1 := hget (x.length + (t.1 + 1)) (by omega)
    have h2 := getElem_append_right_eq x x (x.length + (t.1 + 1)) (t.1 + 1)
      (Nat.le_add_right _ _) ht1_lt rfl
    have hidx : i + (x.length + (t.1 + 1)) = n₂ + 1 := by simp only [n₂]; omega
    rw [← h2, ← h1]
    congr 1
    exact hidx.symm
  exact hdiff (hs₁.symm.trans ((congrArg₂ (· - ·) (ha2.trans hb2.symm)
    (ha1.trans hb1.symm)).trans hs₂))

private lemma isInfiniteFixedPoint_of_isProlongable {L : ℕ} [NeZero L] (hL : 2 ≤ L)
    {α : Type*} (φ : TauCeti.UniformMorphism L α) (a₀ : α) (hprol : φ.IsProlongable a₀) :
    FreeMonoid.IsInfiniteFixedPoint φ.toEnd (φ.fixedPoint a₀) ∧
      φ.fixedPoint a₀ 0 = a₀ ∧
      ∀ m : ℕ, List.infPrefix (φ.fixedPoint a₀) (L ^ m) = φ.iterWord a₀ m := by
  refine ⟨?_, φ.fixedPoint_zero a₀, fun m ↦ ?_⟩
  · rw [FreeMonoid.isInfiniteFixedPoint_iff,
      InfiniteWord.concatStreamsTo_iff_of_length_eq (by omega : 0 < L) (fun m ↦ by simp)]
    intro m; rw [φ.toEnd_of, FreeMonoid.toList_ofList]
    refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
    have hiL : i < L := by simpa using hi
    rw [List.getElem_infSlice, φ.getElem_wordBlock]
    exact hprol.fixedPoint_mul_add hL ⟨i, hiL⟩ m
  · rw [hprol.iterWord_eq_map_range hL m, List.infPrefix_def]

private lemma forall_infPrefix_of_morphism {L : ℕ} [NeZero L] (hL : 2 ≤ L)
    {α : Type*} (φ : TauCeti.UniformMorphism L α) (a₀ : α) (hprol : φ.IsProlongable a₀)
    (P : List α → Prop) (hsingle : P [a₀]) (hstep : ∀ w, P w → P (φ.expandWord w))
    (hpref : ∀ u v, u <+: v → P v → P u) (n : ℕ) :
    P (List.infPrefix (φ.fixedPoint a₀) n) := by
  have hiter : ∀ m : ℕ, P (φ.iterWord a₀ m) := fun m ↦ by
    induction m with
    | zero => simpa using hsingle
    | succ m ih => rw [φ.iterWord_succ]; exact hstep _ ih
  have hp : List.infPrefix (φ.fixedPoint a₀) (L ^ n) = φ.iterWord a₀ n :=
    (isInfiniteFixedPoint_of_isProlongable hL φ a₀ hprol).2.2 n
  exact hpref _ _ (hp ▸ List.infPrefix_prefix_of_le (Nat.lt_pow_self (by omega : 1 < L)).le)
    (hiter n)

private lemma not_preserves_of_witness {L : ℕ} (φ : TauCeti.UniformMorphism L (Fin 3))
    (P : List (Fin 3) → Prop) (f : List (Fin 3) → Bool)
    (hf : ∀ u, f u = true ↔ P u) (w : List (Fin 3)) (hw : P w)
    (hbad : f (φ.expandWord w) = false) :
    ¬ (∀ u, P u → P (φ.expandWord u)) := fun hpres ↦
  Bool.noConfusion (((hf _).mpr (hpres w hw)).symm.trans hbad)

end GeneralHelpers

/-! ### 2. The `5`-uniform morphism `phi5` (Theorems 1–3, Lemmas 1–12) -/

section Phi5Morphisms

private lemma phi5_no_aaa_two (a b c : Fin 3) :
    ¬ ([a, a, a] <:+: phi5.wordBlock b ++ phi5.wordBlock c) := by
  rw [wordBlock_phi5, wordBlock_phi5]; revert a b c; decide

private lemma phi5_no_square2_two (b c : Fin 3) (r : Fin 7) :
    ¬ List.IsWordSquare (((phi5.wordBlock b ++ phi5.wordBlock c).drop r.1).take 4) := by
  rw [wordBlock_phi5, wordBlock_phi5]; revert b c r; decide

private lemma phi5_no_square3_two (b c : Fin 3) (r : Fin 5) :
    ¬ List.IsWordSquare (((phi5.wordBlock b ++ phi5.wordBlock c).drop r.1).take 6) := by
  rw [wordBlock_phi5, wordBlock_phi5]; revert b c r; decide

private lemma phi5_no_cube4_three (b c d : Fin 3) (r : Fin 4) :
    ¬ List.IsWordCube
      (((phi5.wordBlock b ++ phi5.wordBlock c ++ phi5.wordBlock d).drop r.1).take 12) := by
  rw [wordBlock_phi5, wordBlock_phi5, wordBlock_phi5]; revert b c d r; decide

private lemma phi5_no_cube4_four (b c d e : Fin 3) :
    ¬ List.IsWordCube
      (((phi5.wordBlock b ++ phi5.wordBlock c ++ phi5.wordBlock d ++
        phi5.wordBlock e).drop 4).take 12) := by
  rw [wordBlock_phi5, wordBlock_phi5, wordBlock_phi5, wordBlock_phi5]; revert b c d e; decide

private lemma phi5_stepDiff_sep :
    ∀ s r : Fin 5, r ≠ 0 → ∃ t : Fin 5,
      (s + t).1 < 4 ∧ (s + t + r).1 < 4 ∧
        stepDiff phi5 (s + t) ≠ stepDiff phi5 (s + t + r) :=
  stepDiff_sep_of_list phi5 [0, 1, 2, 1, 0] (wordBlock_phi5 0) rfl (by decide)

private lemma phi5_no_aa_one (a b : Fin 3) : ¬ ([a, a] <:+: phi5.wordBlock b) := by
  rw [wordBlock_phi5]; revert a b; decide

private lemma phi5_no_aa_two_ne (a b c : Fin 3) (hbc : b ≠ c) :
    ¬ ([a, a] <:+: phi5.wordBlock b ++ phi5.wordBlock c) := by
  rw [wordBlock_phi5, wordBlock_phi5]; revert a b c hbc; decide

private lemma phi5_no_abba_one (a b c : Fin 3) :
    ¬ ([a, b, b, a] <:+: phi5.wordBlock c) := by
  rw [wordBlock_phi5]; revert a b c; decide

private lemma phi5_no_abba_two_ne (a b c d : Fin 3) (hcd : c ≠ d) :
    ¬ ([a, b, b, a] <:+: phi5.wordBlock c ++ phi5.wordBlock d) := by
  rw [wordBlock_phi5, wordBlock_phi5]; revert a b c d hcd; decide

private lemma phi5_no_ws4_three (b c d : Fin 3) (r : Fin 6) :
    ¬ List.IsWeakSquare
      (((phi5.wordBlock b ++ phi5.wordBlock c ++ phi5.wordBlock d).drop r.1).take 10) := by
  rw [wordBlock_phi5, wordBlock_phi5, wordBlock_phi5]; revert b c d r; decide

private lemma phi5_block_zero (c : Fin 3) : phi5.block c 0 = c :=
  calc phi5.block c 0 = (phi5.wordBlock c)[0]'(by simp) :=
        (phi5.getElem_wordBlock c 0 (by simp)).symm
    _ = ([c, c + 1, c + 2, c + 1, c] : List (Fin 3))[0] := by congr 1; exact wordBlock_phi5 c
    _ = c := rfl

private lemma phi5_block_four (c : Fin 3) : phi5.block c 4 = c :=
  calc phi5.block c 4 = (phi5.wordBlock c)[4]'(by simp) :=
        (phi5.getElem_wordBlock c 4 (by simp)).symm
    _ = ([c, c + 1, c + 2, c + 1, c] : List (Fin 3))[4] := by congr 1; exact wordBlock_phi5 c
    _ = c := rfl

private lemma phi5_block_adj_ne (c : Fin 3) (r : Fin 4) :
    phi5.block c ⟨r.1, by omega⟩ ≠ phi5.block c ⟨r.1 + 1, by omega⟩ := by
  rw [← phi5.getElem_wordBlock c r.1 (by simp; omega),
    ← phi5.getElem_wordBlock c (r.1 + 1) (by simp; omega)]
  simp only [wordBlock_phi5]; revert c r; decide

private lemma phi5_no_square2 (w x : List (Fin 3)) (hx : x.length = 2) :
    ¬ (x ++ x <:+: phi5.expandWord w) := by
  intro hinf
  obtain ⟨b, c, hbc⟩ :=
    infix_expandWord_two_blocks phi5 hinf (List.ne_nil_of_length_pos (by simp [hx])) (by simp [hx])
  obtain ⟨r, hr⟩ := infix_eq_drop_take hbc (M := 4) (N := 10) (by simp [hx]) (by simp) (by decide)
  have hsq : List.IsWordSquare (x ++ x) := ⟨x, List.ne_nil_of_length_pos (by omega), rfl⟩
  rw [hr] at hsq; exact phi5_no_square2_two b c r hsq

private lemma phi5_no_square3 (w x : List (Fin 3)) (hx : x.length = 3) :
    ¬ (x ++ x <:+: phi5.expandWord w) := by
  intro hinf
  obtain ⟨b, c, hbc⟩ :=
    infix_expandWord_two_blocks phi5 hinf (List.ne_nil_of_length_pos (by simp [hx])) (by simp [hx])
  obtain ⟨r, hr⟩ := infix_eq_drop_take hbc (M := 6) (N := 10) (by simp [hx]) (by simp) (by decide)
  have hsq : List.IsWordSquare (x ++ x) := ⟨x, List.ne_nil_of_length_pos (by omega), rfl⟩
  rw [hr] at hsq; exact phi5_no_square3_two b c r hsq

/-- **Lemma (1)** (`arXiv:1505.00019`, Section 6): for any ternary word `w` (and in particular any
cubefree word), `phi5.expandWord w` contains no cube `[a, a, a]` of a single letter. -/
theorem lemma1_phi5 (w : List (Fin 3)) (a : Fin 3) :
    ¬ ([a, a, a] <:+: phi5.expandWord w) := fun hinf ↦
  let ⟨b, c, hbc⟩ := infix_expandWord_two_blocks phi5 hinf (by simp) (by simp)
  phi5_no_aaa_two a b c hbc

/-- **Lemma (2)** (`arXiv:1505.00019`, Section 6): for any ternary word `w` (and in particular any
cubefree word), `phi5.expandWord w` contains no cube `x ++ x ++ x` with `x.length = 2`. -/
theorem lemma2_phi5 (w : List (Fin 3)) {x : List (Fin 3)} (hx : x.length = 2) :
    ¬ (x ++ x ++ x <:+: phi5.expandWord w) :=
  fun hinf ↦ phi5_no_square2 w x hx ((List.prefix_append _ _).isInfix.trans hinf)

/-- **Lemma (3)** (`arXiv:1505.00019`, Section 6): for any ternary word `w` (and in particular any
cubefree word), `phi5.expandWord w` contains no cube `x ++ x ++ x` with `x.length = 3`. -/
theorem lemma3_phi5 (w : List (Fin 3)) {x : List (Fin 3)} (hx : x.length = 3) :
    ¬ (x ++ x ++ x <:+: phi5.expandWord w) :=
  fun hinf ↦ phi5_no_square3 w x hx ((List.prefix_append _ _).isInfix.trans hinf)

/-- **Lemma (4)** (`arXiv:1505.00019`, Section 6): for any ternary word `w` (and in particular any
cubefree word), `phi5.expandWord w` contains no cube `x ++ x ++ x` with `x.length = 4`. -/
theorem lemma4_phi5 (w : List (Fin 3)) {x : List (Fin 3)} (hx : x.length = 4) :
    ¬ (x ++ x ++ x <:+: phi5.expandWord w) := by
  intro hinf; set u := x ++ x ++ x
  have hulen : u.length = 12 := by simp [u, hx]
  have hcb : List.IsWordCube u := ⟨x, List.ne_nil_of_length_pos (by omega), rfl⟩
  obtain ⟨k, r, _, hr, hbound, hu_eq⟩ :=
    exists_drop_take_of_infix_expandWord phi5 hinf (List.ne_nil_of_length_pos (by omega))
  rw [hulen] at hbound hu_eq
  by_cases hr4 : r < 4
  · have hk3 : k + 3 ≤ w.length := by omega
    have hinf3 := infix_expandWord_take_of_bound phi5 (m := 3) hk3
      (hulen ▸ by omega) (hulen ▸ hu_eq)
    rw [take_three_drop_eq w hk3, phi5.expandWord_cons, phi5.expandWord_cons,
      phi5.expandWord_singleton, ← List.append_assoc] at hinf3
    have hlen3 : (phi5.wordBlock w[k] ++ phi5.wordBlock w[k + 1] ++
        phi5.wordBlock w[k + 2]).length = 15 := by
      simp only [List.length_append, phi5.length_wordBlock]
    obtain ⟨s, hr_eq⟩ := infix_eq_drop_take hinf3 (M := 12) (N := 15) hulen hlen3 (by decide)
    rw [hr_eq] at hcb; exact phi5_no_cube4_three w[k] w[k + 1] w[k + 2] s hcb
  · have hr_eq4 : r = 4 := by omega
    have hk4 : k + 4 ≤ w.length := by omega
    have h4eq :
        ((phi5.expandWord w).drop (5 * k)).take (5 * 4) =
          phi5.wordBlock w[k] ++ phi5.wordBlock w[k + 1] ++
            phi5.wordBlock w[k + 2] ++ phi5.wordBlock w[k + 3] := by
      rw [drop_take_expandWord_eq phi5 w hk4, take_four_drop_eq w hk4,
        phi5.expandWord_cons, phi5.expandWord_cons, phi5.expandWord_cons,
        phi5.expandWord_singleton, ← List.append_assoc, ← List.append_assoc]
    have htake : u = ((phi5.wordBlock w[k] ++ phi5.wordBlock w[k + 1] ++
        phi5.wordBlock w[k + 2] ++ phi5.wordBlock w[k + 3]).drop 4).take 12 := by
      rw [← h4eq, List.drop_take, List.take_take, Nat.min_eq_left (by omega),
        List.drop_drop, ← hr_eq4, ← hu_eq]
    rw [htake] at hcb; exact phi5_no_cube4_four w[k] w[k + 1] w[k + 2] w[k + 3] hcb

/-- **Lemma (5)** (`arXiv:1505.00019`, Section 6): for any cubefree ternary word `w`,
`phi5.expandWord w` contains no cube `x ++ x ++ x` with `x ≠ []` and `5 ∣ x.length`. -/
theorem lemma5_phi5 {w : List (Fin 3)} (hw : w.IsCubefreeWord)
    {x : List (Fin 3)} (hx : x ≠ []) (hdvd : 5 ∣ x.length) :
    ¬ (x ++ x ++ x <:+: phi5.expandWord w) :=
  divisible_cube_pullback isCyclic_phi5 hw hx hdvd

/-- **Lemma (6)** (`arXiv:1505.00019`, Section 6): for any ternary word `w`,
`phi5.expandWord w` contains no square `x ++ x` with `5 < x.length` and `¬ 5 ∣ x.length`. -/
theorem lemma6_phi5 (w x : List (Fin 3)) (hxlen : 5 < x.length) (hndvd : ¬ 5 ∣ x.length) :
    ¬ (x ++ x <:+: phi5.expandWord w) :=
  no_nondiv_long_square_of_stepDiff (by decide) isCyclic_phi5 phi5_stepDiff_sep w x hxlen hndvd

/-- **Theorem 1** (`arXiv:1505.00019`, Section 6): the `5`-uniform morphism `phi5`
(`0 ↦ 01210`, `1 ↦ 12021`, `2 ↦ 20102`) is cubefree. -/
theorem theorem1_phi5 : phi5.IsCubefree := by
  intro w hw; rw [List.isCubefreeWord_iff]; rintro u hu ⟨x, hx, rfl⟩
  have hpos : 0 < x.length := List.length_pos_iff.mpr hx
  rcases Nat.lt_trichotomy x.length 5 with hlt | heq5 | hgt
  · rcases (by omega : x.length = 1 ∨ x.length = 2 ∨ x.length = 3 ∨ x.length = 4) with
      h1 | h2 | h3 | h4
    · obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp h1; exact lemma1_phi5 w a hu
    · exact lemma2_phi5 w h2 hu
    · exact lemma3_phi5 w h3 hu
    · exact lemma4_phi5 w h4 hu
  · exact lemma5_phi5 hw hx ⟨1, by omega⟩ hu
  · by_cases hdvd : 5 ∣ x.length
    · exact lemma5_phi5 hw hx hdvd hu
    · exact lemma6_phi5 w x hgt hdvd ((List.prefix_append _ _).isInfix.trans hu)

private lemma adj_ne_of_isWeaklySquarefreeWord {α : Type*} {w : List α}
    (hw : w.IsWeaklySquarefreeWord) {k : ℕ} (hk : k + 1 < w.length) :
    w[k] ≠ w[k + 1] := by
  intro heq
  have hws : [w[k], w[k + 1]] <:+: w := by
    rw [← take_two_drop_eq w hk]
    exact (List.take_prefix _ _).isInfix.trans (List.drop_suffix _ _).isInfix
  rw [heq] at hws; exact hw [w[k + 1], w[k + 1]] hws ⟨w[k + 1], [], rfl⟩

/-- **Lemma (7)** (`arXiv:1505.00019`, Section 6): for any weakly squarefree ternary word `w`,
`phi5.expandWord w` contains no square `[a, a]` of a single letter. -/
theorem lemma7_phi5 {w : List (Fin 3)} (hw : w.IsWeaklySquarefreeWord) (a : Fin 3) :
    ¬ ([a, a] <:+: phi5.expandWord w) := by
  intro hinf
  rcases infix_expandWord_one_or_two_blocks phi5 hinf (by simp) (by simp) with
    ⟨k, _, hk⟩ | ⟨k, hklen, hk⟩
  · exact phi5_no_aa_one a w[k] hk
  · exact phi5_no_aa_two_ne a w[k] w[k + 1] (adj_ne_of_isWeaklySquarefreeWord hw hklen) hk

/-- **Lemma (8)** (`arXiv:1505.00019`, Section 6): for any weakly squarefree ternary word `w`,
`phi5.expandWord w` contains no weak square `[a, b, b, a]`. -/
theorem lemma8_phi5 {w : List (Fin 3)} (hw : w.IsWeaklySquarefreeWord) (a b : Fin 3) :
    ¬ ([a, b, b, a] <:+: phi5.expandWord w) := by
  intro hinf
  rcases infix_expandWord_one_or_two_blocks phi5 hinf (by simp) (by simp) with
    ⟨k, _, hk⟩ | ⟨k, hklen, hk⟩
  · exact phi5_no_abba_one a b w[k] hk
  · exact phi5_no_abba_two_ne a b w[k] w[k + 1] (adj_ne_of_isWeaklySquarefreeWord hw hklen) hk

/-- **Lemma (9)** (`arXiv:1505.00019`, Section 6): for any ternary word `w` (and in particular any
weakly squarefree word), `phi5.expandWord w` contains no weak square `[a] ++ x ++ x ++ [a]` with
`x.length = 2`. -/
theorem lemma9_phi5 (w : List (Fin 3)) (a : Fin 3) {x : List (Fin 3)} (hx : x.length = 2) :
    ¬ ([a] ++ x ++ x ++ [a] <:+: phi5.expandWord w) := fun hinf ↦
  phi5_no_square2 w x hx (List.IsInfix.trans ⟨[a], [a], by simp [List.append_assoc]⟩ hinf)

/-- **Lemma (10)** (`arXiv:1505.00019`, Section 6): for any ternary word `w` (and in particular any
weakly squarefree word), `phi5.expandWord w` contains no weak square `[a] ++ x ++ x ++ [a]` with
`x.length = 3`. -/
theorem lemma10_phi5 (w : List (Fin 3)) (a : Fin 3) {x : List (Fin 3)} (hx : x.length = 3) :
    ¬ ([a] ++ x ++ x ++ [a] <:+: phi5.expandWord w) := fun hinf ↦
  phi5_no_square3 w x hx (List.IsInfix.trans ⟨[a], [a], by simp [List.append_assoc]⟩ hinf)

/-- **Lemma (11)** (`arXiv:1505.00019`, Section 6): for any ternary word `w` (and in particular any
weakly squarefree word), `phi5.expandWord w` contains no weak square `[a] ++ x ++ x ++ [a]` with
`x.length = 4`. -/
theorem lemma11_phi5 (w : List (Fin 3)) (a : Fin 3) {x : List (Fin 3)} (hx : x.length = 4) :
    ¬ ([a] ++ x ++ x ++ [a] <:+: phi5.expandWord w) := by
  intro hinf; set u := [a] ++ x ++ x ++ [a]
  have hulen : u.length = 10 := by simp [u, hx]
  obtain ⟨b, c, d, hbcd⟩ :=
    infix_expandWord_three_blocks phi5 hinf (List.ne_nil_of_length_pos (by omega)) (by omega)
  obtain ⟨r, hr⟩ := infix_eq_drop_take hbcd (M := 10) (N := 15) hulen (by simp) (by decide)
  have hws : List.IsWeakSquare u := ⟨a, x, rfl⟩
  rw [hr] at hws; exact phi5_no_ws4_three b c d r hws

private lemma not_isWeaklySquarefreeWord_of_getElem_eq {α : Type*} (w : List α)
    (a : α) {k q : ℕ} (hq : 0 < q) (hkq : k + 2 * q + 2 ≤ w.length)
    (ha1 : w[k]'(by omega) = a) (ha2 : w[k + 2 * q + 1]'(by omega) = a)
    (h12 : ∀ (t : ℕ) (ht : t < q), w[k + 1 + t]'(by omega) = w[k + 1 + q + t]'(by omega)) :
    ¬ w.IsWeaklySquarefreeWord := by
  intro hw; let u := (w.drop (k + 1)).take q
  have hulen : u.length = q := by
    rw [List.length_take, List.length_drop, Nat.min_eq_left (by omega)]
  have hu_get : ∀ (t : ℕ) (ht : t < q), u[t]'(by omega) = w[k + 1 + t]'(by omega) :=
    fun t ht ↦ by simp [u]
  have heq : (w.drop k).take (2 * q + 2) = [a] ++ u ++ u ++ [a] := by
    rw [(by simp only [List.cons_append, List.nil_append, List.append_assoc] :
      [a] ++ u ++ u ++ [a] = a :: (u ++ (u ++ [a])))]
    refine List.ext_getElem (by simp [hulen]; omega) fun j hj₁ hj₂ ↦ ?_
    rw [List.length_take, List.length_drop, Nat.min_eq_left (by omega)] at hj₁
    rw [List.getElem_take, List.getElem_drop]
    rcases j with _ | j
    · simp [ha1]
    · rw [List.getElem_cons_succ]
      by_cases hjq : j < q
      · rw [getElem_append_left_eq u (u ++ [a]) j j (hulen ▸ hjq) rfl, hu_get j hjq]
        congr 1; omega
      · by_cases hj2q : j < 2 * q
        · have ht : j - q < q := by omega
          rw [getElem_append_right_eq u (u ++ [a]) j (j - q) (hulen ▸ by omega)
              (by simp only [List.length_append, List.length_singleton, hulen]; omega)
              (hulen ▸ by omega),
            getElem_append_left_eq u [a] (j - q) (j - q) (hulen ▸ ht) rfl,
            hu_get (j - q) ht, h12 (j - q) ht]
          congr 1; omega
        · have hjlast : j = 2 * q := by omega
          subst hjlast
          rw [getElem_append_right_eq u (u ++ [a]) (2 * q) q (hulen ▸ by omega)
              (by simp only [List.length_append, List.length_singleton, hulen]; omega)
              (hulen ▸ by omega),
            getElem_append_right_eq u [a] q 0 (hulen ▸ le_rfl) (by simp)
              (by rw [hulen, add_zero])]
          have hidx : w[k + (2 * q + 1)]'(by omega) = w[k + 2 * q + 1]'(by omega) := by
            congr 1
          exact hidx.trans ha2
  exact hw ([a] ++ u ++ u ++ [a])
    (heq ▸ (List.take_prefix _ _).isInfix.trans (List.drop_suffix _ _).isInfix) ⟨a, u, rfl⟩

/-- **Lemma (12)** (`arXiv:1505.00019`, Section 6): for any weakly squarefree ternary word `w`,
`phi5.expandWord w` contains no weak square `[a] ++ x ++ x ++ [a]` with `5 ∣ x.length`. -/
theorem lemma12_phi5 {w : List (Fin 3)} (hw : w.IsWeaklySquarefreeWord)
    (a : Fin 3) (x : List (Fin 3)) (hdvd : 5 ∣ x.length) :
    ¬ ([a] ++ x ++ x ++ [a] <:+: phi5.expandWord w) := by
  intro hinf; rcases eq_or_ne x [] with rfl | hx
  · exact lemma7_phi5 hw a (by simpa using hinf)
  · rcases hdvd with ⟨q, hq_eq⟩
    have hq : 0 < q := by
      have hxpos : 0 < x.length := List.length_pos_iff.mpr hx
      by_contra hq0; have hq_zero : q = 0 := by omega
      rw [hq_zero, mul_zero] at hq_eq; omega
    set u := a :: (x ++ (x ++ [a]))
    rw [(by simp only [u, List.cons_append, List.nil_append, List.append_assoc] :
      [a] ++ x ++ x ++ [a] = u)] at hinf
    obtain ⟨i, hi_bound, hblk⟩ := block_eq_of_infix_expandWord phi5 hinf
    have hlen_ws : u.length = 10 * q + 2 := by
      simp only [u, List.length_cons, List.length_nil, List.length_append, hq_eq]; omega
    rw [hlen_ws] at hi_bound
    have hu_x1 : ∀ (m : ℕ) (hm : m < x.length), u[m + 1]'(by simp [u]; omega) = x[m] :=
      fun m hm ↦ by simp only [u, List.getElem_cons_succ]; exact List.getElem_append_left hm
    have hu_x2 : ∀ (m : ℕ) (hm : m < x.length),
        u[(5 * q + m) + 1]'(by simp [u, hq_eq]; omega) = x[m] := fun m hm ↦ by
      simp only [u, List.getElem_cons_succ]
      rw [getElem_append_right_eq x (x ++ [a]) (5 * q + m) m (hq_eq ▸ Nat.le_add_right _ _)
        (by simp [hq_eq]; omega) (by rw [hq_eq])]
      exact List.getElem_append_left hm
    have hu_last : u[(10 * q) + 1]'(by simp [u, hq_eq]; omega) = a := by
      simp only [u, List.getElem_cons_succ]
      rw [getElem_append_right_eq x (x ++ [a]) (10 * q) (5 * q) (hq_eq ▸ by omega)
          (by simp only [List.length_append, List.length_singleton, hq_eq]; omega)
          (by rw [hq_eq]; ring),
        getElem_append_right_eq x [a] (5 * q) 0 (hq_eq ▸ le_rfl) (by simp)
          (by rw [hq_eq, add_zero])]
      rfl
    obtain ⟨k, r, hik, hr⟩ : ∃ k r : ℕ, i = 5 * k + r ∧ r < 5 :=
      ⟨i / 5, i % 5, (Nat.div_add_mod i 5).symm, Nat.mod_lt i (by decide)⟩
    by_cases hr4 : r = 4
    · have hk_bound : k + 2 * q + 2 ≤ w.length := by omega
      have ha1 : w[k]'(by omega) = a := (phi5_block_four _).symm.trans
        (hblk (by omega : k < w.length) 4 0 (hlen_ws ▸ by omega) (by simp [hik, hr4]))
      have ha2 : w[k + 2 * q + 1]'(by omega) = a := (phi5_block_zero _).symm.trans
        ((hblk (by omega : k + 2 * q + 1 < w.length) 0
          ((10 * q) + 1) (hlen_ws ▸ by omega) (by simp [hik, hr4]; ring)).trans hu_last)
      have h12 : ∀ (t : ℕ) (ht : t < q),
          w[k + 1 + t]'(by omega) = w[k + 1 + q + t]'(by omega) := by
        intro t ht; have hlt : 5 * t < x.length := by rw [hq_eq]; omega
        have b1 := hblk (by omega : k + 1 + t < w.length) 0
          ((5 * t) + 1) (hlen_ws ▸ by omega) (by simp [hik, hr4]; ring)
        have b2 := hblk (by omega : k + 1 + q + t < w.length) 0
          ((5 * q + 5 * t) + 1) (hlen_ws ▸ by omega) (by simp [hik, hr4]; ring)
        exact (isCyclic_phi5.unique_letter_at 0 _).unique
          (b1.trans ((hu_x1 (5 * t) hlt).trans ((hu_x2 (5 * t) hlt).symm.trans b2.symm))) rfl
      exact not_isWeaklySquarefreeWord_of_getElem_eq w a hq hk_bound ha1 ha2 h12 hw
    · have hr_lt4 : r < 4 := by omega
      have hk_bound : k + 2 * q < w.length := by omega
      have hx0_lt : 0 < x.length := by rw [hq_eq]; omega
      have hk_eq : w[k]'(by omega) = w[k + q]'(by omega) := by
        have b1 := hblk (by omega : k < w.length) ⟨r + 1, by omega⟩
          (0 + 1) (hlen_ws ▸ by omega) (by simp [hik]; ring)
        have b2 := hblk (by omega : k + q < w.length) ⟨r + 1, by omega⟩
          ((5 * q + 0) + 1) (hlen_ws ▸ by omega) (by simp [hik]; ring)
        exact (isCyclic_phi5.unique_letter_at ⟨r + 1, by omega⟩ _).unique
          (b1.trans ((hu_x1 0 hx0_lt).trans ((hu_x2 0 hx0_lt).symm.trans b2.symm))) rfl
      have hlast_lt : 5 * q - 1 < x.length := by rw [hq_eq]; omega
      have ha_eq : x[5 * q - 1]'hlast_lt = a := by
        have b0 := hblk (by omega : k < w.length) ⟨r, hr⟩
          0 (hlen_ws ▸ by omega) (by simp [hik])
        have b1 := hblk (by omega : k + q < w.length) ⟨r, hr⟩
          ((5 * q - 1) + 1) (hlen_ws ▸ by omega) (by simp [hik]; omega)
        have hcongr : phi5.block w[k + q] ⟨r, hr⟩ = phi5.block w[k] ⟨r, hr⟩ :=
          congrArg (fun c ↦ phi5.block c ⟨r, hr⟩) hk_eq.symm
        exact (hu_x1 (5 * q - 1) hlast_lt).symm.trans (b1.symm.trans (hcongr.trans b0))
      have hsame :
          phi5.block (w[k + 2 * q]'(by omega)) ⟨r, hr⟩ =
            phi5.block (w[k + 2 * q]'(by omega)) ⟨r + 1, by omega⟩ := by
        have b1 := hblk (by omega : k + 2 * q < w.length) ⟨r, hr⟩
          ((5 * q + (5 * q - 1)) + 1) (hlen_ws ▸ by omega) (by simp [hik]; omega)
        have b2 := hblk (by omega : k + 2 * q < w.length) ⟨r + 1, by omega⟩
          ((10 * q) + 1) (hlen_ws ▸ by omega) (by simp [hik]; ring)
        exact b1.trans ((hu_x2 (5 * q - 1) hlast_lt).trans
          (ha_eq.trans (hu_last.symm.trans b2.symm)))
      exact phi5_block_adj_ne w[k + 2 * q] ⟨r, hr_lt4⟩ hsame

/-- **Theorem 2** (`arXiv:1505.00019`, Section 6): the `5`-uniform morphism `phi5`
(`0 ↦ 01210`, `1 ↦ 12021`, `2 ↦ 20102`) is weakly squarefree. -/
theorem theorem2_phi5 : phi5.IsWeaklySquarefree := by
  intro w hw; rw [List.isWeaklySquarefreeWord_iff]; rintro u hu ⟨a, x, rfl⟩
  rcases Nat.lt_trichotomy x.length 5 with hlt | heq5 | hgt
  · rcases (by omega : x.length = 0 ∨ x.length = 1 ∨ x.length = 2 ∨
        x.length = 3 ∨ x.length = 4) with h0 | h1 | h2 | h3 | h4
    · obtain rfl := List.length_eq_zero_iff.mp h0; exact lemma7_phi5 hw a hu
    · obtain ⟨b, rfl⟩ := List.length_eq_one_iff.mp h1; exact lemma8_phi5 hw a b hu
    · exact lemma9_phi5 w a h2 hu
    · exact lemma10_phi5 w a h3 hu
    · exact lemma11_phi5 w a h4 hu
  · exact lemma12_phi5 hw a x ⟨1, by omega⟩ hu
  · by_cases hdvd : 5 ∣ x.length
    · exact lemma12_phi5 hw a x hdvd hu
    · exact lemma6_phi5 w x hgt hdvd
        (List.IsInfix.trans ⟨[a], [a], by simp [List.append_assoc]⟩ hu)

/-- **Theorem 3** (`arXiv:1505.00019`, Section 6): `phi5` generates an infinite fixed point
`phi5.fixedPoint 0` starting at `0`. -/
theorem theorem3_phi5 :
    ∃ z : ℕ → Fin 3,
      FreeMonoid.IsInfiniteFixedPoint phi5.toEnd z ∧
        z 0 = 0 ∧
        ∀ m : ℕ, List.infPrefix z (5 ^ m) = phi5.iterWord 0 m :=
  ⟨phi5.fixedPoint 0,
    isInfiniteFixedPoint_of_isProlongable (by decide) phi5 0 isProlongable_phi5_zero⟩

/-- The infinite fixed point `phi5.fixedPoint 0` is cubefree. -/
theorem isCubefreeInf_fixedPoint_phi5 : List.IsCubefreeInf (phi5.fixedPoint 0) := by
  rw [List.isCubefreeInf_iff_forall_infPrefix]
  exact forall_infPrefix_of_morphism (by decide) phi5 0 isProlongable_phi5_zero
    List.IsCubefreeWord (List.isCubefreeWord_singleton 0) theorem1_phi5
    (fun _ _ hp hv ↦ hv.of_prefix hp)

/-- The infinite fixed point `phi5.fixedPoint 0` is weakly squarefree. -/
theorem isWeaklySquarefreeInf_fixedPoint_phi5 :
    List.IsWeaklySquarefreeInf (phi5.fixedPoint 0) := by
  rw [List.isWeaklySquarefreeInf_iff_forall_infPrefix]
  exact forall_infPrefix_of_morphism (by decide) phi5 0 isProlongable_phi5_zero
    List.IsWeaklySquarefreeWord (List.isWeaklySquarefreeWord_singleton 0) theorem2_phi5
    (fun _ _ hp hv ↦ hv.of_prefix hp)

/-- **Remark** (`arXiv:1505.00019`, Section 6, after Theorem 3): `phi5` is neither squarefree
nor overlap-free, since `phi5.expandWord [1, 0, 1]` contains the overlap
`[2] ++ [1, 0, 1] ++ [2] ++ [1, 0, 1] ++ [2]` and the square `[2, 1, 0, 1] ++ [2, 1, 0, 1]`. -/
theorem remark_phi5_not_squarefree_not_overlapFree :
    ¬ phi5.IsSquarefree ∧ ¬ phi5.IsOverlapFree := by
  refine ⟨not_preserves_of_witness phi5 List.IsSquarefreeWord List.isSquarefreeFast
      List.isSquarefreeFast_eq_true_iff [1, 0, 1] (by decide) ?_,
    not_preserves_of_witness phi5 List.IsOverlapFreeWord List.isOverlapFreeFast
      List.isOverlapFreeFast_eq_true_iff [1, 0, 1] (by decide) ?_⟩
  · simp only [phi5.expandWord_cons, phi5.expandWord_nil, wordBlock_phi5]; decide
  · simp only [phi5.expandWord_cons, phi5.expandWord_nil, wordBlock_phi5]; decide

end Phi5Morphisms

/-! ### 3. The `4`-uniform Thue morphism `phi4` (Theorem 4, Lemmas 13–17, Erratum) -/

section Phi4Morphisms

private lemma phi4_no_aaa_two (a b c : Fin 3) :
    ¬ ([a, a, a] <:+: phi4.wordBlock b ++ phi4.wordBlock c) := by
  rw [wordBlock_phi4, wordBlock_phi4]; revert a b c; decide

private lemma phi4_no_overlap1_two (b c : Fin 3) (r : Fin 4) :
    ¬ List.IsWordOverlap (((phi4.wordBlock b ++ phi4.wordBlock c).drop r.1).take 5) := by
  rw [wordBlock_phi4, wordBlock_phi4]; revert b c r; decide

private lemma phi4_no_overlap2_three (b c d : Fin 3) (r : Fin 6) :
    ¬ List.IsWordOverlap
      (((phi4.wordBlock b ++ phi4.wordBlock c ++ phi4.wordBlock d).drop r.1).take 7) := by
  rw [wordBlock_phi4, wordBlock_phi4, wordBlock_phi4]; revert b c d r; decide

private lemma phi4_stepDiff_sep :
    ∀ s r : Fin 4, r ≠ 0 → ∃ t : Fin 4,
      (s + t).1 < 3 ∧ (s + t + r).1 < 3 ∧
        stepDiff phi4 (s + t) ≠ stepDiff phi4 (s + t + r) :=
  stepDiff_sep_of_list phi4 [0, 1, 1, 0] (wordBlock_phi4 0) rfl (by decide)

/-- **Lemma (13)** (`arXiv:1505.00019`, Section 6): for any ternary word `w` (and in particular
any cubefree word), `phi4.expandWord w` contains no cube `[a, a, a]` of a single letter. -/
theorem lemma13_phi4 (w : List (Fin 3)) (a : Fin 3) :
    ¬ ([a, a, a] <:+: phi4.expandWord w) := fun hinf ↦
  let ⟨b, c, hbc⟩ := infix_expandWord_two_blocks phi4 hinf (by simp) (by simp)
  phi4_no_aaa_two a b c hbc

/-- **Lemma (14)** (`arXiv:1505.00019`, Section 6): for any ternary word `w` (and in particular
any cubefree word), `phi4.expandWord w` contains no overlap `[a] ++ x ++ [a] ++ x ++ [a]` with
`x.length = 1`. -/
theorem lemma14_phi4 (w : List (Fin 3)) (a : Fin 3) {x : List (Fin 3)} (hx : x.length = 1) :
    ¬ ([a] ++ x ++ [a] ++ x ++ [a] <:+: phi4.expandWord w) := by
  intro hinf; set u := [a] ++ x ++ [a] ++ x ++ [a]
  have hulen : u.length = 5 := by simp [u, hx]
  obtain ⟨b, c, hbc⟩ :=
    infix_expandWord_two_blocks phi4 hinf (List.ne_nil_of_length_pos (by omega)) (by omega)
  obtain ⟨r, hr⟩ := infix_eq_drop_take hbc (M := 5) (N := 8) hulen (by simp) (by decide)
  have hov : List.IsWordOverlap u := ⟨a, x, rfl⟩
  rw [hr] at hov; exact phi4_no_overlap1_two b c r hov

/-- **Lemma (15)** (`arXiv:1505.00019`, Section 6): for any ternary word `w` (and in particular
any cubefree word), `phi4.expandWord w` contains no overlap `[a] ++ x ++ [a] ++ x ++ [a]` with
`x.length = 2`. -/
theorem lemma15_phi4 (w : List (Fin 3)) (a : Fin 3) {x : List (Fin 3)} (hx : x.length = 2) :
    ¬ ([a] ++ x ++ [a] ++ x ++ [a] <:+: phi4.expandWord w) := by
  intro hinf; set u := [a] ++ x ++ [a] ++ x ++ [a]
  have hulen : u.length = 7 := by simp [u, hx]
  obtain ⟨b, c, d, hbcd⟩ :=
    infix_expandWord_three_blocks phi4 hinf (List.ne_nil_of_length_pos (by omega)) (by omega)
  obtain ⟨r, hr⟩ := infix_eq_drop_take hbcd (M := 7) (N := 12) hulen
    (by simp only [List.length_append, phi4.length_wordBlock]) (by decide)
  have hov : List.IsWordOverlap u := ⟨a, x, rfl⟩
  rw [hr] at hov; exact phi4_no_overlap2_three b c d r hov

private lemma lemma16_counterexample_cubefree :
    List.isCubefreeFast ([0, 1, 0, 1, 0] : List (Fin 3)) = true := by
  decide

/-- **Erratum counterexample to Lemma (16)** (`arXiv:1505.00019`, Section 6):
the word `w = [0, 1, 0, 1, 0]` (`12121`) is cubefree (`w.IsCubefreeWord`), yet
`phi4.expandWord w` contains the overlap `[0] ++ x ++ [0] ++ x ++ [0]` where
`x = [1, 1, 0, 1, 2, 2, 1]` and `([0] ++ x).length = 8` is divisible by `4`. -/
theorem lemma16_counterexample :
    let w : List (Fin 3) := [0, 1, 0, 1, 0]
    w.IsCubefreeWord ∧
      ∃ (a : Fin 3) (x : List (Fin 3)),
        4 ∣ ([a] ++ x).length ∧ ([a] ++ x ++ [a] ++ x ++ [a] <:+: phi4.expandWord w) := by
  refine ⟨(List.isCubefreeFast_eq_true_iff _).mp lemma16_counterexample_cubefree,
    0, [1, 1, 0, 1, 2, 2, 1], ⟨2, by decide⟩, ?_⟩
  rw [phi4.expandWord_cons, phi4.expandWord_cons, phi4.expandWord_cons, phi4.expandWord_cons,
    phi4.expandWord_singleton, wordBlock_phi4, wordBlock_phi4]
  decide

private lemma not_isOverlapFreeWord_of_getElem_eq {α : Type*} (w : List α) {k q : ℕ}
    (hq : 0 < q) (hkq : k + 2 * q + 1 ≤ w.length)
    (h12 : ∀ (t : ℕ) (ht : t < q), w[k + t]'(by omega) = w[k + q + t]'(by omega))
    (h13 : w[k]'(by omega) = w[k + 2 * q]'(by omega)) :
    ¬ w.IsOverlapFreeWord := by
  intro hw; let b := w[k]'(by omega); let y := (w.drop (k + 1)).take (q - 1)
  have hylen : y.length = q - 1 := by
    rw [List.length_take, List.length_drop, Nat.min_eq_left (by omega)]
  set p := [b] ++ y
  have hplen : p.length = q := by simp [p, hylen]; omega
  have hp_get : ∀ (t : ℕ) (ht : t < q), p[t]'(by omega) = w[k + t]'(by omega) := by
    intro t ht; rcases t with _ | t
    · simp [p, b]
    · rw [getElem_append_right_eq [b] y (t + 1) t (by simp) (by omega) (by simp; omega)]
      simp only [y, List.getElem_take, List.getElem_drop]; congr 1; omega
  have heq : (w.drop k).take (2 * q + 1) = [b] ++ y ++ [b] ++ y ++ [b] := by
    rw [(by simp only [p, List.append_assoc] : [b] ++ y ++ [b] ++ y ++ [b] = p ++ (p ++ [b]))]
    refine List.ext_getElem (by simp [hplen]; omega) fun j hj₁ hj₂ ↦ ?_
    rw [List.length_take, List.length_drop, Nat.min_eq_left (by omega)] at hj₁
    rw [List.getElem_take, List.getElem_drop]
    by_cases hjq : j < q
    · rw [getElem_append_left_eq p (p ++ [b]) j j (hplen ▸ hjq) rfl, hp_get j hjq]
    · by_cases hj2q : j < 2 * q
      · have ht : j - q < q := by omega
        rw [getElem_append_right_eq p (p ++ [b]) j (j - q) (hplen ▸ by omega)
            (by simp only [List.length_append, List.length_singleton, hplen]; omega)
            (hplen ▸ by omega),
          getElem_append_left_eq p [b] (j - q) (j - q) (hplen ▸ ht) rfl,
          hp_get (j - q) ht, h12 (j - q) ht]
        congr 1; omega
      · have hjlast : j = 2 * q := by omega
        subst hjlast
        rw [getElem_append_right_eq p (p ++ [b]) (2 * q) q (hplen ▸ by omega)
            (by simp only [List.length_append, List.length_singleton, hplen]; omega)
            (hplen ▸ by omega),
          getElem_append_right_eq p [b] q 0 (hplen ▸ le_rfl) (by simp)
            (by rw [hplen, add_zero])]
        exact h13.symm
  exact hw ([b] ++ y ++ [b] ++ y ++ [b])
    (heq ▸ (List.take_prefix _ _).isInfix.trans (List.drop_suffix _ _).isInfix) ⟨b, y, rfl⟩

/-- **Repaired Lemma (16) (overlap form)** (`arXiv:1505.00019`, Section 6): for any overlap-free
ternary word `w`, `phi4.expandWord w` contains no overlap `[a] ++ x ++ [a] ++ x ++ [a]` with
`4 ∣ ([a] ++ x).length`. -/
theorem lemma16_repaired_overlap {w : List (Fin 3)} (hw : w.IsOverlapFreeWord)
    (a : Fin 3) (x : List (Fin 3)) (hdvd : 4 ∣ ([a] ++ x).length) :
    ¬ ([a] ++ x ++ [a] ++ x ++ [a] <:+: phi4.expandWord w) := by
  intro hinf; set p := [a] ++ x; rcases hdvd with ⟨q, hq_eq⟩
  have hq : 0 < q := by
    have hppos : 0 < p.length := by simp [p]
    by_contra hq0; have hq_zero : q = 0 := by omega
    rw [hq_zero, mul_zero] at hq_eq; omega
  rw [(by simp only [p, List.append_assoc] :
    [a] ++ x ++ [a] ++ x ++ [a] = p ++ (p ++ [a]))] at hinf
  obtain ⟨i, hi_bound, hblk⟩ := block_eq_of_infix_expandWord phi4 hinf
  have hlen_ov : (p ++ (p ++ [a])).length = 8 * q + 1 := by
    simp only [List.length_append, List.length_singleton, hq_eq]; omega
  rw [hlen_ov] at hi_bound
  obtain ⟨k, r, hik, hr⟩ : ∃ k r : ℕ, i = 4 * k + r ∧ r < 4 :=
    ⟨i / 4, i % 4, (Nat.div_add_mod i 4).symm, Nat.mod_lt i (by decide)⟩
  have hkq : k + 2 * q + 1 ≤ w.length := by omega
  have h12 : ∀ (t : ℕ) (ht : t < q), w[k + t]'(by omega) = w[k + q + t]'(by omega) := by
    intro t ht; have hlt : 4 * t < p.length := by rw [hq_eq]; omega
    have b1 := hblk (by omega : k + t < w.length) ⟨r, hr⟩ (4 * t) (hlen_ov ▸ by omega)
      (by simp [hik]; ring)
    have b2 := hblk (by omega : k + q + t < w.length) ⟨r, hr⟩ (4 * q + 4 * t) (hlen_ov ▸ by omega)
      (by simp [hik]; ring)
    have v1 := getElem_append_left_eq p (p ++ [a]) (4 * t) (4 * t) hlt rfl
    have v2 := getElem_append_right_eq p (p ++ [a]) (4 * q + 4 * t) (4 * t)
      (hq_eq ▸ Nat.le_add_right _ _)
      (by simp only [List.length_append, List.length_singleton, hq_eq]; omega)
      (by rw [hq_eq])
    have v3 := getElem_append_left_eq p [a] (4 * t) (4 * t) hlt rfl
    exact (isCyclic_phi4.unique_letter_at ⟨r, hr⟩ _).unique
      (b1.trans (v1.trans (v3.symm.trans (v2.symm.trans b2.symm)))) rfl
  have h13 : w[k]'(by omega) = w[k + 2 * q]'(by omega) := by
    have hp0_lt : 0 < p.length := by rw [hq_eq]; omega
    have b1 := hblk (by omega : k < w.length) ⟨r, hr⟩ 0 (hlen_ov ▸ by omega) (by simp [hik])
    have b2 := hblk (by omega : k + 2 * q < w.length) ⟨r, hr⟩ (8 * q) (hlen_ov ▸ by omega)
      (by simp [hik]; ring)
    have v1 := getElem_append_left_eq p (p ++ [a]) 0 0 hp0_lt rfl
    have v2 := getElem_append_right_eq p (p ++ [a]) (8 * q) (4 * q) (hq_eq ▸ by omega)
      (by simp only [List.length_append, List.length_singleton, hq_eq]; omega)
      (by rw [hq_eq]; ring)
    have v3 := getElem_append_right_eq p [a] (4 * q) 0 (hq_eq ▸ le_rfl) (by simp)
      (by rw [hq_eq, add_zero])
    exact (isCyclic_phi4.unique_letter_at ⟨r, hr⟩ _).unique
      (b1.trans (v1.trans ((rfl : p[0] = a).trans (v3.symm.trans (v2.symm.trans b2.symm))))) rfl
  exact not_isOverlapFreeWord_of_getElem_eq w hq hkq h12 h13 hw

/-- **Repaired Lemma (16) (cube form)** (`arXiv:1505.00019`, Section 6): for any cubefree ternary
word `w`, `phi4.expandWord w` contains no cube `x ++ x ++ x` with `x ≠ []` and `4 ∣ x.length`. -/
theorem lemma16_repaired_cube {w : List (Fin 3)} (hw : w.IsCubefreeWord)
    {x : List (Fin 3)} (hx : x ≠ []) (hdvd : 4 ∣ x.length) :
    ¬ (x ++ x ++ x <:+: phi4.expandWord w) :=
  divisible_cube_pullback isCyclic_phi4 hw hx hdvd

/-- **Lemma (17)** (`arXiv:1505.00019`, Section 6): for any ternary word `w`,
`phi4.expandWord w` contains no square `x ++ x` with `4 < x.length` and `¬ 4 ∣ x.length`. -/
theorem lemma17_phi4 (w x : List (Fin 3)) (hxlen : 4 < x.length) (hndvd : ¬ 4 ∣ x.length) :
    ¬ (x ++ x <:+: phi4.expandWord w) :=
  no_nondiv_long_square_of_stepDiff (by decide) isCyclic_phi4 phi4_stepDiff_sep w x hxlen hndvd

/-- `phi4` is cubefree. -/
theorem isCubefree_phi4 : phi4.IsCubefree := by
  intro w hw; rw [List.isCubefreeWord_iff]; rintro u hu ⟨x, hx, rfl⟩
  rcases Nat.lt_trichotomy x.length 4 with hlt | heq4 | hgt
  · obtain ⟨a, y, rfl⟩ := List.exists_cons_of_ne_nil hx
    have hov : [a] ++ y ++ [a] ++ y ++ [a] <:+: phi4.expandWord w :=
      List.IsInfix.trans
        ⟨[], y, by simp only [List.nil_append, List.cons_append, List.append_assoc]⟩ hu
    rcases (by simp at hlt; omega : y.length = 0 ∨ y.length = 1 ∨ y.length = 2) with
      h0 | h1 | h2
    · obtain rfl := List.length_eq_zero_iff.mp h0; exact lemma13_phi4 w a hov
    · exact lemma14_phi4 w a h1 hov
    · exact lemma15_phi4 w a h2 hov
  · exact lemma16_repaired_cube hw hx ⟨1, by omega⟩ hu
  · by_cases hdvd : 4 ∣ x.length
    · exact lemma16_repaired_cube hw hx hdvd hu
    · exact lemma17_phi4 w x hgt hdvd ((List.prefix_append _ _).isInfix.trans hu)

/-- `phi4` is overlap-free. -/
theorem isOverlapFree_phi4 : phi4.IsOverlapFree := by
  intro w hw; rw [List.isOverlapFreeWord_iff]; rintro u hu ⟨a, x, rfl⟩
  set p := [a] ++ x
  rcases Nat.lt_trichotomy p.length 4 with hlt | heq4 | hgt
  · rcases (by simp [p] at hlt; omega : x.length = 0 ∨ x.length = 1 ∨ x.length = 2) with
      h0 | h1 | h2
    · obtain rfl := List.length_eq_zero_iff.mp h0; exact lemma13_phi4 w a hu
    · exact lemma14_phi4 w a h1 hu
    · exact lemma15_phi4 w a h2 hu
  · exact lemma16_repaired_overlap hw a x ⟨1, by omega⟩ hu
  · by_cases hdvd : 4 ∣ p.length
    · exact lemma16_repaired_overlap hw a x hdvd hu
    · have hsq : p ++ p <:+: [a] ++ x ++ [a] ++ x ++ [a] :=
        ⟨[], [a], by simp only [p, List.nil_append, List.append_assoc]⟩
      exact lemma17_phi4 w p hgt hdvd (hsq.trans hu)

/-- **Theorem 4** (`arXiv:1505.00019v1`, Section 6): the `4`-uniform morphism `phi4`
(`0 ↦ 0110`, `1 ↦ 1221`, `2 ↦ 2002`) is a ternary Thue morphism. -/
theorem theorem4_phi4 : phi4.IsThue :=
  ⟨by decide, isCubefree_phi4, isOverlapFree_phi4, ⟨0, isProlongable_phi4_zero⟩⟩

/-- Free-monoid endomorphism form of Theorem 4 (`FreeMonoid.IsThueMorphism phi4.toEnd`). -/
theorem theorem4_phi4_toEnd : FreeMonoid.IsThueMorphism phi4.toEnd :=
  (TauCeti.UniformMorphism.isThue_iff_toEnd phi4).mp theorem4_phi4

/-- The infinite fixed point `phi4.fixedPoint 0` is overlap-free (and hence cubefree). -/
theorem isOverlapFreeInf_fixedPoint_phi4 : List.IsOverlapFreeInf (phi4.fixedPoint 0) := by
  rw [List.isOverlapFreeInf_iff_forall_infPrefix]
  exact forall_infPrefix_of_morphism (by decide) phi4 0 isProlongable_phi4_zero
    List.IsOverlapFreeWord (List.isOverlapFreeWord_singleton 0) isOverlapFree_phi4
    (fun _ _ hp hv ↦ hv.of_prefix hp)

/-- **Remark** (`arXiv:1505.00019`, Section 6, after Theorem 4): `phi4` is neither squarefree
nor weakly squarefree, since `phi4.expandWord [0] = [0, 1, 1, 0]` contains `[1, 1]` and is
itself a weak square. -/
theorem remark_phi4_not_squarefree_not_weaklySquarefree :
    ¬ phi4.IsSquarefree ∧ ¬ phi4.IsWeaklySquarefree := by
  refine ⟨not_preserves_of_witness phi4 List.IsSquarefreeWord List.isSquarefreeFast
      List.isSquarefreeFast_eq_true_iff [0] (by decide) ?_,
    not_preserves_of_witness phi4 List.IsWeaklySquarefreeWord List.isWeaklySquarefreeFast
      List.isWeaklySquarefreeFast_eq_true_iff [0] (by decide) ?_⟩
  · simp only [phi4.expandWord_singleton, wordBlock_phi4]; decide
  · simp only [phi4.expandWord_singleton, wordBlock_phi4]; decide

end Phi4Morphisms

/-! ### 4. The `3`-uniform cubefree morphism `phi3Prime` (Theorem 5, Lemmas 18–22) -/

section Phi3PrimeMorphisms

private lemma phi3Prime_no_aaa_two (a b c : Fin 3) :
    ¬ ([a, a, a] <:+: phi3Prime.wordBlock b ++ phi3Prime.wordBlock c) := by
  rw [wordBlock_phi3Prime, wordBlock_phi3Prime]; revert a b c; decide

private lemma phi3Prime_no_cube2_three (b c d : Fin 3) (r : Fin 4) :
    ¬ List.IsWordCube
      (((phi3Prime.wordBlock b ++ phi3Prime.wordBlock c ++
        phi3Prime.wordBlock d).drop r.1).take 6) := by
  rw [wordBlock_phi3Prime, wordBlock_phi3Prime, wordBlock_phi3Prime]; revert b c d r; decide

private lemma phi3Prime_stepDiff_sep :
    ∀ s r : Fin 3, r ≠ 0 → ∃ t : Fin 3,
      (s + t).1 < 2 ∧ (s + t + r).1 < 2 ∧
        stepDiff phi3Prime (s + t) ≠ stepDiff phi3Prime (s + t + r) :=
  stepDiff_sep_of_list phi3Prime [0, 1, 0] (wordBlock_phi3Prime 0) rfl (by decide)

/-- **Lemma (18)** (`arXiv:1505.00019`, Section 6): for any ternary word `w` (and in particular
any cubefree word), `phi3Prime.expandWord w` contains no cube `[a, a, a]` of a single letter. -/
theorem lemma18_phi3Prime (w : List (Fin 3)) (a : Fin 3) :
    ¬ ([a, a, a] <:+: phi3Prime.expandWord w) := fun hinf ↦
  let ⟨b, c, hbc⟩ := infix_expandWord_two_blocks phi3Prime hinf (by simp) (by simp)
  phi3Prime_no_aaa_two a b c hbc

/-- **Lemma (19)** (`arXiv:1505.00019`, Section 6): for any ternary word `w` (and in particular
any cubefree word), `phi3Prime.expandWord w` contains no cube `x ++ x ++ x` with `x.length = 2`. -/
theorem lemma19_phi3Prime (w : List (Fin 3)) {x : List (Fin 3)} (hx : x.length = 2) :
    ¬ (x ++ x ++ x <:+: phi3Prime.expandWord w) := by
  intro hinf; set u := x ++ x ++ x
  have hulen : u.length = 6 := by simp [u, hx]
  obtain ⟨b, c, d, hbcd⟩ :=
    infix_expandWord_three_blocks phi3Prime hinf (List.ne_nil_of_length_pos (by omega)) (by omega)
  obtain ⟨r, hr⟩ := infix_eq_drop_take hbcd (M := 6) (N := 9) hulen
    (by simp only [List.length_append, phi3Prime.length_wordBlock]) (by decide)
  have hcb : List.IsWordCube u := ⟨x, List.ne_nil_of_length_pos (by omega), rfl⟩
  rw [hr] at hcb; exact phi3Prime_no_cube2_three b c d r hcb

/-- **Lemma (20)** (`arXiv:1505.00019`, Section 6): for any cubefree ternary word `w`,
`phi3Prime.expandWord w` contains no cube `x ++ x ++ x` with `x ≠ []` and `3 ∣ x.length`. -/
theorem lemma20_phi3Prime {w : List (Fin 3)} (hw : w.IsCubefreeWord)
    {x : List (Fin 3)} (hx : x ≠ []) (hdvd : 3 ∣ x.length) :
    ¬ (x ++ x ++ x <:+: phi3Prime.expandWord w) :=
  divisible_cube_pullback isCyclic_phi3Prime hw hx hdvd

/-- **Lemma (21)** (`arXiv:1505.00019`, Section 6): for any ternary word `w` (and in particular
any cubefree word), `phi3Prime.expandWord w` contains no cube `x ++ x ++ x` with `3 < x.length` and
`¬ 3 ∣ x.length`. -/
theorem lemma21_phi3Prime (w : List (Fin 3)) {x : List (Fin 3)} (hxlen : 3 < x.length)
    (hndvd : ¬ 3 ∣ x.length) :
    ¬ (x ++ x ++ x <:+: phi3Prime.expandWord w) :=
  fun hinf ↦ no_nondiv_long_square_of_stepDiff (by decide) isCyclic_phi3Prime
    phi3Prime_stepDiff_sep w x hxlen hndvd ((List.prefix_append _ _).isInfix.trans hinf)

/-- **Lemma (22)** (`arXiv:1505.00019`, Section 6): `phi3Prime` generates an infinite fixed point
`phi3Prime.fixedPoint 0` starting at `0`. -/
theorem lemma22_phi3Prime :
    ∃ z : ℕ → Fin 3,
      FreeMonoid.IsInfiniteFixedPoint phi3Prime.toEnd z ∧
        z 0 = 0 ∧
        ∀ m : ℕ, List.infPrefix z (3 ^ m) = phi3Prime.iterWord 0 m :=
  ⟨phi3Prime.fixedPoint 0,
    isInfiniteFixedPoint_of_isProlongable (by decide) phi3Prime 0 isProlongable_phi3Prime_zero⟩

/-- `phi3Prime` is cubefree. -/
theorem isCubefree_phi3Prime : phi3Prime.IsCubefree := by
  intro w hw; rw [List.isCubefreeWord_iff]; rintro u hu ⟨x, hx, rfl⟩
  have hpos : 0 < x.length := List.length_pos_iff.mpr hx
  rcases Nat.lt_trichotomy x.length 3 with hlt | heq3 | hgt
  · rcases (by omega : x.length = 1 ∨ x.length = 2) with h1 | h2
    · obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp h1; exact lemma18_phi3Prime w a hu
    · exact lemma19_phi3Prime w h2 hu
  · exact lemma20_phi3Prime hw hx ⟨1, by omega⟩ hu
  · by_cases hdvd : 3 ∣ x.length
    · exact lemma20_phi3Prime hw hx hdvd hu
    · exact lemma21_phi3Prime w hgt hdvd hu

/-- **Theorem 5** (`arXiv:1505.00019`, Section 6): the `3`-uniform morphism `phi3Prime`
(`0 ↦ 010`, `1 ↦ 121`, `2 ↦ 202`) is cubefree and generates an infinite fixed point
`phi3Prime.fixedPoint 0` starting at `0`. -/
theorem theorem5_phi3Prime :
    phi3Prime.IsCubefree ∧
      ∃ z : ℕ → Fin 3,
        FreeMonoid.IsInfiniteFixedPoint phi3Prime.toEnd z ∧
          z 0 = 0 ∧
          ∀ m : ℕ, List.infPrefix z (3 ^ m) = phi3Prime.iterWord 0 m :=
  ⟨isCubefree_phi3Prime, lemma22_phi3Prime⟩

/-- The infinite fixed point `phi3Prime.fixedPoint 0` is cubefree. -/
theorem isCubefreeInf_fixedPoint_phi3Prime : List.IsCubefreeInf (phi3Prime.fixedPoint 0) := by
  rw [List.isCubefreeInf_iff_forall_infPrefix]
  exact forall_infPrefix_of_morphism (by decide) phi3Prime 0 isProlongable_phi3Prime_zero
    List.IsCubefreeWord (List.isCubefreeWord_singleton 0) isCubefree_phi3Prime
    (fun _ _ hp hv ↦ hv.of_prefix hp)

/-- **Remark** (`arXiv:1505.00019`, Section 6, after Theorem 5): `phi3Prime` is neither squarefree
nor weakly squarefree nor overlap-free, witnessed respectively by `[0, 1]`, `[0, 1, 2]`, and
`[1, 0, 1]`. -/
theorem remark_phi3Prime_not_sf_wsf_of :
    ¬ phi3Prime.IsSquarefree ∧ ¬ phi3Prime.IsWeaklySquarefree ∧ ¬ phi3Prime.IsOverlapFree := by
  refine ⟨not_preserves_of_witness phi3Prime List.IsSquarefreeWord List.isSquarefreeFast
      List.isSquarefreeFast_eq_true_iff [0, 1] (by decide) ?_,
    not_preserves_of_witness phi3Prime List.IsWeaklySquarefreeWord List.isWeaklySquarefreeFast
      List.isWeaklySquarefreeFast_eq_true_iff [0, 1, 2] (by decide) ?_,
    not_preserves_of_witness phi3Prime List.IsOverlapFreeWord List.isOverlapFreeFast
      List.isOverlapFreeFast_eq_true_iff [1, 0, 1] (by decide) ?_⟩
  · simp only [phi3Prime.expandWord_cons, phi3Prime.expandWord_nil, wordBlock_phi3Prime]; decide
  · simp only [phi3Prime.expandWord_cons, phi3Prime.expandWord_nil, wordBlock_phi3Prime]; decide
  · simp only [phi3Prime.expandWord_cons, phi3Prime.expandWord_nil, wordBlock_phi3Prime]; decide

end Phi3PrimeMorphisms

end Papers.arxiv_1505_00019
