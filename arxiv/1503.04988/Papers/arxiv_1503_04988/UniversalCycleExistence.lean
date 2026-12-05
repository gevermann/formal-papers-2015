module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew Sackman, "Perfect Consistent
   Hashing", arXiv:1503.04988, https://arxiv.org/abs/1503.04988. Original paper copyright (c)
   2015 the author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1503_04988.UniversalCycle

import Mathlib.Data.List.Rotate

/-!
# Section 3 (Existence): Universal Cycles of Shorthand Permutations for All `n ≥ 2`

This module proves the general existence of universal cycles of shorthand permutations
(`main.tex:539-541`, Jackson 1993; Holroyd–Ruskey–Williams 2010) unconditionally under standard
Lean axioms via a self-contained directed Eulerian circuit (Hierholzer) construction on the
`(n - 2)`-permutation overlap digraph.

## Main results

* `Papers.arxiv_1503_04988.exists_universalCycle`: for every `n ≥ 2`, there exists a universal
  cycle `u : Fin (n !) → Fin n` of all shorthand permutations of `Fin n`.
-/

public section

namespace Papers.arxiv_1503_04988

open scoped Nat

/-! ### Directed Eulerian circuits on finite balanced weakly-connected edge lists -/

private def outDeg {V : Type*} [DecidableEq V] (H : List (V × V)) (v : V) : ℕ :=
  (H.filter fun e ↦ decide (e.1 = v)).length

private def inDeg {V : Type*} [DecidableEq V] (H : List (V × V)) (v : V) : ℕ :=
  (H.filter fun e ↦ decide (e.2 = v)).length

private theorem outDeg_perm {V : Type*} [DecidableEq V] {H₁ H₂ : List (V × V)}
    (hp : H₁.Perm H₂) (v : V) : outDeg H₁ v = outDeg H₂ v :=
  (hp.filter _).length_eq

private theorem inDeg_perm {V : Type*} [DecidableEq V] {H₁ H₂ : List (V × V)}
    (hp : H₁.Perm H₂) (v : V) : inDeg H₁ v = inDeg H₂ v :=
  (hp.filter _).length_eq

private theorem outDeg_append {V : Type*} [DecidableEq V] (A B : List (V × V)) (v : V) :
    outDeg (A ++ B) v = outDeg A v + outDeg B v := by
  simp only [outDeg, List.filter_append, List.length_append]

private theorem inDeg_append {V : Type*} [DecidableEq V] (A B : List (V × V)) (v : V) :
    inDeg (A ++ B) v = inDeg A v + inDeg B v := by
  simp only [inDeg, List.filter_append, List.length_append]

private theorem outDeg_cons {V : Type*} [DecidableEq V] (e : V × V) (R : List (V × V)) (v : V) :
    outDeg (e :: R) v = (if e.1 = v then 1 else 0) + outDeg R v := by
  simp only [outDeg, List.filter_cons]
  by_cases h : e.1 = v
  · simp only [h, decide_true, ↓reduceIte, List.length_cons, Nat.add_comm]
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]

private theorem inDeg_cons {V : Type*} [DecidableEq V] (e : V × V) (R : List (V × V)) (v : V) :
    inDeg (e :: R) v = (if e.2 = v then 1 else 0) + inDeg R v := by
  simp only [inDeg, List.filter_cons]
  by_cases h : e.2 = v
  · simp only [h, decide_true, ↓reduceIte, List.length_cons, Nat.add_comm]
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]

private theorem exists_out_edge_of_pos {V : Type*} [DecidableEq V] {R : List (V × V)} {v : V}
    (hpos : 0 < outDeg R v) : ∃ e ∈ R, e.1 = v := by
  have hne : (R.filter fun e ↦ decide (e.1 = v)) ≠ [] := List.ne_nil_of_length_pos hpos
  obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil _ hne
  have hm := List.mem_filter.mp he
  exact ⟨e, hm.1, of_decide_eq_true hm.2⟩

/-- A nonempty cyclic list of directed edges where each edge ends at the start of the next. -/
private def IsDirCycle {V : Type*} (t : List (V × V)) : Prop :=
  ∃ hne : t ≠ [], ∀ i : Fin t.length,
    t[i.val].2 = (t[(i.val + 1) % t.length]'(Nat.mod_lt _ (List.length_pos_of_ne_nil hne))).1

private theorem isDirCycle_deg_eq {V : Type*} [DecidableEq V] {t : List (V × V)}
    (ht : IsDirCycle t) (v : V) : outDeg t v = inDeg t v := by
  rcases ht with ⟨hne, hstep⟩
  have hmap_snd : t.map Prod.snd = (t.rotate 1).map Prod.fst := by
    refine List.ext_getElem (by simp only [List.length_map, List.length_rotate]) fun i hi1 _ ↦ ?_
    simp only [List.getElem_map, List.getElem_rotate]
    exact hstep ⟨i, by simpa only [List.length_map] using hi1⟩
  have hperm : (t.map Prod.snd).Perm (t.map Prod.fst) := by
    rw [hmap_snd]
    exact (List.rotate_perm t 1).map Prod.fst
  have hcount : (t.map Prod.fst).count v = (t.map Prod.snd).count v := hperm.symm.count_eq v
  have hout : outDeg t v = (t.map Prod.fst).count v := by
    simp only [outDeg, List.count_eq_length_filter, List.filter_map, Function.comp_def,
      List.length_map]
    congr 1
  have hin : inDeg t v = (t.map Prod.snd).count v := by
    simp only [inDeg, List.count_eq_length_filter, List.filter_map, Function.comp_def,
      List.length_map]
    congr 1
  rw [hout, hin, hcount]

private theorem isDirCycle_rotate {V : Type*} {t : List (V × V)} (ht : IsDirCycle t) (k : ℕ) :
    IsDirCycle (t.rotate k) := by
  rcases ht with ⟨hne, hstep⟩
  have hne' : t.rotate k ≠ [] := by
    intro h
    exact hne (by simpa only [List.rotate_eq_nil_iff] using h)
  refine ⟨hne', fun i ↦ ?_⟩
  rcases i with ⟨idx, hidx_lt⟩
  have hlen : 0 < t.length := List.length_pos_of_ne_nil hne
  have hlen_rot : (t.rotate k).length = t.length := List.length_rotate t k
  simp only [List.getElem_rotate]
  have hi_lt : (idx + k) % t.length < t.length := Nat.mod_lt _ hlen
  have hs := hstep ⟨(idx + k) % t.length, hi_lt⟩
  have hidx_eq : ((idx + 1) % (t.rotate k).length + k) % t.length =
      ((idx + k) % t.length + 1) % t.length := by
    rw [hlen_rot, Nat.mod_add_mod, Nat.mod_add_mod]
    congr 1
    omega
  simpa only [hidx_eq] using hs

private theorem isDirCycle_rotate_start {V : Type*} {t : List (V × V)} (ht : IsDirCycle t)
    {e : V × V} (he : e ∈ t) :
    ∃ t' : List (V × V), IsDirCycle t' ∧ t'.Perm t ∧
      ∀ hne : t' ≠ [], (t'.head hne).1 = e.1 := by
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem he
  refine ⟨t.rotate k, isDirCycle_rotate ht k, List.rotate_perm t k, fun _ ↦ ?_⟩
  rw [List.head_eq_getElem_zero]
  simp only [List.getElem_rotate, Nat.zero_add, Nat.mod_eq_of_lt hk]

private theorem isDirCycle_append_same_start {V : Type*} {t₁ t₂ : List (V × V)}
    (h₁ : IsDirCycle t₁) (h₂ : IsDirCycle t₂)
    (hsame : (t₁.head h₁.1).1 = (t₂.head h₂.1).1) :
    IsDirCycle (t₁ ++ t₂) := by
  rcases h₁ with ⟨hne1, hs1⟩
  rcases h₂ with ⟨hne2, hs2⟩
  have hne : t₁ ++ t₂ ≠ [] := List.append_ne_nil_of_left_ne_nil hne1 t₂
  have hl1 : 0 < t₁.length := List.length_pos_of_ne_nil hne1
  have hl2 : 0 < t₂.length := List.length_pos_of_ne_nil hne2
  have hhead1 : (t₁.head hne1).1 = t₁[0].1 := by rw [List.head_eq_getElem_zero]
  have hhead2 : (t₂.head hne2).1 = t₂[0].1 := by rw [List.head_eq_getElem_zero]
  have h0eq : t₁[0].1 = t₂[0].1 := hhead1.symm.trans (hsame.trans hhead2)
  refine ⟨hne, fun i ↦ ?_⟩
  rcases i with ⟨idx, hidx⟩
  have hlen_app : (t₁ ++ t₂).length = t₁.length + t₂.length := List.length_append
  by_cases h1 : idx + 1 < t₁.length
  · have hlt1 : idx < t₁.length := by omega
    have hmod : (idx + 1) % (t₁ ++ t₂).length = idx + 1 := Nat.mod_eq_of_lt (by omega)
    rw [List.getElem_append_left hlt1]
    simp only [hmod, List.getElem_append_left h1]
    have hs := hs1 ⟨idx, hlt1⟩
    simpa only [Nat.mod_eq_of_lt h1] using hs
  · by_cases h2 : idx + 1 = t₁.length
    · have hlt1 : idx < t₁.length := by omega
      have hmod : (idx + 1) % (t₁ ++ t₂).length = t₁.length := by
        rw [h2]
        exact Nat.mod_eq_of_lt (by omega)
      rw [List.getElem_append_left hlt1]
      simp only [hmod, List.getElem_append_right (le_refl t₁.length), Nat.sub_self]
      have hs := hs1 ⟨idx, hlt1⟩
      have h0 : (idx + 1) % t₁.length = 0 := by rw [h2, Nat.mod_self]
      have hs' : t₁[idx].2 = t₁[0].1 := by simpa only [h0] using hs
      exact hs'.trans h0eq
    · have hge : t₁.length ≤ idx := by omega
      by_cases h3 : idx + 1 < t₁.length + t₂.length
      · have hmod : (idx + 1) % (t₁ ++ t₂).length = idx + 1 := Nat.mod_eq_of_lt (by omega)
        rw [List.getElem_append_right hge]
        simp only [hmod, List.getElem_append_right (by omega : t₁.length ≤ idx + 1)]
        have hs := hs2 ⟨idx - t₁.length, by omega⟩
        have hidx' : (idx - t₁.length + 1) % t₂.length = idx + 1 - t₁.length := by
          rw [Nat.mod_eq_of_lt (by omega)]
          omega
        simpa only [hidx'] using hs
      · have hlast : idx + 1 = (t₁ ++ t₂).length := by omega
        have hmod : (idx + 1) % (t₁ ++ t₂).length = 0 := by rw [hlast, Nat.mod_self]
        rw [List.getElem_append_right hge]
        simp only [hmod, List.getElem_append_left hl1]
        have hs := hs2 ⟨idx - t₁.length, by omega⟩
        have hidx' : (idx - t₁.length + 1) % t₂.length = 0 := by
          have heq : idx - t₁.length + 1 = t₂.length := by omega
          rw [heq, Nat.mod_self]
        have hs' : t₂[idx - t₁.length].2 = t₂[0].1 := by simpa only [hidx'] using hs
        exact hs'.trans h0eq.symm

private theorem exists_walk_back {V : Type*} [DecidableEq V] (fuel : ℕ) :
    ∀ (start cur : V) (R : List (V × V)), R.length ≤ fuel →
      (cur ≠ start →
        outDeg R cur = inDeg R cur + 1 ∧
        inDeg R start = outDeg R start + 1 ∧
        ∀ v, v ≠ cur → v ≠ start → outDeg R v = inDeg R v) →
      ∃ (p R' : List (V × V)),
        R.Perm (p ++ R') ∧
        (p = [] → cur = start) ∧
        (∀ hp : p ≠ [], (p.head hp).1 = cur ∧ (p.getLast hp).2 = start ∧
          ∀ i : Fin p.length, ∀ hi : i.val + 1 < p.length, p[i.val].2 = p[i.val + 1].1) := by
  induction fuel with
  | zero =>
    intro start cur R hlen hbal
    have hR : R = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hlen)
    subst hR
    by_cases hcs : cur = start
    · exact ⟨[], [], List.Perm.refl [], fun _ ↦ hcs, fun hp ↦ absurd rfl hp⟩
    · have h1 := (hbal hcs).1
      simp only [outDeg, inDeg, List.filter_nil, List.length_nil] at h1
      omega
  | succ fuel ih =>
    intro start cur R hlen hbal
    by_cases hcs : cur = start
    · exact ⟨[], R, List.Perm.refl R, fun _ ↦ hcs, fun hp ↦ absurd rfl hp⟩
    · rcases hbal hcs with ⟨hcur, hstart, hother⟩
      have hpos : 0 < outDeg R cur := by omega
      obtain ⟨e, heR, he1⟩ := exists_out_edge_of_pos hpos
      have hperm_e : R.Perm (e :: R.erase e) := List.perm_cons_erase heR
      have hlen_rem : (R.erase e).length ≤ fuel := by
        have hlen_eq : R.length = (R.erase e).length + 1 := by
          simpa only [List.length_cons] using hperm_e.length_eq
        omega
      have hbal' : e.2 ≠ start →
          outDeg (R.erase e) e.2 = inDeg (R.erase e) e.2 + 1 ∧
          inDeg (R.erase e) start = outDeg (R.erase e) start + 1 ∧
          ∀ v, v ≠ e.2 → v ≠ start → outDeg (R.erase e) v = inDeg (R.erase e) v := by
        intro he2_ne
        have hout_eq (v : V) : outDeg R v = (if e.1 = v then 1 else 0) + outDeg (R.erase e) v := by
          rw [outDeg_perm hperm_e v, outDeg_cons]
        have hin_eq (v : V) : inDeg R v = (if e.2 = v then 1 else 0) + inDeg (R.erase e) v := by
          rw [inDeg_perm hperm_e v, inDeg_cons]
        refine ⟨?_, ?_, ?_⟩
        · have h1 := hout_eq e.2
          have h2 := hin_eq e.2
          rw [he1] at h1
          by_cases he2_cur : e.2 = cur
          · rw [he2_cur] at h1 h2 ⊢
            simp only [↓reduceIte] at h1 h2
            omega
          · have h3 := hother e.2 he2_cur he2_ne
            have hne' : cur ≠ e.2 := Ne.symm he2_cur
            simp only [hne', ↓reduceIte] at h1 h2
            omega
        · have h1 := hout_eq start
          have h2 := hin_eq start
          rw [he1] at h1
          simp only [hcs, he2_ne, ↓reduceIte] at h1 h2
          omega
        · intro v hv1 hv2
          have h1 := hout_eq v
          have h2 := hin_eq v
          rw [he1] at h1
          have hne2 : e.2 ≠ v := Ne.symm hv1
          by_cases hv_cur : v = cur
          · subst hv_cur
            simp only [↓reduceIte, hne2] at h1 h2
            omega
          · have h3 := hother v hv_cur hv2
            have hne1 : cur ≠ v := Ne.symm hv_cur
            simp only [hne1, hne2, ↓reduceIte] at h1 h2
            omega
      obtain ⟨p, R', hperm_p, hnil_p, hchain_p⟩ := ih start e.2 (R.erase e) hlen_rem hbal'
      refine ⟨e :: p, R', ?_, fun h ↦ absurd h (List.cons_ne_nil e p), fun _ ↦ ?_⟩
      · exact hperm_e.trans (List.Perm.cons e hperm_p)
      · refine ⟨by simpa only [List.head_cons] using he1, ?_, ?_⟩
        · by_cases hp : p = []
          · subst hp
            simpa only [List.getLast_singleton] using hnil_p rfl
          · rw [List.getLast_cons hp]
            exact (hchain_p hp).2.1
        · rintro ⟨idx, hidx⟩ hi
          cases idx with
          | zero =>
            have hp_ne : p ≠ [] := by
              intro h; subst h; simp only [List.length_cons, List.length_nil] at hi; omega
            have hp_head := (hchain_p hp_ne).1
            rw [List.head_eq_getElem_zero] at hp_head
            simp only [List.getElem_cons_zero, List.getElem_cons_succ, hp_head]
          | succ k =>
            have hp_ne : p ≠ [] := by
              intro h; subst h; simp only [List.length_cons, List.length_nil] at hi; omega
            have hk : k + 1 < p.length := by
              simp only [List.length_cons] at hi; omega
            have hstep := (hchain_p hp_ne).2.2 ⟨k, by omega⟩ hk
            simpa only [List.getElem_cons_succ] using hstep

private theorem extract_cycle_at {V : Type*} [DecidableEq V] {R : List (V × V)}
    (hbal : ∀ u, outDeg R u = inDeg R u) {e₀ : V × V} (he₀ : e₀ ∈ R) :
    ∃ (c R' : List (V × V)), IsDirCycle c ∧ R.Perm (c ++ R') ∧
      (∀ hne : c ≠ [], (c.head hne).1 = e₀.1) := by
  have hperm0 : R.Perm (e₀ :: R.erase e₀) := List.perm_cons_erase he₀
  have hbal' : e₀.2 ≠ e₀.1 →
      outDeg (R.erase e₀) e₀.2 = inDeg (R.erase e₀) e₀.2 + 1 ∧
      inDeg (R.erase e₀) e₀.1 = outDeg (R.erase e₀) e₀.1 + 1 ∧
      ∀ v, v ≠ e₀.2 → v ≠ e₀.1 → outDeg (R.erase e₀) v = inDeg (R.erase e₀) v := by
    intro hne
    have hout_eq (v : V) : outDeg R v = (if e₀.1 = v then 1 else 0) + outDeg (R.erase e₀) v := by
      rw [outDeg_perm hperm0 v, outDeg_cons]
    have hin_eq (v : V) : inDeg R v = (if e₀.2 = v then 1 else 0) + inDeg (R.erase e₀) v := by
      rw [inDeg_perm hperm0 v, inDeg_cons]
    refine ⟨?_, ?_, ?_⟩
    · have h1 := hout_eq e₀.2; have h2 := hin_eq e₀.2; have h3 := hbal e₀.2
      have hne' : e₀.1 ≠ e₀.2 := Ne.symm hne
      simp only [hne', ↓reduceIte] at h1 h2; omega
    · have h1 := hout_eq e₀.1; have h2 := hin_eq e₀.1; have h3 := hbal e₀.1
      simp only [hne, ↓reduceIte] at h1 h2; omega
    · intro v hv1 hv2
      have h1 := hout_eq v; have h2 := hin_eq v; have h3 := hbal v
      have hne1 : e₀.1 ≠ v := Ne.symm hv2
      have hne2 : e₀.2 ≠ v := Ne.symm hv1
      simp only [hne1, hne2, ↓reduceIte] at h1 h2; omega
  obtain ⟨p, R', hperm_p, hnil_p, hchain_p⟩ :=
    exists_walk_back (R.erase e₀).length e₀.1 e₀.2 (R.erase e₀) (le_refl _) hbal'
  refine ⟨e₀ :: p, R', ?_, hperm0.trans (List.Perm.cons e₀ hperm_p), fun _ ↦ rfl⟩
  refine ⟨List.cons_ne_nil e₀ p, fun i ↦ ?_⟩
  rcases i with ⟨idx, hidx⟩
  by_cases hi : idx + 1 < (e₀ :: p).length
  · have hmod : (idx + 1) % (e₀ :: p).length = idx + 1 := Nat.mod_eq_of_lt hi
    simp only [hmod]
    cases idx with
    | zero =>
      have hp_ne : p ≠ [] := by
        intro h; subst h; simp only [List.length_cons, List.length_nil] at hi; omega
      have hp_head := (hchain_p hp_ne).1
      rw [List.head_eq_getElem_zero] at hp_head
      simp only [List.getElem_cons_zero, List.getElem_cons_succ, hp_head]
    | succ k =>
      have hp_ne : p ≠ [] := by
        intro h; subst h; simp only [List.length_cons, List.length_nil] at hi; omega
      have hk : k + 1 < p.length := by simp only [List.length_cons] at hi; omega
      have hstep := (hchain_p hp_ne).2.2 ⟨k, by omega⟩ hk
      simpa only [List.getElem_cons_succ] using hstep
  · have hlast : idx + 1 = (e₀ :: p).length := by omega
    have hmod : (idx + 1) % (e₀ :: p).length = 0 := by rw [hlast, Nat.mod_self]
    simp only [hmod, List.getElem_cons_zero]
    by_cases hp : p = []
    · subst hp
      have hi0 : idx = 0 := by simp only [List.length_cons, List.length_nil] at hlast; omega
      subst hi0
      simp only [List.getElem_cons_zero]
      exact hnil_p rfl
    · have hgl := (hchain_p hp).2.1
      rw [List.getLast_eq_getElem] at hgl
      cases idx with
      | zero =>
        have hpl := List.length_pos_of_ne_nil hp
        simp only [List.length_cons] at hlast
        omega
      | succ k =>
        have hk : k = p.length - 1 := by simp only [List.length_cons] at hlast; omega
        simpa only [List.getElem_cons_succ, hk] using hgl

private theorem exists_directed_eulerian_cycle {V : Type*} [DecidableEq V]
    {H : List (V × V)} (hH : H ≠ [])
    (hbal : ∀ v, outDeg H v = inDeg H v)
    (hconn : ∀ e₁ ∈ H, ∀ e₂ ∈ H,
      Relation.EqvGen (fun a b ↦ (a, b) ∈ H) e₁.1 e₂.1) :
    ∃ t : List (V × V), IsDirCycle t ∧ t.Perm H := by
  have hloop : ∀ (fuel : ℕ) (t R : List (V × V)), R.length ≤ fuel →
      IsDirCycle t → H.Perm (t ++ R) →
      ∃ t' : List (V × V), IsDirCycle t' ∧ t'.Perm H := by
    intro fuel
    induction fuel with
    | zero =>
      intro t R hlen ht hp
      have hR : R = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hlen)
      subst hR
      rw [List.append_nil] at hp
      exact ⟨t, ht, hp.symm⟩
    | succ fuel ih =>
      intro t R hlen ht hp
      by_cases hR : R = []
      · subst hR
        rw [List.append_nil] at hp
        exact ⟨t, ht, hp.symm⟩
      · have hbalR : ∀ v, outDeg R v = inDeg R v := by
          intro v
          have h1 := outDeg_perm hp v
          have h2 := inDeg_perm hp v
          rw [outDeg_append] at h1
          rw [inDeg_append] at h2
          have h3 := isDirCycle_deg_eq ht v
          have h4 := hbal v
          omega
        have hshared : ∃ eR ∈ R, ∃ eT ∈ t, eR.1 = eT.1 := by
          by_contra hno
          push Not at hno
          let inT (v : V) : Prop := ∃ eT ∈ t, eT.1 = v
          have hclosed : ∀ a b : V, (a, b) ∈ H → (inT a ↔ inT b) := by
            intro a b hab
            have hmem : (a, b) ∈ t ++ R := hp.subset hab
            rcases List.mem_append.mp hmem with hmt | hmR
            · constructor
              · intro _
                have hin_pos : 0 < inDeg t b := by
                  have : (a, b) ∈ t.filter fun e ↦ decide (e.2 = b) :=
                    List.mem_filter.mpr ⟨hmt, decide_eq_true rfl⟩
                  exact List.length_pos_of_mem this
                have hout_pos : 0 < outDeg t b := by rw [isDirCycle_deg_eq ht b]; exact hin_pos
                exact exists_out_edge_of_pos hout_pos
              · intro _
                exact ⟨(a, b), hmt, rfl⟩
            · have hna : ¬ inT a := by
                rintro ⟨eT, heT, heq⟩
                exact hno (a, b) hmR eT heT heq.symm
              have hnb : ¬ inT b := by
                rintro ⟨eT, heT, heq⟩
                have hin_pos : 0 < inDeg R b := by
                  have : (a, b) ∈ R.filter fun e ↦ decide (e.2 = b) :=
                    List.mem_filter.mpr ⟨hmR, decide_eq_true rfl⟩
                  exact List.length_pos_of_mem this
                have hout_pos : 0 < outDeg R b := by rw [hbalR b]; exact hin_pos
                obtain ⟨eR', heR', heR1⟩ := exists_out_edge_of_pos hout_pos
                exact hno eR' heR' eT heT (heR1.trans heq.symm)
              exact ⟨fun ha ↦ absurd ha hna, fun hb ↦ absurd hb hnb⟩
          have heqv_closed : ∀ {u v : V},
              Relation.EqvGen (fun a b ↦ (a, b) ∈ H) u v → (inT u ↔ inT v) := by
            intro u v huv
            induction huv with
            | rel a b hab => exact hclosed a b hab
            | refl _ => exact Iff.rfl
            | symm _ _ _ ih_s => exact ih_s.symm
            | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
          obtain ⟨eR, heR⟩ := List.exists_mem_of_ne_nil R hR
          obtain ⟨eT, heT⟩ := List.exists_mem_of_ne_nil t ht.1
          have heR_H : eR ∈ H := hp.symm.subset (List.mem_append_right t heR)
          have heT_H : eT ∈ H := hp.symm.subset (List.mem_append_left R heT)
          have hT_in : inT eT.1 := ⟨eT, heT, rfl⟩
          have hR_in : inT eR.1 := (heqv_closed (hconn eT heT_H eR heR_H)).mp hT_in
          rcases hR_in with ⟨eT', heT', heq⟩
          exact hno eR heR eT' heT' heq.symm
        rcases hshared with ⟨eR, heR, eT, heT, hstart_eq⟩
        obtain ⟨c, R', hc, hpR, hchead⟩ := extract_cycle_at hbalR heR
        obtain ⟨t1, ht1, hpt1, ht1head⟩ := isDirCycle_rotate_start ht heT
        have hsplice : IsDirCycle (t1 ++ c) :=
          isDirCycle_append_same_start ht1 hc
            ((ht1head ht1.1).trans (hstart_eq.symm.trans (hchead hc.1).symm))
        have hperm_next : H.Perm ((t1 ++ c) ++ R') := by
          have h1 : (t ++ R).Perm (t1 ++ (c ++ R')) := List.Perm.append hpt1.symm hpR
          rw [← List.append_assoc] at h1
          exact hp.trans h1
        have hlen_next : R'.length ≤ fuel := by
          have hclen : 0 < c.length := List.length_pos_of_ne_nil hc.1
          have hRlen : R.length = c.length + R'.length := by
            simpa only [List.length_append] using hpR.length_eq
          omega
        exact ih (t1 ++ c) R' hlen_next hsplice hperm_next
  obtain ⟨e₀, he₀⟩ := List.exists_mem_of_ne_nil H hH
  obtain ⟨t₀, R₀, ht₀, hp₀, _⟩ := extract_cycle_at hbal he₀
  exact hloop R₀.length t₀ R₀ (le_refl _) ht₀ hp₀

/-! ### Shorthand-permutation overlap digraph and general existence theorem -/

private def shSrc {n : ℕ} (e : ShorthandPerm n) : Fin (n - 2) ↪ Fin n :=
  ⟨fun j ↦ e ⟨j.val, by omega⟩, fun i j hij ↦ by
    have hfin : (⟨i.val, by omega⟩ : Fin (n - 1)) = ⟨j.val, by omega⟩ := e.injective hij
    exact Fin.ext (congrArg (Fin.val (n := n - 1)) hfin)⟩

private def shTgt {n : ℕ} (e : ShorthandPerm n) : Fin (n - 2) ↪ Fin n :=
  ⟨fun j ↦ e ⟨j.val + 1, by omega⟩, fun i j hij ↦ by
    have hfin : (⟨i.val + 1, by omega⟩ : Fin (n - 1)) = ⟨j.val + 1, by omega⟩ := e.injective hij
    have hv : i.val + 1 = j.val + 1 := congrArg (Fin.val (n := n - 1)) hfin
    exact Fin.ext (by omega)⟩

private theorem shEdge_injective {n : ℕ} (hn : 3 ≤ n) :
    Function.Injective (fun e : ShorthandPerm n ↦ (shSrc e, shTgt e)) := by
  intro e₁ e₂ heq
  have h1 : shSrc e₁ = shSrc e₂ := congrArg Prod.fst heq
  have h2 : shTgt e₁ = shTgt e₂ := congrArg Prod.snd heq
  refine DFunLike.ext _ _ fun j ↦ ?_
  by_cases hj : j.val < n - 2
  · exact DFunLike.congr_fun h1 ⟨j.val, hj⟩
  · have hprev : j.val - 1 < n - 2 := by omega
    have hval := DFunLike.congr_fun h2 ⟨j.val - 1, hprev⟩
    have hidx : (⟨j.val - 1 + 1, by omega⟩ : Fin (n - 1)) = j := Fin.ext (by dsimp only; omega)
    change e₁ ⟨j.val - 1 + 1, by omega⟩ = e₂ ⟨j.val - 1 + 1, by omega⟩ at hval
    rwa [hidx] at hval

private def permToV {n : ℕ} (π : Equiv.Perm (Fin n)) : Fin (n - 2) ↪ Fin n :=
  ⟨fun j ↦ π ⟨j.val, by omega⟩, fun i j hij ↦ by
    have hfin : (⟨i.val, by omega⟩ : Fin n) = ⟨j.val, by omega⟩ := π.injective hij
    exact Fin.ext (congrArg (Fin.val (n := n)) hfin)⟩

private theorem exists_perm_extending_v {n : ℕ} (hn : 3 ≤ n) (v : Fin (n - 2) ↪ Fin n) :
    ∃ π : Equiv.Perm (Fin n), permToV π = v := by
  have hcard : (Finset.univ \ Finset.univ.image v).card = 2 := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
      Finset.card_image_of_injective _ v.injective, Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨x, y, hxy, hset⟩ := Finset.card_eq_two.mp hcard
  have hx_not : ∀ j : Fin (n - 2), v j ≠ x := by
    intro j hj
    have hmem : x ∈ Finset.univ \ Finset.univ.image v := by
      rw [hset]; simp only [Finset.mem_insert, true_or]
    exact (Finset.mem_sdiff.mp hmem).2 (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hj⟩)
  have hy_not : ∀ j : Fin (n - 2), v j ≠ y := by
    intro j hj
    have hmem : y ∈ Finset.univ \ Finset.univ.image v := by
      rw [hset]; simp only [Finset.mem_insert, Finset.mem_singleton, or_true]
    exact (Finset.mem_sdiff.mp hmem).2 (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hj⟩)
  let g : Fin n → Fin n := fun i ↦
    if h : i.val < n - 2 then v ⟨i.val, h⟩
    else if i.val = n - 2 then x else y
  have hg : Function.Injective g := by
    intro i j hij
    dsimp only [g] at hij
    by_cases hi : i.val < n - 2 <;> by_cases hj : j.val < n - 2
    · simp only [hi, hj, ↓reduceDIte] at hij
      have hfin : (⟨i.val, hi⟩ : Fin (n - 2)) = ⟨j.val, hj⟩ := v.injective hij
      exact Fin.ext (congrArg (Fin.val (n := n - 2)) hfin)
    · simp only [hi, hj, ↓reduceDIte] at hij
      split_ifs at hij
      · exact absurd hij (hx_not ⟨i.val, hi⟩)
      · exact absurd hij (hy_not ⟨i.val, hi⟩)
    · simp only [hi, hj, ↓reduceDIte] at hij
      split_ifs at hij
      · exact absurd hij.symm (hx_not ⟨j.val, hj⟩)
      · exact absurd hij.symm (hy_not ⟨j.val, hj⟩)
    · simp only [hi, hj, ↓reduceDIte] at hij
      by_cases hi2 : i.val = n - 2 <;> by_cases hj2 : j.val = n - 2
      · exact Fin.ext (by omega)
      · simp only [hi2, hj2, ↓reduceIte] at hij
        exact absurd hij hxy
      · simp only [hi2, hj2, ↓reduceIte] at hij
        exact absurd hij.symm hxy
      · exact Fin.ext (by omega)
  refine ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg), DFunLike.ext _ _ fun j ↦ ?_⟩
  change (if h : j.val < n - 2 then v ⟨j.val, h⟩ else _) = v j
  simp only [j.isLt, ↓reduceDIte]

private def cyclicShiftPerm (n : ℕ) (hn : 1 ≤ n) : Equiv.Perm (Fin n) where
  toFun i := ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩
  invFun i := ⟨(i.val + n - 1) % n, Nat.mod_lt _ (by omega)⟩
  left_inv i := by
    apply Fin.ext
    dsimp only
    by_cases h : i.val + 1 < n
    · rw [Nat.mod_eq_of_lt h]
      have hs : i.val + 1 + n - 1 = i.val + n := by omega
      rw [hs, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
    · have hi : i.val + 1 = n := by have := i.isLt; omega
      rw [hi, Nat.mod_self]
      have hs : 0 + n - 1 = n - 1 := by omega
      rw [hs, Nat.mod_eq_of_lt (by omega)]
      omega
  right_inv i := by
    apply Fin.ext
    dsimp only
    by_cases h0 : i.val = 0
    · rw [h0]
      have hs : 0 + n - 1 = n - 1 := by omega
      have hlt : n - 1 < n := by omega
      have hs2 : n - 1 + 1 = n := by omega
      rw [hs, Nat.mod_eq_of_lt hlt, hs2, Nat.mod_self]
    · have hs : i.val + n - 1 = (i.val - 1) + n := by omega
      have hlt : i.val - 1 < n := by omega
      have hs2 : i.val - 1 + 1 = i.val := by omega
      rw [hs, Nat.add_mod_right, Nat.mod_eq_of_lt hlt, hs2, Nat.mod_eq_of_lt i.isLt]

private theorem perm_conj_swap {α : Type*} [DecidableEq α]
    (g : Equiv.Perm α) (x y : α) :
    g * Equiv.swap x y * g⁻¹ = Equiv.swap (g x) (g y) := by
  have hinv_l : ∀ a : α, g⁻¹ (g a) = a := fun a ↦ by
    rw [← Equiv.Perm.mul_apply, inv_mul_cancel]; rfl
  have hinv_r : ∀ a : α, g (g⁻¹ a) = a := fun a ↦ by
    rw [← Equiv.Perm.mul_apply, mul_inv_cancel]; rfl
  refine Equiv.ext fun z ↦ ?_
  simp only [Equiv.Perm.coe_mul, Function.comp_apply]
  by_cases hzx : z = g x
  · subst hzx
    rw [hinv_l, Equiv.swap_apply_left, Equiv.swap_apply_left]
  · by_cases hzy : z = g y
    · subst hzy
      rw [hinv_l, Equiv.swap_apply_right, Equiv.swap_apply_right]
    · have hx' : g⁻¹ z ≠ x := fun h ↦ hzx (by rw [← h, hinv_r])
      have hy' : g⁻¹ z ≠ y := fun h ↦ hzy (by rw [← h, hinv_r])
      rw [Equiv.swap_apply_of_ne_of_ne hx' hy', hinv_r,
        Equiv.swap_apply_of_ne_of_ne hzx hzy]

/-- **Existence of Universal Cycles of Shorthand Permutations** (`main.tex:539-541`,
Jackson 1993 / Holroyd–Ruskey–Williams 2010): for every `n ≥ 2`, there exists a universal cycle
`u : Fin (n !) → Fin n` of all shorthand permutations of `Fin n`. -/
theorem exists_universalCycle (n : ℕ) (hn : 2 ≤ n) :
    ∃ u : Fin (n !) → Fin n, IsUniversalCycle n u := by
  by_cases h2 : n = 2
  · subst h2
    refine ⟨fun i ↦ i, isUniversalCycle_iff.mpr ⟨?_, ?_⟩⟩
    · intro i a b _
      exact Fin.ext (by omega)
    · intro i j hij
      have h0 : (⟨(i.val + 0) % 2 !, Nat.mod_lt _ (Nat.factorial_pos 2)⟩ : Fin 2) =
          ⟨(j.val + 0) % 2 !, Nat.mod_lt _ (Nat.factorial_pos 2)⟩ :=
        (cyclicWindow_apply 2 (fun k ↦ k) i ⟨0, by decide⟩).symm.trans
          ((congrFun hij ⟨0, by decide⟩).trans
            (cyclicWindow_apply 2 (fun k ↦ k) j ⟨0, by decide⟩))
      have hi : i.val % 2 = i.val := Nat.mod_eq_of_lt i.isLt
      have hj : j.val % 2 = j.val := Nat.mod_eq_of_lt j.isLt
      exact Fin.ext (by
        have hv := congrArg Fin.val h0
        simpa only [Nat.add_zero, Nat.factorial_two, hi, hj] using hv)
  · have hn3 : 3 ≤ n := by omega
    have hn1 : 1 ≤ n := by omega
    let V := Fin (n - 2) ↪ Fin n
    let allE : List (ShorthandPerm n) := (Finset.univ : Finset (ShorthandPerm n)).toList
    let H : List (V × V) := allE.map fun e ↦ (shSrc e, shTgt e)
    have hH_nodup : H.Nodup :=
      (Finset.nodup_toList _).map (shEdge_injective hn3)
    have hH_len : H.length = n ! := by
      simp only [H, allE, List.length_map, Finset.length_toList, Finset.card_univ,
        card_shorthandPerm n hn1]
    have hH_ne : H ≠ [] := by
      intro h
      have h0 : H.length = 0 := by rw [h]; rfl
      rw [hH_len] at h0
      exact (Nat.factorial_pos n).ne' h0
    have hmem_H (a b : V) : (a, b) ∈ H ↔ ∃ e : ShorthandPerm n, shSrc e = a ∧ shTgt e = b := by
      simp only [H, allE, List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and, Prod.mk.injEq]
    have hout2 : ∀ v : V, outDeg H v = 2 := by
      intro v
      have hf : (H.filter fun p ↦ decide (p.1 = v)).length =
          (Finset.univ.filter fun e : ShorthandPerm n ↦ shSrc e = v).card := by
        have hperm : (H.filter fun p ↦ decide (p.1 = v)).Perm
            ((allE.filter fun e ↦ decide (shSrc e = v)).map fun e ↦ (shSrc e, shTgt e)) := by
          simp only [H, List.filter_map, Function.comp_def]
          exact List.Perm.refl _
        rw [hperm.length_eq, List.length_map]
        have hnd : (allE.filter fun e ↦ decide (shSrc e = v)).Nodup :=
          (Finset.nodup_toList _).filter _
        have hfeq : (allE.filter fun e ↦ decide (shSrc e = v)).toFinset =
            Finset.univ.filter fun e : ShorthandPerm n ↦ shSrc e = v := by
          ext e
          simp only [List.mem_toFinset, List.mem_filter, allE, Finset.mem_toList,
            Finset.mem_univ, true_and, decide_eq_true_eq, Finset.mem_filter]
        rw [← List.toFinset_card_of_nodup hnd, hfeq]
      rw [outDeg, hf]
      have hcard_miss : (Finset.univ \ Finset.univ.image v).card = 2 := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
          Finset.card_image_of_injective _ v.injective, Finset.card_univ, Fintype.card_fin]
        omega
      have hbij : (Finset.univ.filter fun e : ShorthandPerm n ↦ shSrc e = v).card =
          (Finset.univ \ Finset.univ.image v).card := by
        refine Finset.card_bij (fun (e : ShorthandPerm n) _ ↦ e ⟨n - 2, by omega⟩) ?_ ?_ ?_
        · intro e he
          have hsrc : shSrc e = v := (Finset.mem_filter.mp he).2
          refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
          intro him
          rcases Finset.mem_image.mp him with ⟨j, _, hj⟩
          have h1 : e ⟨j.val, by omega⟩ = e ⟨n - 2, by omega⟩ := by
            rw [← hj, ← hsrc]; rfl
          have h2 : j.val = n - 2 := congrArg Fin.val (e.injective h1)
          omega
        · intro e₁ he₁ e₂ he₂ hlast
          have hs1 : shSrc e₁ = v := (Finset.mem_filter.mp he₁).2
          have hs2 : shSrc e₂ = v := (Finset.mem_filter.mp he₂).2
          refine DFunLike.ext _ _ fun j ↦ ?_
          by_cases hj : j.val < n - 2
          · exact DFunLike.congr_fun (hs1.trans hs2.symm) ⟨j.val, hj⟩
          · have hj_eq : j = ⟨n - 2, by omega⟩ := Fin.ext (by dsimp only; omega)
            rw [hj_eq]
            exact hlast
        · intro x hx
          have hx_not : ∀ j : Fin (n - 2), v j ≠ x := by
            intro j hj
            exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hj⟩)
          let e : ShorthandPerm n :=
            ⟨fun j ↦ if h : j.val < n - 2 then v ⟨j.val, h⟩ else x, fun i j hij ↦ by
              by_cases hi : i.val < n - 2 <;> by_cases hj : j.val < n - 2
              · simp only [hi, hj, ↓reduceDIte] at hij
                have hfin : (⟨i.val, hi⟩ : Fin (n - 2)) = ⟨j.val, hj⟩ := v.injective hij
                exact Fin.ext (congrArg (Fin.val (n := n - 2)) hfin)
              · simp only [hi, hj, ↓reduceDIte] at hij
                exact absurd hij (hx_not ⟨i.val, hi⟩)
              · simp only [hi, hj, ↓reduceDIte] at hij
                exact absurd hij.symm (hx_not ⟨j.val, hj⟩)
              · exact Fin.ext (by omega)⟩
          refine ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ e, DFunLike.ext _ _ fun j ↦ ?_⟩, ?_⟩
          · change (if h : j.val < n - 2 then v ⟨j.val, h⟩ else x) = v j
            simp only [j.isLt, ↓reduceDIte]
          · change (if h : n - 2 < n - 2 then _ else x) = x
            simp only [lt_irrefl, ↓reduceDIte]
      exact hbij.trans hcard_miss
    have hin2 : ∀ v : V, inDeg H v = 2 := by
      intro v
      have hf : (H.filter fun p ↦ decide (p.2 = v)).length =
          (Finset.univ.filter fun e : ShorthandPerm n ↦ shTgt e = v).card := by
        have hperm : (H.filter fun p ↦ decide (p.2 = v)).Perm
            ((allE.filter fun e ↦ decide (shTgt e = v)).map fun e ↦ (shSrc e, shTgt e)) := by
          simp only [H, List.filter_map, Function.comp_def]
          exact List.Perm.refl _
        rw [hperm.length_eq, List.length_map]
        have hnd : (allE.filter fun e ↦ decide (shTgt e = v)).Nodup :=
          (Finset.nodup_toList _).filter _
        have hfeq : (allE.filter fun e ↦ decide (shTgt e = v)).toFinset =
            Finset.univ.filter fun e : ShorthandPerm n ↦ shTgt e = v := by
          ext e
          simp only [List.mem_toFinset, List.mem_filter, allE, Finset.mem_toList,
            Finset.mem_univ, true_and, decide_eq_true_eq, Finset.mem_filter]
        rw [← List.toFinset_card_of_nodup hnd, hfeq]
      rw [inDeg, hf]
      have hcard_miss : (Finset.univ \ Finset.univ.image v).card = 2 := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
          Finset.card_image_of_injective _ v.injective, Finset.card_univ, Fintype.card_fin]
        omega
      have hbij : (Finset.univ.filter fun e : ShorthandPerm n ↦ shTgt e = v).card =
          (Finset.univ \ Finset.univ.image v).card := by
        refine Finset.card_bij (fun (e : ShorthandPerm n) _ ↦ e ⟨0, by omega⟩) ?_ ?_ ?_
        · intro e he
          have htgt : shTgt e = v := (Finset.mem_filter.mp he).2
          refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
          intro him
          rcases Finset.mem_image.mp him with ⟨j, _, hj⟩
          have h1 : e ⟨j.val + 1, by omega⟩ = e ⟨0, by omega⟩ := by
            rw [← hj, ← htgt]; rfl
          have h2 : j.val + 1 = 0 := congrArg Fin.val (e.injective h1)
          omega
        · intro e₁ he₁ e₂ he₂ hfirst
          have ht1 : shTgt e₁ = v := (Finset.mem_filter.mp he₁).2
          have ht2 : shTgt e₂ = v := (Finset.mem_filter.mp he₂).2
          refine DFunLike.ext _ _ fun j ↦ ?_
          by_cases hj : j.val = 0
          · have hj0 : j = ⟨0, by omega⟩ := Fin.ext hj
            rw [hj0]
            exact hfirst
          · have h1 := DFunLike.congr_fun (ht1.trans ht2.symm) ⟨j.val - 1, by omega⟩
            have hidx : (⟨j.val - 1 + 1, by omega⟩ : Fin (n - 1)) = j :=
              Fin.ext (by dsimp only; omega)
            change e₁ ⟨j.val - 1 + 1, by omega⟩ = e₂ ⟨j.val - 1 + 1, by omega⟩ at h1
            rwa [hidx] at h1
        · intro x hx
          have hx_not : ∀ j : Fin (n - 2), v j ≠ x := by
            intro j hj
            exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hj⟩)
          let e : ShorthandPerm n :=
            ⟨fun j ↦ if h : j.val = 0 then x else v ⟨j.val - 1, by omega⟩, fun i j hij ↦ by
              by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0
              · exact Fin.ext (by omega)
              · simp only [hi, hj, ↓reduceDIte] at hij
                exact absurd hij.symm (hx_not ⟨j.val - 1, by omega⟩)
              · simp only [hi, hj, ↓reduceDIte] at hij
                exact absurd hij (hx_not ⟨i.val - 1, by omega⟩)
              · simp only [hi, hj, ↓reduceDIte] at hij
                have hfin : (⟨i.val - 1, by omega⟩ : Fin (n - 2)) = ⟨j.val - 1, by omega⟩ :=
                  v.injective hij
                have hv : i.val - 1 = j.val - 1 := congrArg (Fin.val (n := n - 2)) hfin
                exact Fin.ext (by omega)⟩
          refine ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ e, DFunLike.ext _ _ fun j ↦ ?_⟩, ?_⟩
          · change (if h : j.val + 1 = 0 then x else v ⟨j.val + 1 - 1, by omega⟩) = v j
            have hne : j.val + 1 ≠ 0 := Nat.succ_ne_zero _
            simp only [hne, ↓reduceDIte]
            congr 1
          · change (if h : (0 : ℕ) = 0 then x else v ⟨0 - 1, by omega⟩) = x
            simp only [↓reduceDIte]
      exact hbij.trans hcard_miss
    have hbal : ∀ v : V, outDeg H v = inDeg H v := fun v ↦ (hout2 v).trans (hin2 v).symm
    let s : Equiv.Perm (Fin n) := cyclicShiftPerm n hn1
    let t0 : Equiv.Perm (Fin n) := Equiv.swap ⟨n - 2, by omega⟩ ⟨n - 1, by omega⟩
    let R := Relation.EqvGen (fun a b : V ↦ (a, b) ∈ H)
    have hstep_s : ∀ π : Equiv.Perm (Fin n), R (permToV π) (permToV (π * s)) := by
      intro π
      apply Relation.EqvGen.rel
      rw [hmem_H]
      refine ⟨permToShorthand n π, DFunLike.ext _ _ fun j ↦ ?_, DFunLike.ext _ _ fun j ↦ ?_⟩
      · exact permToShorthand_apply n π ⟨j.val, by omega⟩
      · rw [show shTgt (permToShorthand n π) j = permToShorthand n π ⟨j.val + 1, by omega⟩ from rfl,
          permToShorthand_apply]
        change π ⟨j.val + 1, by omega⟩ = π (s ⟨j.val, by omega⟩)
        congr 1
        apply Fin.ext
        change j.val + 1 = (j.val + 1) % n
        exact (Nat.mod_eq_of_lt (by omega)).symm
    have hstep_t0 : ∀ π : Equiv.Perm (Fin n), R (permToV π) (permToV (π * t0)) := by
      intro π
      have hsame_v : permToV (π * t0) = permToV π := by
        refine DFunLike.ext _ _ fun j ↦ ?_
        change π (t0 ⟨j.val, by omega⟩) = π ⟨j.val, by omega⟩
        congr 1
        have h1 : (⟨j.val, by omega⟩ : Fin n) ≠ ⟨n - 2, by omega⟩ := by
          intro heq; have hv : j.val = n - 2 := congrArg Fin.val heq; omega
        have h2 : (⟨j.val, by omega⟩ : Fin n) ≠ ⟨n - 1, by omega⟩ := by
          intro heq; have hv : j.val = n - 1 := congrArg Fin.val heq; omega
        exact Equiv.swap_apply_of_ne_of_ne h1 h2
      rw [hsame_v]
      exact Relation.EqvGen.refl _
    have hmul_closed : ∀ {g₁ g₂ : Equiv.Perm (Fin n)},
        (∀ π, R (permToV π) (permToV (π * g₁))) →
        (∀ π, R (permToV π) (permToV (π * g₂))) →
        ∀ π, R (permToV π) (permToV (π * (g₁ * g₂))) := by
      intro g₁ g₂ hg₁ hg₂ π
      rw [← mul_assoc]
      exact Relation.EqvGen.trans _ _ _ (hg₁ π) (hg₂ (π * g₁))
    have hinv_closed : ∀ {g : Equiv.Perm (Fin n)},
        (∀ π, R (permToV π) (permToV (π * g))) →
        ∀ π, R (permToV π) (permToV (π * g⁻¹)) := by
      intro g hg π
      have h := hg (π * g⁻¹)
      rw [mul_assoc, inv_mul_cancel, mul_one] at h
      exact Relation.EqvGen.symm _ _ h
    have hpow_s : ∀ (k : ℕ) (π : Equiv.Perm (Fin n)), R (permToV π) (permToV (π * s ^ k)) := by
      intro k
      induction k with
      | zero => intro π; rw [pow_zero, mul_one]; exact Relation.EqvGen.refl _
      | succ k ih =>
        intro π
        rw [pow_succ]
        exact hmul_closed ih hstep_s π
    have hconj_t0 : ∀ (k : ℕ) (π : Equiv.Perm (Fin n)),
        R (permToV π) (permToV (π * (s ^ k * t0 * (s ^ k)⁻¹))) := fun k ↦
      hmul_closed (hmul_closed (hpow_s k) hstep_t0) (hinv_closed (hpow_s k))
    have hs_pow_apply : ∀ (k : ℕ) (x : Fin n),
        ((s ^ k) x).val = (x.val + k) % n := by
      intro k
      induction k with
      | zero =>
        intro x
        simp only [pow_zero, Equiv.Perm.coe_one, id_eq, Nat.add_zero, Nat.mod_eq_of_lt x.isLt]
      | succ k ih =>
        intro x
        rw [pow_succ', Equiv.Perm.coe_mul, Function.comp_apply]
        change (((s ^ k) x).val + 1) % n = (x.val + (k + 1)) % n
        rw [ih x, Nat.mod_add_mod, Nat.add_assoc]
    have hadj_swap : ∀ (i : ℕ) (hi : i + 1 < n) (π : Equiv.Perm (Fin n)),
        R (permToV π) (permToV (π * Equiv.swap ⟨i, by omega⟩ ⟨i + 1, hi⟩)) := by
      intro i hi π
      have hconj_eq : s ^ (i + 2) * t0 * (s ^ (i + 2))⁻¹ =
          Equiv.swap ⟨i, by omega⟩ ⟨i + 1, hi⟩ := by
        rw [perm_conj_swap]
        congr 1
        · apply Fin.ext
          rw [hs_pow_apply]
          have h1 : n - 2 + (i + 2) = i + n := by omega
          rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        · apply Fin.ext
          rw [hs_pow_apply]
          have h1 : n - 1 + (i + 2) = (i + 1) + n := by omega
          rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
      rw [← hconj_eq]
      exact hconj_t0 (i + 2) π
    have hswap_lt : ∀ (d : ℕ) (a : ℕ) (ha : a + d < n) (π : Equiv.Perm (Fin n)),
        R (permToV π) (permToV (π * Equiv.swap ⟨a, by omega⟩ ⟨a + d, ha⟩)) := by
      intro d
      induction d with
      | zero =>
        intro a _ π
        simp only [Nat.add_zero, Equiv.swap_self]
        change R (permToV π) (permToV (π * 1))
        rw [mul_one]
        exact Relation.EqvGen.refl _
      | succ d ih =>
        intro a ha π
        by_cases hd : d = 0
        · subst hd
          exact hadj_swap a ha π
        · let x : Fin n := ⟨a, by omega⟩
          let y : Fin n := ⟨a + d, by omega⟩
          let z : Fin n := ⟨a + (d + 1), ha⟩
          have hxy : x ≠ y := by
            intro heq; have hv : a = a + d := congrArg Fin.val heq; omega
          have hxz : x ≠ z := by
            intro heq; have hv : a = a + (d + 1) := congrArg Fin.val heq; omega
          have hdecomp : Equiv.swap x z =
              Equiv.swap y z * Equiv.swap x y * Equiv.swap y z := by
            have h1 := perm_conj_swap (Equiv.swap y z) x y
            rw [Equiv.swap_inv, Equiv.swap_apply_of_ne_of_ne hxy hxz,
              Equiv.swap_apply_left] at h1
            exact h1.symm
          have hsw_yz : ∀ σ, R (permToV σ) (permToV (σ * Equiv.swap y z)) := by
            have hyz : (⟨a + d + 1, by omega⟩ : Fin n) = z := Fin.ext (by dsimp only [z]; omega)
            simpa only [y, hyz] using hadj_swap (a + d) (by omega)
          have hsw_xy : ∀ σ, R (permToV σ) (permToV (σ * Equiv.swap x y)) := ih a (by omega)
          change R (permToV π) (permToV (π * Equiv.swap x z))
          rw [hdecomp]
          exact hmul_closed (hmul_closed hsw_yz hsw_xy) hsw_yz π
    have hall_swap : ∀ (a b : Fin n) (π : Equiv.Perm (Fin n)),
        R (permToV π) (permToV (π * Equiv.swap a b)) := by
      intro a b π
      rcases le_total a.val b.val with hab | hba
      · have h1 := hswap_lt (b.val - a.val) a.val (by omega) π
        have hb : (⟨a.val + (b.val - a.val), by omega⟩ : Fin n) = b :=
          Fin.ext (by dsimp only; omega)
        simpa only [Fin.eta, hb] using h1
      · rw [Equiv.swap_comm]
        have h1 := hswap_lt (a.val - b.val) b.val (by omega) π
        have ha : (⟨b.val + (a.val - b.val), by omega⟩ : Fin n) = a :=
          Fin.ext (by dsimp only; omega)
        simpa only [Fin.eta, ha] using h1
    have hall_perm : ∀ (g : Equiv.Perm (Fin n)) (π : Equiv.Perm (Fin n)),
        R (permToV π) (permToV (π * g)) := by
      intro g
      refine Equiv.Perm.swap_induction_on g ?_ ?_
      · intro π; rw [mul_one]; exact Relation.EqvGen.refl _
      · intro f x y _ ihf π
        exact hmul_closed (hall_swap x y) ihf π
    have hconn : ∀ e₁ ∈ H, ∀ e₂ ∈ H, R e₁.1 e₂.1 := by
      intro e₁ _ e₂ _
      obtain ⟨π₁, hπ₁⟩ := exists_perm_extending_v hn3 e₁.1
      obtain ⟨π₂, hπ₂⟩ := exists_perm_extending_v hn3 e₂.1
      rw [← hπ₁, ← hπ₂]
      have h := hall_perm (π₁⁻¹ * π₂) π₁
      rwa [← mul_assoc, mul_inv_cancel, one_mul] at h
    obtain ⟨t, ht, hperm_t⟩ := exists_directed_eulerian_cycle hH_ne hbal hconn
    have ht_len : t.length = n ! := hperm_t.length_eq.trans hH_len
    have ht_nodup : t.Nodup := (hperm_t.nodup_iff).mpr hH_nodup
    have hi_lt_t : ∀ i : Fin (n !), i.val < t.length := fun i ↦ by rw [ht_len]; exact i.isLt
    have hex_sh : ∀ i : Fin (n !), ∃ e : ShorthandPerm n,
        (shSrc e, shTgt e) = t[i.val]'(hi_lt_t i) := by
      intro i
      have hmem : t[i.val]'(hi_lt_t i) ∈ H := hperm_t.subset (List.getElem_mem _)
      obtain ⟨e, h1, h2⟩ := (hmem_H _ _).mp hmem
      exact ⟨e, Prod.ext h1 h2⟩
    let edgeAt (i : Fin (n !)) : ShorthandPerm n := (hex_sh i).choose
    have hedgeAt (i : Fin (n !)) :
        (shSrc (edgeAt i), shTgt (edgeAt i)) = t[i.val]'(hi_lt_t i) :=
      (hex_sh i).choose_spec
    have hshift : ∀ (i : Fin (n !)) (j : Fin (n - 2)),
        edgeAt ⟨(i.val + 1) % n !, Nat.mod_lt _ (Nat.factorial_pos n)⟩ ⟨j.val, by omega⟩ =
          edgeAt i ⟨j.val + 1, by omega⟩ := by
      intro i j
      have hcyc := ht.2 ⟨i.val, hi_lt_t i⟩
      have h1 : (t[i.val]'(hi_lt_t i)).2 = shTgt (edgeAt i) :=
        (congrArg Prod.snd (hedgeAt i)).symm
      have h2 : (t[(i.val + 1) % t.length]'(Nat.mod_lt _ (List.length_pos_of_ne_nil ht.1))).1 =
          shSrc (edgeAt ⟨(i.val + 1) % n !, Nat.mod_lt _ (Nat.factorial_pos n)⟩) := by
        have he := hedgeAt ⟨(i.val + 1) % n !, Nat.mod_lt _ (Nat.factorial_pos n)⟩
        have hfst := congrArg Prod.fst he
        dsimp only at hfst
        simpa only [ht_len] using hfst.symm
      have hveq : shSrc (edgeAt ⟨(i.val + 1) % n !, Nat.mod_lt _ (Nat.factorial_pos n)⟩) =
          shTgt (edgeAt i) := h2.symm.trans (hcyc.symm.trans h1)
      exact DFunLike.congr_fun hveq j
    let u : Fin (n !) → Fin n := fun i ↦ edgeAt i ⟨0, by omega⟩
    have hwin_eq : ∀ (k : ℕ) (hk : k < n - 1) (i : Fin (n !)),
        cyclicWindow n u i ⟨k, hk⟩ = edgeAt i ⟨k, hk⟩ := by
      intro k
      induction k with
      | zero =>
        intro hk i
        simp only [cyclicWindow_apply, Nat.add_zero, Nat.mod_eq_of_lt i.isLt, Fin.eta, u]
      | succ k ih =>
        intro hk i
        let i' : Fin (n !) := ⟨(i.val + 1) % n !, Nat.mod_lt _ (Nat.factorial_pos n)⟩
        have hstep1 : cyclicWindow n u i ⟨k + 1, hk⟩ = cyclicWindow n u i' ⟨k, by omega⟩ := by
          simp only [cyclicWindow_apply, i']
          congr 1
          apply Fin.ext
          change (i.val + (k + 1)) % (n !) = ((i.val + 1) % (n !) + k) % (n !)
          rw [Nat.mod_add_mod]
          congr 1
          omega
        rw [hstep1, ih (by omega) i']
        exact hshift i ⟨k, by omega⟩
    refine ⟨u, isUniversalCycle_iff.mpr ⟨?_, ?_⟩⟩
    · intro i a b hab
      rw [hwin_eq a.val a.isLt i, hwin_eq b.val b.isLt i] at hab
      exact (edgeAt i).injective hab
    · intro i j hij
      have hedge_eq : edgeAt i = edgeAt j := by
        refine DFunLike.ext _ _ fun k ↦ ?_
        have hk := congrFun hij k
        rwa [hwin_eq k.val k.isLt i, hwin_eq k.val k.isLt j] at hk
      have ht_eq : t[i.val]'(hi_lt_t i) = t[j.val]'(hi_lt_t j) := by
        rw [← hedgeAt i, ← hedgeAt j, hedge_eq]
      have hinj := List.nodup_iff_injective_getElem.mp ht_nodup
      have hfin : (⟨i.val, hi_lt_t i⟩ : Fin t.length) = ⟨j.val, hi_lt_t j⟩ :=
        hinj ht_eq
      exact Fin.ext (congrArg (Fin.val (n := t.length)) hfin)

end Papers.arxiv_1503_04988
