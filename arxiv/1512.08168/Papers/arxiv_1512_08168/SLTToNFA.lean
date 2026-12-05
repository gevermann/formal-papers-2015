module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kazuhiro Inaba, "Quick Brown Fox in Formal
   Languages", arXiv:1512.08168, https://arxiv.org/abs/1512.08168. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1512_08168.Defs
public import Papers.arxiv_1512_08168.SLT2Graph

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Data.List.GetD

/-!
# Polynomial-Time Conversions from `2-SLT` and `3-SLT` to `NFA`

Polynomial-time language-preserving translations from `2`-strictly locally testable (`2-SLT`)
and `3`-strictly locally testable (`3-SLT`) acceptors to `NFAInstance`
(`main.tex:346-348`), used in `StrictlyLocallyTestable.lean` and `AlwaysPerfectPangram.lean`.

## Main definitions

* `slt2ToNFA`: `(|Σ| + 1)`-state `NFAInstance` equivalent to a `2-SLT` acceptor.
* `slt3ToNFA`: `(|Σ|² + |Σ| + 1)`-state `NFAInstance` equivalent to a `3-SLT` acceptor.

## Main results

* `slt2ToNFA_language`, `computableInPolyTime_slt2ToNFA`: exact language preservation and
  polynomial-time computability of `slt2ToNFA`.
* `slt3ToNFA_language`, `computableInPolyTime_slt3ToNFA`: exact language preservation and
  polynomial-time computability of `slt3ToNFA`.
-/

public section

namespace Papers.arxiv_1512_08168

open Turing.MultiTapeTM ComputableInPolyTime
open Cslib.Algorithms.Lean.DFS

/-! ### Polynomial-Time Conversion `2-SLT → NFA` -/

/-- Polynomial-time conversion of a `2-SLT` acceptor `(S, I, E)` to an equivalent `NFAInstance`
with `|Σ| + 1` states (`main.tex:346-348`). -/
@[expose] def slt2ToNFA (s : SLTInstance) : NFAInstance :=
  let a := s.alphaSize
  let startTrans := (slt2StartVerts s).map fun c => (a, c, c)
  let intTrans := s.interiorSet.flatMap fun f =>
    match f with
    | [x, y] => if decide (x < a) && decide (y < a) then [(x, y, y)] else []
    | _ => []
  { alphaSize := a
    numStates := a + 1
    start := [a]
    accept := slt2EndVerts s
    trans := startTrans ++ intTrans }

/-- Exact language preservation for `slt2ToNFA`. -/
theorem slt2ToNFA_language (s : SLTInstance) :
    (slt2ToNFA s).language = s.language 2 := by
  let a := s.alphaSize
  let N := slt2ToNFA s
  have hstep_init : ∀ (c : Fin N.alphaSize) (q : Fin N.numStates),
      q ∈ N.toNFA.step ⟨a, Nat.lt_succ_self a⟩ c ↔ [c.val] ∈ s.startSet ∧ q.val = c.val := by
    intro c q
    rw [N.mem_toNFA_step]
    simp only [N, slt2ToNFA, List.mem_append, List.mem_map, List.mem_flatMap, Prod.mk.injEq]
    constructor
    · rintro (⟨x, hx, _, h2, h3⟩ | ⟨f, _, hf⟩)
      · have hxc : x = c.val := h2
        subst hxc
        exact ⟨mem_slt2StartVerts_iff.mp hx, h3.symm⟩
      · cases f with
        | nil => simp at hf
        | cons x rest =>
          cases rest with
          | nil => simp at hf
          | cons y rest' =>
            cases rest' with
            | nil =>
              dsimp only at hf
              split_ifs at hf with hxy
              · simp only [List.mem_singleton, Prod.mk.injEq, Bool.and_eq_true,
                  decide_eq_true_eq] at hf hxy
                dsimp only [a] at hf
                omega
              · simp at hf
            | cons _ _ => simp at hf
    · rintro ⟨hc, hq⟩
      left
      exact ⟨c.val, mem_slt2StartVerts_iff.mpr hc, rfl, rfl, hq.symm⟩
  have hstep_v : ∀ (u c : Fin N.alphaSize) (q : Fin N.numStates),
      q ∈ N.toNFA.step ⟨u.val, Nat.lt_succ_of_lt u.isLt⟩ c ↔
        [u.val, c.val] ∈ s.interiorSet ∧ q.val = c.val := by
    intro u c q
    rw [N.mem_toNFA_step]
    simp only [N, slt2ToNFA, List.mem_append, List.mem_map, List.mem_flatMap, Prod.mk.injEq]
    constructor
    · rintro (⟨_, _, h1, _, _⟩ | ⟨f, hf, hmem⟩)
      · have hu := u.isLt; dsimp only [N, slt2ToNFA] at hu; omega
      · cases f with
        | nil => simp at hmem
        | cons x rest =>
          cases rest with
          | nil => simp at hmem
          | cons y rest' =>
            cases rest' with
            | nil =>
              dsimp only at hmem
              split_ifs at hmem with hxy
              · simp only [List.mem_singleton, Prod.mk.injEq] at hmem
                rcases hmem with ⟨h1, h2, h3⟩
                exact ⟨by simpa [h1, h2] using hf, h3.trans h2.symm⟩
              · simp at hmem
            | cons _ _ => simp at hmem
    · rintro ⟨hf, hq⟩
      right
      refine ⟨[u.val, c.val], hf, ?_⟩
      have hu := u.isLt; have hc := c.isLt
      dsimp only [N, slt2ToNFA] at hu hc
      simp [hu, hc, hq]
  have heval_v : ∀ (u : Fin N.alphaSize) (w : List (Fin N.alphaSize)) (q : Fin N.numStates),
      q ∈ N.toNFA.evalFrom {⟨u.val, Nat.lt_succ_of_lt u.isLt⟩} w ↔
        (u :: w).IsChain (Edge (slt2Adj s)) ∧
        q.val = ((u :: w).getLast (List.cons_ne_nil _ _)).val := by
    intro u w
    induction w generalizing u with
    | nil =>
      intro q
      rw [NFA.evalFrom_nil]
      simp only [Set.mem_singleton_iff, Fin.ext_iff, List.getLast_singleton]
      exact ⟨fun h => ⟨List.isChain_singleton _, h⟩, fun h => h.2⟩
    | cons c w ih =>
      intro q
      rw [NFA.evalFrom_cons, NFA.evalFrom_eq_biUnion_singleton]
      simp only [Set.mem_iUnion, NFA.mem_stepSet, Set.mem_singleton_iff, exists_eq_left, hstep_v]
      constructor
      · rintro ⟨q', ⟨hf, hq'⟩, hrest⟩
        have hq'eq : q' = ⟨c.val, Nat.lt_succ_of_lt c.isLt⟩ := Fin.ext hq'
        rw [hq'eq] at hrest
        obtain ⟨hch, hlast⟩ := (ih c q).mp hrest
        exact ⟨List.isChain_cons_cons.mpr ⟨edge_slt2Adj_iff.mpr hf, hch⟩, by simpa using hlast⟩
      · rintro ⟨hch, hlast⟩
        obtain ⟨huc, hch'⟩ := List.isChain_cons_cons.mp hch
        refine ⟨⟨c.val, Nat.lt_succ_of_lt c.isLt⟩, ⟨edge_slt2Adj_iff.mp huc, rfl⟩, ?_⟩
        exact (ih c q).mpr ⟨hch', by simpa using hlast⟩
  have hL : ∀ w : List (Fin N.alphaSize), w ∈ N.language ↔
      ∃ (hd : Fin N.alphaSize) (tl : List (Fin N.alphaSize)), w = hd :: tl ∧
        [hd.val] ∈ s.startSet ∧ [((hd :: tl).getLast (List.cons_ne_nil _ _)).val] ∈ s.endSet ∧
        (hd :: tl).IsChain (Edge (slt2Adj s)) := by
    intro w
    rw [N.mem_language_iff, NFA.mem_accepts]
    have hst : N.toNFA.start = {(⟨a, Nat.lt_succ_self a⟩ : Fin N.numStates)} := by
      ext q
      rw [N.mem_toNFA_start, Set.mem_singleton_iff, Fin.ext_iff]
      simp [N, slt2ToNFA, a]
    rw [hst]
    cases w with
    | nil =>
      simp only [NFA.evalFrom_nil, Set.mem_singleton_iff, exists_eq_right, reduceCtorEq,
        false_and, exists_false, iff_false]
      intro hacc
      rw [N.mem_toNFA_accept] at hacc
      exact Nat.lt_irrefl a (lt_alphaSize_of_mem_slt2EndVerts hacc)
    | cons hd tl =>
      rw [NFA.evalFrom_cons, NFA.evalFrom_eq_biUnion_singleton]
      simp only [Set.mem_iUnion, NFA.mem_stepSet, Set.mem_singleton_iff, exists_eq_left,
        hstep_init]
      constructor
      · rintro ⟨q, hqacc, q', ⟨hst_hd, hq'⟩, hrest⟩
        have hq'eq : q' = ⟨hd.val, Nat.lt_succ_of_lt hd.isLt⟩ := Fin.ext hq'
        rw [hq'eq] at hrest
        obtain ⟨hch, hlast⟩ := (heval_v hd tl q).mp hrest
        refine ⟨hd, tl, rfl, hst_hd, ?_, hch⟩
        have hqmem : q.val ∈ slt2EndVerts s := (N.mem_toNFA_accept q).mp hqacc
        rw [hlast] at hqmem
        exact mem_slt2EndVerts_iff.mp hqmem
      · rintro ⟨hd', tl', heq, hst_hd, hed_last, hch⟩
        obtain ⟨rfl, rfl⟩ := List.cons.inj heq
        let qlast : Fin N.numStates :=
          ⟨((hd :: tl).getLast (List.cons_ne_nil _ _)).val,
            Nat.lt_succ_of_lt ((hd :: tl).getLast (List.cons_ne_nil _ _)).isLt⟩
        refine ⟨qlast, (N.mem_toNFA_accept qlast).mpr (mem_slt2EndVerts_iff.mpr hed_last),
          ⟨hd.val, Nat.lt_succ_of_lt hd.isLt⟩, ⟨hst_hd, rfl⟩, ?_⟩
        exact (heval_v hd tl qlast).mpr ⟨hch, rfl⟩
  ext w
  exact (hL w).trans mem_slt2_language_iff.symm

/-- `slt2ToNFA` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_slt2ToNFA :
    ComputableInPolyTime slt2ToNFA encSLT encNFA := by
  have ha := computableInPolyTime_slt_alphaSize
  have hab := unary_to_binary.comp ha
  have hsingleStep : ComputableInPolyTime
      (fun p : ℕ × List ℕ =>
        match p.2 with | [x] => if decide (x < p.1) then [x] else [] | _ => [])
      (encPair encUnary (encList encNat)) (encList encNat) := by
    let encP := encPair encUnary (encList encNat)
    have hlen1 : ComputableInPolyTime (fun p : ℕ × List ℕ => p.2.length == 1) encP encBool :=
      unary_beq ((length (enc := encNat) (encL := encList encNat)).comp (snd _ _))
        (const (encOut := encUnary) 1)
    have hhd : ComputableInPolyTime (fun p : ℕ × List ℕ => p.2.getD 0 0) encP encNat :=
      listGetDWithInput (snd _ _) (const (encOut := encUnary) 0) 0
    have hlt := binary_lt' hhd (unary_to_binary.comp (fst _ _))
    refine (ComputableInPolyTime.ite' (bool_and' hlen1 hlt)
      ((cons encNat).comp (hhd.prod (const (encOut := encList encNat) [])))
      (const (encOut := encList encNat) [])).of_enc_eq fun p => congrArg (encList encNat) ?_
    rcases p with ⟨a, w⟩
    cases w with
    | nil => rfl
    | cons x rest =>
      cases rest with
      | nil => simp
      | cons _ _ => rfl
  have hsv : ComputableInPolyTime slt2StartVerts encSLT (encList encNat) :=
    (flatMapWith hsingleStep ha computableInPolyTime_slt_startSet).of_enc_eq fun _ => rfl
  have hev : ComputableInPolyTime slt2EndVerts encSLT (encList encNat) :=
    (flatMapWith hsingleStep ha computableInPolyTime_slt_endSet).of_enc_eq fun _ => rfl
  let encT := encPair encNat (encPair encNat encNat)
  have hstTrans : ComputableInPolyTime
      (fun s : SLTInstance => (slt2StartVerts s).map fun c => (s.alphaSize, c, c))
      encSLT (encList encT) :=
    mapWith ((fst encNat encNat).prod ((snd encNat encNat).prod (snd encNat encNat))) hab hsv
  have hintTrans : ComputableInPolyTime
      (fun s : SLTInstance => s.interiorSet.flatMap fun f =>
        match f with
        | [x, y] => if decide (x < s.alphaSize) && decide (y < s.alphaSize) then [(x, y, y)] else []
        | _ => []) encSLT (encList encT) := by
    let encP := encPair encUnary (encList encNat)
    have hlen2 : ComputableInPolyTime (fun p : ℕ × List ℕ => p.2.length == 2) encP encBool :=
      unary_beq ((length (enc := encNat) (encL := encList encNat)).comp (snd _ _))
        (const (encOut := encUnary) 2)
    have h0 : ComputableInPolyTime (fun p : ℕ × List ℕ => p.2.getD 0 0) encP encNat :=
      listGetDWithInput (snd _ _) (const (encOut := encUnary) 0) 0
    have h1 : ComputableInPolyTime (fun p : ℕ × List ℕ => p.2.getD 1 0) encP encNat :=
      listGetDWithInput (snd _ _) (const (encOut := encUnary) 1) 0
    have hcond := bool_and' hlen2
      (bool_and' (binary_lt' h0 (unary_to_binary.comp (fst _ _)))
        (binary_lt' h1 (unary_to_binary.comp (fst _ _))))
    have hstep : ComputableInPolyTime
        (fun p : ℕ × List ℕ =>
          match p.2 with
          | [x, y] => if decide (x < p.1) && decide (y < p.1) then [(x, y, y)] else []
          | _ => []) encP (encList encT) := by
      refine (ComputableInPolyTime.ite' hcond
        ((cons encT).comp ((h0.prod (h1.prod h1)).prod (const (encOut := encList encT) [])))
        (const (encOut := encList encT) [])).of_enc_eq fun p => congrArg (encList encT) ?_
      rcases p with ⟨a, f⟩
      cases f with
      | nil => rfl
      | cons x rest =>
        cases rest with
        | nil => rfl
        | cons y rest' => cases rest' with | nil => simp | cons _ _ => rfl
    exact (flatMapWith hstep ha computableInPolyTime_slt_interiorSet).of_enc_eq fun _ => rfl
  exact (computableInPolyTime_nfa_mk ha (unary_add' ha (const (encOut := encUnary) 1))
    ((cons encNat).comp (hab.prod (const (encOut := encList encNat) []))) hev
    ((listAppend encT).comp (hstTrans.prod hintTrans))).of_enc_eq fun _ => rfl

/-! ### Polynomial-Time Conversion `3-SLT → NFA` -/

/-- Polynomial-time conversion of a `3-SLT` acceptor `(S, I, E)` to an equivalent `NFAInstance`
with `|Σ|² + |Σ| + 1` states (`main.tex:346-348`). -/
@[expose] def slt3ToNFA (s : SLTInstance) : NFAInstance :=
  let a := s.alphaSize
  let qInit := a * a + a
  let initTrans := (List.range a).map fun c₁ => (qInit, c₁, a * a + c₁)
  let startTrans := s.startSet.flatMap fun st =>
    match st with
    | [c₁, c₂] => if decide (c₁ < a) && decide (c₂ < a) then [(a * a + c₁, c₂, c₁ * a + c₂)] else []
    | _ => []
  let intTrans := s.interiorSet.flatMap fun f =>
    match f with
    | [c₁, c₂, c₃] =>
      if decide (c₁ < a) && decide (c₂ < a) && decide (c₃ < a) then
        [(c₁ * a + c₂, c₃, c₂ * a + c₃)]
      else []
    | _ => []
  let accStates := s.endSet.flatMap fun e =>
    match e with
    | [c₁, c₂] => if decide (c₁ < a) && decide (c₂ < a) then [c₁ * a + c₂] else []
    | _ => []
  { alphaSize := a
    numStates := a * a + a + 1
    start := [qInit]
    accept := accStates
    trans := initTrans ++ startTrans ++ intTrans }

/-- Exact language preservation for `slt3ToNFA`. -/
theorem slt3ToNFA_language (s : SLTInstance) :
    (slt3ToNFA s).language = s.language 3 := by
  let a := s.alphaSize
  let N := slt3ToNFA s
  have hpair_lt : ∀ x y : Fin a, x.val * a + y.val < a * a := fun x y => by
    have h1 : x.val * a + y.val < (x.val + 1) * a := by
      rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_lt_add_left y.isLt _
    exact h1.trans_le (Nat.mul_le_mul_right a x.isLt)
  have hpair_inj : ∀ {x₁ y₁ x₂ y₂ : Fin a},
      x₁.val * a + y₁.val = x₂.val * a + y₂.val → x₁ = x₂ ∧ y₁ = y₂ := by
    intro x₁ y₁ x₂ y₂ h
    have hx : x₁.val = x₂.val := by
      have hdiv := congrArg (· / a) h
      have ha_pos : 0 < a := Nat.lt_of_le_of_lt (Nat.zero_le _) x₁.isLt
      rw [Nat.mul_comm x₁.val a, Nat.mul_comm x₂.val a,
        Nat.mul_add_div ha_pos, Nat.mul_add_div ha_pos,
        Nat.div_eq_of_lt y₁.isLt, Nat.div_eq_of_lt y₂.isLt] at hdiv
      omega
    have hy : y₁.val = y₂.val := by rw [hx] at h; omega
    exact ⟨Fin.ext hx, Fin.ext hy⟩
  have hstep_init : ∀ (c : Fin N.alphaSize) (q : Fin N.numStates),
      q ∈ N.toNFA.step ⟨a * a + a, Nat.lt_succ_self (a * a + a)⟩ c ↔ q.val = a * a + c.val := by
    intro c q
    rw [N.mem_toNFA_step]
    simp only [N, slt3ToNFA, List.mem_append, List.mem_map, List.mem_range, List.mem_flatMap,
      Prod.mk.injEq]
    constructor
    · rintro ((⟨x, _, _, h2, h3⟩ | ⟨st, _, hmem⟩) | ⟨f, _, hmem⟩)
      · rw [← h3, h2]
      · cases st with
        | nil => simp at hmem
        | cons x r =>
          cases r with
          | nil => simp at hmem
          | cons y r' =>
            cases r' with
            | nil =>
              dsimp only at hmem
              split_ifs at hmem with hxy
              · simp only [List.mem_singleton, Prod.mk.injEq, Bool.and_eq_true,
                  decide_eq_true_eq] at hmem hxy
                dsimp only [a] at hmem
                omega
              · simp at hmem
            | cons _ _ => simp at hmem
      · cases f with
        | nil => simp at hmem
        | cons x r1 =>
          cases r1 with
          | nil => simp at hmem
          | cons y r2 =>
            cases r2 with
            | nil => simp at hmem
            | cons z r3 =>
              cases r3 with
              | nil =>
                dsimp only at hmem
                split_ifs at hmem with hxyz
                · simp only [List.mem_singleton, Prod.mk.injEq, Bool.and_eq_true,
                    decide_eq_true_eq] at hmem hxyz
                  have hlt := hpair_lt ⟨x, hxyz.1.1⟩ ⟨y, hxyz.1.2⟩
                  dsimp only [a] at hmem hlt
                  omega
                · simp at hmem
              | cons _ _ => simp at hmem
    · intro hq
      left; left
      exact ⟨c.val, c.isLt, rfl, rfl, hq.symm⟩
  have hstep_one : ∀ (c₁ c₂ : Fin N.alphaSize) (q : Fin N.numStates),
      q ∈ N.toNFA.step
          ⟨a * a + c₁.val, Nat.lt_succ_of_lt (Nat.add_lt_add_left c₁.isLt (a * a))⟩ c₂ ↔
        [c₁.val, c₂.val] ∈ s.startSet ∧ q.val = c₁.val * a + c₂.val := by
    intro c₁ c₂ q
    rw [N.mem_toNFA_step]
    simp only [N, slt3ToNFA, List.mem_append, List.mem_map, List.mem_range, List.mem_flatMap,
      Prod.mk.injEq]
    constructor
    · rintro ((⟨_, _, h1, _, _⟩ | ⟨st, hst, hmem⟩) | ⟨f, _, hmem⟩)
      · have hc₁ := c₁.isLt; dsimp only [N, slt3ToNFA, a] at hc₁ h1; omega
      · cases st with
        | nil => simp at hmem
        | cons x r =>
          cases r with
          | nil => simp at hmem
          | cons y r' =>
            cases r' with
            | nil =>
              dsimp only at hmem
              split_ifs at hmem with hxy
              · simp only [List.mem_singleton, Prod.mk.injEq] at hmem
                dsimp only [a] at hmem
                have hx : x = c₁.val := by omega
                have hy : y = c₂.val := hmem.2.1.symm
                subst hx; subst hy
                exact ⟨hst, hmem.2.2⟩
              · simp at hmem
            | cons _ _ => simp at hmem
      · cases f with
        | nil => simp at hmem
        | cons x r1 =>
          cases r1 with
          | nil => simp at hmem
          | cons y r2 =>
            cases r2 with
            | nil => simp at hmem
            | cons z r3 =>
              cases r3 with
              | nil =>
                dsimp only at hmem
                split_ifs at hmem with hxyz
                · simp only [List.mem_singleton, Prod.mk.injEq, Bool.and_eq_true,
                    decide_eq_true_eq] at hmem hxyz
                  have hlt := hpair_lt ⟨x, hxyz.1.1⟩ ⟨y, hxyz.1.2⟩
                  dsimp only [a] at hmem hlt
                  omega
                · simp at hmem
              | cons _ _ => simp at hmem
    · rintro ⟨hst, hq⟩
      left; right
      refine ⟨[c₁.val, c₂.val], hst, ?_⟩
      have hc₁ := c₁.isLt; have hc₂ := c₂.isLt
      dsimp only [N, slt3ToNFA] at hc₁ hc₂
      simp [hc₁, hc₂, hq, a]
  have hpair_lt_num : ∀ x y : Fin a, x.val * a + y.val < N.numStates := fun x y => by
    change x.val * a + y.val < a * a + a + 1
    have := hpair_lt x y; omega
  have hstep_pair : ∀ (c₁ c₂ c₃ : Fin N.alphaSize) (q : Fin N.numStates),
      q ∈ N.toNFA.step ⟨c₁.val * a + c₂.val, hpair_lt_num c₁ c₂⟩ c₃ ↔
        [c₁.val, c₂.val, c₃.val] ∈ s.interiorSet ∧ q.val = c₂.val * a + c₃.val := by
    intro c₁ c₂ c₃ q
    have hlt := hpair_lt c₁ c₂
    rw [N.mem_toNFA_step]
    simp only [N, slt3ToNFA, List.mem_append, List.mem_map, List.mem_range, List.mem_flatMap,
      Prod.mk.injEq]
    constructor
    · rintro ((⟨_, _, h1, _, _⟩ | ⟨st, _, hmem⟩) | ⟨f, hf, hmem⟩)
      · dsimp only [a] at hlt h1; omega
      · cases st with
        | nil => simp at hmem
        | cons x r =>
          cases r with
          | nil => simp at hmem
          | cons y r' =>
            cases r' with
            | nil =>
              dsimp only at hmem
              split_ifs at hmem with hxy
              · simp only [List.mem_singleton, Prod.mk.injEq] at hmem
                dsimp only [a] at hlt hmem; omega
              · simp at hmem
            | cons _ _ => simp at hmem
      · cases f with
        | nil => simp at hmem
        | cons x r1 =>
          cases r1 with
          | nil => simp at hmem
          | cons y r2 =>
            cases r2 with
            | nil => simp at hmem
            | cons z r3 =>
              cases r3 with
              | nil =>
                dsimp only at hmem
                split_ifs at hmem with hxyz
                · simp only [List.mem_singleton, Prod.mk.injEq, Bool.and_eq_true,
                    decide_eq_true_eq] at hmem hxyz
                  have ⟨hx, hy⟩ := hpair_inj (x₁ := ⟨x, hxyz.1.1⟩) (y₁ := ⟨y, hxyz.1.2⟩)
                    (x₂ := c₁) (y₂ := c₂) hmem.1.symm
                  have hx' : x = c₁.val := congrArg Fin.val hx
                  have hy' : y = c₂.val := congrArg Fin.val hy
                  have hz' : z = c₃.val := hmem.2.1.symm
                  subst hx'; subst hy'; subst hz'
                  exact ⟨hf, hmem.2.2⟩
                · simp at hmem
              | cons _ _ => simp at hmem
    · rintro ⟨hf, hq⟩
      right
      refine ⟨[c₁.val, c₂.val, c₃.val], hf, ?_⟩
      have hc₁ := c₁.isLt; have hc₂ := c₂.isLt; have hc₃ := c₃.isLt
      dsimp only [N, slt3ToNFA] at hc₁ hc₂ hc₃
      simp [hc₁, hc₂, hc₃, hq, a]
  have heval_pair : ∀ (c₁ c₂ : Fin N.alphaSize) (w : List (Fin N.alphaSize)) (q : Fin N.numStates),
      q ∈ N.toNFA.evalFrom {⟨c₁.val * a + c₂.val, hpair_lt_num c₁ c₂⟩} w ↔
        (∀ i, i + 3 ≤ (c₁ :: c₂ :: w).length →
          (((c₁ :: c₂ :: w).drop i).take 3).map Fin.val ∈ s.interiorSet) ∧
        ∃ d₁ d₂ : Fin N.alphaSize,
          (c₁ :: c₂ :: w).drop ((c₁ :: c₂ :: w).length - 2) = [d₁, d₂] ∧
          q.val = d₁.val * a + d₂.val := by
    intro c₁ c₂ w
    induction w generalizing c₁ c₂ with
    | nil =>
      intro q
      rw [NFA.evalFrom_nil]
      simp only [Set.mem_singleton_iff, Fin.ext_iff, List.length_cons, List.length_nil]
      constructor
      · intro hq
        refine ⟨fun i hi => by omega, c₁, c₂, rfl, hq⟩
      · rintro ⟨_, d₁, d₂, hdrop, hq⟩
        have hdrop' : [c₁, c₂] = [d₁, d₂] := by simpa using hdrop
        have h1 : c₁ = d₁ := (List.cons.inj hdrop').1
        have h2 : c₂ = d₂ := (List.cons.inj (List.cons.inj hdrop').2).1
        rw [hq, h1, h2]
    | cons c₃ w ih =>
      intro q
      rw [NFA.evalFrom_cons, NFA.evalFrom_eq_biUnion_singleton]
      simp only [Set.mem_iUnion, NFA.mem_stepSet, Set.mem_singleton_iff, exists_eq_left, hstep_pair]
      constructor
      · rintro ⟨q', ⟨hf, hq'⟩, hrest⟩
        have hq'eq : q' = ⟨c₂.val * a + c₃.val, hpair_lt_num c₂ c₃⟩ := Fin.ext hq'
        rw [hq'eq] at hrest
        obtain ⟨hint, d₁, d₂, hdrop, hqval⟩ := (ih c₂ c₃ q).mp hrest
        refine ⟨fun i hi => ?_, d₁, d₂, ?_, hqval⟩
        · cases i with
          | zero => simpa using hf
          | succ i' => exact hint i' (by simp at hi ⊢; omega)
        · have hsub : (c₁ :: c₂ :: c₃ :: w).length - 2 = ((c₂ :: c₃ :: w).length - 2) + 1 := by
            simp
          rw [hsub, List.drop_succ_cons]
          exact hdrop
      · rintro ⟨hint, d₁, d₂, hdrop, hqval⟩
        have hf : [c₁.val, c₂.val, c₃.val] ∈ s.interiorSet := by
          simpa using hint 0 (by simp)
        refine ⟨⟨c₂.val * a + c₃.val, hpair_lt_num c₂ c₃⟩, ⟨hf, rfl⟩, ?_⟩
        refine (ih c₂ c₃ q).mpr ⟨fun i hi => ?_, d₁, d₂, ?_, hqval⟩
        · exact hint (i + 1) (by simp at hi ⊢; omega)
        · have hsub : (c₁ :: c₂ :: c₃ :: w).length - 2 = ((c₂ :: c₃ :: w).length - 2) + 1 := by
            simp
          rw [hsub, List.drop_succ_cons] at hdrop
          exact hdrop
  have hacc_iff : ∀ (d₁ d₂ : Fin a),
      (⟨d₁.val * a + d₂.val, hpair_lt_num d₁ d₂⟩ : Fin N.numStates) ∈
        N.toNFA.accept ↔ [d₁.val, d₂.val] ∈ s.endSet := by
    intro d₁ d₂
    rw [N.mem_toNFA_accept]
    simp only [N, slt3ToNFA, List.mem_flatMap]
    constructor
    · rintro ⟨e, he, hmem⟩
      cases e with
      | nil => simp at hmem
      | cons x r =>
        cases r with
        | nil => simp at hmem
        | cons y r' =>
          cases r' with
          | nil =>
            dsimp only at hmem
            split_ifs at hmem with hxy
            · simp only [List.mem_singleton, Bool.and_eq_true, decide_eq_true_eq] at hmem hxy
              have ⟨hx, hy⟩ := hpair_inj (x₁ := d₁) (y₁ := d₂)
                (x₂ := ⟨x, hxy.1⟩) (y₂ := ⟨y, hxy.2⟩) hmem
              have hx' : d₁.val = x := congrArg Fin.val hx
              have hy' : d₂.val = y := congrArg Fin.val hy
              rwa [hx', hy']
            · simp at hmem
          | cons _ _ => simp at hmem
    · intro he
      refine ⟨[d₁.val, d₂.val], he, ?_⟩
      have hd₁ := d₁.isLt; have hd₂ := d₂.isLt
      dsimp only [a] at hd₁ hd₂
      simp [hd₁, hd₂, a]
  have hacc_lt : ∀ q : Fin N.numStates, q ∈ N.toNFA.accept → q.val < a * a := by
    intro q hq
    rw [N.mem_toNFA_accept] at hq
    simp only [N, slt3ToNFA, List.mem_flatMap] at hq
    obtain ⟨e, -, hmem⟩ := hq
    cases e with
    | nil => simp at hmem
    | cons x r =>
      cases r with
      | nil => simp at hmem
      | cons y r' =>
        cases r' with
        | nil =>
          dsimp only at hmem
          split_ifs at hmem with hxy
          · simp only [List.mem_singleton, Bool.and_eq_true, decide_eq_true_eq] at hmem hxy
            rw [hmem]; exact hpair_lt ⟨x, hxy.1⟩ ⟨y, hxy.2⟩
          · simp at hmem
        | cons _ _ => simp at hmem
  have hL : ∀ w : List (Fin N.alphaSize), w ∈ N.language ↔
      3 - 1 ≤ w.length ∧ (w.take (3 - 1)).map Fin.val ∈ s.startSet ∧
        (w.drop (w.length - (3 - 1))).map Fin.val ∈ s.endSet ∧
        ∀ i, i + 3 ≤ w.length → ((w.drop i).take 3).map Fin.val ∈ s.interiorSet := by
    intro w
    rw [N.mem_language_iff, NFA.mem_accepts]
    have hst : N.toNFA.start =
        {(⟨a * a + a, Nat.lt_succ_self (a * a + a)⟩ : Fin N.numStates)} := by
      ext q
      rw [N.mem_toNFA_start, Set.mem_singleton_iff, Fin.ext_iff]
      simp [N, slt3ToNFA, a]
    rw [hst]
    cases w with
    | nil =>
      simp only [NFA.evalFrom_nil, Set.mem_singleton_iff, exists_eq_right, List.length_nil]
      constructor
      · intro hacc; have hlt := hacc_lt _ hacc; dsimp only at hlt; omega
      · intro h; omega
    | cons c₁ w =>
      cases w with
      | nil =>
        rw [NFA.evalFrom_cons, NFA.evalFrom_eq_biUnion_singleton]
        simp only [NFA.evalFrom_nil, Set.mem_iUnion, NFA.mem_stepSet, Set.mem_singleton_iff,
          exists_eq_left, hstep_init, List.length_singleton]
        constructor
        · rintro ⟨q, hacc, q', hq', rfl⟩
          have := hacc_lt _ hacc; omega
        · intro h; omega
      | cons c₂ rest =>
        rw [NFA.evalFrom_cons, NFA.evalFrom_eq_biUnion_singleton]
        simp only [Set.mem_iUnion, NFA.mem_stepSet, Set.mem_singleton_iff, exists_eq_left,
          hstep_init]
        constructor
        · rintro ⟨q, hqacc, q₁, hq₁, hrest₁⟩
          have hq₁eq : q₁ =
              ⟨a * a + c₁.val, Nat.lt_succ_of_lt (Nat.add_lt_add_left c₁.isLt (a * a))⟩ :=
            Fin.ext hq₁
          rw [hq₁eq, NFA.evalFrom_cons, NFA.evalFrom_eq_biUnion_singleton] at hrest₁
          simp only [Set.mem_iUnion, NFA.mem_stepSet, Set.mem_singleton_iff, exists_eq_left,
            hstep_one] at hrest₁
          obtain ⟨q₂, ⟨hst12, hq₂⟩, hrest₂⟩ := hrest₁
          have hq₂eq : q₂ = ⟨c₁.val * a + c₂.val, hpair_lt_num c₁ c₂⟩ := Fin.ext hq₂
          rw [hq₂eq] at hrest₂
          obtain ⟨hint, d₁, d₂, hdrop, hqval⟩ := (heval_pair c₁ c₂ rest q).mp hrest₂
          refine ⟨by simp, by simpa using hst12, ?_, hint⟩
          rw [hdrop]
          have hqeq : q = ⟨d₁.val * a + d₂.val, hpair_lt_num d₁ d₂⟩ := Fin.ext hqval
          rw [hqeq] at hqacc
          simp only [List.map_cons, List.map_nil]
          exact (hacc_iff d₁ d₂).mp hqacc
        · rintro ⟨_, hst12, hed, hint⟩
          have hdrop_len :
              ((c₁ :: c₂ :: rest).drop ((c₁ :: c₂ :: rest).length - 2)).length = 2 := by
            simp; omega
          rcases hdrop_eq : (c₁ :: c₂ :: rest).drop ((c₁ :: c₂ :: rest).length - 2) with
            _ | ⟨d₁, _ | ⟨d₂, _ | ⟨_, _⟩⟩⟩
          · rw [hdrop_eq] at hdrop_len; simp at hdrop_len
          · rw [hdrop_eq] at hdrop_len; simp at hdrop_len
          · let qEnd : Fin N.numStates := ⟨d₁.val * a + d₂.val, hpair_lt_num d₁ d₂⟩
            rw [hdrop_eq] at hed
            refine ⟨qEnd, (hacc_iff d₁ d₂).mpr (by simpa using hed),
              ⟨a * a + c₁.val, Nat.lt_succ_of_lt (Nat.add_lt_add_left c₁.isLt (a * a))⟩, rfl, ?_⟩
            rw [NFA.evalFrom_cons, NFA.evalFrom_eq_biUnion_singleton]
            simp only [Set.mem_iUnion, NFA.mem_stepSet, Set.mem_singleton_iff, exists_eq_left,
              hstep_one]
            refine ⟨⟨c₁.val * a + c₂.val, hpair_lt_num c₁ c₂⟩,
              ⟨by simpa using hst12, rfl⟩, ?_⟩
            exact (heval_pair c₁ c₂ rest qEnd).mpr ⟨hint, d₁, d₂, hdrop_eq, rfl⟩
          · rw [hdrop_eq] at hdrop_len; simp at hdrop_len
  ext w
  exact (hL w).trans (SLTInstance.mem_language_iff (s := s) (k := 3) (w := w)).symm

/-- `slt3ToNFA` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_slt3ToNFA :
    ComputableInPolyTime slt3ToNFA encSLT encNFA := by
  have ha := computableInPolyTime_slt_alphaSize
  have ha2u : ComputableInPolyTime (fun s : SLTInstance => s.alphaSize * s.alphaSize)
      encSLT encUnary := unary_mul' ha ha
  have hqInitU : ComputableInPolyTime
      (fun s : SLTInstance => s.alphaSize * s.alphaSize + s.alphaSize) encSLT encUnary :=
    unary_add' ha2u ha
  have hnumSt := unary_add' hqInitU (const (encOut := encUnary) 1)
  have hqInitB := unary_to_binary.comp hqInitU
  have ha2b := unary_to_binary.comp ha2u
  let encT := encPair encNat (encPair encNat encNat)
  have hinitTrans : ComputableInPolyTime
      (fun s : SLTInstance =>
        (List.range s.alphaSize).map fun c₁ =>
          (s.alphaSize * s.alphaSize + s.alphaSize, c₁, s.alphaSize * s.alphaSize + c₁))
      encSLT (encList encT) := by
    let encP := encPair (encPair encNat encNat) encUnary
    have hc : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.2) encP encNat :=
      unary_to_binary.comp (snd _ _)
    have hstep : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => (p.1.1, p.2, p.1.2 + p.2))
        encP encT :=
      (fst _ _).fst'.prod (hc.prod (binary_add' (fst _ _).snd' hc))
    exact (mapWith hstep (hqInitB.prod ha2b) (ComputableInPolyTime.range.comp ha)).of_enc_eq
      fun _ => rfl
  have hacc : ComputableInPolyTime
      (fun s : SLTInstance => s.endSet.flatMap fun e =>
        match e with
        | [c₁, c₂] =>
          if decide (c₁ < s.alphaSize) && decide (c₂ < s.alphaSize) then
            [c₁ * s.alphaSize + c₂]
          else []
        | _ => []) encSLT (encList encNat) := by
    let encP := encPair encUnary (encList encNat)
    have hlen2 : ComputableInPolyTime (fun p : ℕ × List ℕ => p.2.length == 2) encP encBool :=
      unary_beq ((length (enc := encNat) (encL := encList encNat)).comp (snd _ _))
        (const (encOut := encUnary) 2)
    have h0 : ComputableInPolyTime (fun p : ℕ × List ℕ => p.2.getD 0 0) encP encNat :=
      listGetDWithInput (snd _ _) (const (encOut := encUnary) 0) 0
    have h1 : ComputableInPolyTime (fun p : ℕ × List ℕ => p.2.getD 1 0) encP encNat :=
      listGetDWithInput (snd _ _) (const (encOut := encUnary) 1) 0
    have hab' := unary_to_binary.comp (fst encUnary (encList encNat))
    have hcond := bool_and' hlen2 (bool_and' (binary_lt' h0 hab') (binary_lt' h1 hab'))
    have hval := binary_add' (binary_mul.comp (h0.prod hab')) h1
    have hstep : ComputableInPolyTime
        (fun p : ℕ × List ℕ =>
          match p.2 with
          | [c₁, c₂] => if decide (c₁ < p.1) && decide (c₂ < p.1) then [c₁ * p.1 + c₂] else []
          | _ => []) encP (encList encNat) := by
      refine (ComputableInPolyTime.ite' hcond
        ((cons encNat).comp (hval.prod (const (encOut := encList encNat) [])))
        (const (encOut := encList encNat) [])).of_enc_eq fun p => congrArg (encList encNat) ?_
      rcases p with ⟨a, e⟩
      cases e with
      | nil => rfl
      | cons x r =>
        cases r with
        | nil => rfl
        | cons y r' => cases r' with | nil => simp | cons _ _ => rfl
    exact (flatMapWith hstep ha computableInPolyTime_slt_endSet).of_enc_eq fun _ => rfl
  have hstartTrans : ComputableInPolyTime
      (fun s : SLTInstance => s.startSet.flatMap fun st =>
        match st with
        | [c₁, c₂] =>
          if decide (c₁ < s.alphaSize) && decide (c₂ < s.alphaSize) then
            [(s.alphaSize * s.alphaSize + c₁, c₂, c₁ * s.alphaSize + c₂)]
          else []
        | _ => []) encSLT (encList encT) := by
    let encP := encPair (encPair encUnary encNat) (encList encNat)
    have hlen2 : ComputableInPolyTime (fun p : (ℕ × ℕ) × List ℕ => p.2.length == 2) encP encBool :=
      unary_beq ((length (enc := encNat) (encL := encList encNat)).comp (snd _ _))
        (const (encOut := encUnary) 2)
    have h0 : ComputableInPolyTime (fun p : (ℕ × ℕ) × List ℕ => p.2.getD 0 0) encP encNat :=
      listGetDWithInput (snd _ _) (const (encOut := encUnary) 0) 0
    have h1 : ComputableInPolyTime (fun p : (ℕ × ℕ) × List ℕ => p.2.getD 1 0) encP encNat :=
      listGetDWithInput (snd _ _) (const (encOut := encUnary) 1) 0
    have hab' := unary_to_binary.comp (fst (encPair encUnary encNat) (encList encNat)).fst'
    have hcond := bool_and' hlen2 (bool_and' (binary_lt' h0 hab') (binary_lt' h1 hab'))
    have htr := (binary_add' (fst _ _).snd' h0).prod
      (h1.prod (binary_add' (binary_mul.comp (h0.prod hab')) h1))
    have hstep : ComputableInPolyTime
        (fun p : (ℕ × ℕ) × List ℕ =>
          match p.2 with
          | [c₁, c₂] =>
            if decide (c₁ < p.1.1) && decide (c₂ < p.1.1) then
              [(p.1.2 + c₁, c₂, c₁ * p.1.1 + c₂)]
            else []
          | _ => []) encP (encList encT) := by
      refine (ComputableInPolyTime.ite' hcond
        ((cons encT).comp (htr.prod (const (encOut := encList encT) [])))
        (const (encOut := encList encT) [])).of_enc_eq fun p => congrArg (encList encT) ?_
      rcases p with ⟨⟨a, a2⟩, st⟩
      cases st with
      | nil => rfl
      | cons x r =>
        cases r with
        | nil => rfl
        | cons y r' => cases r' with | nil => simp | cons _ _ => rfl
    exact (flatMapWith hstep (ha.prod ha2b) computableInPolyTime_slt_startSet).of_enc_eq
      fun _ => rfl
  have hintTrans : ComputableInPolyTime
      (fun s : SLTInstance => s.interiorSet.flatMap fun f =>
        match f with
        | [c₁, c₂, c₃] =>
          if decide (c₁ < s.alphaSize) && decide (c₂ < s.alphaSize) &&
              decide (c₃ < s.alphaSize) then
            [(c₁ * s.alphaSize + c₂, c₃, c₂ * s.alphaSize + c₃)]
          else []
        | _ => []) encSLT (encList encT) := by
    let encP := encPair encUnary (encList encNat)
    have hlen3 : ComputableInPolyTime (fun p : ℕ × List ℕ => p.2.length == 3) encP encBool :=
      unary_beq ((length (enc := encNat) (encL := encList encNat)).comp (snd _ _))
        (const (encOut := encUnary) 3)
    have h0 : ComputableInPolyTime (fun p : ℕ × List ℕ => p.2.getD 0 0) encP encNat :=
      listGetDWithInput (snd _ _) (const (encOut := encUnary) 0) 0
    have h1 : ComputableInPolyTime (fun p : ℕ × List ℕ => p.2.getD 1 0) encP encNat :=
      listGetDWithInput (snd _ _) (const (encOut := encUnary) 1) 0
    have h2 : ComputableInPolyTime (fun p : ℕ × List ℕ => p.2.getD 2 0) encP encNat :=
      listGetDWithInput (snd _ _) (const (encOut := encUnary) 2) 0
    have hab' := unary_to_binary.comp (fst encUnary (encList encNat))
    have hcond := bool_and' hlen3
      (bool_and' (bool_and' (binary_lt' h0 hab') (binary_lt' h1 hab')) (binary_lt' h2 hab'))
    have htr := (binary_add' (binary_mul.comp (h0.prod hab')) h1).prod
      (h2.prod (binary_add' (binary_mul.comp (h1.prod hab')) h2))
    have hstep : ComputableInPolyTime
        (fun p : ℕ × List ℕ =>
          match p.2 with
          | [c₁, c₂, c₃] =>
            if decide (c₁ < p.1) && decide (c₂ < p.1) && decide (c₃ < p.1) then
              [(c₁ * p.1 + c₂, c₃, c₂ * p.1 + c₃)]
            else []
          | _ => []) encP (encList encT) := by
      refine (ComputableInPolyTime.ite' hcond
        ((cons encT).comp (htr.prod (const (encOut := encList encT) [])))
        (const (encOut := encList encT) [])).of_enc_eq fun p => congrArg (encList encT) ?_
      rcases p with ⟨a, f⟩
      cases f with
      | nil => rfl
      | cons x r1 =>
        cases r1 with
        | nil => rfl
        | cons y r2 =>
          cases r2 with
          | nil => rfl
          | cons z r3 => cases r3 with | nil => simp | cons _ _ => rfl
    exact (flatMapWith hstep ha computableInPolyTime_slt_interiorSet).of_enc_eq fun _ => rfl
  exact (computableInPolyTime_nfa_mk ha hnumSt
    ((cons encNat).comp (hqInitB.prod (const (encOut := encList encNat) []))) hacc
    ((listAppend encT).comp
      (((listAppend encT).comp (hinitTrans.prod hstartTrans)).prod hintTrans))).of_enc_eq
    fun _ => rfl

end Papers.arxiv_1512_08168
