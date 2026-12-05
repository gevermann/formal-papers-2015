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

public import Papers.arxiv_1510_04849.HomEnumeration
public import Papers.arxiv_1510_04849.Redei

import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.List.OfFn

/-!
# Completeness of Block-Product Equations and Theorem `thm:main`

This module completes Section 8 (`paper_long.tex:998-1115`) and Theorem `thm:main`
(`paper_long.tex:707-718`) of Czarnetzki and Krebs, *Using Duality in Circuit Complexity*
(`arXiv:1510.04849`), proving repaired `lemma:exPhn`, repaired `lemma:exhn`, completeness of the
block-product equations for every nontrivial commutative variety, the trivial-variety
counterexample, and unconditional joint non-vacuity witnesses.

## Main results

* `lemma_exPhn`: repaired `lemma:exPhn` (`paper_long.tex:998-1008`) with slice-size bound.
* `lemma_exhn`: repaired `lemma:exhn` (`paper_long.tex:1061-1066`) with refined partition.
* `blockProduct_completeness`: completeness (`paper_long.tex:1091-1093`).
* `theorem_main`, `mem_blockProduct_iff_satisfiesBlockProductEq`, and
  `mem_constSizeCircuits_iff_satisfiesBlockProductEq`: Theorem `thm:main`
  (`paper_long.tex:707-718`).
* `theorem_main_trivial_variety_counterexample` and `main_theorems_nonvacuity`.
-/

public section

namespace Papers.arxiv_1510_04849

open Set Filter Topology FreeMonoid

section CompletenessProof

/-- Repaired `lemma:exPhn` (`paper_long.tex:998-1008`): replacing the word-length bound
`n ≤ |s| = |t|` by the slice-size bound `K ≤ |P[s]|`, proved via Rédei's bounded-step rewriting
theorem (`exists_bounded_step_chain_of_commMonoidHom`), Pigeonhole, and ultrafilter compactness. -/
theorem lemma_exPhn {V : FiniteMonoidVariety} (hcomm : V.IsCommutative)
    {A : Type} [Finite A] {L : Set (List A)}
    (hL : ∀ μ ν : Ultrafilter (List A),
      BlockProductEq (monoidsToLanguages V) A μ ν → (L ∈ μ ↔ L ∈ ν))
    {P : Set (ℕ × ℕ)} (hP : ∀ x ∈ P, ∀ y ∈ P, (x, y) ∈ swapRel L) :
    ∃ (K : ℕ) (M : Type) (_ : Monoid M) (_ : Finite M),
      V.mem M ∧ ∃ h : FreeMonoid A →* M,
        ∀ (s t : List A) (hlen : s.length = t.length), K ≤ (posSlice s.length P).length →
          (∀ i : Fin s.length, (i.1, s.length - 1 - i.1) ∉ P →
            s[i.1] = t[i.1]'(hlen ▸ i.2)) →
          h (ofList (wordSlice s P)) = h (ofList (wordSlice t P)) →
          (s ∈ L ↔ t ∈ L) := by
  classical
  by_contra hno
  -- For every `(h : HomV V A)` and `D : FinPartition (ℕ × ℕ)`, define the set `X h D` of
  -- monochromatic separating 4-tuples `(w, a, b, p)`.
  let Quad := List A × List A × List A × List (ℕ × ℕ)
  let X (h : HomV V A) (D : FinPartition (ℕ × ℕ)) : Set Quad :=
    {q | (q.1, q.2.1, q.2.2.2) ∈ ValidSubstDomain A ∧
      (q.1, q.2.2.1, q.2.2.2) ∈ ValidSubstDomain A ∧
      q.2.2.2 ≠ [] ∧
      (∃ c : Fin D.numParts, ∀ x ∈ q.2.2.2, x ∈ D.classSet c) ∧
      h.hom (ofList q.2.1) = h.hom (ofList q.2.2.1) ∧
      substWord (q.1, q.2.1, q.2.2.2) ∈ L ∧
      substWord (q.1, q.2.2.1, q.2.2.2) ∉ L}
  -- Step 1: every `X h D` is nonempty via Rédei + Pigeonhole + permutation invariance.
  have hXne : ∀ (h : HomV V A) (D : FinPartition (ℕ × ℕ)), (X h D).Nonempty := by
    intro h D
    let _ : Monoid (Fin h.card) := h.instMonoid
    obtain ⟨B, hB⟩ := exists_bounded_step_chain_of_commMonoidHom
      (hcomm.mul_comm h.memV) h.hom
    let K : ℕ := D.numParts * B + 1
    have hsep : ∃ (s t : List A) (hlen : s.length = t.length),
        K ≤ (posSlice s.length P).length ∧
        (∀ i : Fin s.length, (i.1, s.length - 1 - i.1) ∉ P →
          s[i.1] = t[i.1]'(hlen ▸ i.2)) ∧
        h.hom (ofList (wordSlice s P)) = h.hom (ofList (wordSlice t P)) ∧
        s ∈ L ∧ t ∉ L := by
      have hex : ¬ ∀ (s t : List A) (hlen : s.length = t.length),
          K ≤ (posSlice s.length P).length →
          (∀ i : Fin s.length, (i.1, s.length - 1 - i.1) ∉ P →
            s[i.1] = t[i.1]'(hlen ▸ i.2)) →
          h.hom (ofList (wordSlice s P)) = h.hom (ofList (wordSlice t P)) → (s ∈ L ↔ t ∈ L) :=
        fun hall ↦ hno ⟨K, Fin h.card, h.instMonoid, inferInstance, h.memV, h.hom, hall⟩
      push Not at hex
      obtain ⟨s, t, hlen, hK, hout, hheq, hnotiff⟩ := hex
      rcases hnotiff with ⟨hsL, htNotL⟩ | ⟨hsNotL, htL⟩
      · exact ⟨s, t, hlen, hK, hout, hheq, hsL, htNotL⟩
      · refine ⟨t, s, hlen.symm, by rwa [← hlen], fun i hi ↦ ?_, hheq.symm, htL, hsNotL⟩
        exact (hout ⟨i.1, hlen.symm ▸ i.2⟩ (by simpa [hlen] using hi)).symm
    obtain ⟨s, t, hlen, hK, hout, hheq, hsL, htNotL⟩ := hsep
    have hws_len : (wordSlice s P).length = (wordSlice t P).length := by
      simp [hlen]
    obtain ⟨N, seq, hseq0, hseqN, hseq_len, hsteps⟩ :=
      hB (wordSlice s P) (wordSlice t P) hws_len hheq
    let W (i : Fin (N + 1)) : List A := substWord (s, seq i, posSlice s.length P)
    have hW0 : W 0 ∈ L := by
      dsimp only [W]
      rw [hseq0, substWord_wordSlice_eq rfl fun _ _ ↦ rfl]
      exact hsL
    have hWN : W (Fin.last N) ∉ L := by
      dsimp only [W]
      rw [hseqN, substWord_wordSlice_eq hlen hout]
      exact htNotL
    -- Discrete intermediate value theorem on `Fin (N + 1)`: find `W k.castSucc ∈ L, W k.succ ∉ L`.
    have hex_step : ∃ k : Fin N, W k.castSucc ∈ L ∧ W k.succ ∉ L := by
      by_contra hnone
      push Not at hnone
      have hall : ∀ j : ℕ, ∀ hj : j < N + 1, W ⟨j, hj⟩ ∈ L := by
        intro j
        induction j with
        | zero => intro _; exact hW0
        | succ j ih =>
          intro hj
          have hjN : j < N := Nat.lt_of_succ_lt_succ hj
          exact hnone ⟨j, hjN⟩ (ih (Nat.lt_trans hjN (Nat.lt_succ_self N)))
      exact hWN (hall N (Nat.lt_succ_self N))
    obtain ⟨k, hWkL, hWk1NotL⟩ := hex_step
    obtain ⟨a, b, r, hab_len, ha_le, hab_hom, hpermA, hpermB⟩ := hsteps k
    -- The step must be nonempty (`1 ≤ a.length`), otherwise `seq k.castSucc ~ seq k.succ`
    -- contradicting `mem_iff_of_perm_in_class hP`!
    have ha_pos : 1 ≤ a.length := by
      by_contra h0
      have ha0 : a = [] := List.eq_nil_of_length_eq_zero (by omega)
      have hb0 : b = [] := List.eq_nil_of_length_eq_zero (by omega)
      rw [ha0, List.nil_append] at hpermA
      rw [hb0, List.nil_append] at hpermB
      have hseq_perm : (seq k.castSucc).Perm (seq k.succ) := hpermA.trans hpermB.symm
      have hW_len1 : (W k.castSucc).length = s.length := length_substWord _
      have hW_len2 : (W k.succ).length = s.length := length_substWord _
      have hW_out : ∀ i : Fin (W k.castSucc).length,
          (i.1, (W k.castSucc).length - 1 - i.1) ∉ P →
          (W k.castSucc)[i.1] = (W k.succ)[i.1]'(by omega) := by
        intro i hi
        have hiP : (i.1, s.length - 1 - i.1) ∉ P := by simpa [hW_len1] using hi
        have hnot : ∀ x ∈ posSlice s.length P, x.1 ≠ i.1 := by
          intro x hx heq
          have hp := posSlice_props s.length P
          have hsum := hp.1 x hx
          have hx_eq : x = (i.1, s.length - 1 - i.1) := by ext <;> omega
          exact hiP (hx_eq ▸ hp.2.2.2 x hx)
        have hD1 := mem_validSubstDomain_posSlice s (seq k.castSucc) P
          (by rw [hseq_len, length_wordSlice])
        have hD2 := mem_validSubstDomain_posSlice s (seq k.succ) P
          (by rw [hseq_len, length_wordSlice])
        rw [getElem_substWord_of_not_pos hD1 (hW_len1 ▸ i.2) hnot,
          getElem_substWord_of_not_pos hD2 (hW_len1 ▸ i.2) hnot]
      have hW_perm : (wordSlice (W k.castSucc) P).Perm (wordSlice (W k.succ) P) := by
        rw [wordSlice_substWord_posSlice (by rw [hseq_len, length_wordSlice]),
          wordSlice_substWord_posSlice (by rw [hseq_len, length_wordSlice])]
        exact hseq_perm
      exact hWk1NotL ((mem_iff_of_perm_in_class hP (by omega) hW_out hW_perm).mp hWkL)
    -- Apply Pigeonhole to `posSlice s.length P`!
    obtain ⟨c, hc_len⟩ := exists_class_large_filter D B (posSlice s.length P) hK
    let posAll := posSlice s.length P
    let p : List (ℕ × ℕ) := (posAll.filter fun x ↦ decide (D.partOf x = c)).take a.length
    let posRest : List (ℕ × ℕ) := posAll.filter fun x ↦ decide (x ∉ p)
    have hplen : p.length = a.length := by
      simp only [p, posAll, List.length_take]
      omega
    have hprops := posSlice_props s.length P
    have hp_sub : ∀ x ∈ p, x ∈ posAll := fun x hx ↦
      (List.mem_filter.mp (List.mem_of_mem_take hx)).1
    have hp_cls : ∀ x ∈ p, x ∈ D.classSet c := fun x hx ↦
      (FinPartition.mem_classSet D c x).mpr
        (of_decide_eq_true (List.mem_filter.mp (List.mem_of_mem_take hx)).2)
    have hp_pair : p.Pairwise (fun x y ↦ x.1 < y.1) :=
      (hprops.2.1.filter _).take
    have hr_sub : ∀ x ∈ posRest, x ∈ posAll := fun x hx ↦ (List.mem_filter.mp hx).1
    have hr_pair : posRest.Pairwise (fun x y ↦ x.1 < y.1) := hprops.2.1.filter _
    have hpart : ∀ x ∈ posAll, (x ∈ p ∧ x ∉ posRest) ∨ (x ∉ p ∧ x ∈ posRest) := by
      intro x hx
      by_cases hxp : x ∈ p
      · exact Or.inl ⟨hxp, fun hxr ↦ (of_decide_eq_true (List.mem_filter.mp hxr).2) hxp⟩
      · exact Or.inr ⟨hxp, List.mem_filter.mpr ⟨hx, decide_eq_true hxp⟩⟩
    have hrlen : r.length = posRest.length := by
      have hndAll : posAll.Nodup :=
        hprops.2.1.imp fun h heq ↦ Nat.ne_of_lt h (congrArg Prod.fst heq)
      have hndp : p.Nodup := hp_pair.imp fun h heq ↦ Nat.ne_of_lt h (congrArg Prod.fst heq)
      have hndr : posRest.Nodup := hr_pair.imp fun h heq ↦ Nat.ne_of_lt h (congrArg Prod.fst heq)
      have hsum_len : p.length + posRest.length = posAll.length := by
        rw [← List.toFinset_card_of_nodup hndp, ← List.toFinset_card_of_nodup hndr,
          ← List.toFinset_card_of_nodup hndAll, ← Finset.card_union_of_disjoint]
        · congr 1
          ext x
          simp only [Finset.mem_union, List.mem_toFinset]
          constructor
          · rintro (h | h)
            · exact hp_sub x h
            · exact hr_sub x h
          · intro hx
            rcases hpart x hx with ⟨h, _⟩ | ⟨_, h⟩
            · exact Or.inl h
            · exact Or.inr h
        · rw [Finset.disjoint_left]
          intro x hxp hxr
          rw [List.mem_toFinset] at hxp hxr
          exact (of_decide_eq_true (List.mem_filter.mp hxr).2) hxp
      have htot : a.length + r.length = posAll.length := by
        have h1 := hpermA.length_eq
        rw [List.length_append, hseq_len, length_wordSlice] at h1
        exact h1.symm
      omega
    have hp_validA : (s, a, p) ∈ ValidSubstDomain A :=
      mem_validSubstDomain_iff.mpr ⟨hplen.symm, fun x hx ↦ hprops.1 x (hp_sub x hx), hp_pair,
        fun x hx ↦ hprops.2.2.1 x (hp_sub x hx)⟩
    have hp_validB : (s, b, p) ∈ ValidSubstDomain A :=
      mem_validSubstDomain_iff.mpr ⟨by rw [← hab_len, hplen],
        fun x hx ↦ hprops.1 x (hp_sub x hx), hp_pair, fun x hx ↦ hprops.2.2.1 x (hp_sub x hx)⟩
    have hr_valid : (s, r, posRest) ∈ ValidSubstDomain A :=
      mem_validSubstDomain_iff.mpr ⟨hrlen, fun x hx ↦ hprops.1 x (hr_sub x hx), hr_pair,
        fun x hx ↦ hprops.2.2.1 x (hr_sub x hx)⟩
    obtain ⟨hw0A, houtA, hpermA'⟩ := substWord_two_part_perm hp_validA hr_valid hp_sub hr_sub hpart
    obtain ⟨hw0B, houtB, hpermB'⟩ := substWord_two_part_perm hp_validB hr_valid hp_sub hr_sub hpart
    let w0 := substWord (s, r, posRest)
    have hw0len : w0.length = s.length := length_substWord _
    have hWaL : substWord (w0, a, p) ∈ L := by
      have hlen_a : (substWord (w0, a, p)).length = s.length := by
        rw [length_substWord, hw0len]
      have hlen1 : (substWord (w0, a, p)).length = (W k.castSucc).length := by
        rw [hlen_a, length_substWord]
      have hout1 : ∀ i : Fin (substWord (w0, a, p)).length,
          (i.1, (substWord (w0, a, p)).length - 1 - i.1) ∉ P →
          (substWord (w0, a, p))[i.1] = (W k.castSucc)[i.1]'(hlen1 ▸ i.2) := by
        intro i hi
        have h1 := houtA i hi
        have hiP : (i.1, s.length - 1 - i.1) ∉ P := by simpa [hlen_a] using hi
        have hnot : ∀ x ∈ posSlice s.length P, x.1 ≠ i.1 := by
          intro x hx heq
          have hsum := hprops.1 x hx
          have hx_eq : x = (i.1, s.length - 1 - i.1) := Prod.ext heq (by omega)
          exact hiP (hx_eq ▸ hprops.2.2.2 x hx)
        have hD1 := mem_validSubstDomain_posSlice s (seq k.castSucc) P
          (by rw [hseq_len, length_wordSlice])
        have h2 := getElem_substWord_of_not_pos hD1 (hlen_a ▸ i.2) hnot
        exact h1.trans h2.symm
      have hperm1 : (wordSlice (substWord (w0, a, p)) P).Perm (wordSlice (W k.castSucc) P) := by
        rw [wordSlice_substWord_posSlice (by rw [hseq_len, length_wordSlice])]
        exact hpermA'.trans hpermA.symm
      exact (mem_iff_of_perm_in_class hP hlen1 hout1 hperm1).mpr hWkL
    have hWbNotL : substWord (w0, b, p) ∉ L := by
      have hlen_b : (substWord (w0, b, p)).length = s.length := by
        rw [length_substWord, hw0len]
      have hlen1 : (substWord (w0, b, p)).length = (W k.succ).length := by
        rw [hlen_b, length_substWord]
      have hout1 : ∀ i : Fin (substWord (w0, b, p)).length,
          (i.1, (substWord (w0, b, p)).length - 1 - i.1) ∉ P →
          (substWord (w0, b, p))[i.1] = (W k.succ)[i.1]'(hlen1 ▸ i.2) := by
        intro i hi
        have h1 := houtB i hi
        have hiP : (i.1, s.length - 1 - i.1) ∉ P := by simpa [hlen_b] using hi
        have hnot : ∀ x ∈ posSlice s.length P, x.1 ≠ i.1 := by
          intro x hx heq
          have hsum := hprops.1 x hx
          have hx_eq : x = (i.1, s.length - 1 - i.1) := Prod.ext heq (by omega)
          exact hiP (hx_eq ▸ hprops.2.2.2 x hx)
        have hD2 := mem_validSubstDomain_posSlice s (seq k.succ) P
          (by rw [hseq_len, length_wordSlice])
        have h2 := getElem_substWord_of_not_pos hD2 (hlen_b ▸ i.2) hnot
        exact h1.trans h2.symm
      have hperm1 : (wordSlice (substWord (w0, b, p)) P).Perm (wordSlice (W k.succ) P) := by
        rw [wordSlice_substWord_posSlice (by rw [hseq_len, length_wordSlice])]
        exact hpermB'.trans hpermB.symm
      intro hmem
      exact hWk1NotL ((mem_iff_of_perm_in_class hP hlen1 hout1 hperm1).mp hmem)
    exact ⟨(w0, a, b, p), hw0A, hw0B,
      fun hnil ↦ by dsimp only at hnil; rw [hnil] at hplen; simp at hplen; omega,
      ⟨c, hp_cls⟩, hab_hom, hWaL, hWbNotL⟩
  -- Step 2: `{X h D}` is a filter base on `Quad`.
  let ℱ : Set (Set Quad) := {S | ∃ (h : HomV V A) (D : FinPartition (ℕ × ℕ)), S = X h D}
  have hℱ : IsFilterBase ℱ := isFilterBase_iff.mpr fun T hT ↦ by
    choose getH getD hgetEq using fun s : T ↦ hT s.2
    let hProd : HomV V A := prodHomV getH
    let RefType := ∀ s : T, Fin (getD s).numParts
    have _ : Fintype RefType := inferInstance
    let eRef := Fintype.equivFin RefType
    let Dref : FinPartition (ℕ × ℕ) :=
      { numParts := Fintype.card RefType
        partOf := fun x ↦ eRef (fun s ↦ (getD s).partOf x) }
    obtain ⟨q, hqA, hqB, hqne, ⟨c, hqc⟩, hqhom, hqL, hqNotL⟩ := hXne hProd Dref
    refine ⟨q, fun s hs ↦ ?_⟩
    have hsEq : s = X (getH ⟨s, hs⟩) (getD ⟨s, hs⟩) := hgetEq ⟨s, hs⟩
    rw [hsEq]
    refine ⟨hqA, hqB, hqne, ⟨(eRef.symm c) ⟨s, hs⟩, fun x hx ↦ ?_⟩,
      prodHomV_eq_proj getH hqhom ⟨s, hs⟩, hqL, hqNotL⟩
    rw [FinPartition.mem_classSet]
    have h1 : Dref.partOf x = c := (FinPartition.mem_classSet Dref c x).mp (hqc x hx)
    have h2 : (fun s' ↦ (getD s').partOf x) = eRef.symm c := by
      rw [← h1]; exact (eRef.symm_apply_apply _).symm
    exact congrFun h2 ⟨s, hs⟩
  -- Step 3: Extend to an ultrafilter `Γ` on `Quad`, project to `γu, γv, u, v, α`, contradict `hL`.
  obtain ⟨Γ, hΓ⟩ := exists_ultrafilter_of_isFilterBase hℱ
  let Dtriv : FinPartition (ℕ × ℕ) := ⟨1, fun _ ↦ ⟨0, Nat.one_pos⟩⟩
  let htriv : HomV V A := trivHomV V A
  have hBaseMem : X htriv Dtriv ∈ Γ := hΓ ⟨htriv, Dtriv, rfl⟩
  let projU (q : Quad) : SubstTuple A := (q.1, q.2.1, q.2.2.2)
  let projV (q : Quad) : SubstTuple A := (q.1, q.2.2.1, q.2.2.2)
  let γu : Ultrafilter (SubstTuple A) := Γ.map projU
  let γv : Ultrafilter (SubstTuple A) := Γ.map projV
  let u : FreeProfiniteMonoid A :=
    (FreeProfiniteMonoid.freeProfiniteMonoidHomeoStoneReg A).symm
      (StoneSpace.proj (regularLanguages A) (γu.map projSub))
  let v : FreeProfiniteMonoid A :=
    (FreeProfiniteMonoid.freeProfiniteMonoidHomeoStoneReg A).symm
      (StoneSpace.proj (regularLanguages A) (γv.map projSub))
  have hu_stone : FreeProfiniteMonoid.toStoneReg u =
      StoneSpace.proj (regularLanguages A) (γu.map projSub) := by
    rw [← FreeProfiniteMonoid.freeProfiniteMonoidHomeoStoneReg_apply u]
    exact (FreeProfiniteMonoid.freeProfiniteMonoidHomeoStoneReg A).apply_symm_apply _
  have hv_stone : FreeProfiniteMonoid.toStoneReg v =
      StoneSpace.proj (regularLanguages A) (γv.map projSub) := by
    rw [← FreeProfiniteMonoid.freeProfiniteMonoidHomeoStoneReg_apply v]
    exact (FreeProfiniteMonoid.freeProfiniteMonoidHomeoStoneReg A).apply_symm_apply _
  have hlam : γu.map lenPresMap = γv.map lenPresMap := by
    dsimp only [γu, γv]
    rw [Ultrafilter.map_map, Ultrafilter.map_map]
    refine ultrafilter_map_eq_of_eqOn hBaseMem fun q hq ↦ ?_
    have hqA := (mem_validSubstDomain_iff.mp hq.1).1
    have hqB := (mem_validSubstDomain_iff.mp hq.2.1).1
    change (q.1, q.2.1.length, q.2.2.2) = (q.1, q.2.2.1.length, q.2.2.2)
    rw [hqA, hqB]
  have hu2 : (FreeProfiniteMonoid.toStoneReg u).sets ⊆ (γu.map projSub).sets := by
    intro K hK
    have hK' : K ∈ FreeProfiniteMonoid.toStoneReg u := hK
    rw [hu_stone, StoneSpace.mem_proj] at hK'
    exact hK'.2
  have hv2 : (FreeProfiniteMonoid.toStoneReg v).sets ⊆ (γv.map projSub).sets := by
    intro K hK
    have hK' : K ∈ FreeProfiniteMonoid.toStoneReg v := hK
    rw [hv_stone, StoneSpace.mem_proj] at hK'
    exact hK'.2
  have hVid : VarietySatisfiesProfiniteId (monoidsToLanguages V) u v := by
    rw [varietySatisfiesProfiniteId_iff]
    intro M _ _ hMV
    rw [monoidSatisfiesProfiniteId_iff]
    intro φ
    let hM : HomV V A := ofFiniteMonoidHom hMV φ
    have hXM : X hM Dtriv ∈ Γ := hΓ ⟨hM, Dtriv, rfl⟩
    let m : M := FreeProfiniteMonoid.extendHom φ u
    let K : Set (List A) := (φ ∘ ofList) ⁻¹' {m}
    have hKreg : Language.IsRegular K := Language.IsRegular.of_finite_monoid φ {m}
    have hKu : K ∈ FreeProfiniteMonoid.toStoneReg u :=
      FreeProfiniteMonoid.mem_toStoneReg.mpr
        ⟨hKreg, by rw [FreeProfiniteMonoid.closure_ofWord_image_of_recognized]; rfl⟩
    have hKu_γ : K ∈ γu.map projSub := hu2 hKu
    have hKu_Γ : {q : Quad | φ (ofList q.2.1) = m} ∈ Γ := by
      dsimp only [γu] at hKu_γ
      rw [Ultrafilter.map_map] at hKu_γ
      exact Ultrafilter.mem_map.mp hKu_γ
    have hKv_Γ : {q : Quad | φ (ofList q.2.2.1) = m} ∈ Γ := by
      refine mem_of_superset (Filter.inter_mem hKu_Γ hXM) ?_
      intro q ⟨hqm, hqX⟩
      have hφeq : φ (ofList q.2.1) = φ (ofList q.2.2.1) :=
        (ofFiniteMonoidHom_eq_iff hMV φ _ _).mp hqX.2.2.2.2.1
      change φ (ofList q.2.2.1) = m
      rw [← hφeq]
      exact hqm
    have hKv_γ : K ∈ γv.map projSub := by
      dsimp only [γv]
      rw [Ultrafilter.map_map]
      exact Ultrafilter.mem_map.mpr hKv_Γ
    have hKv : K ∈ FreeProfiniteMonoid.toStoneReg v := by
      rw [hv_stone, StoneSpace.mem_proj]
      exact ⟨mem_regularLanguages.mpr hKreg, hKv_γ⟩
    rw [FreeProfiniteMonoid.mem_toStoneReg,
      FreeProfiniteMonoid.closure_ofWord_image_of_recognized] at hKv
    exact hKv.2.symm
  have hne_u : {t : SubstTuple A | t.2.2 ≠ []} ∈ γu :=
    Ultrafilter.mem_map.mpr (mem_of_superset hBaseMem fun q hq ↦ hq.2.2.1)
  have hpart_u : ∀ D : FinPartition (ℕ × ℕ),
      (⋃ c : Fin D.numParts, {t : SubstTuple A | ∀ x ∈ t.2.2, x ∈ D.classSet c}) ∈ γu := by
    intro D
    have hXD : X htriv D ∈ Γ := hΓ ⟨htriv, D, rfl⟩
    refine Ultrafilter.mem_map.mpr (mem_of_superset hXD fun q hq ↦ ?_)
    obtain ⟨c, hc⟩ := hq.2.2.2.1
    exact mem_iUnion.mpr ⟨c, hc⟩
  obtain ⟨α, hαu⟩ := (theorem_contPos γu hne_u).2.mpr hpart_u
  have hαv : betaContentPos γv = singletonCompact α := by
    have hne_v : {t : SubstTuple A | t.2.2 ≠ []} ∈ γv :=
      Ultrafilter.mem_map.mpr (mem_of_superset hBaseMem fun q hq ↦ hq.2.2.1)
    rw [(theorem_contPos γv hne_v).1]
    intro Q hQ
    have h1 := ((theorem_contPos γu hne_u).1 α).mp hαu Q hQ
    exact Ultrafilter.mem_map.mpr (Ultrafilter.mem_map.mp h1)
  have hInU : L ∈ γu.map substWord := by
    dsimp only [γu]
    rw [Ultrafilter.map_map]
    exact Ultrafilter.mem_map.mpr (mem_of_superset hBaseMem fun q hq ↦ hq.2.2.2.2.2.1)
  have hNotInV : Lᶜ ∈ γv.map substWord := by
    dsimp only [γv]
    rw [Ultrafilter.map_map]
    exact Ultrafilter.mem_map.mpr (mem_of_superset hBaseMem fun q hq ↦ hq.2.2.2.2.2.2)
  have hEq : BlockProductEq (monoidsToLanguages V) A (γu.map substWord) (γv.map substWord) :=
    blockProductEq_iff.mpr ⟨u, v, γu, γv, α, hVid, hlam, hu2, hv2, hαu, hαv, rfl, rfl⟩
  exact (Ultrafilter.compl_mem_iff_notMem.mp hNotInV) ((hL _ _ hEq).mp hInU)

/-- Repaired `lemma:exhn` (`paper_long.tex:1061-1066`): for a nontrivial commutative variety `V`,
if `L` satisfies all equations in `BlockProductEq (monoidsToLanguages V) A` and `D` is a finite
partition contained in `swapRel L`, there exists a refined finite partition `D'` of `ℕ × ℕ` and a
single homomorphism `h : FreeMonoid A →* M` into `M ∈ V` such that for ALL equal-length words
`s, t : List A`, agreeing under `h` on every `D'`-slice implies `s ∈ L ↔ t ∈ L`. -/
theorem lemma_exhn {V : FiniteMonoidVariety} (hcomm : V.IsCommutative) (hnt : V.IsNontrivial)
    {A : Type} [Finite A] {L : Set (List A)}
    (hL : ∀ μ ν : Ultrafilter (List A),
      BlockProductEq (monoidsToLanguages V) A μ ν → (L ∈ μ ↔ L ∈ ν))
    (D : FinPartition (ℕ × ℕ))
    (hD : ∀ p q : ℕ × ℕ, D.partOf p = D.partOf q → (p, q) ∈ swapRel L) :
    ∃ (D' : FinPartition (ℕ × ℕ)) (M : Type) (_ : Monoid M) (_ : Finite M),
      V.mem M ∧ ∃ h : FreeMonoid A →* M,
        ∀ s t : List A, s.length = t.length →
          (∀ c : Fin D'.numParts,
            h (ofList (wordSlice s (D'.classSet c))) =
              h (ofList (wordSlice t (D'.classSet c)))) →
          (s ∈ L ↔ t ∈ L) := by
  classical
  have hperClass : ∀ c : Fin D.numParts,
      ∃ (K : ℕ) (h : HomV V A),
        ∀ (s t : List A) (hlen : s.length = t.length),
          K ≤ (posSlice s.length (D.classSet c)).length →
          (∀ i : Fin s.length, (i.1, s.length - 1 - i.1) ∉ D.classSet c →
            s[i.1] = t[i.1]'(hlen ▸ i.2)) →
          h.hom (ofList (wordSlice s (D.classSet c))) =
            h.hom (ofList (wordSlice t (D.classSet c))) →
          (s ∈ L ↔ t ∈ L) := by
    intro c
    obtain ⟨K, Mc, _, _, hMcV, hc, hspec⟩ := lemma_exPhn hcomm hL (P := D.classSet c)
      fun x hx y hy ↦ hD x y (((FinPartition.mem_classSet D c x).mp hx).trans
        ((FinPartition.mem_classSet D c y).mp hy).symm)
    refine ⟨K, ofFiniteMonoidHom hMcV hc, fun s t hlen hK hout heq ↦ ?_⟩
    exact hspec s t hlen hK hout ((ofFiniteMonoidHom_eq_iff hMcV hc _ _).mp heq)
  choose K_of h_of h_spec using hperClass
  -- Refine `D` by splitting each class `c` into `big` (`|posSlice m c| ≥ K_of c`) and
  -- `K_of c` singleton-per-length slices (`idxOf x = r`).
  let Idx := Σ c : Fin D.numParts, Option (Fin (K_of c))
  have _ : Fintype Idx := inferInstance
  let eIdx := Fintype.equivFin Idx
  let partIdx (x : ℕ × ℕ) : Idx :=
    let c := D.partOf x
    let sl := posSlice (x.1 + x.2 + 1) (D.classSet c)
    if hlt : sl.idxOf x < K_of c ∧ sl.length < K_of c then
      ⟨c, some ⟨sl.idxOf x, hlt.1⟩⟩
    else
      ⟨c, none⟩
  have hpart_fst : ∀ x : ℕ × ℕ, (partIdx x).1 = D.partOf x := fun x ↦ by
    dsimp only [partIdx]
    split_ifs <;> rfl
  have hopt_inj : ∀ {a b : Fin D.numParts} {u : Option (Fin (K_of a))} {v : Option (Fin (K_of b))},
      (⟨a, u⟩ : Idx) = ⟨b, v⟩ →
      (∀ r, u = some r → ∃ r', v = some r' ∧ r.1 = r'.1) ∧ (u = none → v = none) := by
    rintro a _ u v h
    cases h
    exact ⟨fun r hr ↦ ⟨r, hr, rfl⟩, id⟩
  let D' : FinPartition (ℕ × ℕ) :=
    { numParts := Fintype.card Idx
      partOf := fun x ↦ eIdx (partIdx x) }
  -- Build letter-distinguishing homomorphism into `A → N` using `V.IsNontrivial`.
  obtain ⟨N, _, _, hNV, n₀, hn₀_ne⟩ :
      ∃ (N : Type) (_ : Monoid N) (_ : Finite N), V.mem N ∧ ∃ n₀ : N, n₀ ≠ 1 := by
    obtain ⟨N, _, _, hNV, hntN⟩ := FiniteMonoidVariety.isNontrivial_iff.mp hnt
    obtain ⟨x, y, hxy⟩ := hntN.exists_pair_ne
    by_cases hx : x = 1
    · exact ⟨N, _, _, hNV, y, fun hy ↦ hxy (hx.trans hy.symm)⟩
    · exact ⟨N, _, _, hNV, x, hx⟩
  have hAN_V : V.mem (A → N) := V.mem_pi_finite (fun _ : A ↦ N) fun _ ↦ hNV
  let hLetter : FreeMonoid A →* (A → N) :=
    FreeMonoid.lift fun a x ↦ if x = a then n₀ else 1
  have hLetter_single : ∀ a b : A, hLetter (ofList [a]) = hLetter (ofList [b]) → a = b := by
    intro a b heq
    have h1 := congrFun heq a
    have ha : hLetter (ofList [a]) a = n₀ := by
      rw [show ofList [a] = of a from rfl]; simp [hLetter]
    have hb : hLetter (ofList [b]) a = if a = b then n₀ else 1 := by
      rw [show ofList [b] = of b from rfl]; simp [hLetter]
    rw [ha, hb] at h1
    by_contra hne
    simp only [hne, ↓reduceIte] at h1
    exact hn₀_ne h1
  let hLetterV : HomV V A := ofFiniteMonoidHom hAN_V hLetter
  -- Product of all `h_of c` and `hLetterV`.
  let hsAll : Option (Fin D.numParts) → HomV V A
    | none => hLetterV
    | some c => h_of c
  let hAll : HomV V A := prodHomV hsAll
  let _ : Monoid (Fin hAll.card) := hAll.instMonoid
  refine ⟨D', Fin hAll.card, hAll.instMonoid, inferInstance, hAll.memV, hAll.hom, ?_⟩
  intro s t hlen hagree
  -- Define hybrid words `w_k` (`k = 0..D'.numParts`): keep `s` on classes `< k`, take `t` on `≥ k`.
  let W (k : ℕ) : List A :=
    List.ofFn fun i : Fin s.length ↦
      if (D'.partOf (i.1, s.length - 1 - i.1)).1 < k then t[i.1]'(hlen ▸ i.2) else s[i.1]
  have hWlen : ∀ k : ℕ, (W k).length = s.length := fun k ↦ by simp [W]
  have hW0 : W 0 = s := by
    apply List.ext_getElem (hWlen 0)
    intro i hi1 hi2
    simp [W]
  have hWN : W D'.numParts = t := by
    apply List.ext_getElem ((hWlen _).trans hlen)
    intro i hi1 hi2
    simp [W]
  -- Prove each step `W k ∈ L ↔ W (k + 1) ∈ L` for `k < D'.numParts`.
  have hstep : ∀ k : ℕ, k < D'.numParts → (W k ∈ L ↔ W (k + 1) ∈ L) := by
    intro k hk
    let c' : Fin D'.numParts := ⟨k, hk⟩
    rcases hidx_eq : eIdx.symm c' with ⟨c, opt⟩
    have hc'_eq : eIdx ⟨c, opt⟩ = c' := by rw [← hidx_eq]; exact eIdx.apply_symm_apply c'
    cases opt with
    | none =>
      -- Big slice of class `c`: either empty at length `s.length`, or equals all of `D.classSet c`!
      by_cases hbig : K_of c ≤ (posSlice s.length (D.classSet c)).length
      · have hslice_eq : ∀ i : Fin s.length,
            (i.1, s.length - 1 - i.1) ∈ D'.classSet c' ↔
            (i.1, s.length - 1 - i.1) ∈ D.classSet c := by
          intro i
          rw [FinPartition.mem_classSet, FinPartition.mem_classSet]
          dsimp only [D']
          rw [← hc'_eq, eIdx.injective.eq_iff]
          constructor
          · intro hp
            exact (hpart_fst _).symm.trans (congrArg Sigma.fst hp)
          · intro hc_eq
            have hsum : i.1 + (s.length - 1 - i.1) + 1 = s.length := by omega
            dsimp only [partIdx]
            have hnotlt : ¬ ((posSlice (i.1 + (s.length - 1 - i.1) + 1)
                (D.classSet (D.partOf (i.1, s.length - 1 - i.1)))).idxOf
                  (i.1, s.length - 1 - i.1) < K_of (D.partOf (i.1, s.length - 1 - i.1)) ∧
                (posSlice (i.1 + (s.length - 1 - i.1) + 1)
                  (D.classSet (D.partOf (i.1, s.length - 1 - i.1)))).length <
                  K_of (D.partOf (i.1, s.length - 1 - i.1))) := by
              rw [hsum, hc_eq]
              omega
            simp only [hnotlt, ↓reduceDIte]
            revert hnotlt
            rw [hc_eq]
            intro _
            rfl
        have hW_out : ∀ i : Fin (W k).length,
            (i.1, (W k).length - 1 - i.1) ∉ D.classSet c →
            (W k)[i.1] = (W (k + 1))[i.1]'(lt_of_lt_of_eq i.2
              ((hWlen k).trans (hWlen (k + 1)).symm)) := by
          intro i hi
          have his : i.1 < s.length := hWlen k ▸ i.2
          have hi_notc' : (i.1, s.length - 1 - i.1) ∉ D'.classSet c' := fun h ↦
            hi (by simpa [hWlen] using (hslice_eq ⟨i.1, his⟩).mp h)
          have hne_k : (D'.partOf (i.1, s.length - 1 - i.1)).1 ≠ k := fun heq ↦
            hi_notc' ((FinPartition.mem_classSet D' c' _).mpr (Fin.ext heq))
          simp only [W, List.getElem_ofFn]
          have hiff_lt : (D'.partOf (i.1, s.length - 1 - i.1)).1 < k ↔
              (D'.partOf (i.1, s.length - 1 - i.1)).1 < k + 1 := by omega
          by_cases hlt : (D'.partOf (i.1, s.length - 1 - i.1)).1 < k
          · simp [hlt, hiff_lt.mp hlt]
          · simp [hlt, mt hiff_lt.mpr hlt]
        have hW_s : wordSlice (W k) (D.classSet c) = wordSlice s (D'.classSet c') := by
          refine wordSlice_congr (hWlen k) (fun i ↦ ?_) (fun i hi ↦ ?_)
          · simpa [hWlen] using (hslice_eq ⟨i.1, hWlen k ▸ i.2⟩).symm
          · have his : i.1 < s.length := hWlen k ▸ i.2
            have hc'i : D'.partOf (i.1, s.length - 1 - i.1) = c' :=
              (FinPartition.mem_classSet D' c' _).mp
                ((hslice_eq ⟨i.1, his⟩).mpr (by simpa [hWlen] using hi))
            simp only [W, List.getElem_ofFn, hc'i, c', lt_irrefl, ↓reduceIte]
        have hW_t : wordSlice (W (k + 1)) (D.classSet c) = wordSlice t (D'.classSet c') := by
          refine wordSlice_congr ((hWlen _).trans hlen) (fun i ↦ ?_) (fun i hi ↦ ?_)
          · simpa [hWlen] using (hslice_eq ⟨i.1, hWlen (k + 1) ▸ i.2⟩).symm
          · have his : i.1 < s.length := hWlen (k + 1) ▸ i.2
            have hc'i : D'.partOf (i.1, s.length - 1 - i.1) = c' :=
              (FinPartition.mem_classSet D' c' _).mp
                ((hslice_eq ⟨i.1, his⟩).mpr (by simpa [hWlen] using hi))
            simp only [W, List.getElem_ofFn, hc'i, c', Nat.lt_succ_self, ↓reduceIte]
        have hhom_eq : (h_of c).hom (ofList (wordSlice (W k) (D.classSet c))) =
            (h_of c).hom (ofList (wordSlice (W (k + 1)) (D.classSet c))) := by
          rw [hW_s, hW_t]
          exact prodHomV_eq_proj hsAll (hagree c') (some c)
        exact h_spec c (W k) (W (k + 1)) (by rw [hWlen, hWlen]) (by rw [hWlen]; exact hbig)
          hW_out hhom_eq
      · -- Small slice: `D'.classSet c'` has NO elements at length `s.length`, so `W k = W (k + 1)`!
        have hEq : W k = W (k + 1) := by
          apply List.ext_getElem (by rw [hWlen, hWlen])
          intro i hi1 hi2
          have his : i < s.length := hWlen k ▸ hi1
          have hne_k : (D'.partOf (i, s.length - 1 - i)).1 ≠ k := by
            intro heq
            have h1 : partIdx (i, s.length - 1 - i) = ⟨c, none⟩ := by
              have h2 : D'.partOf (i, s.length - 1 - i) = c' := Fin.ext heq
              rw [← hc'_eq] at h2
              exact eIdx.injective h2
            have hc_eq : D.partOf (i, s.length - 1 - i) = c :=
              (hpart_fst _).symm.trans (congrArg Sigma.fst h1)
            have hsum : i + (s.length - 1 - i) + 1 = s.length := by omega
            have hmem : (i, s.length - 1 - i) ∈ posSlice s.length (D.classSet c) :=
              mem_posSlice_iff.mpr ⟨his, rfl, (FinPartition.mem_classSet D c _).mpr hc_eq⟩
            have hidx_lt : (posSlice s.length (D.classSet c)).idxOf (i, s.length - 1 - i) <
                (posSlice s.length (D.classSet c)).length := List.idxOf_lt_length_of_mem hmem
            have hcond : (posSlice (i + (s.length - 1 - i) + 1)
                (D.classSet (D.partOf (i, s.length - 1 - i)))).idxOf (i, s.length - 1 - i) <
                  K_of (D.partOf (i, s.length - 1 - i)) ∧
                (posSlice (i + (s.length - 1 - i) + 1)
                  (D.classSet (D.partOf (i, s.length - 1 - i)))).length <
                  K_of (D.partOf (i, s.length - 1 - i)) := by
              rw [hsum, hc_eq]
              omega
            dsimp only [partIdx] at h1
            split_ifs at h1
            obtain ⟨_, hr', _⟩ := (hopt_inj h1).1 _ rfl
            cases hr'
          simp only [W, List.getElem_ofFn]
          have hiff_lt : (D'.partOf (i, s.length - 1 - i)).1 < k ↔
              (D'.partOf (i, s.length - 1 - i)).1 < k + 1 := by omega
          by_cases hlt : (D'.partOf (i, s.length - 1 - i)).1 < k
          · simp [hlt, hiff_lt.mp hlt]
          · simp [hlt, mt hiff_lt.mpr hlt]
        rw [hEq]
    | some r =>
      -- Singleton-per-length slice `(c, some r)`: at length `s.length`, at most 1 position belongs
      -- to `D'.classSet c'`, so `hLetter` agreement forces `s[i] = t[i]`, hence `W k = W (k + 1)`!
      have huniq : ∀ i j : Fin s.length,
          (i.1, s.length - 1 - i.1) ∈ D'.classSet c' →
          (j.1, s.length - 1 - j.1) ∈ D'.classSet c' → i = j := by
        intro i j hi hj
        rw [FinPartition.mem_classSet] at hi hj
        dsimp only [D'] at hi hj
        rw [← hc'_eq] at hi hj
        have hpi : partIdx (i.1, s.length - 1 - i.1) = ⟨c, some r⟩ := eIdx.injective hi
        have hpj : partIdx (j.1, s.length - 1 - j.1) = ⟨c, some r⟩ := eIdx.injective hj
        have hci : D.partOf (i.1, s.length - 1 - i.1) = c :=
          (hpart_fst _).symm.trans (congrArg Sigma.fst hpi)
        have hcj : D.partOf (j.1, s.length - 1 - j.1) = c :=
          (hpart_fst _).symm.trans (congrArg Sigma.fst hpj)
        have hsumi : i.1 + (s.length - 1 - i.1) + 1 = s.length := by omega
        have hsumj : j.1 + (s.length - 1 - j.1) + 1 = s.length := by omega
        dsimp only [partIdx] at hpi hpj
        split_ifs at hpi with hci_lt
        · split_ifs at hpj with hcj_lt
          · have hri :
                (posSlice s.length (D.classSet c)).idxOf (i.1, s.length - 1 - i.1) = r.1 := by
              obtain ⟨r', hr', hval⟩ := (hopt_inj hpi).1 _ rfl
              cases Option.some.inj hr'
              simpa [hsumi, hci] using hval
            have hrj :
                (posSlice s.length (D.classSet c)).idxOf (j.1, s.length - 1 - j.1) = r.1 := by
              obtain ⟨r', hr', hval⟩ := (hopt_inj hpj).1 _ rfl
              cases Option.some.inj hr'
              simpa [hsumj, hcj] using hval
            have hmemi : (i.1, s.length - 1 - i.1) ∈ posSlice s.length (D.classSet c) :=
              mem_posSlice_iff.mpr ⟨i.2, rfl, (FinPartition.mem_classSet D c _).mpr hci⟩
            have hmemj : (j.1, s.length - 1 - j.1) ∈ posSlice s.length (D.classSet c) :=
              mem_posSlice_iff.mpr ⟨j.2, rfl, (FinPartition.mem_classSet D c _).mpr hcj⟩
            have hgi := List.getElem_idxOf (List.idxOf_lt_length_of_mem hmemi)
            have hgj := List.getElem_idxOf (List.idxOf_lt_length_of_mem hmemj)
            have hpair_eq : (i.1, s.length - 1 - i.1) = (j.1, s.length - 1 - j.1) := by
              rw [← hgi, ← hgj]
              congr 1
              rw [hri, hrj]
            exact Fin.ext (congrArg Prod.fst hpair_eq)
          · exact nomatch (hopt_inj hpj).2 rfl
        · exact nomatch (hopt_inj hpi).2 rfl
      have hEq : W k = W (k + 1) := by
        apply List.ext_getElem (by rw [hWlen, hWlen])
        intro i hi1 hi2
        have his : i < s.length := hWlen k ▸ hi1
        simp only [W, List.getElem_ofFn]
        by_cases hkc : (D'.partOf (i, s.length - 1 - i)).1 = k
        · have hi_mem : (i, s.length - 1 - i) ∈ D'.classSet c' :=
            (FinPartition.mem_classSet D' c' _).mpr (Fin.ext hkc)
          have hws : wordSlice s (D'.classSet c') = [s[i]] :=
            wordSlice_eq_singleton_of_unique ⟨i, his⟩ fun j ↦
              ⟨fun hj ↦ huniq j ⟨i, his⟩ hj hi_mem, fun h ↦ h ▸ hi_mem⟩
          have hwt : wordSlice t (D'.classSet c') = [t[i]'(hlen ▸ his)] :=
            wordSlice_eq_singleton_of_unique ⟨i, hlen ▸ his⟩ fun j ↦
              ⟨fun hj ↦ Fin.ext (congrArg (fun x : Fin s.length ↦ x.1)
                  (huniq ⟨j.1, hlen.symm ▸ j.2⟩ ⟨i, his⟩ (by simpa [hlen] using hj) hi_mem)),
                fun h ↦ by subst h; simpa [hlen] using hi_mem⟩
          have hle_eq : hLetter (ofList [s[i]]) = hLetter (ofList [t[i]'(hlen ▸ his)]) := by
            rw [← hws, ← hwt]
            exact (ofFiniteMonoidHom_eq_iff hAN_V hLetter _ _).mp
              (prodHomV_eq_proj hsAll (hagree c') none)
          have hst_eq : s[i] = t[i]'(hlen ▸ his) := hLetter_single _ _ hle_eq
          simp [hkc, hst_eq]
        · have hiff_lt : (D'.partOf (i, s.length - 1 - i)).1 < k ↔
              (D'.partOf (i, s.length - 1 - i)).1 < k + 1 := by omega
          by_cases hlt : (D'.partOf (i, s.length - 1 - i)).1 < k
          · simp [hlt, hiff_lt.mp hlt]
          · simp [hlt, mt hiff_lt.mpr hlt]
      rw [hEq]
  have hchain : ∀ k : ℕ, k ≤ D'.numParts → (W 0 ∈ L ↔ W k ∈ L) := by
    intro k
    induction k with
    | zero => intro _; exact Iff.rfl
    | succ k ih =>
      intro hk
      exact (ih (Nat.le_of_succ_le hk)).trans (hstep k hk)
  rw [← hW0, ← hWN]
  exact hchain D'.numParts le_rfl

/-- Completeness Theorem (`paper_long.tex:1091-1093`): for any nontrivial commutative variety `V`
and finite alphabet `A`, if a language `L ⊆ A*` satisfies all equations in
`BlockProductEq (monoidsToLanguages V) A`, then `L ∈ (monoidsToLanguages V ⊡ P_arb)_A`. -/
theorem blockProduct_completeness {V : FiniteMonoidVariety} (hcomm : V.IsCommutative)
    (hnt : V.IsNontrivial) {A : Type} [Finite A] {L : Set (List A)}
    (hL : ∀ μ ν : Ultrafilter (List A),
      BlockProductEq (monoidsToLanguages V) A μ ν → (L ∈ μ ↔ L ∈ ν)) :
    L ∈ blockProduct (monoidsToLanguages V) A := by
  classical
  obtain ⟨D0, hD0⟩ := lemma_finIndex (fun a b ↦ satisfiesBlockProductEqOfId_comm hcomm hL a b)
  obtain ⟨D, M, _, _, hMV, h, hdet⟩ := lemma_exhn hcomm hnt hL D0 hD0
  let B := blockProduct (monoidsToLanguages V) A
  -- Helper (`paper_long.tex:1096-1107`): `{w | h(w[P]) = m} ∈ B` for every `P ⊆ ℕ²` and `m ∈ M`.
  have hslice_mem : ∀ (P : Set (ℕ × ℕ)) (m : M),
      {w : List A | h (ofList (wordSlice w P)) = m} ∈ B := by
    intro P m
    let DP : FinPartition (ℕ × ℕ) :=
      ⟨2, fun x ↦ if x ∈ P then ⟨0, by omega⟩ else ⟨1, by omega⟩⟩
    let φ : FreeMonoid (A × Fin 2) →* M :=
      FreeMonoid.lift fun p ↦ if p.2.1 = 0 then h (of p.1) else 1
    have hS : (φ ∘ ofList) ⁻¹' {m} ∈ (monoidsToLanguages V).langs (A × Fin 2) :=
      mem_monoidsToLanguages_langs.mpr
        (FiniteMonoidVariety.recognizedBy_iff.mpr ⟨M, _, _, hMV, φ, {m}, rfl⟩)
    have hEq : (natTransduction DP) ⁻¹' ((φ ∘ ofList) ⁻¹' {m}) =
        {w : List A | h (ofList (wordSlice w P)) = m} := by
      have hfold_list : ∀ {k : ℕ} (f : Fin k → A × Fin 2),
          φ (ofList (List.ofFn f)) =
            (List.finRange k).foldr
              (fun j acc ↦ (if (f j).2.1 = 0 then h (of (f j).1) else 1) * acc) 1 := by
        intro k
        induction k with
        | zero => intro f; simp
        | succ k ih =>
          intro f
          have ih' := ih (fun i ↦ f i.succ)
          rw [List.ofFn_succ,
            show ofList (f 0 :: List.ofFn fun i ↦ f i.succ) =
              of (f 0) * ofList (List.ofFn fun i ↦ f i.succ) from rfl,
            map_mul, ih', List.finRange_succ, List.foldr_cons, List.foldr_map]
          simp [φ]
      have hfilt_fold : ∀ {k : ℕ} (l : List (Fin k)) (g : Fin k → A) (q : Fin k → Bool),
          l.foldr (fun j acc ↦ (if q j then h (of (g j)) else 1) * acc) 1 =
            h (ofList ((l.filter q).map g)) := by
        intro k l g q
        induction l with
        | nil => simp
        | cons a tl ih =>
          simp only [List.foldr_cons, List.filter_cons]
          cases q a
          · simp only [Bool.false_eq_true, ↓reduceIte, one_mul, ih]
          · simp only [↓reduceIte, List.map_cons]
            rw [show ofList (g a :: (tl.filter q).map g) =
              of (g a) * ofList ((tl.filter q).map g) from rfl, map_mul, ih]
      ext w
      simp only [mem_preimage, Function.comp_apply, mem_singleton_iff]
      have hnat : natTransduction DP w =
          List.ofFn fun i : Fin w.length ↦ (w[i.1], DP.partOf (i.1, w.length - 1 - i.1)) := by
        apply List.ext_getElem (by simp)
        intro i hi1 hi2
        rw [getElem_natTransduction, List.getElem_ofFn]
      rw [hnat, hfold_list]
      have hrew : (List.finRange w.length).foldr
            (fun j acc ↦ (if (DP.partOf (j.1, w.length - 1 - j.1)).1 = 0 then h (of w[j.1]) else 1)
              * acc) 1 =
          (List.finRange w.length).foldr
            (fun j acc ↦ (if decide ((j.1, w.length - 1 - j.1) ∈ P) then h (of w[j.1]) else 1)
              * acc) 1 := by
        congr 1; funext j acc
        by_cases hj : (j.1, w.length - 1 - j.1) ∈ P <;> simp [DP, hj]
      rw [hrew, hfilt_fold, ← wordSlice_eq_map_filter_finRange]
      exact Iff.rfl
    rw [← hEq]
    exact preimage_natTransduction_mem_blockProduct DP hS
  -- Partition `ℕ` by the finite signature `sig n : (Fin D.numParts → M) → Bool`.
  have _ : Fintype M := Fintype.ofFinite M
  let Tup := Fin D.numParts → M
  let Sig := Tup → Bool
  let sig (n : ℕ) : Sig := fun tup ↦
    decide (∃ w : List A, w.length = n ∧
      (∀ c : Fin D.numParts, h (ofList (wordSlice w (D.classSet c))) = tup c) ∧ w ∈ L)
  have hLeq : L = ⋃ F : Sig,
      {w : List A | w.length ∈ {n | sig n = F}} ∩
        ⋃ tup ∈ {tup : Tup | F tup = true},
          ⋂ c : Fin D.numParts, {w : List A | h (ofList (wordSlice w (D.classSet c))) = tup c} := by
    ext w
    simp only [mem_iUnion, mem_inter_iff, mem_iInter]
    constructor
    · intro hwL
      refine ⟨sig w.length, rfl, fun c ↦ h (ofList (wordSlice w (D.classSet c))), ?_,
        fun _ ↦ rfl⟩
      change sig w.length (fun c ↦ h (ofList (wordSlice w (D.classSet c)))) = true
      exact decide_eq_true ⟨w, rfl, fun _ ↦ rfl, hwL⟩
    · rintro ⟨F, hsig, tup, hFtup, htup_eq⟩
      change sig w.length = F at hsig
      change F tup = true at hFtup
      rw [← hsig] at hFtup
      obtain ⟨w', hw'len, hw'tup, hw'L⟩ := of_decide_eq_true hFtup
      exact (hdet w w' hw'len.symm fun c ↦ (htup_eq c).trans (hw'tup c).symm).mpr hw'L
  rw [hLeq]
  have hterm : ∀ F : Sig,
      ({w : List A | w.length ∈ {n | sig n = F}} ∩
        ⋃ tup ∈ {tup : Tup | F tup = true},
          ⋂ c : Fin D.numParts,
            {w : List A | h (ofList (wordSlice w (D.classSet c))) = tup c}) ∈ B := by
    intro F
    refine B.inf_mem (lengthLang_mem_blockProduct hnt _) ?_
    have hinner : ∀ tup ∈ {tup : Tup | F tup = true},
        (⋂ c : Fin D.numParts,
          {w : List A | h (ofList (wordSlice w (D.classSet c))) = tup c}) ∈ B := fun tup _ ↦ by
      have := B.iInf_mem fun c ↦ hslice_mem (D.classSet c) (tup c)
      simpa only [Set.iInf_eq_iInter] using this
    have := B.biSup_mem (Set.toFinite _) hinner
    simpa only [Set.iSup_eq_iUnion] using this
  have := B.iSup_mem hterm
  simpa only [Set.iSup_eq_iUnion] using this

/-- Theorem `thm:main` (`paper_long.tex:707-718`): for every nontrivial commutative variety of
finite monoids `V` and every finite alphabet `A`, the Boolean algebra `(monoidsToLanguages V ⊡
P_arb)_A` is precisely the Boolean subalgebra defined by the ultrafilter equations
`BlockProductEq (monoidsToLanguages V) A`. -/
theorem theorem_main {V : FiniteMonoidVariety} (hcomm : V.IsCommutative) (hnt : V.IsNontrivial)
    (A : Type) [Finite A] :
    booleanSubalgebraOfEquations {p | BlockProductEq (monoidsToLanguages V) A p.1 p.2} =
      blockProduct (monoidsToLanguages V) A := by
  apply le_antisymm
  · intro L hL
    rw [mem_booleanSubalgebraOfEquations_iff] at hL
    exact blockProduct_completeness hcomm hnt fun μ ν hEq ↦
      langSatisfiesEq_iff.mp (hL (μ, ν) hEq)
  · intro L hL
    rw [mem_booleanSubalgebraOfEquations_iff]
    rintro ⟨μ, ν⟩ hEq
    exact (satisfiesEq_iff _ _ _).mp (blockProduct_soundness hcomm hEq) L hL

/-- Pointwise form of Theorem `thm:main` (`paper_long.tex:707-718`): a language `L ⊆ A*` belongs
to `(monoidsToLanguages V ⊡ P_arb)_A` iff it satisfies every equation in
`BlockProductEq (monoidsToLanguages V) A`. -/
theorem mem_blockProduct_iff_satisfiesBlockProductEq {V : FiniteMonoidVariety}
    (hcomm : V.IsCommutative) (hnt : V.IsNontrivial) {A : Type} [Finite A] (L : Set (List A)) :
    L ∈ blockProduct (monoidsToLanguages V) A ↔
      ∀ μ ν : Ultrafilter (List A),
        BlockProductEq (monoidsToLanguages V) A μ ν → (L ∈ μ ↔ L ∈ ν) := by
  rw [← theorem_main hcomm hnt A, mem_booleanSubalgebraOfEquations_iff]
  constructor
  · intro h μ ν hEq
    exact langSatisfiesEq_iff.mp (h (μ, ν) hEq)
  · rintro h ⟨μ, ν⟩ hEq
    exact langSatisfiesEq_iff.mpr (h μ ν hEq)

/-- Circuit-class form of Theorem `thm:main` (`paper_long.tex:707-718`, combining `theorem_main`
and `lem_taucircuit_iff`): when `V` is commutative and satisfies `HasNonInvolution`, a language
`L ⊆ A*` is recognized by a constant-size circuit family over `baseOfVariety (monoidsToLanguages V)`
iff it satisfies every equation in `BlockProductEq (monoidsToLanguages V) A`. -/
theorem mem_constSizeCircuits_iff_satisfiesBlockProductEq {V : FiniteMonoidVariety}
    (hcomm : V.IsCommutative) (hni : V.HasNonInvolution) {A : Type} [Finite A]
    (L : Set (List A)) :
    L ∈ InConstSizeCircuits A (baseOfVariety (monoidsToLanguages V)) ↔
      ∀ μ ν : Ultrafilter (List A),
        BlockProductEq (monoidsToLanguages V) A μ ν → (L ∈ μ ↔ L ∈ ν) := by
  rw [lem_taucircuit_iff hcomm hni]
  exact mem_blockProduct_iff_satisfiesBlockProductEq hcomm
    (FiniteMonoidVariety.IsNontrivial.of_hasNonInvolution hni) L

/-- Counterexample showing `V.IsNontrivial` is necessary for Completeness / `thm:main`
(`paper_long.tex:707, 1091`): on the trivial variety `varTriv`, the singleton language `{[]}`
satisfies every equation in `BlockProductEq (monoidsToLanguages varTriv) Bool` (since `substWord`
preserves word length), yet `{[]} ∉ (monoidsToLanguages varTriv ⊡ P_arb)_Bool`. -/
theorem theorem_main_trivial_variety_counterexample :
    (∀ μ ν : Ultrafilter (List Bool),
      BlockProductEq (monoidsToLanguages varTriv) Bool μ ν →
        (({[]} : Set (List Bool)) ∈ μ ↔ ({[]} : Set (List Bool)) ∈ ν)) ∧
    ({[]} : Set (List Bool)) ∉ blockProduct (monoidsToLanguages varTriv) Bool := by
  constructor
  · intro μ ν hEq
    obtain ⟨_, _, γu, γv, _, _, hlam, _, _, _, _, rfl, rfl⟩ := blockProductEq_iff.mp hEq
    have hlen_pre : ∀ (γ : Ultrafilter (SubstTuple Bool)),
        ({[]} : Set (List Bool)) ∈ γ.map substWord ↔
          {q : List Bool × ℕ × List (ℕ × ℕ) | q.1 = []} ∈ γ.map lenPresMap := by
      intro γ
      simp only [Ultrafilter.mem_map]
      have hset : substWord ⁻¹' ({[]} : Set (List Bool)) =
          lenPresMap ⁻¹' {q : List Bool × ℕ × List (ℕ × ℕ) | q.1 = []} := by
        ext ⟨w, s, p⟩
        simp only [mem_preimage, mem_singleton_iff, lenPresMap_eq]
        change substWord (w, s, p) = [] ↔ w = []
        rw [← List.length_eq_zero_iff, ← List.length_eq_zero_iff, length_substWord]
      rw [hset]
    rw [hlen_pre γu, hlen_pre γv, hlam]
  · -- Every language in `blockProduct (monoidsToLanguages varTriv) Bool` is `∅` or `univ`.
    let Btriv : BooleanSubalgebra (Set (List Bool)) :=
      { carrier := {L | L = ∅ ∨ L = univ}
        supClosed' := by
          rintro L₁ (rfl | rfl) L₂ (rfl | rfl) <;> simp
        infClosed' := by
          rintro L₁ (rfl | rfl) L₂ (rfl | rfl) <;> simp
        compl_mem' := by
          rintro L (rfl | rfl) <;> simp
        bot_mem' := Or.inl rfl }
    have hle : blockProduct (monoidsToLanguages varTriv) Bool ≤ Btriv := by
      rw [blockProduct_le_iff]
      intro D S hS
      obtain ⟨M, _, _, hM, φ, K, rfl⟩ :=
        FiniteMonoidVariety.recognizedBy_iff.mp (mem_monoidsToLanguages_langs.mp hS)
      have _ : Subsingleton M := mem_varTriv_iff.mp hM
      by_cases hK : K.Nonempty
      · right
        ext w
        obtain ⟨m, hm⟩ := hK
        simp only [mem_preimage, Function.comp_apply, mem_univ, iff_true]
        rw [Subsingleton.elim (φ (ofList (natTransduction D w))) m]
        exact hm
      · left
        rw [Set.not_nonempty_iff_eq_empty] at hK
        simp [hK]
    intro hmem
    rcases hle hmem with hemp | huniv
    · exact absurd (show ([] : List Bool) ∈ (∅ : Set (List Bool)) from hemp ▸ rfl) id
    · have h1 : [true] ∈ ({[]} : Set (List Bool)) := huniv.symm ▸ trivial
      have h2 : [true] = ([] : List Bool) := mem_singleton_iff.mp h1
      cases h2

/-- Unconditional joint non-vacuity witness for the main theorems of this formalization:
concrete intended-domain varieties (`varJ1`, `varGCom`, `varJ1JoinGCom`, `varCom`), languages
(`langAnd`, `langParity`), circuits, separating block-product equations with `μ ≠ ν`, and
nontrivial swap-relation partitions simultaneously satisfy all theorem hypotheses. -/
theorem main_theorems_nonvacuity :
    (varJ1.IsCommutative ∧ varJ1.IsNontrivial ∧ varJ1.HasNonInvolution) ∧
    (varGCom.IsCommutative ∧ varGCom.IsNontrivial ∧ varGCom.HasNonInvolution) ∧
    (varCom.IsCommutative ∧ varCom.IsNontrivial ∧ varCom.HasNonInvolution) ∧
    langAnd ∈ InConstSizeCircuits Bool (baseOfVariety (monoidsToLanguages varJ1)) ∧
    langParity ∈ InConstSizeCircuits Bool (baseOfVariety (monoidsToLanguages varGCom)) ∧
    (∃ μ ν : Ultrafilter (List Bool),
      BlockProductEq (monoidsToLanguages varJ1) Bool μ ν ∧ μ ≠ ν) ∧
    (∃ D : FinPartition (ℕ × ℕ), 2 ≤ D.numParts ∧
      ∀ p q : ℕ × ℕ, D.partOf p = D.partOf q → (p, q) ∈ swapRel langAnd) := by
  refine ⟨⟨varJ1_isCommutative,
      FiniteMonoidVariety.IsNontrivial.of_hasNonInvolution varJ1_hasNonInvolution,
      varJ1_hasNonInvolution⟩,
    ⟨varGCom_isCommutative,
      FiniteMonoidVariety.IsNontrivial.of_hasNonInvolution varGCom_hasNonInvolution,
      varGCom_hasNonInvolution⟩,
    ⟨varCom_isCommutative,
      FiniteMonoidVariety.IsNontrivial.of_hasNonInvolution varCom_hasNonInvolution,
      varCom_hasNonInvolution⟩, ?_, ?_, ?_, ?_⟩
  · rw [lem_taucircuit_iff varJ1_isCommutative varJ1_hasNonInvolution]
    exact langAnd_mem_blockProduct_varJ1
  · rw [lem_taucircuit_iff varGCom_isCommutative varGCom_hasNonInvolution]
    exact langParity_mem_blockProduct_varGCom
  · by_contra hno
    push Not at hno
    apply langParity_notMem_blockProduct_varJ1
    rw [mem_blockProduct_iff_satisfiesBlockProductEq varJ1_isCommutative
      (FiniteMonoidVariety.IsNontrivial.of_hasNonInvolution varJ1_hasNonInvolution)]
    intro μ ν hEq
    rw [hno μ ν hEq]
  · refine ⟨⟨2, fun x ↦ if x.1 = 0 then ⟨0, by omega⟩ else ⟨1, by omega⟩⟩, le_rfl, ?_⟩
    intro p q _
    rw [mem_swapRel_iff]
    by_cases hsum : p.1 + p.2 = q.1 + q.2
    · right
      intro w hwlen
      rw [mem_langAnd_iff, mem_langAnd_iff]
      have hp : p.1 < w.length := by omega
      have hq : q.1 < w.length := by omega
      constructor
      · intro hall b hb
        rw [List.mem_iff_getElem] at hb
        obtain ⟨k, hk, rfl⟩ := hb
        have hkw : k < w.length := by simpa using hk
        rw [getElem_swapWord hp hq hkw]
        split_ifs <;> exact hall _ (List.getElem_mem _)
      · intro hall b hb
        rw [List.mem_iff_getElem] at hb
        obtain ⟨k, hk, rfl⟩ := hb
        have h1 := swapWord_swapWord w p.1 q.1
        have hget : w[k] = (swapWord (swapWord w p.1 q.1) p.1 q.1)[k]'(by simp [h1, hk]) := by
          simp [h1]
        have hkw : k < (swapWord w p.1 q.1).length := by simpa using hk
        rw [hget, getElem_swapWord (by simpa using hp) (by simpa using hq) hkw]
        split_ifs <;> exact hall _ (List.getElem_mem _)
    · exact Or.inl hsum

end CompletenessProof

end Papers.arxiv_1510_04849
