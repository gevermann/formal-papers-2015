module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucius Gregory Meredith, "Linear Types Can
   Change the Blockchain", arXiv:1506.01001, https://arxiv.org/abs/1506.01001. Original paper
   copyright (c) 2015 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1506_01001.SemTypedCore

/-! # Semantic Typing: Additive Choice and Exponential Rules

Proves biorthogonal semantic validity for the additive choice box (`[With]`) and all four
exponential rules (`[Storage]`, `[Disposal]`, `[Contraction]`, and the coinductive
`[Replication]` box) of Meredith's linear-logic blockchain scripting language
(`arXiv:1506.01001`, Appendix Section 4; Abramsky 1993, §7).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_1506_01001

open Cslib.Logic.CLL
open Cslib.Logic.CLL.Proposition

section SemTypedBoxes

variable {α Coin : Type*} [DecidableEq α]

/-- Semantic validity of `[With]` (additive choice box). -/
theorem semTyped_with [Infinite α] {xs : List (Addr α)} {t u : Expr α Coin}
    {A B : Proposition Coin} {esL esR : List (Expr α Coin)}
    {tsL tsR : List (Expr α Coin × Expr α Coin)} {Gs : List (Proposition Coin)}
    (hlenL : esL.length = Gs.length) (hlenR : esR.length = Gs.length)
    (hlenX : xs.length = Gs.length) (hnd : xs.Nodup)
    (hsafeL : BoxSafe xs.toFinset ∅
      (judgAllAddrs ((t, A) :: esL.zip Gs) (Multiset.ofList (tsL.map Txn.ofPair)))
      (judgBoxAddrs ((t, A) :: esL.zip Gs) (Multiset.ofList (tsL.map Txn.ofPair))))
    (hsafeR : BoxSafe xs.toFinset ∅
      (judgAllAddrs ((u, B) :: esR.zip Gs) (Multiset.ofList (tsR.map Txn.ofPair)))
      (judgBoxAddrs ((u, B) :: esR.zip Gs) (Multiset.ofList (tsR.map Txn.ofPair))))
    (π : List Bool)
    (ihL : SemTyped (renamePathCtx π ((t, A) :: esL.zip Gs))
      (renamePathMultiset π (Multiset.ofList (tsL.map Txn.ofPair))))
    (ihR : SemTyped (renamePathCtx π ((u, B) :: esR.zip Gs))
      (renamePathMultiset π (Multiset.ofList (tsR.map Txn.ofPair)))) :
    SemTyped
      (renamePathCtx π ((.choose xs t esL tsL u esR tsR, A & B) :: (xs.map Expr.addr).zip Gs))
      (renamePathMultiset π 0) := by
  refine SemTyped.intro fun cs hct hpw hsafe ↦ ?_
  simp only [renamePathCtx_cons, List.map_cons] at hct
  cases hct with
  | @cons c₀ _ cs' _ hc₀ hct' =>
    rw [List.pairwise_cons] at hpw
    let xs' := xs.map (Addr.renamePath π)
    let esL' := esL.map (Expr.renamePath π)
    let esR' := esR.map (Expr.renamePath π)
    let tsL' := tsL.map fun p ↦ (p.1.renamePath π, p.2.renamePath π)
    let tsR' := tsR.map fun p ↦ (p.1.renamePath π, p.2.renamePath π)
    have hlenX' : xs'.length = Gs.length := by simp [xs', hlenX]
    have hlenL' : esL'.length = Gs.length := by simp [esL', hlenL]
    have hlenR' : esR'.length = Gs.length := by simp [esR', hlenR]
    have hnd' : xs'.Nodup := hnd.map (Addr.renamePath_injective π)
    have hct_Gs : CompListTyped cs' (Gs.map Proposition.dual) := by
      have heq_map : (renamePathCtx π ((xs.map Expr.addr).zip Gs)).map (fun p ↦ p.2⫠) =
          Gs.map Proposition.dual := by
        rw [map_snd_renamePathCtx, map_snd_zip_dual (by simp [hlenX])]
      rwa [heq_map] at hct'
    have hlen_cs' : cs'.length = Gs.length := by
      simpa using hct_Gs.length_eq
    let d : Comp α Coin := (.choose xs' (t.renamePath π) esL' tsL' (u.renamePath π) esR' tsR',
      compListSum cs' + zipTxns (xs'.map Expr.addr) (cs'.map Prod.fst))
    have hctx_zip_eq : (renamePathCtx π ((xs.map Expr.addr).zip Gs)).map Prod.fst =
        xs'.map Expr.addr := by
      rw [map_fst_renamePathCtx, map_fst_zip_eq (by simp [hlenX])]
      simp [xs', List.map_map]
    have hlen_ctx_cs' : (renamePathCtx π ((xs.map Expr.addr).zip Gs)).length = cs'.length := by
      have := congrArg List.length hctx_zip_eq
      simpa [xs', hlenX, hlen_cs'] using this
    have hdA : d.allAddrs = judgAllAddrs
        (renamePathCtx π ((.choose xs t esL tsL u esR tsR, A & B) :: (xs.map Expr.addr).zip Gs))
        (renamePathMultiset π 0) ∪ compListAllAddrs cs' := by
      have hclose := comp_allAddrs_close
        (.choose xs' (t.renamePath π) esL' tsL' (u.renamePath π) esR' tsR') (A & B)
        (renamePathCtx π ((xs.map Expr.addr).zip Gs)) (renamePathMultiset π 0) cs' hlen_ctx_cs'
      simpa [d, hctx_zip_eq, Expr.renamePath_choose, xs', esL', esR', tsL', tsR'] using hclose
    have hdB : d.boxAddrs = judgBoxAddrs
        (renamePathCtx π ((.choose xs t esL tsL u esR tsR, A & B) :: (xs.map Expr.addr).zip Gs))
        (renamePathMultiset π 0) ∪ compListBoxAddrs cs' := by
      have hclose := comp_boxAddrs_close
        (.choose xs' (t.renamePath π) esL' tsL' (u.renamePath π) esR' tsR') (A & B)
        (renamePathCtx π ((xs.map Expr.addr).zip Gs)) (renamePathMultiset π 0) cs' hlen_ctx_cs'
      simpa [d, hctx_zip_eq, Expr.renamePath_choose, xs', esL', esR', tsL', tsR'] using hclose
    have hsubLA : judgAllAddrs (renamePathCtx π ((t, A) :: esL.zip Gs))
        (renamePathMultiset π (Multiset.ofList (tsL.map Txn.ofPair))) ⊆
        judgAllAddrs (renamePathCtx π ((.choose xs t esL tsL u esR tsR, A & B) ::
          (xs.map Expr.addr).zip Gs)) (renamePathMultiset π 0) := by
      intro y hy
      rw [judgAllAddrs_renamePath] at hy ⊢
      rcases Finset.mem_image.mp hy with ⟨z, hz, rfl⟩
      apply Finset.mem_image_of_mem
      simp only [judgAllAddrs_eq, ctxAllAddrs_cons, ctxAllAddrs_zip_eq _ _ hlenL,
        Expr.allAddrs_choose, multisetAllAddrs_ofList_pairs, multisetAllAddrs_zero,
        Finset.union_empty, Finset.mem_union] at hz ⊢
      tauto
    have hsubLB : judgBoxAddrs (renamePathCtx π ((t, A) :: esL.zip Gs))
        (renamePathMultiset π (Multiset.ofList (tsL.map Txn.ofPair))) ⊆
        judgBoxAddrs (renamePathCtx π ((.choose xs t esL tsL u esR tsR, A & B) ::
          (xs.map Expr.addr).zip Gs)) (renamePathMultiset π 0) := by
      intro y hy
      rw [judgBoxAddrs_renamePath] at hy ⊢
      rcases Finset.mem_image.mp hy with ⟨z, hz, rfl⟩
      apply Finset.mem_image_of_mem
      simp only [judgBoxAddrs_eq, ctxBoxAddrs_cons, ctxBoxAddrs_zip_eq _ _ hlenL,
        Expr.boxAddrs_choose, multisetBoxAddrs_ofList_pairs, multisetBoxAddrs_zero,
        Finset.union_empty, Finset.mem_union] at hz ⊢
      tauto
    have hsubRA : judgAllAddrs (renamePathCtx π ((u, B) :: esR.zip Gs))
        (renamePathMultiset π (Multiset.ofList (tsR.map Txn.ofPair))) ⊆
        judgAllAddrs (renamePathCtx π ((.choose xs t esL tsL u esR tsR, A & B) ::
          (xs.map Expr.addr).zip Gs)) (renamePathMultiset π 0) := by
      intro y hy
      rw [judgAllAddrs_renamePath] at hy ⊢
      rcases Finset.mem_image.mp hy with ⟨z, hz, rfl⟩
      apply Finset.mem_image_of_mem
      simp only [judgAllAddrs_eq, ctxAllAddrs_cons, ctxAllAddrs_zip_eq _ _ hlenR,
        Expr.allAddrs_choose, multisetAllAddrs_ofList_pairs, multisetAllAddrs_zero,
        Finset.union_empty, Finset.mem_union] at hz ⊢
      tauto
    have hsubRB : judgBoxAddrs (renamePathCtx π ((u, B) :: esR.zip Gs))
        (renamePathMultiset π (Multiset.ofList (tsR.map Txn.ofPair))) ⊆
        judgBoxAddrs (renamePathCtx π ((.choose xs t esL tsL u esR tsR, A & B) ::
          (xs.map Expr.addr).zip Gs)) (renamePathMultiset π 0) := by
      intro y hy
      rw [judgBoxAddrs_renamePath] at hy ⊢
      rcases Finset.mem_image.mp hy with ⟨z, hz, rfl⟩
      apply Finset.mem_image_of_mem
      simp only [judgBoxAddrs_eq, ctxBoxAddrs_cons, ctxBoxAddrs_zip_eq _ _ hlenR,
        Expr.boxAddrs_choose, multisetBoxAddrs_ofList_pairs, multisetBoxAddrs_zero,
        Finset.union_empty, Finset.mem_union] at hz ⊢
      tauto
    have hxs'_sub_j : xs'.toFinset ⊆
        judgAllAddrs (renamePathCtx π ((.choose xs t esL tsL u esR tsR, A & B) ::
          (xs.map Expr.addr).zip Gs)) (renamePathMultiset π 0) := by
      intro y hy
      simp only [xs', list_toFinset_map_renamePath] at hy
      rw [judgAllAddrs_renamePath]
      rcases Finset.mem_image.mp hy with ⟨z, hz, rfl⟩
      apply Finset.mem_image_of_mem
      simp only [judgAllAddrs_eq, ctxAllAddrs_cons, Expr.allAddrs_choose, Finset.mem_union]
      tauto
    simp only [compListAllAddrs_cons, compListBoxAddrs_cons] at hsafe
    have hsafe_j_cs' := hsafe.mono (Finset.Subset.refl _) (Finset.Subset.refl _)
      Finset.subset_union_right Finset.subset_union_right
    have hd_orth : d ∈ orth (plusGen (interp (A⫠)) (interp (B⫠))) := by
      refine mem_orth_intro fun w hw ↦ Comp.Orth.intro fun hsafe_dw ↦ ?_
      rcases mem_plusGen_elim hw with ⟨y, rfl⟩ | ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩
      · have hsn_cs' : Relation.SN Step (compListSum cs') :=
          sn_compListSum_of_typed hct_Gs hpw.2
        have hsafe_xs_cs' : BoxSafe xs'.toFinset ∅
            (multisetAllAddrs (compListSum cs') ∪ listExprAllAddrs (cs'.map Prod.fst))
            (multisetBoxAddrs (compListSum cs') ∪ listExprBoxAddrs (cs'.map Prod.fst)) := by
          refine hsafe_j_cs'.mono hxs'_sub_j (Finset.empty_subset _) ?_ ?_
          · rw [compListAllAddrs_eq_union, Finset.union_comm]
          · rw [compListBoxAddrs_eq_union, Finset.union_comm]
        have hsn_d2 : Relation.SN Step d.2 := by
          have := sn_add_fresh_zip_addrs hnd' (by simp [hlenX', hlen_cs']) hsafe_xs_cs' hsn_cs'
          simpa [d, Multiset.add_comm] using this
        have hsafe_y : BoxSafe {y} ∅ (multisetAllAddrs d.2 ∪ d.1.allAddrs)
            (multisetBoxAddrs d.2 ∪ d.1.boxAddrs) := by
          simpa [Comp.allAddrs_eq, Comp.boxAddrs_eq, Finset.union_comm] using hsafe_dw.boxSafe.symm
        exact sn_swap_head (by simpa using sn_add_fresh_var hsn_d2 y d.1 hsafe_y)
      · have hsafe_d_a : BoxSafe d.allAddrs d.boxAddrs a.allAddrs a.boxAddrs := by
          simpa [Comp.allAddrs_mk, Comp.boxAddrs_mk, Comp.allAddrs_eq, Comp.boxAddrs_eq] using
            hsafe_dw.boxSafe
        have hpw_a : (a :: cs').Pairwise Comp.Safe := by
          rw [List.pairwise_cons]
          refine ⟨fun e he ↦ ?_, hpw.2⟩
          exact (Comp.Safe.of_boxSafe (hsafe_d_a.mono
            ((mem_compListAllAddrs_of_mem he).trans
              (by rw [hdA]; exact Finset.subset_union_right))
            ((mem_compListBoxAddrs_of_mem he).trans
              (by rw [hdB]; exact Finset.subset_union_right))
            (Finset.Subset.refl _) (Finset.Subset.refl _))).symm
        have hsafe_a_jL : BoxSafe
            (judgAllAddrs (renamePathCtx π ((t, A) :: esL.zip Gs))
              (renamePathMultiset π (Multiset.ofList (tsL.map Txn.ofPair))))
            (judgBoxAddrs (renamePathCtx π ((t, A) :: esL.zip Gs))
              (renamePathMultiset π (Multiset.ofList (tsL.map Txn.ofPair))))
            (compListAllAddrs (a :: cs')) (compListBoxAddrs (a :: cs')) := by
          simp only [compListAllAddrs_cons, compListBoxAddrs_cons]
          refine (hsafe_d_a.mono (hsubLA.trans (by rw [hdA]; exact Finset.subset_union_left))
            (hsubLB.trans (by rw [hdB]; exact Finset.subset_union_left))
            (Finset.Subset.refl _) (Finset.Subset.refl _)).union_right
            (hsafe_j_cs'.mono hsubLA hsubLB (Finset.Subset.refl _) (Finset.Subset.refl _))
        have hct_a : CompListTyped (a :: cs')
            ((renamePathCtx π ((t, A) :: esL.zip Gs)).map fun p ↦ p.2⫠) := by
          simp only [renamePathCtx_cons, List.map_cons]
          rw [map_snd_renamePathCtx, map_snd_zip_dual hlenL]
          exact .cons ha hct_Gs
        have hsn_L := ihL.apply hct_a hpw_a hsafe_a_jL
        have hsafeL' : BoxSafe xs'.toFinset ∅
            (judgAllAddrs (renamePathCtx π ((t, A) :: esL.zip Gs))
              (renamePathMultiset π (Multiset.ofList (tsL.map Txn.ofPair))))
            (judgBoxAddrs (renamePathCtx π ((t, A) :: esL.zip Gs))
              (renamePathMultiset π (Multiset.ofList (tsL.map Txn.ofPair)))) := by
          rw [list_toFinset_map_renamePath, judgAllAddrs_renamePath, judgBoxAddrs_renamePath]
          simpa using hsafeL.image_renamePath π
        have hsafe_xs_all : BoxSafe xs'.toFinset ∅
            (multisetAllAddrs (Txn.mk (t.renamePath π) a.1 ::ₘ
              (Multiset.ofList (tsL'.map Txn.ofPair) + (compListSum cs' + a.2))) ∪
              listExprAllAddrs esL' ∪ listExprAllAddrs (cs'.map Prod.fst))
            (multisetBoxAddrs (Txn.mk (t.renamePath π) a.1 ::ₘ
              (Multiset.ofList (tsL'.map Txn.ofPair) + (compListSum cs' + a.2))) ∪
              listExprBoxAddrs esL' ∪ listExprBoxAddrs (cs'.map Prod.fst)) := by
          have h2 : BoxSafe xs'.toFinset ∅ (compListAllAddrs cs') (compListBoxAddrs cs') :=
            hsafe_j_cs'.mono hxs'_sub_j (Finset.empty_subset _) (Finset.Subset.refl _)
              (Finset.Subset.refl _)
          have h3 : BoxSafe xs'.toFinset ∅ a.allAddrs a.boxAddrs :=
            hsafe_d_a.mono (hxs'_sub_j.trans (by rw [hdA]; exact Finset.subset_union_left))
              (Finset.empty_subset _) (Finset.Subset.refl _) (Finset.Subset.refl _)
          refine ((hsafeL'.union_right h2).union_right h3).mono (Finset.Subset.refl _)
            (Finset.Subset.refl _) ?_ ?_
          · intro y hy
            simp only [multisetAllAddrs_cons, multisetAllAddrs_add, Txn.allAddrs_mk,
              Finset.mem_union] at hy
            rw [map_ofPair_renamePath_eq] at hy
            simp only [judgAllAddrs_eq, renamePathCtx_cons, ctxAllAddrs_cons,
              compListAllAddrs_eq_union, Comp.allAddrs_eq, Finset.mem_union]
            rw [← renamePathCtx_zip, ctxAllAddrs_zip_eq _ _ hlenL']
            rcases hy with (((h | h) | (h | (h | h))) | h) | h
            · exact Or.inl (Or.inl (Or.inl (Or.inl h)))
            · exact Or.inr (Or.inl h)
            · exact Or.inl (Or.inl (Or.inr h))
            · exact Or.inl (Or.inr (Or.inr h))
            · exact Or.inr (Or.inr h)
            · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
            · exact Or.inl (Or.inr (Or.inl h))
          · intro y hy
            simp only [multisetBoxAddrs_cons, multisetBoxAddrs_add, Txn.boxAddrs_mk,
              Finset.mem_union] at hy
            rw [map_ofPair_renamePath_eq] at hy
            simp only [judgBoxAddrs_eq, renamePathCtx_cons, ctxBoxAddrs_cons,
              compListBoxAddrs_eq_union, Comp.boxAddrs_eq, Finset.mem_union]
            rw [← renamePathCtx_zip, ctxBoxAddrs_zip_eq _ _ hlenL']
            rcases hy with (((h | h) | (h | (h | h))) | h) | h
            · exact Or.inl (Or.inl (Or.inl (Or.inl h)))
            · exact Or.inr (Or.inl h)
            · exact Or.inl (Or.inl (Or.inr h))
            · exact Or.inl (Or.inr (Or.inr h))
            · exact Or.inr (Or.inr h)
            · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
            · exact Or.inl (Or.inr (Or.inl h))
        have hsn_L_arg : Relation.SN Step (zipTxns esL' (cs'.map Prod.fst) +
            (Txn.mk (t.renamePath π) a.1 ::ₘ
              (Multiset.ofList (tsL'.map Txn.ofPair) + (compListSum cs' + a.2)))) := by
          convert hsn_L using 1
          rw [map_ofPair_renamePath_eq]
          simp only [renamePathCtx_cons, List.map_cons, zipTxns_cons, compListSum_cons]
          rw [map_fst_renamePathCtx, map_fst_zip_eq hlenL]
          simp only [esL', ← Multiset.singleton_add]
          classical
          ext x; simp only [Multiset.count_add]; omega
        have hsn_split := sn_split_var_list hnd' (by simp [hlenX', hlenL'])
          (by simp [hlenX', hlen_cs']) hsafe_xs_all hsn_L_arg
        have hsn_left : Relation.SN Step
            (Txn.mk (t.renamePath π) a.1 ::ₘ
              (Multiset.ofList (tsL'.map Txn.ofPair) + zipTxns (xs'.map Expr.addr) esL' +
                (d.2 + a.2))) := by
          convert hsn_split using 1
          simp only [d, ← Multiset.singleton_add]
          classical
          ext x; simp only [Multiset.count_add]; omega
        exact sn_left_expansion hsn_left
      · have hsafe_d_b : BoxSafe d.allAddrs d.boxAddrs b.allAddrs b.boxAddrs := by
          simpa [Comp.allAddrs_mk, Comp.boxAddrs_mk, Comp.allAddrs_eq, Comp.boxAddrs_eq] using
            hsafe_dw.boxSafe
        have hpw_b : (b :: cs').Pairwise Comp.Safe := by
          rw [List.pairwise_cons]
          refine ⟨fun e he ↦ ?_, hpw.2⟩
          exact (Comp.Safe.of_boxSafe (hsafe_d_b.mono
            ((mem_compListAllAddrs_of_mem he).trans
              (by rw [hdA]; exact Finset.subset_union_right))
            ((mem_compListBoxAddrs_of_mem he).trans
              (by rw [hdB]; exact Finset.subset_union_right))
            (Finset.Subset.refl _) (Finset.Subset.refl _))).symm
        have hsafe_b_jR : BoxSafe
            (judgAllAddrs (renamePathCtx π ((u, B) :: esR.zip Gs))
              (renamePathMultiset π (Multiset.ofList (tsR.map Txn.ofPair))))
            (judgBoxAddrs (renamePathCtx π ((u, B) :: esR.zip Gs))
              (renamePathMultiset π (Multiset.ofList (tsR.map Txn.ofPair))))
            (compListAllAddrs (b :: cs')) (compListBoxAddrs (b :: cs')) := by
          simp only [compListAllAddrs_cons, compListBoxAddrs_cons]
          refine (hsafe_d_b.mono (hsubRA.trans (by rw [hdA]; exact Finset.subset_union_left))
            (hsubRB.trans (by rw [hdB]; exact Finset.subset_union_left))
            (Finset.Subset.refl _) (Finset.Subset.refl _)).union_right
            (hsafe_j_cs'.mono hsubRA hsubRB (Finset.Subset.refl _) (Finset.Subset.refl _))
        have hct_b : CompListTyped (b :: cs')
            ((renamePathCtx π ((u, B) :: esR.zip Gs)).map fun p ↦ p.2⫠) := by
          simp only [renamePathCtx_cons, List.map_cons]
          rw [map_snd_renamePathCtx, map_snd_zip_dual hlenR]
          exact .cons hb hct_Gs
        have hsn_R := ihR.apply hct_b hpw_b hsafe_b_jR
        have hsafeR' : BoxSafe xs'.toFinset ∅
            (judgAllAddrs (renamePathCtx π ((u, B) :: esR.zip Gs))
              (renamePathMultiset π (Multiset.ofList (tsR.map Txn.ofPair))))
            (judgBoxAddrs (renamePathCtx π ((u, B) :: esR.zip Gs))
              (renamePathMultiset π (Multiset.ofList (tsR.map Txn.ofPair)))) := by
          rw [list_toFinset_map_renamePath, judgAllAddrs_renamePath, judgBoxAddrs_renamePath]
          simpa using hsafeR.image_renamePath π
        have hsafe_xs_all : BoxSafe xs'.toFinset ∅
            (multisetAllAddrs (Txn.mk (u.renamePath π) b.1 ::ₘ
              (Multiset.ofList (tsR'.map Txn.ofPair) + (compListSum cs' + b.2))) ∪
              listExprAllAddrs esR' ∪ listExprAllAddrs (cs'.map Prod.fst))
            (multisetBoxAddrs (Txn.mk (u.renamePath π) b.1 ::ₘ
              (Multiset.ofList (tsR'.map Txn.ofPair) + (compListSum cs' + b.2))) ∪
              listExprBoxAddrs esR' ∪ listExprBoxAddrs (cs'.map Prod.fst)) := by
          have h2 : BoxSafe xs'.toFinset ∅ (compListAllAddrs cs') (compListBoxAddrs cs') :=
            hsafe_j_cs'.mono hxs'_sub_j (Finset.empty_subset _) (Finset.Subset.refl _)
              (Finset.Subset.refl _)
          have h3 : BoxSafe xs'.toFinset ∅ b.allAddrs b.boxAddrs :=
            hsafe_d_b.mono (hxs'_sub_j.trans (by rw [hdA]; exact Finset.subset_union_left))
              (Finset.empty_subset _) (Finset.Subset.refl _) (Finset.Subset.refl _)
          refine ((hsafeR'.union_right h2).union_right h3).mono (Finset.Subset.refl _)
            (Finset.Subset.refl _) ?_ ?_
          · intro y hy
            simp only [multisetAllAddrs_cons, multisetAllAddrs_add, Txn.allAddrs_mk,
              Finset.mem_union] at hy
            rw [map_ofPair_renamePath_eq] at hy
            simp only [judgAllAddrs_eq, renamePathCtx_cons, ctxAllAddrs_cons,
              compListAllAddrs_eq_union, Comp.allAddrs_eq, Finset.mem_union]
            rw [← renamePathCtx_zip, ctxAllAddrs_zip_eq _ _ hlenR']
            rcases hy with (((h | h) | (h | (h | h))) | h) | h
            · exact Or.inl (Or.inl (Or.inl (Or.inl h)))
            · exact Or.inr (Or.inl h)
            · exact Or.inl (Or.inl (Or.inr h))
            · exact Or.inl (Or.inr (Or.inr h))
            · exact Or.inr (Or.inr h)
            · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
            · exact Or.inl (Or.inr (Or.inl h))
          · intro y hy
            simp only [multisetBoxAddrs_cons, multisetBoxAddrs_add, Txn.boxAddrs_mk,
              Finset.mem_union] at hy
            rw [map_ofPair_renamePath_eq] at hy
            simp only [judgBoxAddrs_eq, renamePathCtx_cons, ctxBoxAddrs_cons,
              compListBoxAddrs_eq_union, Comp.boxAddrs_eq, Finset.mem_union]
            rw [← renamePathCtx_zip, ctxBoxAddrs_zip_eq _ _ hlenR']
            rcases hy with (((h | h) | (h | (h | h))) | h) | h
            · exact Or.inl (Or.inl (Or.inl (Or.inl h)))
            · exact Or.inr (Or.inl h)
            · exact Or.inl (Or.inl (Or.inr h))
            · exact Or.inl (Or.inr (Or.inr h))
            · exact Or.inr (Or.inr h)
            · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
            · exact Or.inl (Or.inr (Or.inl h))
        have hsn_R_arg : Relation.SN Step (zipTxns esR' (cs'.map Prod.fst) +
            (Txn.mk (u.renamePath π) b.1 ::ₘ
              (Multiset.ofList (tsR'.map Txn.ofPair) + (compListSum cs' + b.2)))) := by
          convert hsn_R using 1
          rw [map_ofPair_renamePath_eq]
          simp only [renamePathCtx_cons, List.map_cons, zipTxns_cons, compListSum_cons]
          rw [map_fst_renamePathCtx, map_fst_zip_eq hlenR]
          simp only [esR', ← Multiset.singleton_add]
          classical
          ext x; simp only [Multiset.count_add]; omega
        have hsn_split := sn_split_var_list hnd' (by simp [hlenX', hlenR'])
          (by simp [hlenX', hlen_cs']) hsafe_xs_all hsn_R_arg
        have hsn_right : Relation.SN Step
            (Txn.mk (u.renamePath π) b.1 ::ₘ
              (Multiset.ofList (tsR'.map Txn.ofPair) + zipTxns (xs'.map Expr.addr) esR' +
                (d.2 + b.2))) := by
          convert hsn_split using 1
          simp only [d, ← Multiset.singleton_add]
          classical
          ext x; simp only [Multiset.count_add]; omega
        exact sn_right_expansion hsn_right
    have hsafe_c0_d : c₀.Safe d := by
      refine Comp.Safe.of_boxSafe ?_
      rw [hdA, hdB]
      exact (hsafe.mono (Finset.Subset.refl _) (Finset.Subset.refl _)
        Finset.subset_union_left Finset.subset_union_left).symm.union_right
        (boxSafe_of_forall_mem_right fun e he ↦ (hpw.1 e he).boxSafe)
    simp only [cll_dual_with, interp_oplus] at hc₀
    have hsn := sn_swap_head ((mem_orth_elim hc₀ hd_orth).apply hsafe_c0_d)
    have heq :
        renamePathMultiset π 0 + compListSum (c₀ :: cs') +
          zipTxns ((renamePathCtx π ((.choose xs t esL tsL u esR tsR, A & B) ::
            (xs.map Expr.addr).zip Gs)).map Prod.fst) ((c₀ :: cs').map Prod.fst) =
        Txn.mk d.1 c₀.1 ::ₘ (c₀.2 + d.2) := by
      simp only [d, renamePathMultiset_zero, renamePathCtx_cons, Expr.renamePath_choose,
        List.map_cons, zipTxns_cons, compListSum_cons, Multiset.zero_add, xs', esL', esR',
        tsL', tsR', hctx_zip_eq, ← Multiset.singleton_add]
      classical
      ext x; simp only [Multiset.count_add]; omega
    rwa [heq]

private theorem semTyped_quest_close {e : Expr α Coin} {A : Proposition Coin}
    {Γ : List (Expr α Coin × Proposition Coin)} {S : Multiset (Txn α Coin)} {π : List Bool}
    {c₀ : Comp α Coin} {cs' : List (Comp α Coin)}
    (hc₀ : c₀ ∈ interp ((ʔA)⫠))
    (hpw1 : ∀ d ∈ cs', c₀.Safe d)
    (hlen : (renamePathCtx π Γ).length = cs'.length)
    (hsafe : BoxSafe (judgAllAddrs (renamePathCtx π ((e, ʔA) :: Γ)) (renamePathMultiset π S))
      (judgBoxAddrs (renamePathCtx π ((e, ʔA) :: Γ)) (renamePathMultiset π S))
      (c₀.allAddrs ∪ compListAllAddrs cs') (c₀.boxAddrs ∪ compListBoxAddrs cs'))
    (hd_orth : (e.renamePath π, renamePathMultiset π S + compListSum cs' +
        zipTxns ((renamePathCtx π Γ).map Prod.fst) (cs'.map Prod.fst)) ∈
      orth (BangGen (interp (A⫠)))) :
    Relation.SN Step
      (renamePathMultiset π S + compListSum (c₀ :: cs') +
        zipTxns ((renamePathCtx π ((e, ʔA) :: Γ)).map Prod.fst) ((c₀ :: cs').map Prod.fst)) := by
  let d : Comp α Coin := (e.renamePath π, renamePathMultiset π S + compListSum cs' +
    zipTxns ((renamePathCtx π Γ).map Prod.fst) (cs'.map Prod.fst))
  have hsafe_c0 : c₀.Safe d := by
    refine Comp.Safe.of_boxSafe ?_
    have hdA : d.allAddrs = judgAllAddrs (renamePathCtx π ((e, ʔA) :: Γ))
        (renamePathMultiset π S) ∪ compListAllAddrs cs' := by
      simpa [d] using comp_allAddrs_close (e.renamePath π) (ʔA) (renamePathCtx π Γ)
        (renamePathMultiset π S) cs' hlen
    have hdB : d.boxAddrs = judgBoxAddrs (renamePathCtx π ((e, ʔA) :: Γ))
        (renamePathMultiset π S) ∪ compListBoxAddrs cs' := by
      simpa [d] using comp_boxAddrs_close (e.renamePath π) (ʔA) (renamePathCtx π Γ)
        (renamePathMultiset π S) cs' hlen
    rw [hdA, hdB]
    exact (hsafe.mono (Finset.Subset.refl _) (Finset.Subset.refl _)
      Finset.subset_union_left Finset.subset_union_left).symm.union_right
      (boxSafe_of_forall_mem_right fun x hx ↦ (hpw1 x hx).boxSafe)
  simp only [cll_dual_quest, interp_bang] at hc₀
  have hsn := sn_swap_head ((mem_orth_elim hc₀ hd_orth).apply hsafe_c0)
  have heq :
      renamePathMultiset π S + compListSum (c₀ :: cs') +
        zipTxns ((renamePathCtx π ((e, ʔA) :: Γ)).map Prod.fst)
          ((c₀ :: cs').map Prod.fst) =
      Txn.mk d.1 c₀.1 ::ₘ (c₀.2 + d.2) := by
    simp only [d, renamePathCtx_cons, List.map_cons, zipTxns_cons, compListSum_cons,
      ← Multiset.singleton_add]
    classical
    ext x; simp only [Multiset.count_add]; omega
  rwa [heq]

/-- Semantic validity of `[Storage]` (dereliction). -/
theorem semTyped_storage {t : Expr α Coin} {A : Proposition Coin}
    {Γ : List (Expr α Coin × Proposition Coin)} {S : Multiset (Txn α Coin)}
    (π : List Bool)
    (ih : SemTyped (renamePathCtx π ((t, A) :: Γ)) (renamePathMultiset π S)) :
    SemTyped (renamePathCtx π ((.storage t, ʔA) :: Γ)) (renamePathMultiset π S) := by
  refine semTyped_renamePath_cons_intro fun c₀ cs' hc₀ hct' hpw hlen hsafe ↦ ?_
  have hjudgA : judgAllAddrs (renamePathCtx π ((t, A) :: Γ)) (renamePathMultiset π S) =
      judgAllAddrs (renamePathCtx π ((.storage t, ʔA) :: Γ)) (renamePathMultiset π S) := by
    simp [judgAllAddrs_eq]
  have hjudgB : judgBoxAddrs (renamePathCtx π ((t, A) :: Γ)) (renamePathMultiset π S) =
      judgBoxAddrs (renamePathCtx π ((.storage t, ʔA) :: Γ)) (renamePathMultiset π S) := by
    simp [judgBoxAddrs_eq]
  let d₀ : Comp α Coin := (t.renamePath π, renamePathMultiset π S + compListSum cs' +
    zipTxns ((renamePathCtx π Γ).map Prod.fst) (cs'.map Prod.fst))
  have hsafe_d0 : BoxSafe (judgAllAddrs (renamePathCtx π ((t, A) :: Γ)) (renamePathMultiset π S))
      (judgBoxAddrs (renamePathCtx π ((t, A) :: Γ)) (renamePathMultiset π S))
      (compListAllAddrs cs') (compListBoxAddrs cs') := by
    rw [hjudgA, hjudgB]
    exact hsafe.mono (Finset.Subset.refl _) (Finset.Subset.refl _)
      Finset.subset_union_right Finset.subset_union_right
  have hd₀ : d₀ ∈ orth (interp (A⫠)) := by
    rw [interp_dual A, orth_orth_interp A]
    exact semTyped_head_mem_interp (by simpa using ih) hct' hpw.2
      (by simpa [renamePathCtx_cons] using hsafe_d0)
  let d : Comp α Coin := (.storage d₀.1, d₀.2)
  have hd_orth : d ∈ orth (BangGen (interp (A⫠))) := by
    refine mem_orth_intro fun b hb ↦ Comp.Orth.intro fun hsafe_db ↦ ?_
    have hsafe_bd0 : b.Safe d₀ := by
      refine Comp.Safe.of_boxSafe ?_
      simpa [d, Comp.allAddrs_mk, Comp.boxAddrs_mk, Comp.allAddrs_eq, Comp.boxAddrs_eq] using
        hsafe_db.boxSafe.symm
    have hsn_read := bangGen_readReady hb hd₀ hsafe_bd0
    simpa [d, Multiset.add_comm] using sn_swap_head hsn_read
  exact semTyped_quest_close hc₀ hpw.1 hlen hsafe (by simpa [d, d₀] using hd_orth)

/-- Semantic validity of `[Disposal]` (weakening). -/
theorem semTyped_disposal {A : Proposition Coin}
    {Γ : List (Expr α Coin × Proposition Coin)} {S : Multiset (Txn α Coin)}
    (π : List Bool)
    (ih : SemTyped (renamePathCtx π Γ) (renamePathMultiset π S)) :
    SemTyped (renamePathCtx π ((.disposal, ʔA) :: Γ)) (renamePathMultiset π S) := by
  refine semTyped_renamePath_cons_intro fun c₀ cs' hc₀ hct' hpw hlen hsafe ↦ ?_
  have hjudgA : judgAllAddrs (renamePathCtx π Γ) (renamePathMultiset π S) =
      judgAllAddrs (renamePathCtx π ((.disposal, ʔA) :: Γ)) (renamePathMultiset π S) := by
    simp [judgAllAddrs_eq]
  have hjudgB : judgBoxAddrs (renamePathCtx π Γ) (renamePathMultiset π S) =
      judgBoxAddrs (renamePathCtx π ((.disposal, ʔA) :: Γ)) (renamePathMultiset π S) := by
    simp [judgBoxAddrs_eq]
  let d : Comp α Coin := (.disposal, renamePathMultiset π S + compListSum cs' +
    zipTxns ((renamePathCtx π Γ).map Prod.fst) (cs'.map Prod.fst))
  have hsafe_d2 : BoxSafe (judgAllAddrs (renamePathCtx π Γ) (renamePathMultiset π S))
      (judgBoxAddrs (renamePathCtx π Γ) (renamePathMultiset π S))
      (compListAllAddrs cs') (compListBoxAddrs cs') := by
    rw [hjudgA, hjudgB]
    exact hsafe.mono (Finset.Subset.refl _) (Finset.Subset.refl _)
      Finset.subset_union_right Finset.subset_union_right
  have hsn_d2 : Relation.SN Step d.2 := ih.apply hct' hpw.2 hsafe_d2
  have hd_orth : d ∈ orth (BangGen (interp (A⫠))) := by
    refine mem_orth_intro fun b hb ↦ Comp.Orth.intro fun hsafe_db ↦ ?_
    have h1 : Relation.SN Step (Txn.mk b.1 .disposal ::ₘ b.2) := bangGen_disposeReady hb
    have hsafe_bd : BoxSafe (multisetAllAddrs (Txn.mk b.1 .disposal ::ₘ b.2))
        (multisetBoxAddrs (Txn.mk b.1 .disposal ::ₘ b.2))
        (multisetAllAddrs d.2) (multisetBoxAddrs d.2) := by
      simpa [d, Comp.allAddrs_mk, Comp.boxAddrs_mk, Comp.allAddrs_eq, Comp.boxAddrs_eq] using
        hsafe_db.boxSafe.symm
    have hcomb := sn_add_of_boxSafe h1 hsn_d2 hsafe_bd
    rw [Multiset.cons_add] at hcomb
    simpa [d, Multiset.add_comm] using sn_swap_head hcomb
  exact semTyped_quest_close hc₀ hpw.1 hlen hsafe (by simpa [d] using hd_orth)

/-- Semantic validity of `[Contraction]`. -/
theorem semTyped_contraction {t u : Expr α Coin} {A : Proposition Coin}
    {Γ : List (Expr α Coin × Proposition Coin)} {S : Multiset (Txn α Coin)}
    (π : List Bool)
    (ih : SemTyped (renamePathCtx π ((t, ʔA) :: (u, ʔA) :: Γ)) (renamePathMultiset π S)) :
    SemTyped (renamePathCtx π ((.contract t u, ʔA) :: Γ)) (renamePathMultiset π S) := by
  refine semTyped_renamePath_cons_intro fun c₀ cs' hc₀ hct' hpw hlen hsafe ↦ ?_
  let d : Comp α Coin := (.contract (t.renamePath π) (u.renamePath π),
    renamePathMultiset π S + compListSum cs' +
      zipTxns ((renamePathCtx π Γ).map Prod.fst) (cs'.map Prod.fst))
  have hdA : d.allAddrs = judgAllAddrs (renamePathCtx π ((.contract t u, ʔA) :: Γ))
      (renamePathMultiset π S) ∪ compListAllAddrs cs' := by
    simpa [d] using comp_allAddrs_close (.contract (t.renamePath π) (u.renamePath π)) (ʔA)
      (renamePathCtx π Γ) (renamePathMultiset π S) cs' hlen
  have hdB : d.boxAddrs = judgBoxAddrs (renamePathCtx π ((.contract t u, ʔA) :: Γ))
      (renamePathMultiset π S) ∪ compListBoxAddrs cs' := by
    simpa [d] using comp_boxAddrs_close (.contract (t.renamePath π) (u.renamePath π)) (ʔA)
      (renamePathCtx π Γ) (renamePathMultiset π S) cs' hlen
  have hjudgA_eq : judgAllAddrs (renamePathCtx π ((t, ʔA) :: (u, ʔA) :: Γ))
      (renamePathMultiset π S) =
      judgAllAddrs (renamePathCtx π ((.contract t u, ʔA) :: Γ))
        (renamePathMultiset π S) := by
    simp [judgAllAddrs_eq, Finset.union_assoc]
  have hjudgB_eq : judgBoxAddrs (renamePathCtx π ((t, ʔA) :: (u, ʔA) :: Γ))
      (renamePathMultiset π S) =
      judgBoxAddrs (renamePathCtx π ((.contract t u, ʔA) :: Γ))
        (renamePathMultiset π S) := by
    simp [judgBoxAddrs_eq, Finset.union_assoc]
  have hsafe_j_cs' : BoxSafe
      (judgAllAddrs (renamePathCtx π ((t, ʔA) :: (u, ʔA) :: Γ)) (renamePathMultiset π S))
      (judgBoxAddrs (renamePathCtx π ((t, ʔA) :: (u, ʔA) :: Γ)) (renamePathMultiset π S))
      (compListAllAddrs cs') (compListBoxAddrs cs') := by
    rw [hjudgA_eq, hjudgB_eq]
    exact hsafe.mono (Finset.Subset.refl _) (Finset.Subset.refl _)
      Finset.subset_union_right Finset.subset_union_right
  have hd_orth : d ∈ orth (BangGen (interp (A⫠))) := by
    refine mem_orth_intro fun b hb ↦ Comp.Orth.intro fun hsafe_db ↦ ?_
    obtain ⟨b₁, hb₁, b₂, hb₂, h12, hsafe1, hsafe2, htr⟩ :=
      bangGen_copyStep hb d.boxAddrs_subset_allAddrs hsafe_db.boxSafe.symm
    have hb₁' : b₁ ∈ interp ((ʔA)⫠) := by
      simp only [cll_dual_quest, interp_bang]; exact subset_orth_orth _ hb₁
    have hb₂' : b₂ ∈ interp ((ʔA)⫠) := by
      simp only [cll_dual_quest, interp_bang]; exact subset_orth_orth _ hb₂
    have hpw_b : (b₁ :: b₂ :: cs').Pairwise Comp.Safe := by
      rw [List.pairwise_cons, List.pairwise_cons]
      refine ⟨fun e he ↦ ?_, fun e he ↦ ?_, hpw.2⟩
      · rcases List.mem_cons.mp he with rfl | he'
        · exact h12
        · exact Comp.Safe.of_boxSafe (hsafe1.mono (Finset.Subset.refl _) (Finset.Subset.refl _)
            ((mem_compListAllAddrs_of_mem he').trans
              (by rw [hdA]; exact Finset.subset_union_right))
            ((mem_compListBoxAddrs_of_mem he').trans
              (by rw [hdB]; exact Finset.subset_union_right)))
      · exact Comp.Safe.of_boxSafe (hsafe2.mono (Finset.Subset.refl _) (Finset.Subset.refl _)
          ((mem_compListAllAddrs_of_mem he).trans
            (by rw [hdA]; exact Finset.subset_union_right))
          ((mem_compListBoxAddrs_of_mem he).trans
            (by rw [hdB]; exact Finset.subset_union_right)))
    have hsafe_b_j : BoxSafe
        (judgAllAddrs (renamePathCtx π ((t, ʔA) :: (u, ʔA) :: Γ)) (renamePathMultiset π S))
        (judgBoxAddrs (renamePathCtx π ((t, ʔA) :: (u, ʔA) :: Γ)) (renamePathMultiset π S))
        (compListAllAddrs (b₁ :: b₂ :: cs')) (compListBoxAddrs (b₁ :: b₂ :: cs')) := by
      simp only [compListAllAddrs_cons, compListBoxAddrs_cons]
      refine (hsafe1.symm.mono ?_ ?_ (Finset.Subset.refl _) (Finset.Subset.refl _)).union_right
        ((hsafe2.symm.mono ?_ ?_ (Finset.Subset.refl _) (Finset.Subset.refl _)).union_right
          hsafe_j_cs')
      · rw [hjudgA_eq, hdA]; exact Finset.subset_union_left
      · rw [hjudgB_eq, hdB]; exact Finset.subset_union_left
      · rw [hjudgA_eq, hdA]; exact Finset.subset_union_left
      · rw [hjudgB_eq, hdB]; exact Finset.subset_union_left
    have hsn_ih := ih.apply
      (by simpa [renamePathCtx_cons] using CompListTyped.cons hb₁' (CompListTyped.cons hb₂' hct'))
      hpw_b hsafe_b_j
    have hsn_sw : Relation.SN Step
        (Txn.mk b₁.1 (t.renamePath π) ::ₘ Txn.mk b₂.1 (u.renamePath π) ::ₘ
          (d.2 + b₁.2 + b₂.2)) := by
      have h1 : Relation.SN Step
          (Txn.mk (t.renamePath π) b₁.1 ::ₘ Txn.mk (u.renamePath π) b₂.1 ::ₘ
            (d.2 + b₁.2 + b₂.2)) := by
        convert hsn_ih using 1
        simp only [d, renamePathCtx_cons, List.map_cons, zipTxns_cons, compListSum_cons,
          ← Multiset.singleton_add]
        classical
        ext x; simp only [Multiset.count_add]; omega
      have h2 := sn_swap_head h1
      rw [Multiset.cons_swap] at h2
      have h3 := sn_swap_head h2
      rwa [Multiset.cons_swap] at h3
    have hsubA : multisetAllAddrs d.2 ∪ (t.renamePath π).allAddrs ∪
        (u.renamePath π).allAddrs ⊆ d.allAddrs := by
      intro y hy
      simp only [d, Comp.allAddrs_mk, Expr.allAddrs_contract, Finset.mem_union] at hy ⊢
      tauto
    have hsubB : multisetBoxAddrs d.2 ∪ (t.renamePath π).boxAddrs ∪
        (u.renamePath π).boxAddrs ⊆ d.boxAddrs := by
      intro y hy
      simp only [d, Comp.boxAddrs_mk, Expr.boxAddrs_contract, Finset.mem_union] at hy ⊢
      tauto
    exact sn_swap_head (htr d.2 (t.renamePath π) (u.renamePath π) hsubA hsubB hsn_sw)
  exact semTyped_quest_close hc₀ hpw.1 hlen hsafe (by simpa [d] using hd_orth)

/-- Semantic validity of `[Replication]` (coinductive `!`-promotion box). -/
theorem semTyped_replication {xs : List (Addr α)} {t : Expr α Coin} {A : Proposition Coin}
    {es : List (Expr α Coin)} {ts : List (Expr α Coin × Expr α Coin)}
    {Gs : List (Proposition Coin)}
    (hlenE : es.length = Gs.length) (hlenX : xs.length = Gs.length)
    (hnd : xs.Nodup) (hpf : PrefixFree ((Expr.bang xs t es ts).allAddrs))
    (hdisj : Disjoint xs.toFinset
      (judgAllAddrs ((t, A) :: es.zip (Gs.map Proposition.quest))
        (Multiset.ofList (ts.map Txn.ofPair))))
    (ih : ∀ σ : List Bool,
      SemTyped (renamePathCtx σ ((t, A) :: es.zip (Gs.map Proposition.quest)))
        (renamePathMultiset σ (Multiset.ofList (ts.map Txn.ofPair))))
    (π : List Bool) :
    SemTyped
      (renamePathCtx π ((.bang xs t es ts, !A) ::
        (xs.map Expr.addr).zip (Gs.map Proposition.quest)))
      (renamePathMultiset π 0) := by
  refine SemTyped.intro fun cs hct hpw hsafe ↦ ?_
  simp only [renamePathCtx_cons, List.map_cons] at hct
  cases hct with
  | @cons c₀ _ cs' _ hc₀ hct' =>
    rw [List.pairwise_cons] at hpw
    let box0 : Expr α Coin := .bang xs t es ts
    let xs_π := xs.map (Addr.renamePath π)
    have hct_Gs : CompListTyped cs' ((Gs.map Proposition.quest).map Proposition.dual) := by
      have heq_map : (renamePathCtx π ((xs.map Expr.addr).zip (Gs.map Proposition.quest))).map
          (fun p ↦ p.2⫠) = (Gs.map Proposition.quest).map Proposition.dual := by
        rw [map_snd_renamePathCtx, map_snd_zip_dual (by simp [hlenX])]
      rwa [heq_map] at hct'
    have hlen_cs' : xs_π.length = cs'.length := by
      have := hct_Gs.length_eq
      simp [xs_π, hlenX, this]
    have hctx_zip_eq : (renamePathCtx π ((xs.map Expr.addr).zip (Gs.map Proposition.quest))).map
        Prod.fst = xs_π.map Expr.addr := by
      rw [map_fst_renamePathCtx, map_fst_zip_eq (by simp [hlenX])]
      simp [xs_π, List.map_map]
    have hlen_xs_q : (xs.map (Expr.addr (Coin := Coin))).length =
        (Gs.map Proposition.quest).length := by simp [hlenX]
    have hjudg_eq_boxA : judgAllAddrs (renamePathCtx π ((box0, !A) ::
        (xs.map Expr.addr).zip (Gs.map Proposition.quest))) (renamePathMultiset π 0) =
        (box0.renamePath π).allAddrs := by
      rw [judgAllAddrs_renamePath, Expr.allAddrs_renamePath]
      congr 1
      ext y
      simp only [box0, judgAllAddrs_eq, ctxAllAddrs_cons,
        ctxAllAddrs_zip_eq _ _ hlen_xs_q, listExprAllAddrs_map_addr, Expr.allAddrs_bang,
        multisetAllAddrs_zero, Finset.union_empty, Finset.mem_union]
      tauto
    have hjudg_eq_boxB : judgBoxAddrs (renamePathCtx π ((box0, !A) ::
        (xs.map Expr.addr).zip (Gs.map Proposition.quest))) (renamePathMultiset π 0) =
        (box0.renamePath π).boxAddrs := by
      rw [judgBoxAddrs_renamePath, Expr.boxAddrs_renamePath]
      congr 1
      ext y
      simp only [box0, judgBoxAddrs_eq, ctxBoxAddrs_cons,
        ctxBoxAddrs_zip_eq _ _ hlen_xs_q, listExprBoxAddrs_map_addr, Expr.boxAddrs_bang,
        multisetBoxAddrs_zero, Finset.union_empty]
    let S_repl : Set (Comp α Coin) :=
      { w | ∃ (σ : List Bool) (bs : List (Comp α Coin)),
          CompListBangGen bs Gs ∧
          bs.Pairwise Comp.Safe ∧
          BoxSafe (box0.renamePath σ).allAddrs (box0.renamePath σ).allAddrs
            (compListAllAddrs bs) (compListBoxAddrs bs) ∧
          w = (box0.renamePath σ,
            compListSum bs + zipTxns ((xs.map (Addr.renamePath σ)).map Expr.addr)
              (bs.map Prod.fst)) }
    have hS_sub : S_repl ⊆ BangGen (interp A) := by
      apply le_bangGen
      rintro w ⟨σ, bs, hbg, hpw_bs, hsafe_bs, rfl⟩
      let box_σ := box0.renamePath σ
      let xs_σ := xs.map (Addr.renamePath σ)
      let es_σ := es.map (Expr.renamePath σ)
      let ts_σ := ts.map fun p ↦ (p.1.renamePath σ, p.2.renamePath σ)
      have hbox_eq : box_σ = .bang xs_σ (t.renamePath σ) es_σ ts_σ :=
        Expr.renamePath_bang σ xs t es ts
      have hboxB_eq : box_σ.boxAddrs = box_σ.allAddrs := by
        rw [hbox_eq, Expr.boxAddrs_bang]
      have hpf_σ : PrefixFree box_σ.allAddrs := by
        simpa [box_σ, Expr.allAddrs_renamePath] using hpf.image_renamePath σ
      have hnd_σ : xs_σ.Nodup := hnd.map (Addr.renamePath_injective σ)
      have hlen_bs : bs.length = Gs.length := hbg.length_eq
      have hlen_xs_bs : (xs_σ.map (Expr.addr (Coin := Coin))).length =
          (bs.map Prod.fst).length := by simp [xs_σ, hlenX, hlen_bs]
      have hxs_sub_box : xs_σ.toFinset ⊆ box_σ.allAddrs := by
        rw [hbox_eq, Expr.allAddrs_bang]
        exact Finset.subset_union_left.trans
          (Finset.subset_union_left.trans Finset.subset_union_left)
      have hjudg_inner_sub : judgAllAddrs (renamePathCtx σ ((t, A) ::
          es.zip (Gs.map Proposition.quest)))
          (renamePathMultiset σ (Multiset.ofList (ts.map Txn.ofPair))) ⊆ box_σ.allAddrs := by
        rw [judgAllAddrs_renamePath, Expr.allAddrs_renamePath]
        apply Finset.image_subset_image
        rw [judgAllAddrs_bang_eq xs t es ts A Gs hlenE]
        exact Finset.subset_union_right
      have hjudg_inner_box_sub : judgBoxAddrs (renamePathCtx σ ((t, A) ::
          es.zip (Gs.map Proposition.quest)))
          (renamePathMultiset σ (Multiset.ofList (ts.map Txn.ofPair))) ⊆ box_σ.allAddrs :=
        (judgBoxAddrs_subset_allAddrs _ _).trans hjudg_inner_sub
      have hw_all : Comp.allAddrs (box_σ, compListSum bs +
          zipTxns (xs_σ.map Expr.addr) (bs.map Prod.fst)) =
          box_σ.allAddrs ∪ compListAllAddrs bs := by
        ext y
        simp only [Comp.allAddrs_mk, multisetAllAddrs_add, compListAllAddrs_eq_union,
          Finset.mem_union]
        constructor
        · rintro (h | (h | h))
          · exact Or.inl h
          · exact Or.inr (Or.inr h)
          · have hz := multisetAllAddrs_zipTxns_subset _ _ h
            rw [listExprAllAddrs_map_addr, Finset.mem_union] at hz
            rcases hz with hz | hz
            · exact Or.inl (hxs_sub_box hz)
            · exact Or.inr (Or.inl hz)
        · rintro (h | (h | h))
          · exact Or.inl h
          · exact Or.inr (Or.inr (listExprAllAddrs_subset_zipTxns_right hlen_xs_bs h))
          · exact Or.inr (Or.inl h)
      have hw_box : Comp.boxAddrs (box_σ, compListSum bs +
          zipTxns (xs_σ.map Expr.addr) (bs.map Prod.fst)) =
          box_σ.allAddrs ∪ compListBoxAddrs bs := by
        ext y
        simp only [Comp.boxAddrs_mk, hboxB_eq, multisetBoxAddrs_add, compListBoxAddrs_eq_union,
          Finset.mem_union]
        constructor
        · rintro (h | (h | h))
          · exact Or.inl h
          · exact Or.inr (Or.inr h)
          · have hz := multisetBoxAddrs_zipTxns_subset _ _ h
            rw [listExprBoxAddrs_map_addr, Finset.empty_union] at hz
            exact Or.inr (Or.inl hz)
        · rintro (h | (h | h))
          · exact Or.inl h
          · exact Or.inr (Or.inr (listExprBoxAddrs_subset_zipTxns_right hlen_xs_bs h))
          · exact Or.inr (Or.inl h)
      refine mem_bangF_intro ?_ ?_ ?_
      · intro c hc hsafe_wc
        have hsafe_wc' : BoxSafe (box_σ.allAddrs ∪ compListAllAddrs bs)
            (box_σ.allAddrs ∪ compListBoxAddrs bs) c.allAddrs c.boxAddrs := by
          rw [← hw_all, ← hw_box]; exact hsafe_wc.boxSafe
        have hsafe_box_c : BoxSafe box_σ.allAddrs box_σ.allAddrs c.allAddrs c.boxAddrs :=
          hsafe_wc'.mono Finset.subset_union_left Finset.subset_union_left
            (Finset.Subset.refl _) (Finset.Subset.refl _)
        have hsafe_bs_c : BoxSafe (compListAllAddrs bs) (compListBoxAddrs bs)
            c.allAddrs c.boxAddrs :=
          hsafe_wc'.mono Finset.subset_union_right Finset.subset_union_right
            (Finset.Subset.refl _) (Finset.Subset.refl _)
        have hpw_cbs : (c :: bs).Pairwise Comp.Safe := by
          rw [List.pairwise_cons]
          exact ⟨fun d hd ↦
            Comp.Safe.of_boxSafe (forall_safe_of_boxSafe_right hsafe_bs_c.symm d hd), hpw_bs⟩
        have hct_cbs : CompListTyped (c :: bs)
            ((renamePathCtx σ ((t, A) :: es.zip (Gs.map Proposition.quest))).map
              fun p ↦ p.2⫠) := by
          simp only [renamePathCtx_cons, List.map_cons]
          rw [map_snd_renamePathCtx, map_snd_zip_dual (by simp [hlenE])]
          exact .cons (by rwa [interp_dual A]) hbg.toTyped
        have hsafe_inner : BoxSafe
            (judgAllAddrs (renamePathCtx σ ((t, A) :: es.zip (Gs.map Proposition.quest)))
              (renamePathMultiset σ (Multiset.ofList (ts.map Txn.ofPair))))
            (judgBoxAddrs (renamePathCtx σ ((t, A) :: es.zip (Gs.map Proposition.quest)))
              (renamePathMultiset σ (Multiset.ofList (ts.map Txn.ofPair))))
            (compListAllAddrs (c :: bs)) (compListBoxAddrs (c :: bs)) := by
          simp only [compListAllAddrs_cons, compListBoxAddrs_cons]
          exact (hsafe_box_c.mono hjudg_inner_sub hjudg_inner_box_sub
            (Finset.Subset.refl _) (Finset.Subset.refl _)).union_right
            (hsafe_bs.mono hjudg_inner_sub hjudg_inner_box_sub
              (Finset.Subset.refl _) (Finset.Subset.refl _))
        have hsn_ih := (ih σ).apply hct_cbs hpw_cbs hsafe_inner
        have hdisj_σ : Disjoint xs_σ.toFinset
            (judgAllAddrs (renamePathCtx σ ((t, A) :: es.zip (Gs.map Proposition.quest)))
              (renamePathMultiset σ (Multiset.ofList (ts.map Txn.ofPair)))) := by
          rw [list_toFinset_map_renamePath, judgAllAddrs_renamePath]
          rw [Finset.disjoint_left]
          intro y hy₁ hy₂
          rcases Finset.mem_image.mp hy₁ with ⟨a, ha, rfl⟩
          rcases Finset.mem_image.mp hy₂ with ⟨b, hb, hba⟩
          have := Addr.renamePath_injective σ hba
          subst this
          exact Finset.disjoint_left.mp hdisj ha hb
        have hsafe_xs_inner := boxSafe_of_prefixFree_disjoint hpf_σ hxs_sub_box hjudg_inner_sub
          (judgBoxAddrs_subset_allAddrs _ _) hdisj_σ
        have hsafe_xs_bs : BoxSafe xs_σ.toFinset ∅ (compListAllAddrs bs) (compListBoxAddrs bs) :=
          hsafe_bs.mono hxs_sub_box (Finset.empty_subset _)
            (Finset.Subset.refl _) (Finset.Subset.refl _)
        have hsafe_xs_c : BoxSafe xs_σ.toFinset ∅ c.allAddrs c.boxAddrs :=
          hsafe_box_c.mono hxs_sub_box (Finset.empty_subset _)
            (Finset.Subset.refl _) (Finset.Subset.refl _)
        have hsafe_xs_all : BoxSafe xs_σ.toFinset ∅
            (multisetAllAddrs (Txn.mk (t.renamePath σ) c.1 ::ₘ
              (Multiset.ofList (ts_σ.map Txn.ofPair) + (compListSum bs + c.2))) ∪
              listExprAllAddrs es_σ ∪ listExprAllAddrs (bs.map Prod.fst))
            (multisetBoxAddrs (Txn.mk (t.renamePath σ) c.1 ::ₘ
              (Multiset.ofList (ts_σ.map Txn.ofPair) + (compListSum bs + c.2))) ∪
              listExprBoxAddrs es_σ ∪ listExprBoxAddrs (bs.map Prod.fst)) := by
          refine ((hsafe_xs_inner.union_right hsafe_xs_bs).union_right hsafe_xs_c).mono
            (Finset.Subset.refl _) (Finset.Subset.refl _) ?_ ?_
          · intro y hy
            simp only [multisetAllAddrs_cons, multisetAllAddrs_add, Txn.allAddrs_mk,
              Finset.mem_union] at hy
            rw [map_ofPair_renamePath_eq] at hy
            have hlen_es_q : es_σ.length = (Gs.map Proposition.quest).length := by
              simp [es_σ, hlenE]
            simp only [judgAllAddrs_eq, renamePathCtx_cons, ctxAllAddrs_cons,
              compListAllAddrs_eq_union, Comp.allAddrs_eq, Finset.mem_union]
            rw [← renamePathCtx_zip, ctxAllAddrs_zip_eq _ _ hlen_es_q]
            rcases hy with (((h | h) | (h | (h | h))) | h) | h
            · exact Or.inl (Or.inl (Or.inl (Or.inl h)))
            · exact Or.inr (Or.inl h)
            · exact Or.inl (Or.inl (Or.inr h))
            · exact Or.inl (Or.inr (Or.inr h))
            · exact Or.inr (Or.inr h)
            · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
            · exact Or.inl (Or.inr (Or.inl h))
          · intro y hy
            simp only [multisetBoxAddrs_cons, multisetBoxAddrs_add, Txn.boxAddrs_mk,
              Finset.mem_union] at hy
            rw [map_ofPair_renamePath_eq] at hy
            have hlen_es_q : es_σ.length = (Gs.map Proposition.quest).length := by
              simp [es_σ, hlenE]
            simp only [judgBoxAddrs_eq, renamePathCtx_cons, ctxBoxAddrs_cons,
              compListBoxAddrs_eq_union, Comp.boxAddrs_eq, Finset.mem_union]
            rw [← renamePathCtx_zip, ctxBoxAddrs_zip_eq _ _ hlen_es_q]
            rcases hy with (((h | h) | (h | (h | h))) | h) | h
            · exact Or.inl (Or.inl (Or.inl (Or.inl h)))
            · exact Or.inr (Or.inl h)
            · exact Or.inl (Or.inl (Or.inr h))
            · exact Or.inl (Or.inr (Or.inr h))
            · exact Or.inr (Or.inr h)
            · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
            · exact Or.inl (Or.inr (Or.inl h))
        have hsn_arg : Relation.SN Step (zipTxns es_σ (bs.map Prod.fst) +
            (Txn.mk (t.renamePath σ) c.1 ::ₘ
              (Multiset.ofList (ts_σ.map Txn.ofPair) + (compListSum bs + c.2)))) := by
          convert hsn_ih using 1
          rw [map_ofPair_renamePath_eq]
          simp only [renamePathCtx_cons, List.map_cons, zipTxns_cons, compListSum_cons]
          rw [map_fst_renamePathCtx, map_fst_zip_eq (by simp [hlenE])]
          simp only [es_σ, ← Multiset.singleton_add]
          classical
          ext x; simp only [Multiset.count_add]; omega
        have hsn_split := sn_split_var_list hnd_σ (by simp [xs_σ, es_σ, hlenX, hlenE])
          (by simp [xs_σ, hlenX, hlen_bs]) hsafe_xs_all hsn_arg
        dsimp only
        rw [show box0.renamePath σ = .bang xs_σ (t.renamePath σ) es_σ ts_σ from hbox_eq]
        refine sn_read_expansion ?_
        convert hsn_split using 1
        simp only [xs_σ, ← Multiset.singleton_add]
        classical
        ext x; simp only [Multiset.count_add]; omega
      · have hsn_disp_bs := sn_dispose_bangGen_list hbg hpw_bs
        have hsn_sw := sn_zipTxns_swap hsn_disp_bs
        have hsafe_xs_disp : BoxSafe xs_σ.toFinset ∅
            (multisetAllAddrs (compListSum bs) ∪
              listExprAllAddrs (List.replicate bs.length (Expr.disposal : Expr α Coin)) ∪
              listExprAllAddrs (bs.map Prod.fst))
            (multisetBoxAddrs (compListSum bs) ∪
              listExprBoxAddrs (List.replicate bs.length (Expr.disposal : Expr α Coin)) ∪
              listExprBoxAddrs (bs.map Prod.fst)) := by
          refine (hsafe_bs.mono hxs_sub_box (Finset.empty_subset _)
            (Finset.Subset.refl _) (Finset.Subset.refl _)).mono
            (Finset.Subset.refl _) (Finset.Subset.refl _) ?_ ?_
          · rw [listExprAllAddrs_replicate_disposal, Finset.union_empty,
              compListAllAddrs_eq_union, Finset.union_comm]
          · rw [listExprBoxAddrs_replicate_disposal, Finset.union_empty,
              compListBoxAddrs_eq_union, Finset.union_comm]
        have hsn_split := sn_split_var_list hnd_σ (by simp [xs_σ, hlenX, hlen_bs])
          (by simp [xs_σ, hlenX, hlen_bs]) hsafe_xs_disp hsn_sw
        dsimp only
        rw [show box0.renamePath σ = .bang xs_σ (t.renamePath σ) es_σ ts_σ from hbox_eq]
        refine sn_dispose_expansion ?_
        have hlen_x_eq : bs.length = xs_σ.length := by simp [xs_σ, hlenX, hlen_bs]
        rw [hlen_x_eq, zipTxns_replicate_disposal] at hsn_split
        convert hsn_split using 1
        simp only [xs_σ]
        classical
        ext x; simp only [Multiset.count_add]; omega
      · intro avoidA avoidB hB hsafe_w_avoid
        let σ₁ := σ ++ [false]
        let σ₂ := σ ++ [true]
        let box₁ := box0.renamePath σ₁
        let box₂ := box0.renamePath σ₂
        have hbox₁_eq : box₁ = box_σ.renameLeft := by
          simp [box₁, box_σ, σ₁, Expr.renameLeft_eq, Expr.renamePath_append]
        have hbox₂_eq : box₂ = box_σ.renameRight := by
          simp [box₂, box_σ, σ₂, Expr.renameRight_eq, Expr.renamePath_append]
        have hbox₁A : box₁.allAddrs = box_σ.allAddrs.image Addr.left := by
          rw [hbox₁_eq, Expr.renameLeft_eq, Expr.allAddrs_renamePath]
          congr 1; funext z; exact (Addr.left_eq_renamePath z).symm
        have hbox₂A : box₂.allAddrs = box_σ.allAddrs.image Addr.right := by
          rw [hbox₂_eq, Expr.renameRight_eq, Expr.allAddrs_renamePath]
          congr 1; funext z; exact (Addr.right_eq_renamePath z).symm
        have hbox₁B : box₁.boxAddrs = box₁.allAddrs := by
          simp only [box₁, box0, Expr.renamePath_bang, Expr.boxAddrs_bang]
        have hbox₂B : box₂.boxAddrs = box₂.allAddrs := by
          simp only [box₂, box0, Expr.renamePath_bang, Expr.boxAddrs_bang]
        have hsafe_box12 : BoxSafe box₁.allAddrs box₁.allAddrs box₂.allAddrs box₂.allAddrs := by
          rw [hbox₁A, hbox₂A]
          exact hpf_σ.boxSafe_left_right
        have hsafe_w_avoid' : BoxSafe (box_σ.allAddrs ∪ compListAllAddrs bs)
            (box_σ.allAddrs ∪ compListBoxAddrs bs) avoidA avoidB := by
          rw [← hw_all, ← hw_box]; exact hsafe_w_avoid
        have hsafe_box_avoid : BoxSafe box_σ.allAddrs box_σ.allAddrs avoidA avoidB :=
          hsafe_w_avoid'.mono Finset.subset_union_left Finset.subset_union_left
            (Finset.Subset.refl _) (Finset.Subset.refl _)
        have hsafe_bs_avoid : BoxSafe (compListAllAddrs bs) (compListBoxAddrs bs) avoidA avoidB :=
          hsafe_w_avoid'.mono Finset.subset_union_right Finset.subset_union_right
            (Finset.Subset.refl _) (Finset.Subset.refl _)
        have hsafe_12_avoid : BoxSafe (box₁.allAddrs ∪ box₂.allAddrs)
            (box₁.allAddrs ∪ box₂.allAddrs) avoidA avoidB := by
          rw [hbox₁A, hbox₂A]
          exact boxSafe_expand_left_right hsafe_box_avoid hB
        have hsafe_12_bs : BoxSafe (box₁.allAddrs ∪ box₂.allAddrs)
            (box₁.allAddrs ∪ box₂.allAddrs) (compListAllAddrs bs) (compListBoxAddrs bs) := by
          rw [hbox₁A, hbox₂A]
          exact boxSafe_expand_left_right hsafe_bs (compListBoxAddrs_subset_allAddrs bs)
        let avoidA_all := avoidA ∪ (box₁.allAddrs ∪ box₂.allAddrs)
        let avoidB_all := avoidB ∪ (box₁.allAddrs ∪ box₂.allAddrs)
        have hB_all : avoidB_all ⊆ avoidA_all :=
          Finset.union_subset_union hB (Finset.Subset.refl _)
        have hxs_sub_all : xs_σ.toFinset.image Addr.left ∪ xs_σ.toFinset.image Addr.right ⊆
            avoidA_all := by
          refine Finset.Subset.trans ?_ Finset.subset_union_right
          rw [hbox₁A, hbox₂A]
          exact Finset.union_subset_union (Finset.image_subset_image hxs_sub_box)
            (Finset.image_subset_image hxs_sub_box)
        obtain ⟨bs₁, bs₂, hbg₁, hbg₂, hpw₁, hpw₂, hsafe_bs12, hsafe_bs1_all, hsafe_bs2_all,
            htr_bs⟩ :=
          split_bangGen_list hbg hpw_bs (by simp [xs_σ, hlenX, hlen_bs]) hB_all hxs_sub_all
            (hsafe_bs_avoid.union_right hsafe_12_bs.symm)
        have hxs₁_eq : xs.map (Addr.renamePath σ₁) = xs_σ.map Addr.left := by
          simp only [xs_σ, σ₁, List.map_map]
          apply List.map_congr_left
          intro z _
          simp [Addr.left_eq_renamePath, Addr.renamePath_append]
        have hxs₂_eq : xs.map (Addr.renamePath σ₂) = xs_σ.map Addr.right := by
          simp only [xs_σ, σ₂, List.map_map]
          apply List.map_congr_left
          intro z _
          simp [Addr.right_eq_renamePath, Addr.renamePath_append]
        let w₁ : Comp α Coin := (box₁, compListSum bs₁ +
          zipTxns ((xs.map (Addr.renamePath σ₁)).map Expr.addr) (bs₁.map Prod.fst))
        let w₂ : Comp α Coin := (box₂, compListSum bs₂ +
          zipTxns ((xs.map (Addr.renamePath σ₂)).map Expr.addr) (bs₂.map Prod.fst))
        have hsafe_box1_bs1 :=
          (hsafe_bs1_all.mono (Finset.Subset.refl _) (Finset.Subset.refl _)
            (Finset.subset_union_left.trans Finset.subset_union_right)
            (Finset.subset_union_left.trans Finset.subset_union_right)).symm
        have hsafe_box2_bs2 :=
          (hsafe_bs2_all.mono (Finset.Subset.refl _) (Finset.Subset.refl _)
            (Finset.subset_union_right.trans Finset.subset_union_right)
            (Finset.subset_union_right.trans Finset.subset_union_right)).symm
        have hsafe_box1_bs2 :=
          (hsafe_bs2_all.mono (Finset.Subset.refl _) (Finset.Subset.refl _)
            (Finset.subset_union_left.trans Finset.subset_union_right)
            (Finset.subset_union_left.trans Finset.subset_union_right)).symm
        have hsafe_bs1_box2 :=
          hsafe_bs1_all.mono (Finset.Subset.refl _) (Finset.Subset.refl _)
            (Finset.subset_union_right.trans Finset.subset_union_right)
            (Finset.subset_union_right.trans Finset.subset_union_right)
        have hxs1_sub : (xs.map (Addr.renamePath σ₁)).toFinset ⊆ box₁.allAddrs := by
          rw [hxs₁_eq, hbox₁A]
          have : (xs_σ.map Addr.left).toFinset = xs_σ.toFinset.image Addr.left := by ext y; simp
          rw [this]
          exact Finset.image_subset_image hxs_sub_box
        have hxs2_sub : (xs.map (Addr.renamePath σ₂)).toFinset ⊆ box₂.allAddrs := by
          rw [hxs₂_eq, hbox₂A]
          have : (xs_σ.map Addr.right).toFinset = xs_σ.toFinset.image Addr.right := by ext y; simp
          rw [this]
          exact Finset.image_subset_image hxs_sub_box
        have hw1A : w₁.allAddrs ⊆ box₁.allAddrs ∪ compListAllAddrs bs₁ := by
          intro y hy
          simp only [w₁, Comp.allAddrs_mk, multisetAllAddrs_add, compListAllAddrs_eq_union,
            Finset.mem_union] at hy ⊢
          rcases hy with h | (h | h)
          · exact Or.inl h
          · exact Or.inr (Or.inr h)
          · have hz := multisetAllAddrs_zipTxns_subset _ _ h
            rw [listExprAllAddrs_map_addr, Finset.mem_union] at hz
            rcases hz with hz | hz
            · exact Or.inl (hxs1_sub hz)
            · exact Or.inr (Or.inl hz)
        have hw1B : w₁.boxAddrs ⊆ box₁.allAddrs ∪ compListBoxAddrs bs₁ := by
          intro y hy
          simp only [w₁, Comp.boxAddrs_mk, hbox₁B, multisetBoxAddrs_add,
            compListBoxAddrs_eq_union, Finset.mem_union] at hy ⊢
          rcases hy with h | (h | h)
          · exact Or.inl h
          · exact Or.inr (Or.inr h)
          · have hz := multisetBoxAddrs_zipTxns_subset _ _ h
            rw [listExprBoxAddrs_map_addr, Finset.empty_union] at hz
            exact Or.inr (Or.inl hz)
        have hw2A : w₂.allAddrs ⊆ box₂.allAddrs ∪ compListAllAddrs bs₂ := by
          intro y hy
          simp only [w₂, Comp.allAddrs_mk, multisetAllAddrs_add, compListAllAddrs_eq_union,
            Finset.mem_union] at hy ⊢
          rcases hy with h | (h | h)
          · exact Or.inl h
          · exact Or.inr (Or.inr h)
          · have hz := multisetAllAddrs_zipTxns_subset _ _ h
            rw [listExprAllAddrs_map_addr, Finset.mem_union] at hz
            rcases hz with hz | hz
            · exact Or.inl (hxs2_sub hz)
            · exact Or.inr (Or.inl hz)
        have hw2B : w₂.boxAddrs ⊆ box₂.allAddrs ∪ compListBoxAddrs bs₂ := by
          intro y hy
          simp only [w₂, Comp.boxAddrs_mk, hbox₂B, multisetBoxAddrs_add,
            compListBoxAddrs_eq_union, Finset.mem_union] at hy ⊢
          rcases hy with h | (h | h)
          · exact Or.inl h
          · exact Or.inr (Or.inr h)
          · have hz := multisetBoxAddrs_zipTxns_subset _ _ h
            rw [listExprBoxAddrs_map_addr, Finset.empty_union] at hz
            exact Or.inr (Or.inl hz)
        refine ⟨w₁, ⟨σ₁, bs₁, hbg₁, hpw₁, hsafe_box1_bs1, rfl⟩,
                w₂, ⟨σ₂, bs₂, hbg₂, hpw₂, hsafe_box2_bs2, rfl⟩, ?_, ?_, ?_, ?_⟩
        · exact Comp.Safe.of_boxSafe
            (((hsafe_box12.union_right hsafe_box1_bs2).union_left
              (hsafe_bs1_box2.union_right hsafe_bs12)).mono hw1A hw1B hw2A hw2B)
        · exact ((hsafe_12_avoid.mono Finset.subset_union_left Finset.subset_union_left
            (Finset.Subset.refl _) (Finset.Subset.refl _)).union_left
            (hsafe_bs1_all.mono (Finset.Subset.refl _) (Finset.Subset.refl _)
              Finset.subset_union_left Finset.subset_union_left)).mono
            hw1A hw1B (Finset.Subset.refl _) (Finset.Subset.refl _)
        · exact ((hsafe_12_avoid.mono Finset.subset_union_right Finset.subset_union_right
            (Finset.Subset.refl _) (Finset.Subset.refl _)).union_left
            (hsafe_bs2_all.mono (Finset.Subset.refl _) (Finset.Subset.refl _)
              Finset.subset_union_left Finset.subset_union_left)).mono
            hw2A hw2B (Finset.Subset.refl _) (Finset.Subset.refl _)
        · intro R e₁ e₂ hRA hRB hsn_post
          let R_tr : Multiset (Txn α Coin) := Txn.mk box₁ e₁ ::ₘ Txn.mk box₂ e₂ ::ₘ R
          have hR_tr_A : multisetAllAddrs R_tr ⊆ avoidA_all := by
            intro y hy
            simp only [R_tr, multisetAllAddrs_cons, Txn.allAddrs_mk, Finset.mem_union] at hy
            simp only [avoidA_all, Finset.mem_union]
            rcases hy with (h | h) | (h | h) | h
            · exact Or.inr (Or.inl h)
            · exact Or.inl (hRA (Finset.mem_union_left _ (Finset.mem_union_right _ h)))
            · exact Or.inr (Or.inr h)
            · exact Or.inl (hRA (Finset.mem_union_right _ h))
            · exact Or.inl (hRA (Finset.mem_union_left _ (Finset.mem_union_left _ h)))
          have hR_tr_B : multisetBoxAddrs R_tr ⊆ avoidB_all := by
            intro y hy
            simp only [R_tr, multisetBoxAddrs_cons, Txn.boxAddrs_mk, hbox₁B, hbox₂B,
              Finset.mem_union] at hy
            simp only [avoidB_all, Finset.mem_union]
            rcases hy with (h | h) | (h | h) | h
            · exact Or.inr (Or.inl h)
            · exact Or.inl (hRB (Finset.mem_union_left _ (Finset.mem_union_right _ h)))
            · exact Or.inr (Or.inr h)
            · exact Or.inl (hRB (Finset.mem_union_right _ h))
            · exact Or.inl (hRB (Finset.mem_union_left _ (Finset.mem_union_left _ h)))
          have hsn_sw1 : Relation.SN Step
              (zipTxns (bs₁.map Prod.fst) ((xs_σ.map Addr.left).map Expr.addr) +
               (zipTxns ((xs_σ.map Addr.right).map Expr.addr) (bs₂.map Prod.fst) +
                (R_tr + compListSum bs₁ + compListSum bs₂))) := by
            apply sn_zipTxns_swap
            convert hsn_post using 1
            simp only [R_tr, w₁, w₂, hxs₁_eq, hxs₂_eq, ← Multiset.singleton_add]
            classical
            ext x; simp only [Multiset.count_add]; omega
          have hsn_sw2 : Relation.SN Step
              (zipTxns (bs₁.map Prod.fst) ((xs_σ.map Addr.left).map Expr.addr) +
               zipTxns (bs₂.map Prod.fst) ((xs_σ.map Addr.right).map Expr.addr) +
               (R_tr + compListSum bs₁ + compListSum bs₂)) := by
            have htmp : Relation.SN Step
                (zipTxns ((xs_σ.map Addr.right).map Expr.addr) (bs₂.map Prod.fst) +
                 (zipTxns (bs₁.map Prod.fst) ((xs_σ.map Addr.left).map Expr.addr) +
                  (R_tr + compListSum bs₁ + compListSum bs₂))) := by
              convert hsn_sw1 using 1
              classical
              ext x; simp only [Multiset.count_add]; omega
            have := sn_zipTxns_swap htmp
            convert this using 1
            classical
            ext x; simp only [Multiset.count_add]; omega
          have hsn_after_tr := htr_bs R_tr hR_tr_A hR_tr_B hsn_sw2
          have hsn_sw3 := sn_zipTxns_swap hsn_after_tr
          have hsafe_xs_12 : BoxSafe xs_σ.toFinset ∅ (box₁.allAddrs ∪ box₂.allAddrs)
              (box₁.allAddrs ∪ box₂.allAddrs) := by
            rw [hbox₁A, hbox₂A]
            exact boxSafe_xs_self_left_right hpf_σ hxs_sub_box
          have hsafe_xs_avoid : BoxSafe xs_σ.toFinset ∅ avoidA avoidB :=
            hsafe_box_avoid.mono hxs_sub_box (Finset.empty_subset _)
              (Finset.Subset.refl _) (Finset.Subset.refl _)
          have hsafe_xs_bs : BoxSafe xs_σ.toFinset ∅
              (compListAllAddrs bs) (compListBoxAddrs bs) :=
            hsafe_bs.mono hxs_sub_box (Finset.empty_subset _)
              (Finset.Subset.refl _) (Finset.Subset.refl _)
          have hsafe_xs_copy : BoxSafe xs_σ.toFinset ∅
              (multisetAllAddrs (R_tr + compListSum bs) ∪
                listExprAllAddrs (xs_σ.map fun z ↦
                  (Expr.contract (.addr z.left) (.addr z.right) : Expr α Coin)) ∪
                listExprAllAddrs (bs.map Prod.fst))
              (multisetBoxAddrs (R_tr + compListSum bs) ∪
                listExprBoxAddrs (xs_σ.map fun z ↦
                  (Expr.contract (.addr z.left) (.addr z.right) : Expr α Coin)) ∪
                listExprBoxAddrs (bs.map Prod.fst)) := by
            refine ((hsafe_xs_avoid.union_right hsafe_xs_12).union_right hsafe_xs_bs).mono
              (Finset.Subset.refl _) (Finset.Subset.refl _) ?_ ?_
            · intro y hy
              simp only [multisetAllAddrs_add, Finset.mem_union] at hy
              rcases hy with ((h | h) | h) | h
              · exact Finset.mem_union_left _ (hR_tr_A h)
              · exact Finset.mem_union_right _
                  (by rw [compListAllAddrs_eq_union]; exact Finset.mem_union_right _ h)
              · exact Finset.mem_union_left _
                  (hxs_sub_all (listExprAllAddrs_map_contract_sub xs_σ h))
              · exact Finset.mem_union_right _
                  (by rw [compListAllAddrs_eq_union]; exact Finset.mem_union_left _ h)
            · intro y hy
              simp only [multisetBoxAddrs_add, listExprBoxAddrs_map_contract_eq,
                Finset.union_empty, Finset.mem_union] at hy
              rcases hy with (h | h) | h
              · exact Finset.mem_union_left _ (hR_tr_B h)
              · exact Finset.mem_union_right _
                  (by rw [compListBoxAddrs_eq_union]; exact Finset.mem_union_right _ h)
              · exact Finset.mem_union_right _
                  (by rw [compListBoxAddrs_eq_union]; exact Finset.mem_union_left _ h)
          have hsn_split := sn_split_var_list hnd_σ (by simp)
            (by simp [xs_σ, hlenX, hlen_bs]) hsafe_xs_copy hsn_sw3
          rw [zipTxns_map_addr_eq] at hsn_split
          dsimp only
          rw [show box0.renamePath σ = .bang xs_σ (t.renamePath σ) es_σ ts_σ from hbox_eq]
          refine sn_copy_expansion ?_
          rw [← hbox_eq, ← hbox₁_eq, ← hbox₂_eq]
          convert hsn_split using 1
          simp only [R_tr, xs_σ, ← Multiset.singleton_add]
          classical
          ext x; simp only [Multiset.count_add]; omega
    simp only [compListAllAddrs_cons, compListBoxAddrs_cons] at hsafe
    have hsafe_box_c0 : BoxSafe (box0.renamePath π).allAddrs (box0.renamePath π).boxAddrs
        c₀.allAddrs c₀.boxAddrs := by
      rw [← hjudg_eq_boxA, ← hjudg_eq_boxB]
      exact hsafe.mono (Finset.Subset.refl _) (Finset.Subset.refl _)
        Finset.subset_union_left Finset.subset_union_left
    have hsafe_box_cs' : BoxSafe (box0.renamePath π).allAddrs (box0.renamePath π).boxAddrs
        (compListAllAddrs cs') (compListBoxAddrs cs') := by
      rw [← hjudg_eq_boxA, ← hjudg_eq_boxB]
      exact hsafe.mono (Finset.Subset.refl _) (Finset.Subset.refl _)
        Finset.subset_union_right Finset.subset_union_right
    have hsafe_c0_cs' : BoxSafe c₀.allAddrs c₀.boxAddrs
        (compListAllAddrs cs') (compListBoxAddrs cs') :=
      boxSafe_of_forall_mem_right fun d hd ↦ (hpw.1 d hd).boxSafe
    have hxs_sub_boxπ : ([] ++ xs_π).toFinset ⊆ (box0.renamePath π).allAddrs := by
      simp only [List.nil_append]
      rw [Expr.renamePath_bang, Expr.allAddrs_bang]
      exact Finset.subset_union_left.trans
        (Finset.subset_union_left.trans Finset.subset_union_left)
    have hpeeled := peel_bangGen (xs₁ := []) (xs₂ := xs_π) (Gs₂ := Gs) (bs₁ := []) (cs₂ := cs')
      (c₀ := c₀) (box := box0.renamePath π)
      (fun bs hbg hpw_bs _ hbox_bs ↦ by
        have hboxB_π : (box0.renamePath π).boxAddrs = (box0.renamePath π).allAddrs := by
          rw [Expr.renamePath_bang, Expr.boxAddrs_bang]
        have hsafe_box_bs : BoxSafe (box0.renamePath π).allAddrs (box0.renamePath π).allAddrs
            (compListAllAddrs bs) (compListBoxAddrs bs) := by
          have h1 := hbox_bs.mono Finset.subset_union_left Finset.subset_union_left
            (Finset.Subset.refl _) (Finset.Subset.refl _)
          rwa [hboxB_π] at h1
        let w : Comp α Coin := (box0.renamePath π,
          compListSum bs + zipTxns (xs_π.map Expr.addr) (bs.map Prod.fst))
        have hw_mem : w ∈ BangGen (interp A) :=
          hS_sub ⟨π, bs, hbg, hpw_bs, hsafe_box_bs, rfl⟩
        have hwA : w.allAddrs ⊆ (box0.renamePath π).allAddrs ∪ compListAllAddrs bs := by
          intro y hy
          simp only [w, Comp.allAddrs_mk, multisetAllAddrs_add, compListAllAddrs_eq_union,
            Finset.mem_union] at hy ⊢
          rcases hy with h | (h | h)
          · exact Or.inl h
          · exact Or.inr (Or.inr h)
          · have hz := multisetAllAddrs_zipTxns_subset _ _ h
            rw [listExprAllAddrs_map_addr, Finset.mem_union] at hz
            rcases hz with hz | hz
            · exact Or.inl (hxs_sub_boxπ (by simpa using hz))
            · exact Or.inr (Or.inl hz)
        have hwB : w.boxAddrs ⊆ (box0.renamePath π).boxAddrs ∪ compListBoxAddrs bs := by
          intro y hy
          simp only [w, Comp.boxAddrs_mk, multisetBoxAddrs_add, compListBoxAddrs_eq_union,
            Finset.mem_union] at hy ⊢
          rcases hy with h | (h | h)
          · exact Or.inl h
          · exact Or.inr (Or.inr h)
          · have hz := multisetBoxAddrs_zipTxns_subset _ _ h
            rw [listExprBoxAddrs_map_addr, Finset.empty_union] at hz
            exact Or.inr (Or.inl hz)
        have hsafe_c0_w : c₀.Safe w := by
          refine Comp.Safe.of_boxSafe ?_
          have hsafe_c0_bs : BoxSafe c₀.allAddrs c₀.boxAddrs
              (compListAllAddrs bs) (compListBoxAddrs bs) :=
            hbox_bs.mono Finset.subset_union_right Finset.subset_union_right
              (Finset.Subset.refl _) (Finset.Subset.refl _)
          exact (hsafe_box_c0.symm.union_right hsafe_c0_bs).mono
            (Finset.Subset.refl _) (Finset.Subset.refl _) hwA hwB
        simp only [cll_dual_bang, interp_quest, Proposition.dual_involution] at hc₀
        have hsn := sn_swap_head ((mem_orth_elim hc₀ hw_mem).apply hsafe_c0_w)
        convert hsn using 1
        simp only [w, List.nil_append, ← Multiset.singleton_add]
        classical
        ext x; simp only [Multiset.count_add]; omega)
      rfl hlen_cs' hxs_sub_boxπ hct_Gs hpw.2 (by simpa using BoxSafe.empty_left _ _)
      (hsafe_box_cs'.union_left hsafe_c0_cs')
    convert hpeeled using 1
    simp only [box0, renamePathMultiset_zero, renamePathCtx_cons, List.map_cons, zipTxns_cons,
      compListSum_cons, Multiset.zero_add, List.nil_append, hctx_zip_eq, ← Multiset.singleton_add]
    classical
    ext x; simp only [Multiset.count_add]; omega

end SemTypedBoxes

end Papers.arxiv_1506_01001
