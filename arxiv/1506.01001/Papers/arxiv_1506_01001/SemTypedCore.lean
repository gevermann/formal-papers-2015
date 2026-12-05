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

public import Papers.arxiv_1506_01001.CompList

/-! # Semantic Typing: Structural, Multiplicative, and Additive-Injection Rules

Defines the biorthogonal semantic typing judgment `SemTyped` and proves semantic validity for the
structural (`ax`, `genesisCoin`, `exchange`, `cut`), multiplicative (`tensor`, `parr`), and
additive-injection (`inl`, `inr`) rules of Meredith's linear-logic blockchain scripting language
(`arXiv:1506.01001`, Appendix Section 4; Abramsky 1993, §7).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_1506_01001

open Cslib.Logic.CLL
open Cslib.Logic.CLL.Proposition

section SemTypedCore

variable {α Coin : Type*} [DecidableEq α]

/-! ## Semantic Typing Judgment and Shared Footprint Helpers -/

/-- Semantic typing judgment: closing `(Γ, S)` against any pairwise-`BoxSafe` list of components
inhabiting the dual types `Γ⊥` yields a strongly normalizing transaction multiset. -/
def SemTyped (Γ : List (Expr α Coin × Proposition Coin)) (S : Multiset (Txn α Coin)) : Prop :=
  ∀ cs : List (Comp α Coin),
    CompListTyped cs (Γ.map fun p ↦ p.2⫠) →
    cs.Pairwise Comp.Safe →
    BoxSafe (judgAllAddrs Γ S) (judgBoxAddrs Γ S) (compListAllAddrs cs) (compListBoxAddrs cs) →
    Relation.SN Step (S + compListSum cs + zipTxns (Γ.map Prod.fst) (cs.map Prod.fst))

theorem SemTyped.intro {Γ : List (Expr α Coin × Proposition Coin)} {S : Multiset (Txn α Coin)}
    (h : ∀ cs : List (Comp α Coin),
      CompListTyped cs (Γ.map fun p ↦ p.2⫠) →
      cs.Pairwise Comp.Safe →
      BoxSafe (judgAllAddrs Γ S) (judgBoxAddrs Γ S) (compListAllAddrs cs) (compListBoxAddrs cs) →
      Relation.SN Step (S + compListSum cs + zipTxns (Γ.map Prod.fst) (cs.map Prod.fst))) :
    SemTyped Γ S := h

theorem SemTyped.apply {Γ : List (Expr α Coin × Proposition Coin)} {S : Multiset (Txn α Coin)}
    (h : SemTyped Γ S) {cs : List (Comp α Coin)}
    (hct : CompListTyped cs (Γ.map fun p ↦ p.2⫠))
    (hpw : cs.Pairwise Comp.Safe)
    (hsafe : BoxSafe (judgAllAddrs Γ S) (judgBoxAddrs Γ S)
      (compListAllAddrs cs) (compListBoxAddrs cs)) :
    Relation.SN Step (S + compListSum cs + zipTxns (Γ.map Prod.fst) (cs.map Prod.fst)) :=
  h cs hct hpw hsafe

/-- Unpack `SemTyped` on a renamed cons-context `renamePathCtx π ((e, C) :: Γ)`. -/
theorem semTyped_renamePath_cons_intro {e : Expr α Coin} {C : Proposition Coin}
    {Γ : List (Expr α Coin × Proposition Coin)} {S : Multiset (Txn α Coin)} {π : List Bool}
    (h : ∀ (c₀ : Comp α Coin) (cs' : List (Comp α Coin)),
      c₀ ∈ interp (C⫠) →
      CompListTyped cs' ((renamePathCtx π Γ).map fun p ↦ p.2⫠) →
      ((∀ d ∈ cs', c₀.Safe d) ∧ cs'.Pairwise Comp.Safe) →
      (renamePathCtx π Γ).length = cs'.length →
      BoxSafe (judgAllAddrs (renamePathCtx π ((e, C) :: Γ)) (renamePathMultiset π S))
        (judgBoxAddrs (renamePathCtx π ((e, C) :: Γ)) (renamePathMultiset π S))
        (c₀.allAddrs ∪ compListAllAddrs cs') (c₀.boxAddrs ∪ compListBoxAddrs cs') →
      Relation.SN Step
        (renamePathMultiset π S + compListSum (c₀ :: cs') +
          zipTxns ((renamePathCtx π ((e, C) :: Γ)).map Prod.fst) ((c₀ :: cs').map Prod.fst))) :
    SemTyped (renamePathCtx π ((e, C) :: Γ)) (renamePathMultiset π S) := by
  refine SemTyped.intro fun cs hct hpw hsafe ↦ ?_
  simp only [renamePathCtx_cons, List.map_cons] at hct
  cases hct with
  | @cons c₀ _ cs' _ hc₀ hct' =>
    rw [List.pairwise_cons] at hpw
    have hlen : (renamePathCtx π Γ).length = cs'.length := by
      simpa using hct'.length_eq.symm
    simp only [compListAllAddrs_cons, compListBoxAddrs_cons] at hsafe
    exact h c₀ cs' hc₀ hct' hpw hlen hsafe

omit [DecidableEq α] in
theorem renamePathCtx_nil_path (Γ : List (Expr α Coin × Proposition Coin)) :
    renamePathCtx [] Γ = Γ := by
  induction Γ with
  | nil => simp [renamePathCtx_nil]
  | cons p Γ ih =>
    cases p with
    | mk e A => simp [renamePathCtx_cons, Expr.renamePath_nil, ih]

omit [DecidableEq α] in
theorem renamePathCtx_zip (π : List Bool) (es : List (Expr α Coin))
    (Gs : List (Proposition Coin)) :
    (es.map (Expr.renamePath π)).zip Gs = renamePathCtx π (es.zip Gs) := by
  induction es generalizing Gs with
  | nil => simp
  | cons e es ih =>
    cases Gs with
    | nil => simp
    | cons G Gs => simp [ih]

omit [DecidableEq α] in
theorem map_ofPair_renamePath_eq (π : List Bool)
    (ts : List (Expr α Coin × Expr α Coin)) :
    Multiset.ofList ((ts.map fun p ↦ (p.1.renamePath π, p.2.renamePath π)).map Txn.ofPair) =
      renamePathMultiset π (Multiset.ofList (ts.map Txn.ofPair)) := by
  induction ts with
  | nil => simp
  | cons p ts ih =>
    cases p with
    | mk a b =>
      simp only [List.map_cons, Txn.ofPair_mk, ← Multiset.cons_coe, renamePathMultiset_cons,
        Txn.renamePath_mk, ih]

theorem list_toFinset_map_renamePath (π : List Bool) (xs : List (Addr α)) :
    (xs.map (Addr.renamePath π)).toFinset = xs.toFinset.image (Addr.renamePath π) := by
  ext y; simp

omit [DecidableEq α] in
theorem map_fst_renamePathCtx (π : List Bool) (Γ : List (Expr α Coin × Proposition Coin)) :
    (renamePathCtx π Γ).map Prod.fst = (Γ.map Prod.fst).map (Expr.renamePath π) := by
  induction Γ with
  | nil => simp [renamePathCtx_nil]
  | cons p Γ ih => simp [renamePathCtx_cons, ih]

omit [DecidableEq α] in
theorem map_snd_renamePathCtx (π : List Bool) (Γ : List (Expr α Coin × Proposition Coin)) :
    (renamePathCtx π Γ).map (fun p ↦ p.2⫠) = Γ.map (fun p ↦ p.2⫠) := by
  induction Γ with
  | nil => simp [renamePathCtx_nil]
  | cons p Γ ih => simp [renamePathCtx_cons, ih]

omit [DecidableEq α] in
theorem map_snd_zip_dual {es : List (Expr α Coin)} {Gs : List (Proposition Coin)}
    (hlen : es.length = Gs.length) :
    (es.zip Gs).map (fun p ↦ p.2⫠) = Gs.map Proposition.dual := by
  induction es generalizing Gs with
  | nil =>
    cases Gs with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons e es ih =>
    cases Gs with
    | nil => simp at hlen
    | cons G Gs => simp [ih (Nat.succ.inj hlen)]

omit [DecidableEq α] in
theorem map_fst_zip_eq {es : List (Expr α Coin)} {Gs : List (Proposition Coin)}
    (hlen : es.length = Gs.length) :
    (es.zip Gs).map Prod.fst = es :=
  List.map_fst_zip (Nat.le_of_eq hlen)

theorem listExprAllAddrs_subset_zipTxns_left {es fs : List (Expr α Coin)}
    (h : es.length = fs.length) :
    listExprAllAddrs es ⊆ multisetAllAddrs (zipTxns es fs) := by
  induction es generalizing fs with
  | nil =>
    cases fs with
    | nil => simp [listExprAllAddrs_nil]
    | cons _ _ => simp at h
  | cons e es ih =>
    cases fs with
    | nil => simp at h
    | cons f fs =>
      simp only [listExprAllAddrs_cons, zipTxns_cons, multisetAllAddrs_cons, Txn.allAddrs_mk]
      exact Finset.union_subset
        (Finset.subset_union_left.trans Finset.subset_union_left)
        ((ih (Nat.succ.inj h)).trans Finset.subset_union_right)

theorem listExprBoxAddrs_subset_zipTxns_left {es fs : List (Expr α Coin)}
    (h : es.length = fs.length) :
    listExprBoxAddrs es ⊆ multisetBoxAddrs (zipTxns es fs) := by
  induction es generalizing fs with
  | nil =>
    cases fs with
    | nil => simp [listExprBoxAddrs_nil]
    | cons _ _ => simp at h
  | cons e es ih =>
    cases fs with
    | nil => simp at h
    | cons f fs =>
      simp only [listExprBoxAddrs_cons, zipTxns_cons, multisetBoxAddrs_cons, Txn.boxAddrs_mk]
      exact Finset.union_subset
        (Finset.subset_union_left.trans Finset.subset_union_left)
        ((ih (Nat.succ.inj h)).trans Finset.subset_union_right)

private theorem ctxAllAddrs_eq_list (Γ : List (Expr α Coin × Proposition Coin)) :
    ctxAllAddrs Γ = listExprAllAddrs (Γ.map Prod.fst) := by
  induction Γ with
  | nil => simp [listExprAllAddrs_nil]
  | cons p Γ ih => simp [listExprAllAddrs_cons, ih]

private theorem ctxBoxAddrs_eq_list (Γ : List (Expr α Coin × Proposition Coin)) :
    ctxBoxAddrs Γ = listExprBoxAddrs (Γ.map Prod.fst) := by
  induction Γ with
  | nil => simp [listExprBoxAddrs_nil]
  | cons p Γ ih => simp [listExprBoxAddrs_cons, ih]

theorem comp_allAddrs_close (e : Expr α Coin) (A : Proposition Coin)
    (Γ : List (Expr α Coin × Proposition Coin)) (S : Multiset (Txn α Coin))
    (cs : List (Comp α Coin)) (hlen : Γ.length = cs.length) :
    Comp.allAddrs (e, S + compListSum cs + zipTxns (Γ.map Prod.fst) (cs.map Prod.fst)) =
      judgAllAddrs ((e, A) :: Γ) S ∪ compListAllAddrs cs := by
  have hlen' : (Γ.map Prod.fst).length = (cs.map Prod.fst).length := by simp [hlen]
  ext x
  simp only [Comp.allAddrs_mk, multisetAllAddrs_add, judgAllAddrs_eq, ctxAllAddrs_cons,
    compListAllAddrs_eq_union, Finset.mem_union]
  constructor
  · rintro (h | ((h | h) | h))
    · exact Or.inl (Or.inl (Or.inl h))
    · exact Or.inl (Or.inr h)
    · exact Or.inr (Or.inr h)
    · have hz := multisetAllAddrs_zipTxns_subset _ _ h
      rw [Finset.mem_union] at hz
      rcases hz with hz | hz
      · exact Or.inl (Or.inl (Or.inr (by rwa [ctxAllAddrs_eq_list])))
      · exact Or.inr (Or.inl hz)
  · rintro (((h | h) | h) | (h | h))
    · exact Or.inl h
    · rw [ctxAllAddrs_eq_list] at h
      exact Or.inr (Or.inr (listExprAllAddrs_subset_zipTxns_left hlen' h))
    · exact Or.inr (Or.inl (Or.inl h))
    · exact Or.inr (Or.inr (listExprAllAddrs_subset_zipTxns_right hlen' h))
    · exact Or.inr (Or.inl (Or.inr h))

theorem comp_boxAddrs_close (e : Expr α Coin) (A : Proposition Coin)
    (Γ : List (Expr α Coin × Proposition Coin)) (S : Multiset (Txn α Coin))
    (cs : List (Comp α Coin)) (hlen : Γ.length = cs.length) :
    Comp.boxAddrs (e, S + compListSum cs + zipTxns (Γ.map Prod.fst) (cs.map Prod.fst)) =
      judgBoxAddrs ((e, A) :: Γ) S ∪ compListBoxAddrs cs := by
  have hlen' : (Γ.map Prod.fst).length = (cs.map Prod.fst).length := by simp [hlen]
  ext x
  simp only [Comp.boxAddrs_mk, multisetBoxAddrs_add, judgBoxAddrs_eq, ctxBoxAddrs_cons,
    compListBoxAddrs_eq_union, Finset.mem_union]
  constructor
  · rintro (h | ((h | h) | h))
    · exact Or.inl (Or.inl (Or.inl h))
    · exact Or.inl (Or.inr h)
    · exact Or.inr (Or.inr h)
    · have hz := multisetBoxAddrs_zipTxns_subset _ _ h
      rw [Finset.mem_union] at hz
      rcases hz with hz | hz
      · exact Or.inl (Or.inl (Or.inr (by rwa [ctxBoxAddrs_eq_list])))
      · exact Or.inr (Or.inl hz)
  · rintro (((h | h) | h) | (h | h))
    · exact Or.inl h
    · rw [ctxBoxAddrs_eq_list] at h
      exact Or.inr (Or.inr (listExprBoxAddrs_subset_zipTxns_left hlen' h))
    · exact Or.inr (Or.inl (Or.inl h))
    · exact Or.inr (Or.inr (listExprBoxAddrs_subset_zipTxns_right hlen' h))
    · exact Or.inr (Or.inl (Or.inr h))

/-- Extracting a single-port component in `interp A` from `SemTyped ((e, A) :: Γ) S` by closing all
tail ports `Γ` against `cs`. -/
theorem semTyped_head_mem_interp {e : Expr α Coin} {A : Proposition Coin}
    {Γ : List (Expr α Coin × Proposition Coin)} {S : Multiset (Txn α Coin)}
    (hsem : SemTyped ((e, A) :: Γ) S) {cs : List (Comp α Coin)}
    (hct : CompListTyped cs (Γ.map fun p ↦ p.2⫠))
    (hpw : cs.Pairwise Comp.Safe)
    (hsafe : BoxSafe (judgAllAddrs ((e, A) :: Γ) S) (judgBoxAddrs ((e, A) :: Γ) S)
      (compListAllAddrs cs) (compListBoxAddrs cs)) :
    (e, S + compListSum cs + zipTxns (Γ.map Prod.fst) (cs.map Prod.fst)) ∈ interp A := by
  have hlen : Γ.length = cs.length := by
    have := hct.length_eq
    simpa using this.symm
  rw [← orth_orth_interp A, ← interp_dual A]
  refine mem_orth_intro fun c hc ↦ Comp.Orth.intro fun hsafe_dc ↦ ?_
  have hsafe_dc' : BoxSafe (judgAllAddrs ((e, A) :: Γ) S ∪ compListAllAddrs cs)
      (judgBoxAddrs ((e, A) :: Γ) S ∪ compListBoxAddrs cs) c.allAddrs c.boxAddrs := by
    rw [← comp_allAddrs_close e A Γ S cs hlen, ← comp_boxAddrs_close e A Γ S cs hlen]
    exact hsafe_dc.boxSafe
  have hsafe_judg_c : BoxSafe (judgAllAddrs ((e, A) :: Γ) S) (judgBoxAddrs ((e, A) :: Γ) S)
      c.allAddrs c.boxAddrs :=
    hsafe_dc'.mono Finset.subset_union_left Finset.subset_union_left
      (Finset.Subset.refl _) (Finset.Subset.refl _)
  have hsafe_cs_c : BoxSafe (compListAllAddrs cs) (compListBoxAddrs cs) c.allAddrs c.boxAddrs :=
    hsafe_dc'.mono Finset.subset_union_right Finset.subset_union_right
      (Finset.Subset.refl _) (Finset.Subset.refl _)
  have hpw' : (c :: cs).Pairwise Comp.Safe := by
    rw [List.pairwise_cons]
    exact ⟨fun d hd ↦ Comp.Safe.of_boxSafe (forall_safe_of_boxSafe_right hsafe_cs_c.symm d hd), hpw⟩
  have hsn := hsem (c :: cs) (.cons hc hct) hpw'
    (by rw [compListAllAddrs_cons, compListBoxAddrs_cons]; exact hsafe_judg_c.union_right hsafe)
  have heq :
      Txn.mk e c.1 ::ₘ ((S + compListSum cs + zipTxns (Γ.map Prod.fst) (cs.map Prod.fst)) + c.2) =
      S + compListSum (c :: cs) +
        zipTxns (((e, A) :: Γ).map Prod.fst) ((c :: cs).map Prod.fst) := by
    simp only [List.map_cons, zipTxns_cons, compListSum_cons, ← Multiset.singleton_add]
    classical
    ext t; simp only [Multiset.count_add]; omega
  rwa [heq]

/-- Adding `zipTxns (xs.map addr) fs` for a duplicate-free list of fresh addresses `xs` preserves
strong normalization. -/
theorem sn_add_fresh_zip_addrs {xs : List (Addr α)} {fs : List (Expr α Coin)}
    {R : Multiset (Txn α Coin)} (hnd : xs.Nodup) (hlen : xs.length = fs.length)
    (hsafe : BoxSafe xs.toFinset ∅ (multisetAllAddrs R ∪ listExprAllAddrs fs)
      (multisetBoxAddrs R ∪ listExprBoxAddrs fs))
    (hsn : Relation.SN Step R) :
    Relation.SN Step (zipTxns (xs.map Expr.addr) fs + R) := by
  induction xs generalizing fs R with
  | nil =>
    cases fs with
    | cons _ _ => simp at hlen
    | nil => simpa using hsn
  | cons x xs ih =>
    cases fs with
    | nil => simp at hlen
    | cons f fs =>
      rw [List.nodup_cons] at hnd
      have hxs_sub : xs.toFinset ⊆ (x :: xs).toFinset := by
        intro y hy; simp only [List.toFinset_cons, Finset.mem_insert]; exact Or.inr hy
      have hx_sub : ({x} : Finset (Addr α)) ⊆ (x :: xs).toFinset := by
        intro y hy; simp only [Finset.mem_singleton] at hy; subst hy; simp
      have hsn_tail : Relation.SN Step (zipTxns (xs.map Expr.addr) fs + R) :=
        ih hnd.2 (Nat.succ.inj hlen)
          (hsafe.mono hxs_sub (Finset.Subset.refl _)
            (Finset.union_subset_union (Finset.Subset.refl _)
              (by simp only [listExprAllAddrs_cons]; exact Finset.subset_union_right))
            (Finset.union_subset_union (Finset.Subset.refl _)
              (by simp only [listExprBoxAddrs_cons]; exact Finset.subset_union_right)))
          hsn
      have hsafe_x_xs : BoxSafe {x} ∅ xs.toFinset ∅ := by
        refine BoxSafe.intro ?_ (fun _ h ↦ (Finset.notMem_empty _ h).elim)
          (fun _ h ↦ (Finset.notMem_empty _ h).elim)
        rw [Finset.disjoint_singleton_left, List.mem_toFinset]
        exact hnd.1
      have hsafe_x_rest : BoxSafe {x} ∅ (multisetAllAddrs R ∪ listExprAllAddrs (f :: fs))
          (multisetBoxAddrs R ∪ listExprBoxAddrs (f :: fs)) :=
        hsafe.mono hx_sub (Finset.Subset.refl _) (Finset.Subset.refl _) (Finset.Subset.refl _)
      have hsafe_x : BoxSafe {x} ∅
          (multisetAllAddrs (zipTxns (xs.map Expr.addr) fs + R) ∪ f.allAddrs)
          (multisetBoxAddrs (zipTxns (xs.map Expr.addr) fs + R) ∪ f.boxAddrs) := by
        refine (hsafe_x_xs.union_right hsafe_x_rest).mono (Finset.Subset.refl _)
          (Finset.Subset.refl _) ?_ ?_
        · intro y hy
          simp only [multisetAllAddrs_add, Finset.mem_union] at hy ⊢
          rcases hy with (h | h) | h
          · have hz := multisetAllAddrs_zipTxns_subset _ _ h
            rw [listExprAllAddrs_map_addr, Finset.mem_union] at hz
            simp only [listExprAllAddrs_cons, Finset.mem_union]
            tauto
          · simp only [listExprAllAddrs_cons, Finset.mem_union]; tauto
          · simp only [listExprAllAddrs_cons, Finset.mem_union]; tauto
        · intro y hy
          simp only [multisetBoxAddrs_add, Finset.empty_union, Finset.mem_union] at hy ⊢
          rcases hy with (h | h) | h
          · have hz := multisetBoxAddrs_zipTxns_subset _ _ h
            rw [listExprBoxAddrs_map_addr, Finset.empty_union] at hz
            simp only [listExprBoxAddrs_cons, Finset.mem_union]
            tauto
          · simp only [listExprBoxAddrs_cons, Finset.mem_union]; tauto
          · simp only [listExprBoxAddrs_cons, Finset.mem_union]; tauto
      simpa [List.map_cons, zipTxns_cons, Multiset.cons_add] using
        sn_add_fresh_var hsn_tail x f hsafe_x

theorem listExprAllAddrs_replicate_disposal (n : ℕ) :
    listExprAllAddrs (List.replicate n (Expr.disposal : Expr α Coin)) = ∅ := by
  induction n with
  | zero => simp [listExprAllAddrs_nil]
  | succ n ih => simp [List.replicate_succ, listExprAllAddrs_cons, ih]

theorem listExprBoxAddrs_replicate_disposal (n : ℕ) :
    listExprBoxAddrs (List.replicate n (Expr.disposal : Expr α Coin)) = ∅ := by
  induction n with
  | zero => simp [listExprBoxAddrs_nil]
  | succ n ih => simp [List.replicate_succ, listExprBoxAddrs_cons, ih]

/-- Disposing every component in a pairwise-safe `BangGen`-typed list is strongly normalizing. -/
theorem sn_dispose_bangGen_list {bs : List (Comp α Coin)} {Gs : List (Proposition Coin)}
    (hbg : CompListBangGen bs Gs) (hpw : bs.Pairwise Comp.Safe) :
    Relation.SN Step (zipTxns (bs.map Prod.fst) (List.replicate bs.length .disposal) +
      compListSum bs) := by
  induction hbg with
  | nil => simpa using sn_zero (α := α) (Coin := Coin)
  | @cons b G bs Gs hb hbg' ih =>
    rw [List.pairwise_cons] at hpw
    have h1 : Relation.SN Step (Txn.mk b.1 .disposal ::ₘ b.2) := bangGen_disposeReady hb
    have h2 := ih hpw.2
    have hsafe_all : BoxSafe b.allAddrs b.boxAddrs (compListAllAddrs bs) (compListBoxAddrs bs) :=
      boxSafe_of_forall_mem_right fun d hd ↦ (hpw.1 d hd).boxSafe
    have hsafe : BoxSafe (multisetAllAddrs (Txn.mk b.1 .disposal ::ₘ b.2))
        (multisetBoxAddrs (Txn.mk b.1 .disposal ::ₘ b.2))
        (multisetAllAddrs (zipTxns (bs.map Prod.fst) (List.replicate bs.length .disposal) +
          compListSum bs))
        (multisetBoxAddrs (zipTxns (bs.map Prod.fst) (List.replicate bs.length .disposal) +
          compListSum bs)) := by
      refine hsafe_all.mono ?_ ?_ ?_ ?_
      · simp [Comp.allAddrs_eq]
      · simp [Comp.boxAddrs_eq]
      · intro y hy
        rw [multisetAllAddrs_add, Finset.mem_union] at hy
        rw [compListAllAddrs_eq_union, Finset.mem_union]
        rcases hy with h | h
        · have hz := multisetAllAddrs_zipTxns_subset _ _ h
          rw [listExprAllAddrs_replicate_disposal, Finset.union_empty] at hz
          exact Or.inl hz
        · exact Or.inr h
      · intro y hy
        rw [multisetBoxAddrs_add, Finset.mem_union] at hy
        rw [compListBoxAddrs_eq_union, Finset.mem_union]
        rcases hy with h | h
        · have hz := multisetBoxAddrs_zipTxns_subset _ _ h
          rw [listExprBoxAddrs_replicate_disposal, Finset.union_empty] at hz
          exact Or.inl hz
        · exact Or.inr h
    have hcomb := sn_add_of_boxSafe h1 h2 hsafe
    have heq :
        zipTxns ((b :: bs).map Prod.fst) (List.replicate (b :: bs).length .disposal) +
          compListSum (b :: bs) =
        (Txn.mk b.1 .disposal ::ₘ b.2) +
          (zipTxns (bs.map Prod.fst) (List.replicate bs.length .disposal) + compListSum bs) := by
      simp only [List.map_cons, List.length_cons, List.replicate_succ, zipTxns_cons,
        compListSum_cons, ← Multiset.singleton_add]
      classical
      ext t; simp only [Multiset.count_add]; omega
    rwa [heq]

omit [DecidableEq α] in
theorem zipTxns_replicate_disposal (xs : List (Addr α)) :
    zipTxns (xs.map Expr.addr) (List.replicate xs.length (Expr.disposal : Expr α Coin)) =
      Multiset.ofList (xs.map fun x ↦ Txn.mk (.addr x) .disposal) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.length_cons, List.replicate_succ, zipTxns_cons,
      ← Multiset.cons_coe, ih]

theorem boxSafe_xs_self_left_right {S : Finset (Addr α)} (hpf : PrefixFree S)
    {xs : List (Addr α)} (hsub : xs.toFinset ⊆ S) :
    BoxSafe xs.toFinset ∅ (S.image Addr.left ∪ S.image Addr.right)
      (S.image Addr.left ∪ S.image Addr.right) := by
  induction xs with
  | nil => exact BoxSafe.empty_left _ _
  | cons x xs ih =>
    have hx : x ∈ S := hsub (by simp)
    have hsub' : xs.toFinset ⊆ S := fun y hy ↦ hsub (by simp [hy])
    have h1 := hpf.boxSafe_self_left_right hx
    have h2 := ih hsub'
    have heq : (x :: xs).toFinset = {x} ∪ xs.toFinset := by ext y; simp
    rw [heq]
    simpa using h1.union_left h2

theorem boxSafe_expand_left_right {S A₂ B₂ : Finset (Addr α)}
    (h : BoxSafe S S A₂ B₂) (hB₂ : B₂ ⊆ A₂) :
    BoxSafe (S.image Addr.left ∪ S.image Addr.right) (S.image Addr.left ∪ S.image Addr.right)
      A₂ B₂ := by
  refine h.expand_left (Finset.Subset.refl _) hB₂ ?_ ?_
  · intro y hy
    right
    rcases Finset.mem_union.mp hy with hy | hy
    · rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩; exact ⟨x, hx, Desc.left x⟩
    · rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩; exact ⟨x, hx, Desc.right x⟩
  · intro y hy
    right
    rcases Finset.mem_union.mp hy with hy | hy
    · rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩; exact ⟨x, hx, Desc.left x⟩
    · rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩; exact ⟨x, hx, Desc.right x⟩

omit [DecidableEq α] in
theorem boxSafe_of_prefixFree_disjoint {S A₁ A₂ B₂ : Finset (Addr α)}
    (hpf : PrefixFree S) (h1 : A₁ ⊆ S) (h2 : A₂ ⊆ S) (hB₂ : B₂ ⊆ A₂) (hdisj : Disjoint A₁ A₂) :
    BoxSafe A₁ ∅ A₂ B₂ := by
  refine BoxSafe.intro hdisj (fun _ h ↦ (Finset.notMem_empty _ h).elim) ?_
  intro y hy x hx hdesc
  have heq : y = x := hpf.eq_of_desc (h2 (hB₂ hy)) (h1 hx) hdesc
  subst heq
  exact Finset.disjoint_left.mp hdisj hx (hB₂ hy)

theorem listExprAllAddrs_map_contract_sub (xs : List (Addr α)) :
    listExprAllAddrs
      (xs.map fun z ↦ (Expr.contract (.addr z.left) (.addr z.right) : Expr α Coin)) ⊆
      xs.toFinset.image Addr.left ∪ xs.toFinset.image Addr.right := by
  induction xs with
  | nil => simp [listExprAllAddrs_nil]
  | cons z zs ih =>
    intro w hw
    simp only [List.map_cons, listExprAllAddrs_cons, Expr.allAddrs_contract,
      Expr.allAddrs_addr, Finset.mem_union, Finset.mem_singleton] at hw
    rcases hw with (rfl | rfl) | hw
    · exact Finset.mem_union_left _ (Finset.mem_image_of_mem Addr.left (by simp))
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem Addr.right (by simp))
    · have hsub : zs.toFinset ⊆ (z :: zs).toFinset := by
        intro u hu; simp only [List.toFinset_cons, Finset.mem_insert]; exact Or.inr hu
      exact Finset.union_subset_union (Finset.image_subset_image hsub)
        (Finset.image_subset_image hsub) (ih hw)

theorem listExprBoxAddrs_map_contract_eq (xs : List (Addr α)) :
    listExprBoxAddrs
      (xs.map fun z ↦ (Expr.contract (.addr z.left) (.addr z.right) : Expr α Coin)) = ∅ := by
  induction xs with
  | nil => simp [listExprBoxAddrs_nil]
  | cons z zs ih =>
    simp only [List.map_cons, listExprBoxAddrs_cons, Expr.boxAddrs_contract,
      Expr.boxAddrs_addr, Finset.union_empty, ih]

/-! ## Structural, Multiplicative, and Additive-Injection Semantic Cases -/

/-- Semantic validity of `[Axiom]`. -/
theorem semTyped_ax (x : Addr α) (A : Proposition Coin) (π : List Bool) :
    SemTyped (renamePathCtx π [(.addr x, A⫠), (.addr x, A)]) (renamePathMultiset π 0) := by
  intro cs hct hpw hsafe
  simp only [renamePathCtx_cons, renamePathCtx_nil, List.map_cons, List.map_nil] at hct
  cases hct with
  | @cons c₁ _ cs₁ _ hc₁ hct₁ =>
    cases hct₁ with
    | @cons c₂ _ cs₂ _ hc₂ hct₂ =>
      cases hct₂
      rw [List.pairwise_cons] at hpw
      have h12 : c₁.Safe c₂ := hpw.1 c₂ (List.mem_cons_self ..)
      rw [Proposition.dual_involution] at hc₁
      rw [interp_dual A] at hc₂
      have hsn_pair : Relation.SN Step (Txn.mk c₁.1 c₂.1 ::ₘ (c₁.2 + c₂.2)) :=
        ((mem_orth_elim hc₂ hc₁).symm).apply h12
      have hsafe_x : BoxSafe {x.renamePath π} ∅
          (multisetAllAddrs (c₁.2 + c₂.2) ∪ c₁.1.allAddrs ∪ c₂.1.allAddrs)
          (multisetBoxAddrs (c₁.2 + c₂.2) ∪ c₁.1.boxAddrs ∪ c₂.1.boxAddrs) := by
        refine hsafe.mono ?_ ?_ ?_ ?_
        · simp [judgAllAddrs_eq]
        · simp
        · intro y hy
          simp only [multisetAllAddrs_add, compListAllAddrs_cons, compListAllAddrs_nil,
            Finset.union_empty, Comp.allAddrs_eq, Finset.mem_union] at hy ⊢
          tauto
        · intro y hy
          simp only [multisetBoxAddrs_add, compListBoxAddrs_cons, compListBoxAddrs_nil,
            Finset.union_empty, Comp.boxAddrs_eq, Finset.mem_union] at hy ⊢
          tauto
      have hres := sn_split_var (x.renamePath π) hsafe_x hsn_pair
      have heq :
          renamePathMultiset π 0 + compListSum [c₁, c₂] +
            zipTxns ((renamePathCtx π [(.addr x, A⫠), (.addr x, A)]).map Prod.fst)
              ([c₁, c₂].map Prod.fst) =
          Txn.mk (.addr (x.renamePath π)) c₁.1 ::ₘ
            Txn.mk (.addr (x.renamePath π)) c₂.1 ::ₘ (c₁.2 + c₂.2) := by
        simp only [renamePathMultiset_zero, renamePathCtx_cons, renamePathCtx_nil,
          Expr.renamePath_addr, List.map_cons, List.map_nil, zipTxns_cons, zipTxns_nil_left,
          compListSum_cons, compListSum_nil, Multiset.zero_add, Multiset.add_zero,
          ← Multiset.singleton_add]
        classical
        ext t; simp only [Multiset.count_add]; omega
      rwa [heq]

/-- Semantic validity of the genesis currency axiom `[genesisCoin]`. -/
theorem semTyped_genesisCoin (c : Coin) (π : List Bool) :
    SemTyped (α := α) (renamePathCtx π [(.currency c, .atom c)]) (renamePathMultiset π 0) := by
  intro cs hct _ _
  simp only [renamePathCtx_cons, renamePathCtx_nil, List.map_cons, List.map_nil] at hct
  cases hct with
  | @cons c₁ _ cs₁ _ hc₁ hct₁ =>
    cases hct₁
    rw [interp_dual (.atom c)] at hc₁
    have hcur : (.currency c, (0 : Multiset (Txn α Coin))) ∈ interp (Proposition.atom c) :=
      currency_mem_interp_atom c
    have hsafe_c : Comp.Safe c₁ (.currency c, 0) := by
      refine Comp.Safe.of_boxSafe ?_
      simpa [Comp.allAddrs_mk, Comp.boxAddrs_mk] using
        BoxSafe.empty_right c₁.allAddrs c₁.boxAddrs
    have hsn := sn_swap_head ((mem_orth_elim hc₁ hcur).apply hsafe_c)
    have heq :
        renamePathMultiset π 0 + compListSum [c₁] +
          zipTxns ((renamePathCtx π [(.currency c, .atom c)]).map Prod.fst)
            ([c₁].map Prod.fst) =
        Txn.mk (.currency c) c₁.1 ::ₘ (c₁.2 + 0) := by
      simp only [renamePathMultiset_zero, renamePathCtx_cons, renamePathCtx_nil,
        Expr.renamePath_currency, List.map_cons, List.map_nil, zipTxns_cons, zipTxns_nil_left,
        compListSum_cons, compListSum_nil, Multiset.zero_add, Multiset.add_zero,
        Multiset.add_cons]
    rwa [heq]

/-- Semantic validity of `[Exchange]`. -/
theorem semTyped_exchange {Γ₁ Γ₂ : List (Expr α Coin × Proposition Coin)}
    {S : Multiset (Txn α Coin)} (hperm : Γ₁.Perm Γ₂) (π : List Bool)
    (ih : SemTyped (renamePathCtx π Γ₁) (renamePathMultiset π S)) :
    SemTyped (renamePathCtx π Γ₂) (renamePathMultiset π S) := by
  intro cs₂ hct₂ hpw₂ hsafe₂
  have hperm_ctx : ∀ {Δ₁ Δ₂ : List (Expr α Coin × Proposition Coin)}, Δ₁.Perm Δ₂ →
      (renamePathCtx π Δ₁).Perm (renamePathCtx π Δ₂) := by
    intro Δ₁ Δ₂ hp
    induction hp with
    | nil => simp [renamePathCtx_nil]
    | cons p _ ihp =>
      rw [renamePathCtx_cons, renamePathCtx_cons]
      exact ihp.cons _
    | swap p q l =>
      rw [renamePathCtx_cons, renamePathCtx_cons, renamePathCtx_cons, renamePathCtx_cons]
      exact List.Perm.swap _ _ _
    | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  have hperm' : (renamePathCtx π Γ₂).Perm (renamePathCtx π Γ₁) := hperm_ctx hperm.symm
  obtain ⟨cs₁, _, hct₁, hpw₁, hsum, hall, hbox, hzip⟩ := perm_compList hperm' hct₂ hpw₂
  have hjudgA : judgAllAddrs (renamePathCtx π Γ₁) (renamePathMultiset π S) =
      judgAllAddrs (renamePathCtx π Γ₂) (renamePathMultiset π S) := by
    simp only [judgAllAddrs_eq, ctxAllAddrs_perm (hperm_ctx hperm)]
  have hjudgB : judgBoxAddrs (renamePathCtx π Γ₁) (renamePathMultiset π S) =
      judgBoxAddrs (renamePathCtx π Γ₂) (renamePathMultiset π S) := by
    simp only [judgBoxAddrs_eq, ctxBoxAddrs_perm (hperm_ctx hperm)]
  rw [hsum, hzip]
  exact ih cs₁ hct₁ hpw₁ (by rwa [hjudgA, hjudgB, ← hall, ← hbox])

/-- Semantic validity of `[Cut]`. -/
theorem semTyped_cut {t u : Expr α Coin} {A : Proposition Coin}
    {Γ Δ : List (Expr α Coin × Proposition Coin)} {S₁ S₂ : Multiset (Txn α Coin)}
    (hsafe_cut : BoxSafe (judgAllAddrs ((t, A) :: Γ) S₁) (judgBoxAddrs ((t, A) :: Γ) S₁)
      (judgAllAddrs ((u, A⫠) :: Δ) S₂) (judgBoxAddrs ((u, A⫠) :: Δ) S₂))
    (π : List Bool)
    (ih₁ : SemTyped (renamePathCtx π ((t, A) :: Γ)) (renamePathMultiset π S₁))
    (ih₂ : SemTyped (renamePathCtx π ((u, A⫠) :: Δ)) (renamePathMultiset π S₂)) :
    SemTyped (renamePathCtx π (Γ ++ Δ)) (renamePathMultiset π (Txn.mk t u ::ₘ (S₁ + S₂))) := by
  intro cs hct hpw hsafe
  simp only [renamePathCtx_append, List.map_append] at hct
  obtain ⟨cs₁, cs₂, rfl, hct₁, hct₂⟩ := hct.split_append
  rw [List.pairwise_append] at hpw
  have hlen₁ : (renamePathCtx π Γ).length = cs₁.length := by
    simpa using hct₁.length_eq.symm
  have hlen₂ : (renamePathCtx π Δ).length = cs₂.length := by
    simpa using hct₂.length_eq.symm
  have hsafe_cut' : BoxSafe
      (judgAllAddrs (renamePathCtx π ((t, A) :: Γ)) (renamePathMultiset π S₁))
      (judgBoxAddrs (renamePathCtx π ((t, A) :: Γ)) (renamePathMultiset π S₁))
      (judgAllAddrs (renamePathCtx π ((u, A⫠) :: Δ)) (renamePathMultiset π S₂))
      (judgBoxAddrs (renamePathCtx π ((u, A⫠) :: Δ)) (renamePathMultiset π S₂)) := by
    rw [judgAllAddrs_renamePath, judgBoxAddrs_renamePath,
      judgAllAddrs_renamePath, judgBoxAddrs_renamePath]
    exact hsafe_cut.image_renamePath π
  have hsub₁A : judgAllAddrs (renamePathCtx π ((t, A) :: Γ)) (renamePathMultiset π S₁) ⊆
      judgAllAddrs (renamePathCtx π (Γ ++ Δ))
        (renamePathMultiset π (Txn.mk t u ::ₘ (S₁ + S₂))) := by
    intro y hy
    simp only [judgAllAddrs_eq, renamePathCtx_cons, renamePathCtx_append, ctxAllAddrs_cons,
      ctxAllAddrs_append, renamePathMultiset_cons, renamePathMultiset_add, multisetAllAddrs_cons,
      multisetAllAddrs_add, Txn.renamePath_mk, Txn.allAddrs_mk, Finset.mem_union] at hy ⊢
    tauto
  have hsub₁B : judgBoxAddrs (renamePathCtx π ((t, A) :: Γ)) (renamePathMultiset π S₁) ⊆
      judgBoxAddrs (renamePathCtx π (Γ ++ Δ))
        (renamePathMultiset π (Txn.mk t u ::ₘ (S₁ + S₂))) := by
    intro y hy
    simp only [judgBoxAddrs_eq, renamePathCtx_cons, renamePathCtx_append, ctxBoxAddrs_cons,
      ctxBoxAddrs_append, renamePathMultiset_cons, renamePathMultiset_add, multisetBoxAddrs_cons,
      multisetBoxAddrs_add, Txn.renamePath_mk, Txn.boxAddrs_mk, Finset.mem_union] at hy ⊢
    tauto
  have hsub₂A : judgAllAddrs (renamePathCtx π ((u, A⫠) :: Δ)) (renamePathMultiset π S₂) ⊆
      judgAllAddrs (renamePathCtx π (Γ ++ Δ))
        (renamePathMultiset π (Txn.mk t u ::ₘ (S₁ + S₂))) := by
    intro y hy
    simp only [judgAllAddrs_eq, renamePathCtx_cons, renamePathCtx_append, ctxAllAddrs_cons,
      ctxAllAddrs_append, renamePathMultiset_cons, renamePathMultiset_add, multisetAllAddrs_cons,
      multisetAllAddrs_add, Txn.renamePath_mk, Txn.allAddrs_mk, Finset.mem_union] at hy ⊢
    tauto
  have hsub₂B : judgBoxAddrs (renamePathCtx π ((u, A⫠) :: Δ)) (renamePathMultiset π S₂) ⊆
      judgBoxAddrs (renamePathCtx π (Γ ++ Δ))
        (renamePathMultiset π (Txn.mk t u ::ₘ (S₁ + S₂))) := by
    intro y hy
    simp only [judgBoxAddrs_eq, renamePathCtx_cons, renamePathCtx_append, ctxBoxAddrs_cons,
      ctxBoxAddrs_append, renamePathMultiset_cons, renamePathMultiset_add, multisetBoxAddrs_cons,
      multisetBoxAddrs_add, Txn.renamePath_mk, Txn.boxAddrs_mk, Finset.mem_union] at hy ⊢
    tauto
  simp only [compListAllAddrs_append, compListBoxAddrs_append] at hsafe
  have hsafe_j1_cs1 := hsafe.mono hsub₁A hsub₁B
    Finset.subset_union_left Finset.subset_union_left
  have hsafe_j1_cs2 := hsafe.mono hsub₁A hsub₁B
    Finset.subset_union_right Finset.subset_union_right
  have hsafe_j2_cs1 := hsafe.mono hsub₂A hsub₂B
    Finset.subset_union_left Finset.subset_union_left
  have hsafe_j2_cs2 := hsafe.mono hsub₂A hsub₂B
    Finset.subset_union_right Finset.subset_union_right
  have hd₁ : (t.renamePath π, renamePathMultiset π S₁ + compListSum cs₁ +
      zipTxns ((renamePathCtx π Γ).map Prod.fst) (cs₁.map Prod.fst)) ∈ interp A :=
    semTyped_head_mem_interp (by simpa using ih₁) hct₁ hpw.1
      (by simpa [renamePathCtx_cons] using hsafe_j1_cs1)
  have hd₂ : (u.renamePath π, renamePathMultiset π S₂ + compListSum cs₂ +
      zipTxns ((renamePathCtx π Δ).map Prod.fst) (cs₂.map Prod.fst)) ∈ interp (A⫠) :=
    semTyped_head_mem_interp (by simpa using ih₂) hct₂ hpw.2.1
      (by simpa [renamePathCtx_cons] using hsafe_j2_cs2)
  have hsafe_d12 : Comp.Safe
      (t.renamePath π, renamePathMultiset π S₁ + compListSum cs₁ +
        zipTxns ((renamePathCtx π Γ).map Prod.fst) (cs₁.map Prod.fst))
      (u.renamePath π, renamePathMultiset π S₂ + compListSum cs₂ +
        zipTxns ((renamePathCtx π Δ).map Prod.fst) (cs₂.map Prod.fst)) := by
    refine Comp.Safe.of_boxSafe ?_
    rw [comp_allAddrs_close (t.renamePath π) A (renamePathCtx π Γ) _ cs₁ hlen₁,
      comp_boxAddrs_close (t.renamePath π) A (renamePathCtx π Γ) _ cs₁ hlen₁,
      comp_allAddrs_close (u.renamePath π) (A⫠) (renamePathCtx π Δ) _ cs₂ hlen₂,
      comp_boxAddrs_close (u.renamePath π) (A⫠) (renamePathCtx π Δ) _ cs₂ hlen₂]
    rw [renamePathCtx_cons, renamePathCtx_cons] at hsafe_cut'
    rw [renamePathCtx_cons] at hsafe_j1_cs2 hsafe_j2_cs1
    exact (hsafe_cut'.union_right hsafe_j1_cs2).union_left
      (hsafe_j2_cs1.symm.union_right (pairwise_safe_iff_boxSafe.mp hpw.2.2))
  rw [interp_dual A] at hd₂
  have hsn := ((mem_orth_elim hd₂ hd₁).symm).apply hsafe_d12
  have heq :
      renamePathMultiset π (Txn.mk t u ::ₘ (S₁ + S₂)) + compListSum (cs₁ ++ cs₂) +
        zipTxns ((renamePathCtx π (Γ ++ Δ)).map Prod.fst) ((cs₁ ++ cs₂).map Prod.fst) =
      Txn.mk (t.renamePath π) (u.renamePath π) ::ₘ
        ((renamePathMultiset π S₁ + compListSum cs₁ +
            zipTxns ((renamePathCtx π Γ).map Prod.fst) (cs₁.map Prod.fst)) +
         (renamePathMultiset π S₂ + compListSum cs₂ +
            zipTxns ((renamePathCtx π Δ).map Prod.fst) (cs₂.map Prod.fst))) := by
    simp only [renamePathMultiset_cons, renamePathMultiset_add, Txn.renamePath_mk,
      compListSum_append, renamePathCtx_append, List.map_append]
    rw [zipTxns_append (by simp [hlen₁])]
    simp only [← Multiset.singleton_add]
    classical
    ext x; simp only [Multiset.count_add]; omega
  rwa [heq]

/-- Semantic validity of `[Tensor]`. -/
theorem semTyped_tensor {t u : Expr α Coin} {A B : Proposition Coin}
    {Γ Δ : List (Expr α Coin × Proposition Coin)} {S₁ S₂ : Multiset (Txn α Coin)}
    (hsafe_ten : BoxSafe (judgAllAddrs ((t, A) :: Γ) S₁) (judgBoxAddrs ((t, A) :: Γ) S₁)
      (judgAllAddrs ((u, B) :: Δ) S₂) (judgBoxAddrs ((u, B) :: Δ) S₂))
    (π : List Bool)
    (ih₁ : SemTyped (renamePathCtx π ((t, A) :: Γ)) (renamePathMultiset π S₁))
    (ih₂ : SemTyped (renamePathCtx π ((u, B) :: Δ)) (renamePathMultiset π S₂)) :
    SemTyped (renamePathCtx π ((.tensor t u, A ⊗ B) :: (Γ ++ Δ)))
      (renamePathMultiset π (S₁ + S₂)) := by
  intro cs hct hpw hsafe
  simp only [renamePathCtx_cons, List.map_cons] at hct
  cases hct with
  | @cons c₀ _ cs' _ hc₀ hct' =>
    rw [List.pairwise_cons] at hpw
    simp only [renamePathCtx_append, List.map_append] at hct'
    obtain ⟨cs₁, cs₂, rfl, hct₁, hct₂⟩ := hct'.split_append
    rw [List.pairwise_append] at hpw
    have hlen₁ : (renamePathCtx π Γ).length = cs₁.length := by
      simpa using hct₁.length_eq.symm
    have hlen₂ : (renamePathCtx π Δ).length = cs₂.length := by
      simpa using hct₂.length_eq.symm
    have hsafe_ten' : BoxSafe
        (judgAllAddrs (renamePathCtx π ((t, A) :: Γ)) (renamePathMultiset π S₁))
        (judgBoxAddrs (renamePathCtx π ((t, A) :: Γ)) (renamePathMultiset π S₁))
        (judgAllAddrs (renamePathCtx π ((u, B) :: Δ)) (renamePathMultiset π S₂))
        (judgBoxAddrs (renamePathCtx π ((u, B) :: Δ)) (renamePathMultiset π S₂)) := by
      rw [judgAllAddrs_renamePath, judgBoxAddrs_renamePath,
        judgAllAddrs_renamePath, judgBoxAddrs_renamePath]
      exact hsafe_ten.image_renamePath π
    have hsub₁A : judgAllAddrs (renamePathCtx π ((t, A) :: Γ)) (renamePathMultiset π S₁) ⊆
        judgAllAddrs (renamePathCtx π ((.tensor t u, A ⊗ B) :: (Γ ++ Δ)))
          (renamePathMultiset π (S₁ + S₂)) := by
      intro y hy
      simp only [judgAllAddrs_eq, renamePathCtx_cons, renamePathCtx_append, ctxAllAddrs_cons,
        ctxAllAddrs_append, Expr.renamePath_tensor, Expr.allAddrs_tensor,
        renamePathMultiset_add, multisetAllAddrs_add, Finset.mem_union] at hy ⊢
      tauto
    have hsub₁B : judgBoxAddrs (renamePathCtx π ((t, A) :: Γ)) (renamePathMultiset π S₁) ⊆
        judgBoxAddrs (renamePathCtx π ((.tensor t u, A ⊗ B) :: (Γ ++ Δ)))
          (renamePathMultiset π (S₁ + S₂)) := by
      intro y hy
      simp only [judgBoxAddrs_eq, renamePathCtx_cons, renamePathCtx_append, ctxBoxAddrs_cons,
        ctxBoxAddrs_append, Expr.renamePath_tensor, Expr.boxAddrs_tensor,
        renamePathMultiset_add, multisetBoxAddrs_add, Finset.mem_union] at hy ⊢
      tauto
    have hsub₂A : judgAllAddrs (renamePathCtx π ((u, B) :: Δ)) (renamePathMultiset π S₂) ⊆
        judgAllAddrs (renamePathCtx π ((.tensor t u, A ⊗ B) :: (Γ ++ Δ)))
          (renamePathMultiset π (S₁ + S₂)) := by
      intro y hy
      simp only [judgAllAddrs_eq, renamePathCtx_cons, renamePathCtx_append, ctxAllAddrs_cons,
        ctxAllAddrs_append, Expr.renamePath_tensor, Expr.allAddrs_tensor,
        renamePathMultiset_add, multisetAllAddrs_add, Finset.mem_union] at hy ⊢
      tauto
    have hsub₂B : judgBoxAddrs (renamePathCtx π ((u, B) :: Δ)) (renamePathMultiset π S₂) ⊆
        judgBoxAddrs (renamePathCtx π ((.tensor t u, A ⊗ B) :: (Γ ++ Δ)))
          (renamePathMultiset π (S₁ + S₂)) := by
      intro y hy
      simp only [judgBoxAddrs_eq, renamePathCtx_cons, renamePathCtx_append, ctxBoxAddrs_cons,
        ctxBoxAddrs_append, Expr.renamePath_tensor, Expr.boxAddrs_tensor,
        renamePathMultiset_add, multisetBoxAddrs_add, Finset.mem_union] at hy ⊢
      tauto
    simp only [compListAllAddrs_cons, compListBoxAddrs_cons] at hsafe
    have hsafe_j_cs' := hsafe.mono (Finset.Subset.refl _) (Finset.Subset.refl _)
      Finset.subset_union_right Finset.subset_union_right
    have hsafe_j_c0 := hsafe.mono (Finset.Subset.refl _) (Finset.Subset.refl _)
      Finset.subset_union_left Finset.subset_union_left
    simp only [compListAllAddrs_append, compListBoxAddrs_append] at hsafe_j_cs'
    have hsafe_j1_cs1 := hsafe_j_cs'.mono hsub₁A hsub₁B
      Finset.subset_union_left Finset.subset_union_left
    have hsafe_j1_cs2 := hsafe_j_cs'.mono hsub₁A hsub₁B
      Finset.subset_union_right Finset.subset_union_right
    have hsafe_j2_cs1 := hsafe_j_cs'.mono hsub₂A hsub₂B
      Finset.subset_union_left Finset.subset_union_left
    have hsafe_j2_cs2 := hsafe_j_cs'.mono hsub₂A hsub₂B
      Finset.subset_union_right Finset.subset_union_right
    let d₁ : Comp α Coin := (t.renamePath π, renamePathMultiset π S₁ + compListSum cs₁ +
      zipTxns ((renamePathCtx π Γ).map Prod.fst) (cs₁.map Prod.fst))
    let d₂ : Comp α Coin := (u.renamePath π, renamePathMultiset π S₂ + compListSum cs₂ +
      zipTxns ((renamePathCtx π Δ).map Prod.fst) (cs₂.map Prod.fst))
    have hd₁ : d₁ ∈ interp A :=
      semTyped_head_mem_interp (by simpa using ih₁) hct₁ hpw.2.1
        (by simpa [renamePathCtx_cons] using hsafe_j1_cs1)
    have hd₂ : d₂ ∈ interp B :=
      semTyped_head_mem_interp (by simpa using ih₂) hct₂ hpw.2.2.1
        (by simpa [renamePathCtx_cons] using hsafe_j2_cs2)
    have hsafe_d12 : d₁.Safe d₂ := by
      refine Comp.Safe.of_boxSafe ?_
      rw [comp_allAddrs_close (t.renamePath π) A (renamePathCtx π Γ) _ cs₁ hlen₁,
        comp_boxAddrs_close (t.renamePath π) A (renamePathCtx π Γ) _ cs₁ hlen₁,
        comp_allAddrs_close (u.renamePath π) B (renamePathCtx π Δ) _ cs₂ hlen₂,
        comp_boxAddrs_close (u.renamePath π) B (renamePathCtx π Δ) _ cs₂ hlen₂]
      rw [renamePathCtx_cons, renamePathCtx_cons] at hsafe_ten'
      rw [renamePathCtx_cons] at hsafe_j1_cs2 hsafe_j2_cs1
      exact (hsafe_ten'.union_right hsafe_j1_cs2).union_left
        (hsafe_j2_cs1.symm.union_right (pairwise_safe_iff_boxSafe.mp hpw.2.2.2))
    have hgen : (.tensor d₁.1 d₂.1, d₁.2 + d₂.2) ∈ tensorGen (interp A) (interp B) :=
      mem_tensorGen_pair hd₁ hd₂ hsafe_d12
    have hsafe_c0_gen : Comp.Safe c₀ (.tensor d₁.1 d₂.1, d₁.2 + d₂.2) := by
      refine Comp.Safe.of_boxSafe ?_
      have hsubA : Comp.allAddrs (.tensor d₁.1 d₂.1, d₁.2 + d₂.2) ⊆
          judgAllAddrs (renamePathCtx π ((.tensor t u, A ⊗ B) :: (Γ ++ Δ)))
            (renamePathMultiset π (S₁ + S₂)) ∪ compListAllAddrs (cs₁ ++ cs₂) := by
        intro y hy
        simp only [Comp.allAddrs_mk, Expr.allAddrs_tensor, multisetAllAddrs_add,
          Finset.mem_union] at hy
        have h1 : d₁.allAddrs = judgAllAddrs (renamePathCtx π ((t, A) :: Γ))
            (renamePathMultiset π S₁) ∪ compListAllAddrs cs₁ := by
          rw [renamePathCtx_cons]
          exact comp_allAddrs_close (t.renamePath π) A (renamePathCtx π Γ) _ cs₁ hlen₁
        have h2 : d₂.allAddrs = judgAllAddrs (renamePathCtx π ((u, B) :: Δ))
            (renamePathMultiset π S₂) ∪ compListAllAddrs cs₂ := by
          rw [renamePathCtx_cons]
          exact comp_allAddrs_close (u.renamePath π) B (renamePathCtx π Δ) _ cs₂ hlen₂
        have hmem : y ∈ d₁.allAddrs ∨ y ∈ d₂.allAddrs := by
          simp only [Comp.allAddrs_eq, Finset.mem_union]; tauto
        rcases hmem with hmem | hmem
        · rw [h1, Finset.mem_union] at hmem
          rcases hmem with hmem | hmem
          · exact Finset.mem_union_left _ (hsub₁A hmem)
          · exact Finset.mem_union_right _
              (by rw [compListAllAddrs_append]; exact Finset.mem_union_left _ hmem)
        · rw [h2, Finset.mem_union] at hmem
          rcases hmem with hmem | hmem
          · exact Finset.mem_union_left _ (hsub₂A hmem)
          · exact Finset.mem_union_right _
              (by rw [compListAllAddrs_append]; exact Finset.mem_union_right _ hmem)
      have hsubB : Comp.boxAddrs (.tensor d₁.1 d₂.1, d₁.2 + d₂.2) ⊆
          judgBoxAddrs (renamePathCtx π ((.tensor t u, A ⊗ B) :: (Γ ++ Δ)))
            (renamePathMultiset π (S₁ + S₂)) ∪ compListBoxAddrs (cs₁ ++ cs₂) := by
        intro y hy
        simp only [Comp.boxAddrs_mk, Expr.boxAddrs_tensor, multisetBoxAddrs_add,
          Finset.mem_union] at hy
        have h1 : d₁.boxAddrs = judgBoxAddrs (renamePathCtx π ((t, A) :: Γ))
            (renamePathMultiset π S₁) ∪ compListBoxAddrs cs₁ := by
          rw [renamePathCtx_cons]
          exact comp_boxAddrs_close (t.renamePath π) A (renamePathCtx π Γ) _ cs₁ hlen₁
        have h2 : d₂.boxAddrs = judgBoxAddrs (renamePathCtx π ((u, B) :: Δ))
            (renamePathMultiset π S₂) ∪ compListBoxAddrs cs₂ := by
          rw [renamePathCtx_cons]
          exact comp_boxAddrs_close (u.renamePath π) B (renamePathCtx π Δ) _ cs₂ hlen₂
        have hmem : y ∈ d₁.boxAddrs ∨ y ∈ d₂.boxAddrs := by
          simp only [Comp.boxAddrs_eq, Finset.mem_union]; tauto
        rcases hmem with hmem | hmem
        · rw [h1, Finset.mem_union] at hmem
          rcases hmem with hmem | hmem
          · exact Finset.mem_union_left _ (hsub₁B hmem)
          · exact Finset.mem_union_right _
              (by rw [compListBoxAddrs_append]; exact Finset.mem_union_left _ hmem)
        · rw [h2, Finset.mem_union] at hmem
          rcases hmem with hmem | hmem
          · exact Finset.mem_union_left _ (hsub₂B hmem)
          · exact Finset.mem_union_right _
              (by rw [compListBoxAddrs_append]; exact Finset.mem_union_right _ hmem)
      have hsafe_c0_cs' : BoxSafe c₀.allAddrs c₀.boxAddrs
          (compListAllAddrs (cs₁ ++ cs₂)) (compListBoxAddrs (cs₁ ++ cs₂)) :=
        boxSafe_of_forall_mem_right fun d hd ↦ (hpw.1 d hd).boxSafe
      exact (hsafe_j_c0.symm.union_right hsafe_c0_cs').mono
        (Finset.Subset.refl _) (Finset.Subset.refl _) hsubA hsubB
    simp only [cll_dual_tensor, interp_parr, Proposition.dual_involution] at hc₀
    have hsn := sn_swap_head ((mem_orth_elim hc₀ hgen).apply hsafe_c0_gen)
    have heq :
        renamePathMultiset π (S₁ + S₂) + compListSum (c₀ :: (cs₁ ++ cs₂)) +
          zipTxns ((renamePathCtx π ((.tensor t u, A ⊗ B) :: (Γ ++ Δ))).map Prod.fst)
            ((c₀ :: (cs₁ ++ cs₂)).map Prod.fst) =
        Txn.mk (.tensor d₁.1 d₂.1) c₀.1 ::ₘ (c₀.2 + (d₁.2 + d₂.2)) := by
      simp only [d₁, d₂, renamePathMultiset_add, renamePathCtx_cons, renamePathCtx_append,
        Expr.renamePath_tensor, List.map_cons, List.map_append, zipTxns_cons,
        compListSum_cons, compListSum_append]
      rw [zipTxns_append (by simp [hlen₁])]
      simp only [← Multiset.singleton_add]
      classical
      ext x; simp only [Multiset.count_add]; omega
    rwa [heq]

/-- Semantic validity of `[Par]`. -/
theorem semTyped_parr [Infinite α] {t u : Expr α Coin} {A B : Proposition Coin}
    {Γ : List (Expr α Coin × Proposition Coin)} {S : Multiset (Txn α Coin)}
    (π : List Bool)
    (ih : SemTyped (renamePathCtx π ((t, A) :: (u, B) :: Γ)) (renamePathMultiset π S)) :
    SemTyped (renamePathCtx π ((.parr t u, A ⅋ B) :: Γ)) (renamePathMultiset π S) := by
  refine semTyped_renamePath_cons_intro fun c₀ cs' hc₀ hct' hpw hlen hsafe ↦ ?_
  let d : Comp α Coin := (.parr (t.renamePath π) (u.renamePath π),
    renamePathMultiset π S + compListSum cs' +
      zipTxns ((renamePathCtx π Γ).map Prod.fst) (cs'.map Prod.fst))
  have hdA : d.allAddrs = judgAllAddrs (renamePathCtx π ((.parr t u, A ⅋ B) :: Γ))
      (renamePathMultiset π S) ∪ compListAllAddrs cs' := by
    simpa [d] using comp_allAddrs_close (.parr (t.renamePath π) (u.renamePath π)) (A ⅋ B)
      (renamePathCtx π Γ) (renamePathMultiset π S) cs' hlen
  have hdB : d.boxAddrs = judgBoxAddrs (renamePathCtx π ((.parr t u, A ⅋ B) :: Γ))
      (renamePathMultiset π S) ∪ compListBoxAddrs cs' := by
    simpa [d] using comp_boxAddrs_close (.parr (t.renamePath π) (u.renamePath π)) (A ⅋ B)
      (renamePathCtx π Γ) (renamePathMultiset π S) cs' hlen
  have hjudgA_eq : judgAllAddrs (renamePathCtx π ((t, A) :: (u, B) :: Γ))
      (renamePathMultiset π S) =
      judgAllAddrs (renamePathCtx π ((.parr t u, A ⅋ B) :: Γ))
        (renamePathMultiset π S) := by
    simp [judgAllAddrs_eq, Finset.union_assoc]
  have hjudgB_eq : judgBoxAddrs (renamePathCtx π ((t, A) :: (u, B) :: Γ))
      (renamePathMultiset π S) =
      judgBoxAddrs (renamePathCtx π ((.parr t u, A ⅋ B) :: Γ))
        (renamePathMultiset π S) := by
    simp [judgBoxAddrs_eq, Finset.union_assoc]
  have hsafe_j_cs' : BoxSafe
      (judgAllAddrs (renamePathCtx π ((t, A) :: (u, B) :: Γ)) (renamePathMultiset π S))
      (judgBoxAddrs (renamePathCtx π ((t, A) :: (u, B) :: Γ)) (renamePathMultiset π S))
      (compListAllAddrs cs') (compListBoxAddrs cs') := by
    rw [hjudgA_eq, hjudgB_eq]
    exact hsafe.mono (Finset.Subset.refl _) (Finset.Subset.refl _)
      Finset.subset_union_right Finset.subset_union_right
  have hd_orth : d ∈ orth (tensorGen (interp (A⫠)) (interp (B⫠))) := by
      refine mem_orth_intro fun w hw ↦ Comp.Orth.intro fun hsafe_dw ↦ ?_
      rcases mem_tensorGen_elim hw with ⟨y, rfl⟩ | ⟨a, ha, b, hb, hsafe_ab, rfl⟩
      · obtain ⟨a₁, ha₁⟩ := exists_fresh_base d.allAddrs
        let y₁ : Addr α := Addr.ofBase a₁
        obtain ⟨a₂, ha₂⟩ := exists_fresh_base (insert y₁ d.allAddrs)
        let y₂ : Addr α := Addr.ofBase a₂
        have hsafe_y1_d : BoxSafe {y₁} ∅ d.allAddrs d.boxAddrs := by
          refine BoxSafe.of_disjoint_bases (by simp) d.boxAddrs_subset_allAddrs ?_
          rw [Finset.disjoint_left]
          intro b hb1 hb2
          simp only [Finset.image_singleton, Finset.mem_singleton, y₁, Addr.ofBase_base] at hb1
          subst hb1
          rcases Finset.mem_image.mp hb2 with ⟨z, hz, hzb⟩
          exact ha₁ z hz hzb
        have hsafe_y2_d : BoxSafe {y₂} ∅ d.allAddrs d.boxAddrs := by
          refine BoxSafe.of_disjoint_bases (by simp) d.boxAddrs_subset_allAddrs ?_
          rw [Finset.disjoint_left]
          intro b hb1 hb2
          simp only [Finset.image_singleton, Finset.mem_singleton, y₂, Addr.ofBase_base] at hb1
          subst hb1
          rcases Finset.mem_image.mp hb2 with ⟨z, hz, hzb⟩
          exact ha₂ z (Finset.mem_insert_of_mem hz) hzb
        have hsafe_y12 : Comp.Safe (.addr y₁, (0 : Multiset (Txn α Coin)))
            (.addr y₂, (0 : Multiset (Txn α Coin))) := by
          refine Comp.Safe.of_boxSafe (BoxSafe.of_disjoint_bases (by simp) (by simp) ?_)
          rw [Finset.disjoint_left]
          intro b hb1 hb2
          simp only [Comp.allAddrs_mk, Expr.allAddrs_addr, multisetAllAddrs_zero,
            Finset.union_empty, Finset.image_singleton, Finset.mem_singleton, y₁, y₂,
            Addr.ofBase_base] at hb1 hb2
          subst hb1
          have := ha₂ y₁ (Finset.mem_insert_self y₁ d.allAddrs)
          simp only [y₁, Addr.ofBase_base] at this
          exact this hb2
        have hpw_ys : ((.addr y₁, (0 : Multiset (Txn α Coin))) :: (.addr y₂, 0) :: cs').Pairwise
            Comp.Safe := by
          rw [List.pairwise_cons, List.pairwise_cons]
          refine ⟨fun e he ↦ ?_, fun e he ↦ ?_, hpw.2⟩
          · rcases List.mem_cons.mp he with rfl | he'
            · exact hsafe_y12
            · exact Comp.Safe.of_boxSafe (by
                simpa [Comp.allAddrs_mk, Comp.boxAddrs_mk] using
                  hsafe_y1_d.mono (Finset.Subset.refl _) (Finset.Subset.refl _)
                    ((mem_compListAllAddrs_of_mem he').trans
                      (by rw [hdA]; exact Finset.subset_union_right))
                    ((mem_compListBoxAddrs_of_mem he').trans
                      (by rw [hdB]; exact Finset.subset_union_right)))
          · exact Comp.Safe.of_boxSafe (by
              simpa [Comp.allAddrs_mk, Comp.boxAddrs_mk] using
                hsafe_y2_d.mono (Finset.Subset.refl _) (Finset.Subset.refl _)
                  ((mem_compListAllAddrs_of_mem he).trans
                    (by rw [hdA]; exact Finset.subset_union_right))
                  ((mem_compListBoxAddrs_of_mem he).trans
                    (by rw [hdB]; exact Finset.subset_union_right)))
        have hsafe_ys : BoxSafe
            (judgAllAddrs (renamePathCtx π ((t, A) :: (u, B) :: Γ)) (renamePathMultiset π S))
            (judgBoxAddrs (renamePathCtx π ((t, A) :: (u, B) :: Γ)) (renamePathMultiset π S))
            (compListAllAddrs ((.addr y₁, 0) :: (.addr y₂, 0) :: cs'))
            (compListBoxAddrs ((.addr y₁, 0) :: (.addr y₂, 0) :: cs')) := by
          simp only [compListAllAddrs_cons, compListBoxAddrs_cons, Comp.allAddrs_mk,
            Comp.boxAddrs_mk, Expr.allAddrs_addr, Expr.boxAddrs_addr, multisetAllAddrs_zero,
            multisetBoxAddrs_zero, Finset.union_empty]
          refine (hsafe_y1_d.symm.mono ?_ ?_ (Finset.Subset.refl _)
            (Finset.Subset.refl _)).union_right
            ((hsafe_y2_d.symm.mono ?_ ?_ (Finset.Subset.refl _)
              (Finset.Subset.refl _)).union_right hsafe_j_cs')
          · rw [hjudgA_eq, hdA]; exact Finset.subset_union_left
          · rw [hjudgB_eq, hdB]; exact Finset.subset_union_left
          · rw [hjudgA_eq, hdA]; exact Finset.subset_union_left
          · rw [hjudgB_eq, hdB]; exact Finset.subset_union_left
        have hct_ys : CompListTyped ((.addr y₁, 0) :: (.addr y₂, 0) :: cs')
            ((renamePathCtx π ((t, A) :: (u, B) :: Γ)).map fun p ↦ p.2⫠) := by
          simp only [renamePathCtx_cons, List.map_cons]
          exact .cons (addr_mem_interp (A⫠) y₁) (.cons (addr_mem_interp (B⫠) y₂) hct')
        have hsn_big := ih ((.addr y₁, 0) :: (.addr y₂, 0) :: cs') hct_ys hpw_ys hsafe_ys
        have hsn_d2 : Relation.SN Step d.2 := by
          refine sn_of_le ?_ hsn_big
          have hle : d.2 ≤ Txn.mk (t.renamePath π) (.addr y₁) ::ₘ
              Txn.mk (u.renamePath π) (.addr y₂) ::ₘ d.2 :=
            le_trans (Multiset.le_cons_self _ _) (Multiset.le_cons_self _ _)
          convert hle using 1
          simp only [d, renamePathCtx_cons, List.map_cons, zipTxns_cons, compListSum_cons,
            Multiset.zero_add, ← Multiset.singleton_add]
          classical
          ext x; simp only [Multiset.count_add]; omega
        have hsafe_y : BoxSafe {y} ∅ (multisetAllAddrs d.2 ∪ d.1.allAddrs)
            (multisetBoxAddrs d.2 ∪ d.1.boxAddrs) := by
          simpa [Comp.allAddrs_eq, Comp.boxAddrs_eq, Finset.union_comm] using hsafe_dw.boxSafe.symm
        exact sn_swap_head (by simpa using sn_add_fresh_var hsn_d2 y d.1 hsafe_y)
      · have hsafe_d_a : BoxSafe d.allAddrs d.boxAddrs a.allAddrs a.boxAddrs := by
          refine hsafe_dw.boxSafe.mono (Finset.Subset.refl _) (Finset.Subset.refl _) ?_ ?_
          · simp only [Expr.allAddrs_tensor, multisetAllAddrs_add, Comp.allAddrs_eq]
            intro y hy; simp only [Finset.mem_union] at hy ⊢; tauto
          · simp only [Expr.boxAddrs_tensor, multisetBoxAddrs_add, Comp.boxAddrs_eq]
            intro y hy; simp only [Finset.mem_union] at hy ⊢; tauto
        have hsafe_d_b : BoxSafe d.allAddrs d.boxAddrs b.allAddrs b.boxAddrs := by
          refine hsafe_dw.boxSafe.mono (Finset.Subset.refl _) (Finset.Subset.refl _) ?_ ?_
          · simp only [Expr.allAddrs_tensor, multisetAllAddrs_add, Comp.allAddrs_eq]
            intro y hy; simp only [Finset.mem_union] at hy ⊢; tauto
          · simp only [Expr.boxAddrs_tensor, multisetBoxAddrs_add, Comp.boxAddrs_eq]
            intro y hy; simp only [Finset.mem_union] at hy ⊢; tauto
        have hpw_ab : (a :: b :: cs').Pairwise Comp.Safe := by
          rw [List.pairwise_cons, List.pairwise_cons]
          refine ⟨fun e he ↦ ?_, fun e he ↦ ?_, hpw.2⟩
          · rcases List.mem_cons.mp he with rfl | he'
            · exact hsafe_ab
            · exact (Comp.Safe.of_boxSafe (hsafe_d_a.mono
                ((mem_compListAllAddrs_of_mem he').trans
                  (by rw [hdA]; exact Finset.subset_union_right))
                ((mem_compListBoxAddrs_of_mem he').trans
                  (by rw [hdB]; exact Finset.subset_union_right))
                (Finset.Subset.refl _) (Finset.Subset.refl _))).symm
          · exact (Comp.Safe.of_boxSafe (hsafe_d_b.mono
              ((mem_compListAllAddrs_of_mem he).trans
                (by rw [hdA]; exact Finset.subset_union_right))
              ((mem_compListBoxAddrs_of_mem he).trans
                (by rw [hdB]; exact Finset.subset_union_right))
              (Finset.Subset.refl _) (Finset.Subset.refl _))).symm
        have hsafe_ab_j : BoxSafe
            (judgAllAddrs (renamePathCtx π ((t, A) :: (u, B) :: Γ)) (renamePathMultiset π S))
            (judgBoxAddrs (renamePathCtx π ((t, A) :: (u, B) :: Γ)) (renamePathMultiset π S))
            (compListAllAddrs (a :: b :: cs')) (compListBoxAddrs (a :: b :: cs')) := by
          simp only [compListAllAddrs_cons, compListBoxAddrs_cons]
          refine (hsafe_d_a.mono ?_ ?_ (Finset.Subset.refl _) (Finset.Subset.refl _)).union_right
            ((hsafe_d_b.mono ?_ ?_ (Finset.Subset.refl _) (Finset.Subset.refl _)).union_right
              hsafe_j_cs')
          · rw [hjudgA_eq, hdA]; exact Finset.subset_union_left
          · rw [hjudgB_eq, hdB]; exact Finset.subset_union_left
          · rw [hjudgA_eq, hdA]; exact Finset.subset_union_left
          · rw [hjudgB_eq, hdB]; exact Finset.subset_union_left
        have hsn_ih := ih (a :: b :: cs')
          (by simpa [renamePathCtx_cons] using CompListTyped.cons ha (CompListTyped.cons hb hct'))
          hpw_ab hsafe_ab_j
        have hsn_sw : Relation.SN Step
            (Txn.mk a.1 (t.renamePath π) ::ₘ Txn.mk b.1 (u.renamePath π) ::ₘ
              (d.2 + (a.2 + b.2))) := by
          have h1 : Relation.SN Step
              (Txn.mk (t.renamePath π) a.1 ::ₘ Txn.mk (u.renamePath π) b.1 ::ₘ
                (d.2 + (a.2 + b.2))) := by
            convert hsn_ih using 1
            simp only [d, renamePathCtx_cons, List.map_cons, zipTxns_cons, compListSum_cons,
              ← Multiset.singleton_add]
            classical
            ext x; simp only [Multiset.count_add]; omega
          have h2 := sn_swap_head h1
          rw [Multiset.cons_swap] at h2
          have h3 := sn_swap_head h2
          rwa [Multiset.cons_swap] at h3
        exact sn_swap_head (sn_pair_expansion hsn_sw)
  have hsafe_c0_d : c₀.Safe d := by
    refine Comp.Safe.of_boxSafe ?_
    rw [hdA, hdB]
    exact (hsafe.mono (Finset.Subset.refl _) (Finset.Subset.refl _)
      Finset.subset_union_left Finset.subset_union_left).symm.union_right
      (boxSafe_of_forall_mem_right fun e he ↦ (hpw.1 e he).boxSafe)
  simp only [cll_dual_parr, interp_tensor] at hc₀
  have hsn := sn_swap_head ((mem_orth_elim hc₀ hd_orth).apply hsafe_c0_d)
  have heq :
      renamePathMultiset π S + compListSum (c₀ :: cs') +
        zipTxns ((renamePathCtx π ((.parr t u, A ⅋ B) :: Γ)).map Prod.fst)
          ((c₀ :: cs').map Prod.fst) =
      Txn.mk d.1 c₀.1 ::ₘ (c₀.2 + d.2) := by
    simp only [d, renamePathCtx_cons, Expr.renamePath_parr, List.map_cons, zipTxns_cons,
      compListSum_cons, ← Multiset.singleton_add]
    classical
    ext x; simp only [Multiset.count_add]; omega
  rwa [heq]

/-- Semantic validity of `[Left]` (`⊕` left injection). -/
theorem semTyped_inl {t : Expr α Coin} {A B : Proposition Coin}
    {Γ : List (Expr α Coin × Proposition Coin)} {S : Multiset (Txn α Coin)}
    (π : List Bool)
    (ih : SemTyped (renamePathCtx π ((t, A) :: Γ)) (renamePathMultiset π S)) :
    SemTyped (renamePathCtx π ((.inl t, A ⊕ B) :: Γ)) (renamePathMultiset π S) := by
  refine semTyped_renamePath_cons_intro fun c₀ cs' hc₀ hct' hpw hlen hsafe ↦ ?_
  have hjudgA : judgAllAddrs (renamePathCtx π ((t, A) :: Γ)) (renamePathMultiset π S) =
      judgAllAddrs (renamePathCtx π ((.inl t, A ⊕ B) :: Γ)) (renamePathMultiset π S) := by
    simp [judgAllAddrs_eq]
  have hjudgB : judgBoxAddrs (renamePathCtx π ((t, A) :: Γ)) (renamePathMultiset π S) =
      judgBoxAddrs (renamePathCtx π ((.inl t, A ⊕ B) :: Γ)) (renamePathMultiset π S) := by
    simp [judgBoxAddrs_eq]
  let d : Comp α Coin := (t.renamePath π, renamePathMultiset π S + compListSum cs' +
    zipTxns ((renamePathCtx π Γ).map Prod.fst) (cs'.map Prod.fst))
  have hsafe_d : BoxSafe (judgAllAddrs (renamePathCtx π ((t, A) :: Γ)) (renamePathMultiset π S))
      (judgBoxAddrs (renamePathCtx π ((t, A) :: Γ)) (renamePathMultiset π S))
      (compListAllAddrs cs') (compListBoxAddrs cs') := by
    rw [hjudgA, hjudgB]
    exact hsafe.mono (Finset.Subset.refl _) (Finset.Subset.refl _)
      Finset.subset_union_right Finset.subset_union_right
  have hd : d ∈ interp A := semTyped_head_mem_interp (by simpa using ih) hct' hpw.2
    (by simpa [renamePathCtx_cons] using hsafe_d)
  have hsafe_c0 : c₀.Safe (.inl d.1, d.2) := by
    refine Comp.Safe.of_boxSafe ?_
    have hdA : Comp.allAddrs (.inl d.1, d.2) =
        judgAllAddrs (renamePathCtx π ((.inl t, A ⊕ B) :: Γ)) (renamePathMultiset π S) ∪
          compListAllAddrs cs' := by
      simpa [d] using comp_allAddrs_close (.inl (t.renamePath π)) (A ⊕ B)
        (renamePathCtx π Γ) (renamePathMultiset π S) cs' hlen
    have hdB : Comp.boxAddrs (.inl d.1, d.2) =
        judgBoxAddrs (renamePathCtx π ((.inl t, A ⊕ B) :: Γ)) (renamePathMultiset π S) ∪
          compListBoxAddrs cs' := by
      simpa [d] using comp_boxAddrs_close (.inl (t.renamePath π)) (A ⊕ B)
        (renamePathCtx π Γ) (renamePathMultiset π S) cs' hlen
    rw [hdA, hdB]
    exact (hsafe.mono (Finset.Subset.refl _) (Finset.Subset.refl _)
      Finset.subset_union_left Finset.subset_union_left).symm.union_right
      (boxSafe_of_forall_mem_right fun e he ↦ (hpw.1 e he).boxSafe)
  simp only [cll_dual_oplus, interp_with, Proposition.dual_involution] at hc₀
  have hsn := sn_swap_head ((mem_orth_elim hc₀ (mem_plusGen_inl hd)).apply hsafe_c0)
  have heq :
      renamePathMultiset π S + compListSum (c₀ :: cs') +
        zipTxns ((renamePathCtx π ((.inl t, A ⊕ B) :: Γ)).map Prod.fst)
          ((c₀ :: cs').map Prod.fst) =
      Txn.mk (.inl d.1) c₀.1 ::ₘ (c₀.2 + d.2) := by
    simp only [d, renamePathCtx_cons, Expr.renamePath_inl, List.map_cons, zipTxns_cons,
      compListSum_cons, ← Multiset.singleton_add]
    classical
    ext x; simp only [Multiset.count_add]; omega
  rwa [heq]

/-- Semantic validity of `[Right]` (`⊕` right injection). -/
theorem semTyped_inr {u : Expr α Coin} {A B : Proposition Coin}
    {Γ : List (Expr α Coin × Proposition Coin)} {S : Multiset (Txn α Coin)}
    (π : List Bool)
    (ih : SemTyped (renamePathCtx π ((u, B) :: Γ)) (renamePathMultiset π S)) :
    SemTyped (renamePathCtx π ((.inr u, A ⊕ B) :: Γ)) (renamePathMultiset π S) := by
  refine semTyped_renamePath_cons_intro fun c₀ cs' hc₀ hct' hpw hlen hsafe ↦ ?_
  have hjudgA : judgAllAddrs (renamePathCtx π ((u, B) :: Γ)) (renamePathMultiset π S) =
      judgAllAddrs (renamePathCtx π ((.inr u, A ⊕ B) :: Γ)) (renamePathMultiset π S) := by
    simp [judgAllAddrs_eq]
  have hjudgB : judgBoxAddrs (renamePathCtx π ((u, B) :: Γ)) (renamePathMultiset π S) =
      judgBoxAddrs (renamePathCtx π ((.inr u, A ⊕ B) :: Γ)) (renamePathMultiset π S) := by
    simp [judgBoxAddrs_eq]
  let d : Comp α Coin := (u.renamePath π, renamePathMultiset π S + compListSum cs' +
    zipTxns ((renamePathCtx π Γ).map Prod.fst) (cs'.map Prod.fst))
  have hsafe_d : BoxSafe (judgAllAddrs (renamePathCtx π ((u, B) :: Γ)) (renamePathMultiset π S))
      (judgBoxAddrs (renamePathCtx π ((u, B) :: Γ)) (renamePathMultiset π S))
      (compListAllAddrs cs') (compListBoxAddrs cs') := by
    rw [hjudgA, hjudgB]
    exact hsafe.mono (Finset.Subset.refl _) (Finset.Subset.refl _)
      Finset.subset_union_right Finset.subset_union_right
  have hd : d ∈ interp B := semTyped_head_mem_interp (by simpa using ih) hct' hpw.2
    (by simpa [renamePathCtx_cons] using hsafe_d)
  have hsafe_c0 : c₀.Safe (.inr d.1, d.2) := by
    refine Comp.Safe.of_boxSafe ?_
    have hdA : Comp.allAddrs (.inr d.1, d.2) =
        judgAllAddrs (renamePathCtx π ((.inr u, A ⊕ B) :: Γ)) (renamePathMultiset π S) ∪
          compListAllAddrs cs' := by
      simpa [d] using comp_allAddrs_close (.inr (u.renamePath π)) (A ⊕ B)
        (renamePathCtx π Γ) (renamePathMultiset π S) cs' hlen
    have hdB : Comp.boxAddrs (.inr d.1, d.2) =
        judgBoxAddrs (renamePathCtx π ((.inr u, A ⊕ B) :: Γ)) (renamePathMultiset π S) ∪
          compListBoxAddrs cs' := by
      simpa [d] using comp_boxAddrs_close (.inr (u.renamePath π)) (A ⊕ B)
        (renamePathCtx π Γ) (renamePathMultiset π S) cs' hlen
    rw [hdA, hdB]
    exact (hsafe.mono (Finset.Subset.refl _) (Finset.Subset.refl _)
      Finset.subset_union_left Finset.subset_union_left).symm.union_right
      (boxSafe_of_forall_mem_right fun e he ↦ (hpw.1 e he).boxSafe)
  simp only [cll_dual_oplus, interp_with, Proposition.dual_involution] at hc₀
  have hsn := sn_swap_head ((mem_orth_elim hc₀ (mem_plusGen_inr hd)).apply hsafe_c0)
  have heq :
      renamePathMultiset π S + compListSum (c₀ :: cs') +
        zipTxns ((renamePathCtx π ((.inr u, A ⊕ B) :: Γ)).map Prod.fst)
          ((c₀ :: cs').map Prod.fst) =
      Txn.mk (.inr d.1) c₀.1 ::ₘ (c₀.2 + d.2) := by
    simp only [d, renamePathCtx_cons, Expr.renamePath_inr, List.map_cons, zipTxns_cons,
      compListSum_cons, ← Multiset.singleton_add]
    classical
    ext x; simp only [Multiset.count_add]; omega
  rwa [heq]

end SemTypedCore

end Papers.arxiv_1506_01001
