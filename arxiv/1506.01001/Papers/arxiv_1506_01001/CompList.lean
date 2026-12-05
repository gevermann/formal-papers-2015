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

public import Papers.arxiv_1506_01001.Biorthogonality
import Mathlib.Data.List.Perm.Basic

/-! # Component Lists, Multi-Variable Splitting, and Biorthogonal Peeling

List-level infrastructure for the biorthogonality fundamental theorem (`Termination.lean`):

1. **Component lists**: `compListSum`, `compListAllAddrs`, `compListBoxAddrs`, `CompListTyped`,
   `CompListBangGen`, permutation transport `perm_compList`, and footprint bounds.
2. **Multi-variable address splitting (`sn_split_var_list`)**: simultaneously links a duplicate-free
   list of fresh addresses `xs` between two expression lists `es` and `fs` (used uniformly by
   `[With]`, `[Read]`, `[Dispose]`, and `[Copy]`).
3. **Coinductive `[Copy]` list splitting (`split_bangGen_list`)**: splits a list of `BangGen`
   components into two mutually `BoxSafe` fresh lists with backward SN transfer.
4. **Biorthogonal peeling (`peel_bangGen`)**: peels `⟦!(G⊥)⟧ = (BangGen ⟦G⊥⟧)⊥⊥` arguments down
   to `BangGen ⟦G⊥⟧` for the `[Replication]` case.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_1506_01001

open Cslib.Logic.CLL
open Cslib.Logic.CLL.Proposition

section CompLists

variable {α Coin : Type*} [DecidableEq α]

/-! ## Basic Operations on Component Lists -/

omit [DecidableEq α] in
/-- Sum of internal transaction multisets across a list of components. -/
def compListSum : List (Comp α Coin) → Multiset (Txn α Coin)
  | [] => 0
  | c :: cs => c.2 + compListSum cs

omit [DecidableEq α] in
@[simp]
theorem compListSum_nil : compListSum ([] : List (Comp α Coin)) = 0 := by rfl

omit [DecidableEq α] in
@[simp]
theorem compListSum_cons (c : Comp α Coin) (cs : List (Comp α Coin)) :
    compListSum (c :: cs) = c.2 + compListSum cs := by rfl

omit [DecidableEq α] in
@[simp]
theorem compListSum_append (cs₁ cs₂ : List (Comp α Coin)) :
    compListSum (cs₁ ++ cs₂) = compListSum cs₁ + compListSum cs₂ := by
  induction cs₁ with
  | nil => simp
  | cons c cs₁ ih => simp [ih, Multiset.add_assoc]

/-- Full address footprint of a list of components. -/
def compListAllAddrs : List (Comp α Coin) → Finset (Addr α)
  | [] => ∅
  | c :: cs => c.allAddrs ∪ compListAllAddrs cs

/-- `!`-box address footprint of a list of components. -/
def compListBoxAddrs : List (Comp α Coin) → Finset (Addr α)
  | [] => ∅
  | c :: cs => c.boxAddrs ∪ compListBoxAddrs cs

@[simp]
theorem compListAllAddrs_nil : compListAllAddrs ([] : List (Comp α Coin)) = ∅ := by rfl

@[simp]
theorem compListAllAddrs_cons (c : Comp α Coin) (cs : List (Comp α Coin)) :
    compListAllAddrs (c :: cs) = c.allAddrs ∪ compListAllAddrs cs := by rfl

@[simp]
theorem compListBoxAddrs_nil : compListBoxAddrs ([] : List (Comp α Coin)) = ∅ := by rfl

@[simp]
theorem compListBoxAddrs_cons (c : Comp α Coin) (cs : List (Comp α Coin)) :
    compListBoxAddrs (c :: cs) = c.boxAddrs ∪ compListBoxAddrs cs := by rfl

@[simp]
theorem compListAllAddrs_append (cs₁ cs₂ : List (Comp α Coin)) :
    compListAllAddrs (cs₁ ++ cs₂) = compListAllAddrs cs₁ ∪ compListAllAddrs cs₂ := by
  induction cs₁ with
  | nil => simp
  | cons c cs₁ ih => simp [ih, Finset.union_assoc]

@[simp]
theorem compListBoxAddrs_append (cs₁ cs₂ : List (Comp α Coin)) :
    compListBoxAddrs (cs₁ ++ cs₂) = compListBoxAddrs cs₁ ∪ compListBoxAddrs cs₂ := by
  induction cs₁ with
  | nil => simp
  | cons c cs₁ ih => simp [ih, Finset.union_assoc]

theorem compListBoxAddrs_subset_allAddrs (cs : List (Comp α Coin)) :
    compListBoxAddrs cs ⊆ compListAllAddrs cs := by
  induction cs with
  | nil => exact Finset.Subset.refl _
  | cons c cs ih => exact Finset.union_subset_union c.boxAddrs_subset_allAddrs ih

theorem compListAllAddrs_eq_union (cs : List (Comp α Coin)) :
    compListAllAddrs cs =
      listExprAllAddrs (cs.map Prod.fst) ∪ multisetAllAddrs (compListSum cs) := by
  induction cs with
  | nil => simp [listExprAllAddrs_nil]
  | cons c cs ih =>
    simp only [compListAllAddrs_cons, List.map_cons, listExprAllAddrs_cons, compListSum_cons,
      multisetAllAddrs_add, ih, Comp.allAddrs_eq]
    ext x
    simp only [Finset.mem_union]
    tauto

theorem compListBoxAddrs_eq_union (cs : List (Comp α Coin)) :
    compListBoxAddrs cs =
      listExprBoxAddrs (cs.map Prod.fst) ∪ multisetBoxAddrs (compListSum cs) := by
  induction cs with
  | nil => simp [listExprBoxAddrs_nil]
  | cons c cs ih =>
    simp only [compListBoxAddrs_cons, List.map_cons, listExprBoxAddrs_cons, compListSum_cons,
      multisetBoxAddrs_add, ih, Comp.boxAddrs_eq]
    ext x
    simp only [Finset.mem_union]
    tauto

theorem mem_compListAllAddrs_of_mem {c : Comp α Coin} {cs : List (Comp α Coin)} (hc : c ∈ cs) :
    c.allAddrs ⊆ compListAllAddrs cs := by
  induction cs with
  | nil => cases hc
  | cons d cs ih =>
    rcases List.mem_cons.mp hc with rfl | hc'
    · exact Finset.subset_union_left
    · exact (ih hc').trans Finset.subset_union_right

theorem mem_compListBoxAddrs_of_mem {c : Comp α Coin} {cs : List (Comp α Coin)} (hc : c ∈ cs) :
    c.boxAddrs ⊆ compListBoxAddrs cs := by
  induction cs with
  | nil => cases hc
  | cons d cs ih =>
    rcases List.mem_cons.mp hc with rfl | hc'
    · exact Finset.subset_union_left
    · exact (ih hc').trans Finset.subset_union_right

theorem boxSafe_of_forall_mem_right {A B : Finset (Addr α)} {cs : List (Comp α Coin)}
    (h : ∀ c ∈ cs, BoxSafe A B c.allAddrs c.boxAddrs) :
    BoxSafe A B (compListAllAddrs cs) (compListBoxAddrs cs) := by
  induction cs with
  | nil => exact BoxSafe.empty_right A B
  | cons c cs ih =>
    exact (h c (List.mem_cons_self ..)).union_right
      (ih fun d hd ↦ h d (List.mem_cons_of_mem _ hd))

theorem boxSafe_of_forall_mem_left {A B : Finset (Addr α)} {cs : List (Comp α Coin)}
    (h : ∀ c ∈ cs, BoxSafe c.allAddrs c.boxAddrs A B) :
    BoxSafe (compListAllAddrs cs) (compListBoxAddrs cs) A B :=
  (boxSafe_of_forall_mem_right fun c hc ↦ (h c hc).symm).symm

theorem forall_safe_of_boxSafe_right {A B : Finset (Addr α)} {cs : List (Comp α Coin)}
    (h : BoxSafe A B (compListAllAddrs cs) (compListBoxAddrs cs)) :
    ∀ c ∈ cs, BoxSafe A B c.allAddrs c.boxAddrs :=
  fun _ hc ↦ h.mono (Finset.Subset.refl _) (Finset.Subset.refl _)
    (mem_compListAllAddrs_of_mem hc) (mem_compListBoxAddrs_of_mem hc)

theorem pairwise_safe_iff_boxSafe {cs₁ cs₂ : List (Comp α Coin)} :
    (∀ c₁ ∈ cs₁, ∀ c₂ ∈ cs₂, c₁.Safe c₂) ↔
      BoxSafe (compListAllAddrs cs₁) (compListBoxAddrs cs₁)
        (compListAllAddrs cs₂) (compListBoxAddrs cs₂) := by
  constructor
  · intro h
    exact boxSafe_of_forall_mem_left fun c₁ hc₁ ↦
      boxSafe_of_forall_mem_right fun c₂ hc₂ ↦ (h c₁ hc₁ c₂ hc₂).boxSafe
  · intro h c₁ hc₁ c₂ hc₂
    exact Comp.Safe.of_boxSafe (h.mono (mem_compListAllAddrs_of_mem hc₁)
      (mem_compListBoxAddrs_of_mem hc₁) (mem_compListAllAddrs_of_mem hc₂)
      (mem_compListBoxAddrs_of_mem hc₂))

/-! ## Component-List Typing and `BangGen` Membership -/

/-- Pointwise membership of a component list in the biorthogonal interpretations of types `As`. -/
inductive CompListTyped : List (Comp α Coin) → List (Proposition Coin) → Prop where
  | nil : CompListTyped [] []
  | cons {c : Comp α Coin} {A : Proposition Coin}
      {cs : List (Comp α Coin)} {As : List (Proposition Coin)} :
      c ∈ interp A → CompListTyped cs As → CompListTyped (c :: cs) (A :: As)

theorem CompListTyped.length_eq {cs : List (Comp α Coin)} {As : List (Proposition Coin)}
    (h : CompListTyped cs As) : cs.length = As.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem CompListTyped.append {cs₁ cs₂ : List (Comp α Coin)} {As₁ As₂ : List (Proposition Coin)}
    (h₁ : CompListTyped cs₁ As₁) (h₂ : CompListTyped cs₂ As₂) :
    CompListTyped (cs₁ ++ cs₂) (As₁ ++ As₂) := by
  induction h₁ with
  | nil => exact h₂
  | cons hc _ ih => exact .cons hc ih

theorem CompListTyped.split_append {cs : List (Comp α Coin)} {As₁ As₂ : List (Proposition Coin)}
    (h : CompListTyped cs (As₁ ++ As₂)) :
    ∃ cs₁ cs₂, cs = cs₁ ++ cs₂ ∧ CompListTyped cs₁ As₁ ∧ CompListTyped cs₂ As₂ := by
  induction As₁ generalizing cs with
  | nil => exact ⟨[], cs, rfl, .nil, h⟩
  | cons A As₁ ih =>
    cases h with
    | cons hc hrest =>
      obtain ⟨cs₁, cs₂, rfl, h₁, h₂⟩ := ih hrest
      exact ⟨_ :: cs₁, cs₂, rfl, .cons hc h₁, h₂⟩

/-- Pointwise membership of a component list in `BangGen (interp (G⫠))`. -/
inductive CompListBangGen : List (Comp α Coin) → List (Proposition Coin) → Prop where
  | nil : CompListBangGen [] []
  | cons {b : Comp α Coin} {G : Proposition Coin}
      {bs : List (Comp α Coin)} {Gs : List (Proposition Coin)} :
      b ∈ BangGen (interp (G⫠)) → CompListBangGen bs Gs → CompListBangGen (b :: bs) (G :: Gs)

theorem CompListBangGen.length_eq {bs : List (Comp α Coin)} {Gs : List (Proposition Coin)}
    (h : CompListBangGen bs Gs) : bs.length = Gs.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem CompListBangGen.append {bs₁ bs₂ : List (Comp α Coin)} {Gs₁ Gs₂ : List (Proposition Coin)}
    (h₁ : CompListBangGen bs₁ Gs₁) (h₂ : CompListBangGen bs₂ Gs₂) :
    CompListBangGen (bs₁ ++ bs₂) (Gs₁ ++ Gs₂) := by
  induction h₁ with
  | nil => exact h₂
  | cons hb _ ih => exact .cons hb ih

/-- Every `BangGen`-typed component list is in particular typed at `((Gs.map quest).map dual)`. -/
theorem CompListBangGen.toTyped {bs : List (Comp α Coin)} {Gs : List (Proposition Coin)}
    (h : CompListBangGen bs Gs) :
    CompListTyped bs ((Gs.map Proposition.quest).map Proposition.dual) := by
  induction h with
  | nil => exact .nil
  | cons hb _ ih =>
    refine .cons ?_ ih
    simp only [cll_dual_quest, interp_bang]
    exact subset_orth_orth _ hb

/-- Strong normalization of the internal transaction sum of any pairwise-safe typed component
list. -/
theorem sn_compListSum_of_typed [Infinite α] {cs : List (Comp α Coin)}
    {As : List (Proposition Coin)}
    (ht : CompListTyped cs As) (hpw : cs.Pairwise Comp.Safe) :
    Relation.SN Step (compListSum cs) := by
  induction ht with
  | nil => exact sn_zero
  | @cons c A cs As hc hrest ih =>
    rw [List.pairwise_cons] at hpw
    have hsn1 : Relation.SN Step c.2 := sn_of_mem_interp hc
    have hsn2 : Relation.SN Step (compListSum cs) := ih hpw.2
    have hsafe_all : BoxSafe c.allAddrs c.boxAddrs (compListAllAddrs cs) (compListBoxAddrs cs) :=
      boxSafe_of_forall_mem_right fun d hd ↦ (hpw.1 d hd).boxSafe
    have hsafe : BoxSafe (multisetAllAddrs c.2) (multisetBoxAddrs c.2)
        (multisetAllAddrs (compListSum cs)) (multisetBoxAddrs (compListSum cs)) := by
      refine hsafe_all.mono ?_ ?_ ?_ ?_
      · rw [Comp.allAddrs_eq]; exact Finset.subset_union_right
      · rw [Comp.boxAddrs_eq]; exact Finset.subset_union_right
      · rw [compListAllAddrs_eq_union]; exact Finset.subset_union_right
      · rw [compListBoxAddrs_eq_union]; exact Finset.subset_union_right
    exact sn_add_of_boxSafe hsn1 hsn2 hsafe

/-! ## `zipTxns` Helpers and Permutation Transport -/

theorem listExprAllAddrs_subset_zipTxns_right {es fs : List (Expr α Coin)}
    (h : es.length = fs.length) :
    listExprAllAddrs fs ⊆ multisetAllAddrs (zipTxns es fs) := by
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
        (Finset.subset_union_right.trans Finset.subset_union_left)
        ((ih (Nat.succ.inj h)).trans Finset.subset_union_right)

theorem listExprBoxAddrs_subset_zipTxns_right {es fs : List (Expr α Coin)}
    (h : es.length = fs.length) :
    listExprBoxAddrs fs ⊆ multisetBoxAddrs (zipTxns es fs) := by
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
        (Finset.subset_union_right.trans Finset.subset_union_left)
        ((ih (Nat.succ.inj h)).trans Finset.subset_union_right)

omit [DecidableEq α] in
/-- Flipping the orientation of every transaction in `zipTxns es fs` preserves strong
normalization. -/
theorem sn_zipTxns_swap {es fs : List (Expr α Coin)} {R : Multiset (Txn α Coin)}
    (hsn : Relation.SN Step (zipTxns es fs + R)) :
    Relation.SN Step (zipTxns fs es + R) := by
  induction es generalizing fs R with
  | nil =>
    cases fs <;> simpa using hsn
  | cons e es ih =>
    cases fs with
    | nil => simpa using hsn
    | cons f fs =>
      simp only [zipTxns_cons, Multiset.cons_add] at hsn ⊢
      have h1 : Relation.SN Step (zipTxns es fs + (Txn.mk f e ::ₘ R)) := by
        rw [Multiset.add_cons]
        exact sn_swap_head hsn
      have h2 := ih h1
      rwa [Multiset.add_cons] at h2

omit [DecidableEq α] in
theorem zipTxns_map_addr_eq {xs : List (Addr α)} (f : Addr α → Expr α Coin) :
    zipTxns (xs.map Expr.addr) (xs.map f) =
      Multiset.ofList (xs.map fun x ↦ Txn.mk (.addr x) (f x)) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, zipTxns_cons, ← Multiset.cons_coe, ih]

/-- Transport a component list along a permutation of the typed context `Γ₁.Perm Γ₂`. -/
theorem perm_compList {Γ₁ Γ₂ : List (Expr α Coin × Proposition Coin)} (hperm : Γ₁.Perm Γ₂) :
    ∀ {cs₁ : List (Comp α Coin)},
      CompListTyped cs₁ (Γ₁.map fun p ↦ p.2⫠) →
      cs₁.Pairwise Comp.Safe →
      ∃ cs₂ : List (Comp α Coin),
        cs₁.Perm cs₂ ∧
        CompListTyped cs₂ (Γ₂.map fun p ↦ p.2⫠) ∧
        cs₂.Pairwise Comp.Safe ∧
        compListSum cs₁ = compListSum cs₂ ∧
        compListAllAddrs cs₁ = compListAllAddrs cs₂ ∧
        compListBoxAddrs cs₁ = compListBoxAddrs cs₂ ∧
        zipTxns (Γ₁.map Prod.fst) (cs₁.map Prod.fst) =
          zipTxns (Γ₂.map Prod.fst) (cs₂.map Prod.fst) := by
  induction hperm with
  | nil =>
    intro cs₁ hct _
    cases hct
    exact ⟨[], .nil, .nil, .nil, rfl, rfl, rfl, rfl⟩
  | cons p hp ih =>
    intro cs₁ hct hpw
    cases hct with
    | @cons c _ cs₁' _ hc hct' =>
      rw [List.pairwise_cons] at hpw
      obtain ⟨cs₂', hperm_cs, hct₂', hpw₂', hsum, hall, hbox, hzip⟩ := ih hct' hpw.2
      refine ⟨c :: cs₂', hperm_cs.cons c, .cons hc hct₂', ?_, ?_, ?_, ?_, ?_⟩
      · rw [List.pairwise_cons]
        exact ⟨fun d hd ↦ hpw.1 d (hperm_cs.mem_iff.mpr hd), hpw₂'⟩
      · simp [hsum]
      · simp [hall]
      · simp [hbox]
      · simp [hzip]
  | swap p q l =>
    intro cs₁ hct hpw
    cases hct with
    | @cons c₁ _ cs' _ hc₁ hct₁ =>
      cases hct₁ with
      | @cons c₂ _ cs'' _ hc₂ hct₂ =>
        rw [List.pairwise_cons] at hpw
        rcases hpw with ⟨h1, hpw'⟩
        rw [List.pairwise_cons] at hpw'
        rcases hpw' with ⟨h2, hpw''⟩
        refine ⟨c₂ :: c₁ :: cs'', List.Perm.swap c₂ c₁ cs'', .cons hc₂ (.cons hc₁ hct₂), ?_, ?_,
          ?_, ?_, ?_⟩
        · rw [List.pairwise_cons, List.pairwise_cons]
          refine ⟨fun d hd ↦ ?_, ⟨fun d hd ↦ h1 d (List.mem_cons_of_mem _ hd), hpw''⟩⟩
          rcases List.mem_cons.mp hd with rfl | hd'
          · exact (h1 c₂ (List.mem_cons_self ..)).symm
          · exact h2 d hd'
        · simp only [compListSum_cons]
          rw [← Multiset.add_assoc, Multiset.add_comm c₁.2 c₂.2, Multiset.add_assoc]
        · simp only [compListAllAddrs_cons]
          exact Finset.union_left_comm c₁.allAddrs c₂.allAddrs (compListAllAddrs cs'')
        · simp only [compListBoxAddrs_cons]
          exact Finset.union_left_comm c₁.boxAddrs c₂.boxAddrs (compListBoxAddrs cs'')
        · simp only [List.map_cons, zipTxns_cons]
          exact Multiset.cons_swap _ _ _
  | trans _ _ ih₁ ih₂ =>
    intro cs₁ hct hpw
    obtain ⟨cs₂, hp₁, hct₂, hpw₂, hs₁, ha₁, hb₁, hz₁⟩ := ih₁ hct hpw
    obtain ⟨cs₃, hp₂, hct₃, hpw₃, hs₂, ha₂, hb₂, hz₂⟩ := ih₂ hct₂ hpw₂
    exact ⟨cs₃, hp₁.trans hp₂, hct₃, hpw₃, hs₁.trans hs₂, ha₁.trans ha₂, hb₁.trans hb₂,
      hz₁.trans hz₂⟩

/-! ## Multi-Variable Address Splitting (`sn_split_var_list`) -/

/-- Simultaneously split a duplicate-free list of fresh addresses `xs` between two expression lists
`es` and `fs`: strong normalization of `zipTxns es fs + R` lifts to
`zipTxns (xs.map addr) es + zipTxns (xs.map addr) fs + R`. -/
theorem sn_split_var_list {xs : List (Addr α)} {es fs : List (Expr α Coin)}
    {R : Multiset (Txn α Coin)}
    (hnd : xs.Nodup)
    (hlen₁ : xs.length = es.length) (hlen₂ : xs.length = fs.length)
    (hsafe : BoxSafe xs.toFinset ∅
      (multisetAllAddrs R ∪ listExprAllAddrs es ∪ listExprAllAddrs fs)
      (multisetBoxAddrs R ∪ listExprBoxAddrs es ∪ listExprBoxAddrs fs))
    (hsn : Relation.SN Step (zipTxns es fs + R)) :
    Relation.SN Step (zipTxns (xs.map Expr.addr) es + zipTxns (xs.map Expr.addr) fs + R) := by
  induction xs generalizing es fs R with
  | nil =>
    cases es with
    | cons _ _ => simp at hlen₁
    | nil =>
      cases fs with
      | cons _ _ => simp at hlen₂
      | nil => simpa using hsn
  | cons x xs ih =>
    cases es with
    | nil => simp at hlen₁
    | cons e es =>
      cases fs with
      | nil => simp at hlen₂
      | cons f fs =>
        rw [List.nodup_cons] at hnd
        have hlen₁' : xs.length = es.length := Nat.succ.inj hlen₁
        have hlen₂' : xs.length = fs.length := Nat.succ.inj hlen₂
        have hxs_sub_cons : xs.toFinset ⊆ (x :: xs).toFinset := by
          intro y hy; simp only [List.toFinset_cons, Finset.mem_insert]; exact Or.inr hy
        have hx_sub_cons : ({x} : Finset (Addr α)) ⊆ (x :: xs).toFinset := by
          intro y hy; simp only [Finset.mem_singleton] at hy; subst hy; simp
        have hsafe_ih : BoxSafe xs.toFinset ∅
            (multisetAllAddrs (Txn.mk e f ::ₘ R) ∪ listExprAllAddrs es ∪ listExprAllAddrs fs)
            (multisetBoxAddrs (Txn.mk e f ::ₘ R) ∪ listExprBoxAddrs es ∪ listExprBoxAddrs fs) := by
          refine hsafe.mono hxs_sub_cons (Finset.Subset.refl _) ?_ ?_
          · intro y hy
            simp only [multisetAllAddrs_cons, Txn.allAddrs_mk, listExprAllAddrs_cons,
              Finset.mem_union] at hy ⊢
            tauto
          · intro y hy
            simp only [multisetBoxAddrs_cons, Txn.boxAddrs_mk, listExprBoxAddrs_cons,
              Finset.mem_union] at hy ⊢
            tauto
        have hsn_ih_arg : Relation.SN Step (zipTxns es fs + (Txn.mk e f ::ₘ R)) := by
          rw [Multiset.add_cons]
          simpa [zipTxns_cons, Multiset.cons_add] using hsn
        have hsn_mid : Relation.SN Step
            (Txn.mk e f ::ₘ
              (zipTxns (xs.map Expr.addr) es + zipTxns (xs.map Expr.addr) fs + R)) := by
          have := ih hnd.2 hlen₁' hlen₂' hsafe_ih hsn_ih_arg
          simpa [Multiset.add_cons] using this
        have hsafe_x_xs : BoxSafe {x} ∅ xs.toFinset ∅ := by
          refine BoxSafe.intro ?_ (fun _ h ↦ (Finset.notMem_empty _ h).elim)
            (fun _ h ↦ (Finset.notMem_empty _ h).elim)
          rw [Finset.disjoint_singleton_left, List.mem_toFinset]
          exact hnd.1
        have hsafe_x_rest : BoxSafe {x} ∅
            (multisetAllAddrs R ∪ listExprAllAddrs (e :: es) ∪ listExprAllAddrs (f :: fs))
            (multisetBoxAddrs R ∪ listExprBoxAddrs (e :: es) ∪ listExprBoxAddrs (f :: fs)) :=
          hsafe.mono hx_sub_cons (Finset.Subset.refl _) (Finset.Subset.refl _)
            (Finset.Subset.refl _)
        have hsafe_x_comb := hsafe_x_xs.union_right hsafe_x_rest
        have hsafe_x : BoxSafe {x} ∅
            (multisetAllAddrs
              (zipTxns (xs.map Expr.addr) es + zipTxns (xs.map Expr.addr) fs + R) ∪
              e.allAddrs ∪ f.allAddrs)
            (multisetBoxAddrs
              (zipTxns (xs.map Expr.addr) es + zipTxns (xs.map Expr.addr) fs + R) ∪
              e.boxAddrs ∪ f.boxAddrs) := by
          refine hsafe_x_comb.mono (Finset.Subset.refl _) (Finset.Subset.refl _) ?_ ?_
          · intro y hy
            simp only [multisetAllAddrs_add, Finset.mem_union] at hy ⊢
            rcases hy with (((h | h) | h) | h) | h
            · have hz := multisetAllAddrs_zipTxns_subset _ _ h
              rw [listExprAllAddrs_map_addr, Finset.mem_union] at hz
              simp only [listExprAllAddrs_cons, Finset.mem_union]
              tauto
            · have hz := multisetAllAddrs_zipTxns_subset _ _ h
              rw [listExprAllAddrs_map_addr, Finset.mem_union] at hz
              simp only [listExprAllAddrs_cons, Finset.mem_union]
              tauto
            · simp only [listExprAllAddrs_cons, Finset.mem_union]; tauto
            · simp only [listExprAllAddrs_cons, Finset.mem_union]; tauto
            · simp only [listExprAllAddrs_cons, Finset.mem_union]; tauto
          · intro y hy
            simp only [multisetBoxAddrs_add, Finset.empty_union, Finset.mem_union] at hy ⊢
            rcases hy with (((h | h) | h) | h) | h
            · have hz := multisetBoxAddrs_zipTxns_subset _ _ h
              rw [listExprBoxAddrs_map_addr, Finset.empty_union] at hz
              simp only [listExprBoxAddrs_cons, Finset.mem_union]
              tauto
            · have hz := multisetBoxAddrs_zipTxns_subset _ _ h
              rw [listExprBoxAddrs_map_addr, Finset.empty_union] at hz
              simp only [listExprBoxAddrs_cons, Finset.mem_union]
              tauto
            · simp only [listExprBoxAddrs_cons, Finset.mem_union]; tauto
            · simp only [listExprBoxAddrs_cons, Finset.mem_union]; tauto
            · simp only [listExprBoxAddrs_cons, Finset.mem_union]; tauto
        have hres := sn_split_var x hsafe_x hsn_mid
        have heq :
            zipTxns ((x :: xs).map Expr.addr) (e :: es) +
              zipTxns ((x :: xs).map Expr.addr) (f :: fs) + R =
            Txn.mk (.addr x) e ::ₘ Txn.mk (.addr x) f ::ₘ
              (zipTxns (xs.map Expr.addr) es + zipTxns (xs.map Expr.addr) fs + R) := by
          simp only [List.map_cons, zipTxns_cons, ← Multiset.singleton_add]
          classical
          ext t; simp only [Multiset.count_add]; omega
        rwa [heq]

/-! ## Multi-Component Coinductive `[Copy]` Splitting (`split_bangGen_list`) -/

private theorem listExprAllAddrs_append (es₁ es₂ : List (Expr α Coin)) :
    listExprAllAddrs (es₁ ++ es₂) = listExprAllAddrs es₁ ∪ listExprAllAddrs es₂ := by
  induction es₁ with
  | nil => simp [listExprAllAddrs_nil]
  | cons e es₁ ih => simp [listExprAllAddrs_cons, ih, Finset.union_assoc]

private theorem listExprBoxAddrs_append (es₁ es₂ : List (Expr α Coin)) :
    listExprBoxAddrs (es₁ ++ es₂) = listExprBoxAddrs es₁ ∪ listExprBoxAddrs es₂ := by
  induction es₁ with
  | nil => simp [listExprBoxAddrs_nil]
  | cons e es₁ ih => simp [listExprBoxAddrs_cons, ih, Finset.union_assoc]

private theorem listExprAllAddrs_map_contract (xs : List (Addr α)) :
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

private theorem listExprBoxAddrs_map_contract (xs : List (Addr α)) :
    listExprBoxAddrs
      (xs.map fun z ↦ (Expr.contract (.addr z.left) (.addr z.right) : Expr α Coin)) = ∅ := by
  induction xs with
  | nil => simp [listExprBoxAddrs_nil]
  | cons z zs ih =>
    simp only [List.map_cons, listExprBoxAddrs_cons, Expr.boxAddrs_contract,
      Expr.boxAddrs_addr, Finset.union_empty, ih]

/-- Simultaneously split a pairwise-safe list of `BangGen` components into two mutually `BoxSafe`
lists outside `(avoidA, avoidB)`, with backward SN transfer across all `contract(x^l, x^r)` links.
-/
theorem split_bangGen_list {bs : List (Comp α Coin)} {Gs : List (Proposition Coin)}
    {xs : List (Addr α)} {avoidA avoidB : Finset (Addr α)}
    (hbg : CompListBangGen bs Gs)
    (hpw : bs.Pairwise Comp.Safe)
    (hlen : xs.length = bs.length)
    (hB : avoidB ⊆ avoidA)
    (hxs_sub : xs.toFinset.image Addr.left ∪ xs.toFinset.image Addr.right ⊆ avoidA)
    (hsafe : BoxSafe (compListAllAddrs bs) (compListBoxAddrs bs) avoidA avoidB) :
    ∃ bs₁ bs₂ : List (Comp α Coin),
      CompListBangGen bs₁ Gs ∧
      CompListBangGen bs₂ Gs ∧
      bs₁.Pairwise Comp.Safe ∧
      bs₂.Pairwise Comp.Safe ∧
      BoxSafe (compListAllAddrs bs₁) (compListBoxAddrs bs₁)
        (compListAllAddrs bs₂) (compListBoxAddrs bs₂) ∧
      BoxSafe (compListAllAddrs bs₁) (compListBoxAddrs bs₁) avoidA avoidB ∧
      BoxSafe (compListAllAddrs bs₂) (compListBoxAddrs bs₂) avoidA avoidB ∧
      ∀ (R : Multiset (Txn α Coin)),
        multisetAllAddrs R ⊆ avoidA →
        multisetBoxAddrs R ⊆ avoidB →
        Relation.SN Step
          (zipTxns (bs₁.map Prod.fst) ((xs.map Addr.left).map Expr.addr) +
           zipTxns (bs₂.map Prod.fst) ((xs.map Addr.right).map Expr.addr) +
           (R + compListSum bs₁ + compListSum bs₂)) →
        Relation.SN Step
          (zipTxns (bs.map Prod.fst)
            (xs.map fun x ↦ Expr.contract (.addr x.left) (.addr x.right)) +
           (R + compListSum bs)) := by
  induction hbg generalizing xs avoidA avoidB with
  | nil =>
    cases xs with
    | cons _ _ => simp at hlen
    | nil =>
      refine ⟨[], [], .nil, .nil, .nil, .nil, BoxSafe.empty_left _ _, BoxSafe.empty_left _ _,
        BoxSafe.empty_left _ _, ?_⟩
      intro R _ _ hsn
      simpa using hsn
  | @cons b G bs Gs hb hbg' ih =>
    cases xs with
    | nil => simp at hlen
    | cons x xs =>
      rw [List.pairwise_cons] at hpw
      have hlen' : xs.length = bs.length := Nat.succ.inj hlen
      have hsafe_b_avoid : BoxSafe b.allAddrs b.boxAddrs avoidA avoidB :=
        hsafe.mono Finset.subset_union_left Finset.subset_union_left
          (Finset.Subset.refl _) (Finset.Subset.refl _)
      have hsafe_bs_avoid : BoxSafe (compListAllAddrs bs) (compListBoxAddrs bs) avoidA avoidB :=
        hsafe.mono Finset.subset_union_right Finset.subset_union_right
          (Finset.Subset.refl _) (Finset.Subset.refl _)
      have hsafe_b_bs : BoxSafe b.allAddrs b.boxAddrs (compListAllAddrs bs) (compListBoxAddrs bs) :=
        boxSafe_of_forall_mem_right fun d hd ↦ (hpw.1 d hd).boxSafe
      have hB_b : avoidB ∪ compListBoxAddrs bs ⊆ avoidA ∪ compListAllAddrs bs :=
        Finset.union_subset_union hB (compListBoxAddrs_subset_allAddrs bs)
      obtain ⟨b₁, hb₁, b₂, hb₂, h12_b, hsafe1_b, hsafe2_b, htr_b⟩ :=
        bangGen_copyStep hb hB_b (hsafe_b_avoid.union_right hsafe_b_bs)
      have hsafe1_avoid : BoxSafe b₁.allAddrs b₁.boxAddrs avoidA avoidB :=
        hsafe1_b.mono (Finset.Subset.refl _) (Finset.Subset.refl _)
          Finset.subset_union_left Finset.subset_union_left
      have hsafe2_avoid : BoxSafe b₂.allAddrs b₂.boxAddrs avoidA avoidB :=
        hsafe2_b.mono (Finset.Subset.refl _) (Finset.Subset.refl _)
          Finset.subset_union_left Finset.subset_union_left
      have hsafe1_bs : BoxSafe b₁.allAddrs b₁.boxAddrs
          (compListAllAddrs bs) (compListBoxAddrs bs) :=
        hsafe1_b.mono (Finset.Subset.refl _) (Finset.Subset.refl _)
          Finset.subset_union_right Finset.subset_union_right
      have hsafe2_bs : BoxSafe b₂.allAddrs b₂.boxAddrs
          (compListAllAddrs bs) (compListBoxAddrs bs) :=
        hsafe2_b.mono (Finset.Subset.refl _) (Finset.Subset.refl _)
          Finset.subset_union_right Finset.subset_union_right
      let avoidA' := avoidA ∪ b₁.allAddrs ∪ b₂.allAddrs
      let avoidB' := avoidB ∪ b₁.boxAddrs ∪ b₂.boxAddrs
      have hB' : avoidB' ⊆ avoidA' :=
        Finset.union_subset_union
          (Finset.union_subset_union hB b₁.boxAddrs_subset_allAddrs)
          b₂.boxAddrs_subset_allAddrs
      have hxs'_sub : xs.toFinset.image Addr.left ∪ xs.toFinset.image Addr.right ⊆ avoidA' := by
        intro y hy
        have hsub_cons : xs.toFinset ⊆ (x :: xs).toFinset := by
          intro z hz; simp only [List.toFinset_cons, Finset.mem_insert]; exact Or.inr hz
        have hy' : y ∈ (x :: xs).toFinset.image Addr.left ∪ (x :: xs).toFinset.image Addr.right :=
          Finset.union_subset_union (Finset.image_subset_image hsub_cons)
            (Finset.image_subset_image hsub_cons) hy
        exact Finset.mem_union_left _ (Finset.mem_union_left _ (hxs_sub hy'))
      have hsafe_bs' : BoxSafe (compListAllAddrs bs) (compListBoxAddrs bs) avoidA' avoidB' :=
        (hsafe_bs_avoid.union_right hsafe1_bs.symm).union_right hsafe2_bs.symm
      obtain ⟨bs₁, bs₂, hbg₁, hbg₂, hpw₁, hpw₂, h12_bs, hsafe1_bs', hsafe2_bs', htr_bs⟩ :=
        ih hpw.2 hlen' hB' hxs'_sub hsafe_bs'
      have hsafe_b1_bs1 : BoxSafe b₁.allAddrs b₁.boxAddrs
          (compListAllAddrs bs₁) (compListBoxAddrs bs₁) :=
        (hsafe1_bs'.mono (Finset.Subset.refl _) (Finset.Subset.refl _)
          (Finset.subset_union_right.trans Finset.subset_union_left)
          (Finset.subset_union_right.trans Finset.subset_union_left)).symm
      have hsafe_b2_bs2 : BoxSafe b₂.allAddrs b₂.boxAddrs
          (compListAllAddrs bs₂) (compListBoxAddrs bs₂) :=
        (hsafe2_bs'.mono (Finset.Subset.refl _) (Finset.Subset.refl _)
          Finset.subset_union_right Finset.subset_union_right).symm
      have hsafe_b1_bs2 : BoxSafe b₁.allAddrs b₁.boxAddrs
          (compListAllAddrs bs₂) (compListBoxAddrs bs₂) :=
        (hsafe2_bs'.mono (Finset.Subset.refl _) (Finset.Subset.refl _)
          (Finset.subset_union_right.trans Finset.subset_union_left)
          (Finset.subset_union_right.trans Finset.subset_union_left)).symm
      have hsafe_bs1_b2 : BoxSafe (compListAllAddrs bs₁) (compListBoxAddrs bs₁)
          b₂.allAddrs b₂.boxAddrs :=
        hsafe1_bs'.mono (Finset.Subset.refl _) (Finset.Subset.refl _)
          Finset.subset_union_right Finset.subset_union_right
      have hsafe1_bs_avoid : BoxSafe (compListAllAddrs bs₁) (compListBoxAddrs bs₁) avoidA avoidB :=
        hsafe1_bs'.mono (Finset.Subset.refl _) (Finset.Subset.refl _)
          (Finset.subset_union_left.trans Finset.subset_union_left)
          (Finset.subset_union_left.trans Finset.subset_union_left)
      have hsafe2_bs_avoid : BoxSafe (compListAllAddrs bs₂) (compListBoxAddrs bs₂) avoidA avoidB :=
        hsafe2_bs'.mono (Finset.Subset.refl _) (Finset.Subset.refl _)
          (Finset.subset_union_left.trans Finset.subset_union_left)
          (Finset.subset_union_left.trans Finset.subset_union_left)
      refine ⟨b₁ :: bs₁, b₂ :: bs₂, .cons hb₁ hbg₁, .cons hb₂ hbg₂, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [List.pairwise_cons]
        exact ⟨fun d hd ↦ Comp.Safe.of_boxSafe (forall_safe_of_boxSafe_right hsafe_b1_bs1 d hd),
          hpw₁⟩
      · rw [List.pairwise_cons]
        exact ⟨fun d hd ↦ Comp.Safe.of_boxSafe (forall_safe_of_boxSafe_right hsafe_b2_bs2 d hd),
          hpw₂⟩
      · exact (h12_b.boxSafe.union_right hsafe_b1_bs2).union_left
          (hsafe_bs1_b2.union_right h12_bs)
      · exact hsafe1_avoid.union_left hsafe1_bs_avoid
      · exact hsafe2_avoid.union_left hsafe2_bs_avoid
      · intro R hRA hRB hsn
        have hxL_mem : x.left ∈ avoidA :=
          hxs_sub (Finset.mem_union_left _
            (Finset.mem_image_of_mem Addr.left (by simp)))
        have hxR_mem : x.right ∈ avoidA :=
          hxs_sub (Finset.mem_union_right _
            (Finset.mem_image_of_mem Addr.right (by simp)))
        let R_ih : Multiset (Txn α Coin) :=
          Txn.mk b₁.1 (.addr x.left) ::ₘ Txn.mk b₂.1 (.addr x.right) ::ₘ (R + b₁.2 + b₂.2)
        have hR_ih_A : multisetAllAddrs R_ih ⊆ avoidA' := by
          intro y hy
          simp only [R_ih, multisetAllAddrs_cons, multisetAllAddrs_add, Txn.allAddrs_mk,
            Expr.allAddrs_addr, Finset.mem_union, Finset.mem_singleton] at hy
          simp only [avoidA', Comp.allAddrs_eq, Finset.mem_union]
          rcases hy with (h | rfl) | (h | rfl) | ((h | h) | h)
          · exact Or.inl (Or.inr (Or.inl h))
          · exact Or.inl (Or.inl hxL_mem)
          · exact Or.inr (Or.inl h)
          · exact Or.inl (Or.inl hxR_mem)
          · exact Or.inl (Or.inl (hRA h))
          · exact Or.inl (Or.inr (Or.inr h))
          · exact Or.inr (Or.inr h)
        have hR_ih_B : multisetBoxAddrs R_ih ⊆ avoidB' := by
          intro y hy
          simp only [R_ih, multisetBoxAddrs_cons, multisetBoxAddrs_add, Txn.boxAddrs_mk,
            Expr.boxAddrs_addr, Finset.mem_union, Finset.notMem_empty, or_false] at hy
          simp only [avoidB', Comp.boxAddrs_eq, Finset.mem_union]
          rcases hy with h | h | ((h | h) | h)
          · exact Or.inl (Or.inr (Or.inl h))
          · exact Or.inr (Or.inl h)
          · exact Or.inl (Or.inl (hRB h))
          · exact Or.inl (Or.inr (Or.inr h))
          · exact Or.inr (Or.inr h)
        have hsn_ih_arg : Relation.SN Step
            (zipTxns (bs₁.map Prod.fst) ((xs.map Addr.left).map Expr.addr) +
             zipTxns (bs₂.map Prod.fst) ((xs.map Addr.right).map Expr.addr) +
             (R_ih + compListSum bs₁ + compListSum bs₂)) := by
          have heq :
              zipTxns (bs₁.map Prod.fst) ((xs.map Addr.left).map Expr.addr) +
                zipTxns (bs₂.map Prod.fst) ((xs.map Addr.right).map Expr.addr) +
                (R_ih + compListSum bs₁ + compListSum bs₂) =
              zipTxns ((b₁ :: bs₁).map Prod.fst) (((x :: xs).map Addr.left).map Expr.addr) +
                zipTxns ((b₂ :: bs₂).map Prod.fst) (((x :: xs).map Addr.right).map Expr.addr) +
                (R + compListSum (b₁ :: bs₁) + compListSum (b₂ :: bs₂)) := by
            simp only [R_ih, List.map_cons, zipTxns_cons, compListSum_cons,
              ← Multiset.singleton_add]
            classical
            ext t; simp only [Multiset.count_add]; omega
          rwa [heq]
        have hsn_after_ih := htr_bs R_ih hR_ih_A hR_ih_B hsn_ih_arg
        let R_b : Multiset (Txn α Coin) :=
          zipTxns (bs.map Prod.fst)
            (xs.map fun y ↦ Expr.contract (.addr y.left) (.addr y.right)) +
          (R + compListSum bs)
        have hR_b_A : multisetAllAddrs R_b ∪ (Expr.addr x.left : Expr α Coin).allAddrs ∪
            (Expr.addr x.right : Expr α Coin).allAddrs ⊆ avoidA ∪ compListAllAddrs bs := by
          intro y hy
          simp only [R_b, multisetAllAddrs_add, Expr.allAddrs_addr, Finset.mem_union,
            Finset.mem_singleton] at hy ⊢
          rcases hy with ((h | (h | h)) | rfl) | rfl
          · have hz := multisetAllAddrs_zipTxns_subset _ _ h
            rw [Finset.mem_union] at hz
            rcases hz with hz | hz
            · right; rw [compListAllAddrs_eq_union]; exact Finset.mem_union_left _ hz
            · left
              have hsub_cons : xs.toFinset ⊆ (x :: xs).toFinset := by
                intro z hz; simp only [List.toFinset_cons, Finset.mem_insert]; exact Or.inr hz
              exact hxs_sub (Finset.union_subset_union (Finset.image_subset_image hsub_cons)
                (Finset.image_subset_image hsub_cons) (listExprAllAddrs_map_contract xs hz))
          · exact Or.inl (hRA h)
          · right; rw [compListAllAddrs_eq_union]; exact Finset.mem_union_right _ h
          · exact Or.inl hxL_mem
          · exact Or.inl hxR_mem
        have hR_b_B : multisetBoxAddrs R_b ∪ (Expr.addr x.left : Expr α Coin).boxAddrs ∪
            (Expr.addr x.right : Expr α Coin).boxAddrs ⊆ avoidB ∪ compListBoxAddrs bs := by
          intro y hy
          simp only [R_b, multisetBoxAddrs_add, Expr.boxAddrs_addr, Finset.union_empty,
            Finset.mem_union] at hy ⊢
          rcases hy with h | (h | h)
          · have hz := multisetBoxAddrs_zipTxns_subset _ _ h
            rw [listExprBoxAddrs_map_contract xs, Finset.union_empty] at hz
            right; rw [compListBoxAddrs_eq_union]; exact Finset.mem_union_left _ hz
          · exact Or.inl (hRB h)
          · right; rw [compListBoxAddrs_eq_union]; exact Finset.mem_union_right _ h
        have hsn_b_arg : Relation.SN Step
            (Txn.mk b₁.1 (.addr x.left) ::ₘ Txn.mk b₂.1 (.addr x.right) ::ₘ
              (R_b + b₁.2 + b₂.2)) := by
          have heq :
              Txn.mk b₁.1 (.addr x.left) ::ₘ Txn.mk b₂.1 (.addr x.right) ::ₘ
                (R_b + b₁.2 + b₂.2) =
              zipTxns (bs.map Prod.fst)
                (xs.map fun y ↦ Expr.contract (.addr y.left) (.addr y.right)) +
              (R_ih + compListSum bs) := by
            simp only [R_b, R_ih, ← Multiset.singleton_add]
            classical
            ext t; simp only [Multiset.count_add]; omega
          rwa [heq]
        have hsn_res := htr_b R_b (.addr x.left) (.addr x.right) hR_b_A hR_b_B hsn_b_arg
        have heq_res :
            zipTxns ((b :: bs).map Prod.fst)
              ((x :: xs).map fun y ↦ Expr.contract (.addr y.left) (.addr y.right)) +
              (R + compListSum (b :: bs)) =
            Txn.mk b.1 (.contract (.addr x.left) (.addr x.right)) ::ₘ (R_b + b.2) := by
          simp only [R_b, List.map_cons, zipTxns_cons, compListSum_cons, ← Multiset.singleton_add]
          classical
          ext t; simp only [Multiset.count_add]; omega
        rwa [heq_res]

/-! ## Biorthogonal Peeling for `[Replication]` (`peel_bangGen`) -/

/-- Peel `⟦!(G⊥)⟧ = (BangGen ⟦G⊥⟧)⊥⊥` arguments down to `BangGen ⟦G⊥⟧` inside a `[Replication]`
interaction. -/
theorem peel_bangGen
    {xs₁ xs₂ : List (Addr α)} {Gs₂ : List (Proposition Coin)}
    {bs₁ cs₂ : List (Comp α Coin)} {c₀ : Comp α Coin} {box : Expr α Coin}
    (hstep : ∀ bs₂ : List (Comp α Coin),
      CompListBangGen bs₂ Gs₂ →
      bs₂.Pairwise Comp.Safe →
      BoxSafe (compListAllAddrs bs₁) (compListBoxAddrs bs₁)
        (compListAllAddrs bs₂) (compListBoxAddrs bs₂) →
      BoxSafe (box.allAddrs ∪ c₀.allAddrs) (box.boxAddrs ∪ c₀.boxAddrs)
        (compListAllAddrs bs₂) (compListBoxAddrs bs₂) →
      Relation.SN Step (Txn.mk box c₀.1 ::ₘ (c₀.2 + compListSum (bs₁ ++ bs₂) +
        zipTxns ((xs₁ ++ xs₂).map Expr.addr) ((bs₁ ++ bs₂).map Prod.fst))))
    (hxs₁ : xs₁.length = bs₁.length) (hxs₂ : xs₂.length = cs₂.length)
    (hxs_sub : (xs₁ ++ xs₂).toFinset ⊆ box.allAddrs)
    (hcs₂ : CompListTyped cs₂ ((Gs₂.map Proposition.quest).map Proposition.dual))
    (hpw₂ : cs₂.Pairwise Comp.Safe)
    (h12 : BoxSafe (compListAllAddrs bs₁) (compListBoxAddrs bs₁)
      (compListAllAddrs cs₂) (compListBoxAddrs cs₂))
    (hbox2 : BoxSafe (box.allAddrs ∪ c₀.allAddrs) (box.boxAddrs ∪ c₀.boxAddrs)
      (compListAllAddrs cs₂) (compListBoxAddrs cs₂)) :
    Relation.SN Step (Txn.mk box c₀.1 ::ₘ (c₀.2 + compListSum (bs₁ ++ cs₂) +
      zipTxns ((xs₁ ++ xs₂).map Expr.addr) ((bs₁ ++ cs₂).map Prod.fst))) := by
  induction cs₂ generalizing xs₁ xs₂ Gs₂ bs₁ with
  | nil =>
    cases xs₂ with
    | cons _ _ => simp at hxs₂
    | nil =>
      cases Gs₂ with
      | cons _ _ => cases hcs₂
      | nil =>
        exact hstep [] .nil .nil (BoxSafe.empty_right _ _) (BoxSafe.empty_right _ _)
  | cons c cs₂ ih =>
    cases xs₂ with
    | nil => simp at hxs₂
    | cons x xs₂ =>
      cases Gs₂ with
      | nil => cases hcs₂
      | cons G Gs₂ =>
        cases hcs₂ with
        | cons hc hcs₂' =>
          rw [List.pairwise_cons] at hpw₂
          have hxs₂' : xs₂.length = cs₂.length := Nat.succ.inj hxs₂
          have hlen_rest : ((xs₁ ++ xs₂).map (Expr.addr (Coin := Coin))).length =
              ((bs₁ ++ cs₂).map Prod.fst).length := by
            simp [hxs₁, hxs₂']
          let rest : Comp α Coin :=
            (.addr x, Txn.mk box c₀.1 ::ₘ (c₀.2 + compListSum (bs₁ ++ cs₂) +
              zipTxns ((xs₁ ++ xs₂).map Expr.addr) ((bs₁ ++ cs₂).map Prod.fst)))
          have hx_box : x ∈ box.allAddrs := hxs_sub (by simp)
          have hrest_sub_A : rest.allAddrs ⊆
              (box.allAddrs ∪ c₀.allAddrs) ∪ compListAllAddrs bs₁ ∪ compListAllAddrs cs₂ := by
            intro y hy
            simp only [rest, Comp.allAddrs_mk, Expr.allAddrs_addr, multisetAllAddrs_cons,
              multisetAllAddrs_add, Txn.allAddrs_mk, Finset.mem_union,
              Finset.mem_singleton] at hy
            rcases hy with rfl | ((h | h) | ((h | h) | h))
            · exact Finset.mem_union_left _
                (Finset.mem_union_left _ (Finset.mem_union_left _ hx_box))
            · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ h))
            · exact Finset.mem_union_left _ (Finset.mem_union_left _
                (Finset.mem_union_right _
                  (by rw [Comp.allAddrs_eq]; exact Finset.mem_union_left _ h)))
            · exact Finset.mem_union_left _ (Finset.mem_union_left _
                (Finset.mem_union_right _
                  (by rw [Comp.allAddrs_eq]; exact Finset.mem_union_right _ h)))
            · rw [compListSum_append, multisetAllAddrs_add, Finset.mem_union] at h
              rcases h with h | h
              · exact Finset.mem_union_left _ (Finset.mem_union_right _
                  (by rw [compListAllAddrs_eq_union]; exact Finset.mem_union_right _ h))
              · exact Finset.mem_union_right _
                  (by rw [compListAllAddrs_eq_union]; exact Finset.mem_union_right _ h)
            · have hz := multisetAllAddrs_zipTxns_subset _ _ h
              rw [listExprAllAddrs_map_addr, Finset.mem_union] at hz
              rcases hz with hz | hz
              · have hsub' : (xs₁ ++ xs₂).toFinset ⊆ (xs₁ ++ x :: xs₂).toFinset := by
                  intro z hzm; simp only [List.mem_toFinset, List.mem_append,
                    List.mem_cons] at hzm ⊢; tauto
                exact Finset.mem_union_left _ (Finset.mem_union_left _
                  (Finset.mem_union_left _ (hxs_sub (hsub' hz))))
              · have hmem : y ∈ compListAllAddrs (bs₁ ++ cs₂) := by
                  rw [compListAllAddrs_eq_union]
                  exact Finset.mem_union_left _ hz
                rw [compListAllAddrs_append, Finset.mem_union] at hmem
                rcases hmem with hmem | hmem
                · exact Finset.mem_union_left _ (Finset.mem_union_right _ hmem)
                · exact Finset.mem_union_right _ hmem
          have hrest_sub_B : rest.boxAddrs ⊆
              (box.boxAddrs ∪ c₀.boxAddrs) ∪ compListBoxAddrs bs₁ ∪ compListBoxAddrs cs₂ := by
            intro y hy
            simp only [rest, Comp.boxAddrs_mk, Expr.boxAddrs_addr, multisetBoxAddrs_cons,
              multisetBoxAddrs_add, Txn.boxAddrs_mk, Finset.empty_union, Finset.mem_union] at hy
            rcases hy with (h | h) | ((h | h) | h)
            · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ h))
            · exact Finset.mem_union_left _ (Finset.mem_union_left _
                (Finset.mem_union_right _
                  (by rw [Comp.boxAddrs_eq]; exact Finset.mem_union_left _ h)))
            · exact Finset.mem_union_left _ (Finset.mem_union_left _
                (Finset.mem_union_right _
                  (by rw [Comp.boxAddrs_eq]; exact Finset.mem_union_right _ h)))
            · rw [compListSum_append, multisetBoxAddrs_add, Finset.mem_union] at h
              rcases h with h | h
              · exact Finset.mem_union_left _ (Finset.mem_union_right _
                  (by rw [compListBoxAddrs_eq_union]; exact Finset.mem_union_right _ h))
              · exact Finset.mem_union_right _
                  (by rw [compListBoxAddrs_eq_union]; exact Finset.mem_union_right _ h)
            · have hz := multisetBoxAddrs_zipTxns_subset _ _ h
              rw [listExprBoxAddrs_map_addr, Finset.empty_union] at hz
              have hmem : y ∈ compListBoxAddrs (bs₁ ++ cs₂) := by
                rw [compListBoxAddrs_eq_union]
                exact Finset.mem_union_left _ hz
              rw [compListBoxAddrs_append, Finset.mem_union] at hmem
              rcases hmem with hmem | hmem
              · exact Finset.mem_union_left _ (Finset.mem_union_right _ hmem)
              · exact Finset.mem_union_right _ hmem
          have hsub_rest_A :
              (box.allAddrs ∪ c₀.allAddrs) ∪ compListAllAddrs bs₁ ∪ compListAllAddrs cs₂ ⊆
                rest.allAddrs := by
            intro y hy
            simp only [rest, Comp.allAddrs_mk, multisetAllAddrs_cons, multisetAllAddrs_add,
              Txn.allAddrs_mk, Finset.mem_union] at hy ⊢
            rcases hy with ((h | h) | h) | h
            · exact Or.inr (Or.inl (Or.inl h))
            · rw [Comp.allAddrs_eq, Finset.mem_union] at h
              rcases h with h | h
              · exact Or.inr (Or.inl (Or.inr h))
              · exact Or.inr (Or.inr (Or.inl (Or.inl h)))
            · rw [compListAllAddrs_eq_union, Finset.mem_union] at h
              rcases h with h | h
              · exact Or.inr (Or.inr (Or.inr (listExprAllAddrs_subset_zipTxns_right hlen_rest
                  (by rw [List.map_append, listExprAllAddrs_append]
                      exact Finset.mem_union_left _ h))))
              · exact Or.inr (Or.inr (Or.inl (Or.inr
                  (by rw [compListSum_append, multisetAllAddrs_add]
                      exact Finset.mem_union_left _ h))))
            · rw [compListAllAddrs_eq_union, Finset.mem_union] at h
              rcases h with h | h
              · exact Or.inr (Or.inr (Or.inr (listExprAllAddrs_subset_zipTxns_right hlen_rest
                  (by rw [List.map_append, listExprAllAddrs_append]
                      exact Finset.mem_union_right _ h))))
              · exact Or.inr (Or.inr (Or.inl (Or.inr
                  (by rw [compListSum_append, multisetAllAddrs_add]
                      exact Finset.mem_union_right _ h))))
          have hsub_rest_B :
              (box.boxAddrs ∪ c₀.boxAddrs) ∪ compListBoxAddrs bs₁ ∪ compListBoxAddrs cs₂ ⊆
                rest.boxAddrs := by
            intro y hy
            simp only [rest, Comp.boxAddrs_mk, multisetBoxAddrs_cons, multisetBoxAddrs_add,
              Txn.boxAddrs_mk, Finset.mem_union] at hy ⊢
            rcases hy with ((h | h) | h) | h
            · exact Or.inr (Or.inl (Or.inl h))
            · rw [Comp.boxAddrs_eq, Finset.mem_union] at h
              rcases h with h | h
              · exact Or.inr (Or.inl (Or.inr h))
              · exact Or.inr (Or.inr (Or.inl (Or.inl h)))
            · rw [compListBoxAddrs_eq_union, Finset.mem_union] at h
              rcases h with h | h
              · exact Or.inr (Or.inr (Or.inr (listExprBoxAddrs_subset_zipTxns_right hlen_rest
                  (by rw [List.map_append, listExprBoxAddrs_append]
                      exact Finset.mem_union_left _ h))))
              · exact Or.inr (Or.inr (Or.inl (Or.inr
                  (by rw [compListSum_append, multisetBoxAddrs_add]
                      exact Finset.mem_union_left _ h))))
            · rw [compListBoxAddrs_eq_union, Finset.mem_union] at h
              rcases h with h | h
              · exact Or.inr (Or.inr (Or.inr (listExprBoxAddrs_subset_zipTxns_right hlen_rest
                  (by rw [List.map_append, listExprBoxAddrs_append]
                      exact Finset.mem_union_right _ h))))
              · exact Or.inr (Or.inr (Or.inl (Or.inr
                  (by rw [compListSum_append, multisetBoxAddrs_add]
                      exact Finset.mem_union_right _ h))))
          have hrest_orth : rest ∈ orth (BangGen (interp (G⫠))) := by
            refine mem_orth_intro fun b hb ↦ Comp.Orth.intro fun hsafe_rb ↦ ?_
            have hsafe_all_b : BoxSafe
                ((box.allAddrs ∪ c₀.allAddrs) ∪ compListAllAddrs bs₁ ∪ compListAllAddrs cs₂)
                ((box.boxAddrs ∪ c₀.boxAddrs) ∪ compListBoxAddrs bs₁ ∪ compListBoxAddrs cs₂)
                b.allAddrs b.boxAddrs :=
              hsafe_rb.boxSafe.mono hsub_rest_A hsub_rest_B (Finset.Subset.refl _)
                (Finset.Subset.refl _)
            have hsafe_box_b : BoxSafe (box.allAddrs ∪ c₀.allAddrs) (box.boxAddrs ∪ c₀.boxAddrs)
                b.allAddrs b.boxAddrs :=
              hsafe_all_b.mono
                (Finset.subset_union_left.trans Finset.subset_union_left)
                (Finset.subset_union_left.trans Finset.subset_union_left)
                (Finset.Subset.refl _) (Finset.Subset.refl _)
            have hsafe_bs1_b : BoxSafe (compListAllAddrs bs₁) (compListBoxAddrs bs₁)
                b.allAddrs b.boxAddrs :=
              hsafe_all_b.mono
                (Finset.subset_union_right.trans Finset.subset_union_left)
                (Finset.subset_union_right.trans Finset.subset_union_left)
                (Finset.Subset.refl _) (Finset.Subset.refl _)
            have hsafe_b_cs2 : BoxSafe b.allAddrs b.boxAddrs
                (compListAllAddrs cs₂) (compListBoxAddrs cs₂) :=
              (hsafe_all_b.mono Finset.subset_union_right Finset.subset_union_right
                (Finset.Subset.refl _) (Finset.Subset.refl _)).symm
            have hsafe_bs1_cs2 : BoxSafe (compListAllAddrs bs₁) (compListBoxAddrs bs₁)
                (compListAllAddrs cs₂) (compListBoxAddrs cs₂) :=
              h12.mono (Finset.Subset.refl _) (Finset.Subset.refl _)
                Finset.subset_union_right Finset.subset_union_right
            have hsafe_box_cs2 : BoxSafe (box.allAddrs ∪ c₀.allAddrs) (box.boxAddrs ∪ c₀.boxAddrs)
                (compListAllAddrs cs₂) (compListBoxAddrs cs₂) :=
              hbox2.mono (Finset.Subset.refl _) (Finset.Subset.refl _)
                Finset.subset_union_right Finset.subset_union_right
            have hstep' : ∀ bs₂ : List (Comp α Coin),
                CompListBangGen bs₂ Gs₂ →
                bs₂.Pairwise Comp.Safe →
                BoxSafe (compListAllAddrs (bs₁ ++ [b])) (compListBoxAddrs (bs₁ ++ [b]))
                  (compListAllAddrs bs₂) (compListBoxAddrs bs₂) →
                BoxSafe (box.allAddrs ∪ c₀.allAddrs) (box.boxAddrs ∪ c₀.boxAddrs)
                  (compListAllAddrs bs₂) (compListBoxAddrs bs₂) →
                Relation.SN Step (Txn.mk box c₀.1 ::ₘ (c₀.2 + compListSum ((bs₁ ++ [b]) ++ bs₂) +
                  zipTxns (((xs₁ ++ [x]) ++ xs₂).map Expr.addr)
                    (((bs₁ ++ [b]) ++ bs₂).map Prod.fst))) := by
              intro bs₂ hbg₂ hpw₂' h12' hbox2'
              have hsafe_b_bs2 : BoxSafe b.allAddrs b.boxAddrs
                  (compListAllAddrs bs₂) (compListBoxAddrs bs₂) := by
                refine h12'.mono ?_ ?_ (Finset.Subset.refl _) (Finset.Subset.refl _)
                · simp
                · simp
              have hsafe_bs1_bs2 : BoxSafe (compListAllAddrs bs₁) (compListBoxAddrs bs₁)
                  (compListAllAddrs bs₂) (compListBoxAddrs bs₂) := by
                refine h12'.mono ?_ ?_ (Finset.Subset.refl _) (Finset.Subset.refl _)
                · simp
                · simp
              have hpw_cons : (b :: bs₂).Pairwise Comp.Safe := by
                rw [List.pairwise_cons]
                exact ⟨fun d hd ↦
                  Comp.Safe.of_boxSafe (forall_safe_of_boxSafe_right hsafe_b_bs2 d hd), hpw₂'⟩
              have hres := hstep (b :: bs₂) (.cons hb hbg₂) hpw_cons
                (hsafe_bs1_b.union_right hsafe_bs1_bs2)
                (hsafe_box_b.union_right hbox2')
              simpa [List.append_assoc] using hres
            have hxs_sub' : ((xs₁ ++ [x]) ++ xs₂).toFinset ⊆ box.allAddrs := by
              simpa [List.append_assoc] using hxs_sub
            have h12_next : BoxSafe (compListAllAddrs (bs₁ ++ [b])) (compListBoxAddrs (bs₁ ++ [b]))
                (compListAllAddrs cs₂) (compListBoxAddrs cs₂) := by
              simp only [compListAllAddrs_append, compListAllAddrs_cons, compListAllAddrs_nil,
                Finset.union_empty, compListBoxAddrs_append, compListBoxAddrs_cons,
                compListBoxAddrs_nil]
              exact hsafe_bs1_cs2.union_left hsafe_b_cs2
            have hsn_ih := ih hstep' (by simp [hxs₁]) hxs₂' hxs_sub' hcs₂' hpw₂.2
              h12_next hsafe_box_cs2
            have heq :
                Txn.mk rest.1 b.1 ::ₘ (rest.2 + b.2) =
                Txn.mk box c₀.1 ::ₘ (c₀.2 + compListSum ((bs₁ ++ [b]) ++ cs₂) +
                  zipTxns (((xs₁ ++ [x]) ++ xs₂).map Expr.addr)
                    (((bs₁ ++ [b]) ++ cs₂).map Prod.fst)) := by
              simp only [rest, List.append_assoc, List.singleton_append, List.map_append,
                List.map_cons, compListSum_append, compListSum_cons]
              rw [zipTxns_append (by simp [hxs₁]), zipTxns_append (by simp [hxs₁])]
              simp only [zipTxns_cons, ← Multiset.singleton_add]
              classical
              ext t; simp only [Multiset.count_add]; omega
            rwa [heq]
          have hsafe_rest_c : rest.Safe c := by
            have hbox_c : BoxSafe (box.allAddrs ∪ c₀.allAddrs) (box.boxAddrs ∪ c₀.boxAddrs)
                c.allAddrs c.boxAddrs :=
              hbox2.mono (Finset.Subset.refl _) (Finset.Subset.refl _)
                Finset.subset_union_left Finset.subset_union_left
            have hbs1_c : BoxSafe (compListAllAddrs bs₁) (compListBoxAddrs bs₁)
                c.allAddrs c.boxAddrs :=
              h12.mono (Finset.Subset.refl _) (Finset.Subset.refl _)
                Finset.subset_union_left Finset.subset_union_left
            have hcs2_c : BoxSafe (compListAllAddrs cs₂) (compListBoxAddrs cs₂)
                c.allAddrs c.boxAddrs :=
              (boxSafe_of_forall_mem_right fun d hd ↦ (hpw₂.1 d hd).boxSafe).symm
            exact Comp.Safe.of_boxSafe (((hbox_c.union_left hbs1_c).union_left hcs2_c).mono
              hrest_sub_A hrest_sub_B (Finset.Subset.refl _) (Finset.Subset.refl _))
          rw [cll_dual_quest, interp_bang] at hc
          have hsn_c : Relation.SN Step (Txn.mk c.1 rest.1 ::ₘ (c.2 + rest.2)) :=
            (mem_orth_elim hc hrest_orth).apply hsafe_rest_c.symm
          have hsn_sw := sn_swap_head hsn_c
          have heq_final :
              Txn.mk box c₀.1 ::ₘ (c₀.2 + compListSum (bs₁ ++ c :: cs₂) +
                zipTxns ((xs₁ ++ x :: xs₂).map Expr.addr) ((bs₁ ++ c :: cs₂).map Prod.fst)) =
              Txn.mk rest.1 c.1 ::ₘ (c.2 + rest.2) := by
            simp only [rest, List.map_append, List.map_cons, compListSum_append, compListSum_cons]
            rw [zipTxns_append (by simp [hxs₁]), zipTxns_append (by simp [hxs₁])]
            simp only [zipTxns_cons, ← Multiset.singleton_add]
            classical
            ext t; simp only [Multiset.count_add]; omega
          rwa [heq_final]

end CompLists

end Papers.arxiv_1506_01001
