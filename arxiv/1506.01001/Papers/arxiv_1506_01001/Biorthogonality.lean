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

public import Mathlib.Order.FixedPoints
public import Papers.arxiv_1506_01001.SNExpansion
public import Papers.arxiv_1506_01001.Typing
import Mathlib.Data.Set.Finite.Basic

/-! # Biorthogonality, Coinductive `!`-Candidates, and Type Interpretation

Girard–Abramsky biorthogonality model for Meredith's linear-logic blockchain scripting language
(`arXiv:1506.01001`, Appendix Section 4; Abramsky 1993, §7):

1. **Components and orthogonality**: `Comp α Coin`, `Comp.Safe`, symmetric orthogonality
   `Comp.Orth` (`⊥`), and biorthogonal closure `orth` (`subset_orth_orth`, `orth_antitone`,
   `orth_orth_orth`).
2. **Coinductive exponential candidates (`BangGen`)**: monotone operator `bangF` and greatest
   fixed point `BangGen X := (bangF X).gfp` via `OrderHom.gfp`, plus `addr_mem_bangGen` and
   `BangGen` unfolding/coinduction API.
3. **Type interpretation (`interp`)**: exact duality `interp (A⫠) = orth (interp A)`, variable
   membership `addr_mem_interp`, currency membership `currency_mem_interp_atom`, and component
   normalization `sn_of_mem_interp`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_1506_01001

open Cslib.Logic.CLL
open Cslib.Logic.CLL.Proposition

section Orthogonality

variable {α Coin : Type*} [DecidableEq α]

/-- A single-port computation component `(e, S)` consisting of an exposed expression `e` and an
internal transaction multiset `S`. -/
abbrev Comp (α Coin : Type*) := Expr α Coin × Multiset (Txn α Coin)

/-- Full address footprint of a component `(e, S)`. -/
def Comp.allAddrs (c : Comp α Coin) : Finset (Addr α) :=
  c.1.allAddrs ∪ multisetAllAddrs c.2

/-- `!`-box address footprint of a component `(e, S)`. -/
def Comp.boxAddrs (c : Comp α Coin) : Finset (Addr α) :=
  c.1.boxAddrs ∪ multisetBoxAddrs c.2

theorem Comp.boxAddrs_subset_allAddrs (c : Comp α Coin) : c.boxAddrs ⊆ c.allAddrs :=
  Finset.union_subset_union c.1.boxAddrs_subset_allAddrs (multisetBoxAddrs_subset_allAddrs c.2)

theorem Comp.allAddrs_eq (c : Comp α Coin) :
    c.allAddrs = c.1.allAddrs ∪ multisetAllAddrs c.2 := by rfl

theorem Comp.boxAddrs_eq (c : Comp α Coin) :
    c.boxAddrs = c.1.boxAddrs ∪ multisetBoxAddrs c.2 := by rfl

@[simp]
theorem Comp.allAddrs_mk (e : Expr α Coin) (S : Multiset (Txn α Coin)) :
    Comp.allAddrs (e, S) = e.allAddrs ∪ multisetAllAddrs S := by rfl

@[simp]
theorem Comp.boxAddrs_mk (e : Expr α Coin) (S : Multiset (Txn α Coin)) :
    Comp.boxAddrs (e, S) = e.boxAddrs ∪ multisetBoxAddrs S := by rfl

/-- `BoxSafe` separation between two components. -/
def Comp.Safe (c₁ c₂ : Comp α Coin) : Prop :=
  BoxSafe c₁.allAddrs c₁.boxAddrs c₂.allAddrs c₂.boxAddrs

theorem Comp.Safe.boxSafe {c₁ c₂ : Comp α Coin} (h : c₁.Safe c₂) :
    BoxSafe c₁.allAddrs c₁.boxAddrs c₂.allAddrs c₂.boxAddrs := h

theorem Comp.Safe.of_boxSafe {c₁ c₂ : Comp α Coin}
    (h : BoxSafe c₁.allAddrs c₁.boxAddrs c₂.allAddrs c₂.boxAddrs) : c₁.Safe c₂ := h

theorem Comp.Safe.symm {c₁ c₂ : Comp α Coin} (h : c₁.Safe c₂) : c₂.Safe c₁ :=
  BoxSafe.symm h

/-- Symmetric orthogonality `c₁ ⊥ c₂`: whenever `c₁` and `c₂` are `BoxSafe`-separated, linking
their exposed ports via `txn(c₁.1, c₂.1)` yields a strongly normalizing transaction multiset. -/
def Comp.Orth (c₁ c₂ : Comp α Coin) : Prop :=
  c₁.Safe c₂ → Relation.SN Step (Txn.mk c₁.1 c₂.1 ::ₘ (c₁.2 + c₂.2))

theorem Comp.Orth.intro {c₁ c₂ : Comp α Coin}
    (h : c₁.Safe c₂ → Relation.SN Step (Txn.mk c₁.1 c₂.1 ::ₘ (c₁.2 + c₂.2))) :
    c₁.Orth c₂ := h

theorem Comp.Orth.apply {c₁ c₂ : Comp α Coin} (h : c₁.Orth c₂) (hsafe : c₁.Safe c₂) :
    Relation.SN Step (Txn.mk c₁.1 c₂.1 ::ₘ (c₁.2 + c₂.2)) := h hsafe

theorem Comp.Orth.symm {c₁ c₂ : Comp α Coin} (h : c₁.Orth c₂) : c₂.Orth c₁ := by
  intro hsafe
  have hsn := h hsafe.symm
  rw [Multiset.add_comm c₂.2 c₁.2]
  exact sn_swap_head hsn

/-- Orthogonal complement `X⊥` of a set of components. -/
def orth (X : Set (Comp α Coin)) : Set (Comp α Coin) :=
  { c | ∀ d ∈ X, c.Orth d }

theorem mem_orth_iff {X : Set (Comp α Coin)} {c : Comp α Coin} :
    c ∈ orth X ↔ ∀ d ∈ X, c.Orth d := Iff.rfl

theorem mem_orth_intro {X : Set (Comp α Coin)} {c : Comp α Coin}
    (h : ∀ d ∈ X, c.Orth d) : c ∈ orth X := h

theorem mem_orth_elim {X : Set (Comp α Coin)} {c d : Comp α Coin}
    (hc : c ∈ orth X) (hd : d ∈ X) : c.Orth d := hc d hd

theorem subset_orth_orth (X : Set (Comp α Coin)) : X ⊆ orth (orth X) :=
  fun _ hc _ hd ↦ (hd _ hc).symm

theorem orth_antitone {X Y : Set (Comp α Coin)} (h : X ⊆ Y) : orth Y ⊆ orth X :=
  fun _ hc d hd ↦ hc d (h hd)

theorem orth_orth_orth (X : Set (Comp α Coin)) : orth (orth (orth X)) = orth X :=
  Set.Subset.antisymm (orth_antitone (subset_orth_orth X)) (subset_orth_orth (orth X))

/-- Every fresh variable component `(.addr x, 0)` is orthogonal to any strongly normalizing
component `(e, S)`. -/
theorem addr_orth_of_sn (x : Addr α) {c : Comp α Coin} (hsn : Relation.SN Step c.2) :
    Comp.Orth (.addr x, (0 : Multiset (Txn α Coin))) c := by
  intro hsafe
  have hsafe' : BoxSafe {x} ∅ (multisetAllAddrs c.2 ∪ c.1.allAddrs)
      (multisetBoxAddrs c.2 ∪ c.1.boxAddrs) := by
    simpa [Comp.Safe, Comp.allAddrs, Comp.boxAddrs, Finset.union_comm] using hsafe
  simpa using sn_add_fresh_var hsn x c.1 hsafe'

/-- Every currency component `(.currency coin, 0)` is orthogonal to any strongly normalizing
component `(e, S)`. -/
theorem currency_orth_of_sn (coin : Coin) {c : Comp α Coin} (hsn : Relation.SN Step c.2) :
    Comp.Orth (.currency coin, (0 : Multiset (Txn α Coin))) c := by
  intro _
  simpa using sn_add_currency hsn coin c.1

omit [DecidableEq α] in
/-- Picking a fresh base address outside any finite set of addresses (using `[Infinite α]`). -/
theorem exists_fresh_base [Infinite α] (avoid : Finset (Addr α)) :
    ∃ a : α, ∀ x ∈ avoid, x.base ≠ a := by
  classical
  obtain ⟨a, _, ha⟩ := (Set.infinite_univ (α := α)).exists_notMem_finset (avoid.image Addr.base)
  refine ⟨a, fun x hx heq ↦ ha ?_⟩
  rw [← heq]
  exact Finset.mem_image_of_mem Addr.base hx

/-- Any component in `orth X` has strongly normalizing internal transactions provided `X`
contains all variable components `(.addr x, 0)` (assuming `[Infinite α]`). -/
theorem sn_of_mem_orth [Infinite α] {X : Set (Comp α Coin)}
    (hvar : ∀ x : Addr α, (.addr x, (0 : Multiset (Txn α Coin))) ∈ X)
    {c : Comp α Coin} (hc : c ∈ orth X) : Relation.SN Step c.2 := by
  obtain ⟨a, ha⟩ := exists_fresh_base c.allAddrs
  let x : Addr α := Addr.ofBase a
  have hsafe : Comp.Safe c (.addr x, 0) := by
    refine BoxSafe.of_disjoint_bases c.boxAddrs_subset_allAddrs (by simp) ?_
    rw [Finset.disjoint_left]
    intro b hb₁ hb₂
    rcases Finset.mem_image.mp hb₁ with ⟨y, hy, rfl⟩
    simp only [Comp.allAddrs_mk, Expr.allAddrs_addr, multisetAllAddrs_zero, Finset.union_empty,
      Finset.image_singleton, Finset.mem_singleton, x, Addr.ofBase_base] at hb₂
    exact ha y hy hb₂
  have hsn := hc (.addr x, 0) (hvar x) hsafe
  exact sn_of_le (by simpa using Multiset.le_cons_self c.2 (Txn.mk c.1 (.addr x))) hsn

/-- Every variable component `(.addr x, 0)` belongs to `orth X` whenever every element of `X`
has strongly normalizing internal transactions. -/
theorem addr_mem_orth_of_sn {X : Set (Comp α Coin)}
    (hsn : ∀ c ∈ X, Relation.SN Step c.2) (x : Addr α) :
    (.addr x, (0 : Multiset (Txn α Coin))) ∈ orth X :=
  fun _ hd ↦ addr_orth_of_sn x (hsn _ hd)

/-- Every currency component `(.currency coin, 0)` belongs to `orth X` whenever every element of
`X` has strongly normalizing internal transactions. -/
theorem currency_mem_orth_of_sn {X : Set (Comp α Coin)}
    (hsn : ∀ c ∈ X, Relation.SN Step c.2) (coin : Coin) :
    (.currency coin, (0 : Multiset (Txn α Coin))) ∈ orth X :=
  fun _ hd ↦ currency_orth_of_sn coin (hsn _ hd)

/-! ## Connective Generators and Coinductive `BangGen` via `OrderHom.gfp` -/

/-- Multiplicative tensor generator `X ⊗₀ Y` (including fresh variables for uniformity). -/
def tensorGen (X Y : Set (Comp α Coin)) : Set (Comp α Coin) :=
  { c | (∃ x : Addr α, c = (.addr x, 0)) ∨
        ∃ a ∈ X, ∃ b ∈ Y, a.Safe b ∧ c = (.tensor a.1 b.1, a.2 + b.2) }

theorem mem_tensorGen_var {X Y : Set (Comp α Coin)} (x : Addr α) :
    (.addr x, (0 : Multiset (Txn α Coin))) ∈ tensorGen X Y :=
  Or.inl ⟨x, rfl⟩

theorem mem_tensorGen_pair {X Y : Set (Comp α Coin)} {a b : Comp α Coin}
    (ha : a ∈ X) (hb : b ∈ Y) (hsafe : a.Safe b) :
    (.tensor a.1 b.1, a.2 + b.2) ∈ tensorGen X Y :=
  Or.inr ⟨a, ha, b, hb, hsafe, rfl⟩

theorem mem_tensorGen_elim {X Y : Set (Comp α Coin)} {c : Comp α Coin}
    (h : c ∈ tensorGen X Y) :
    (∃ x : Addr α, c = (.addr x, 0)) ∨
      ∃ a ∈ X, ∃ b ∈ Y, a.Safe b ∧ c = (.tensor a.1 b.1, a.2 + b.2) := h

/-- Additive disjunction generator `X ⊕₀ Y` (including fresh variables for uniformity). -/
def plusGen (X Y : Set (Comp α Coin)) : Set (Comp α Coin) :=
  { c | (∃ x : Addr α, c = (.addr x, 0)) ∨
        (∃ a ∈ X, c = (.inl a.1, a.2)) ∨
        (∃ b ∈ Y, c = (.inr b.1, b.2)) }

omit [DecidableEq α] in
theorem mem_plusGen_var {X Y : Set (Comp α Coin)} (x : Addr α) :
    (.addr x, (0 : Multiset (Txn α Coin))) ∈ plusGen X Y :=
  Or.inl ⟨x, rfl⟩

omit [DecidableEq α] in
theorem mem_plusGen_inl {X Y : Set (Comp α Coin)} {a : Comp α Coin} (ha : a ∈ X) :
    (.inl a.1, a.2) ∈ plusGen X Y :=
  Or.inr (Or.inl ⟨a, ha, rfl⟩)

omit [DecidableEq α] in
theorem mem_plusGen_inr {X Y : Set (Comp α Coin)} {b : Comp α Coin} (hb : b ∈ Y) :
    (.inr b.1, b.2) ∈ plusGen X Y :=
  Or.inr (Or.inr ⟨b, hb, rfl⟩)

omit [DecidableEq α] in
theorem mem_plusGen_elim {X Y : Set (Comp α Coin)} {c : Comp α Coin}
    (h : c ∈ plusGen X Y) :
    (∃ x : Addr α, c = (.addr x, 0)) ∨
      (∃ a ∈ X, c = (.inl a.1, a.2)) ∨
      (∃ b ∈ Y, c = (.inr b.1, b.2)) := h

/-- Monotone step operator defining coinductive `!`-candidates (`BangGen X := (bangF X).gfp`):
a component `b = (w, W)` can handle `[Read]` against any `c ∈ orth X`, `[Dispose]` against `_`,
and `[Copy]` by splitting into two `BoxSafe`-fresh successors in `S`. -/
def bangF (X : Set (Comp α Coin)) : Set (Comp α Coin) →o Set (Comp α Coin) where
  toFun S :=
    { b | (∀ c ∈ orth X, b.Safe c →
            Relation.SN Step (Txn.mk b.1 (.storage c.1) ::ₘ (b.2 + c.2))) ∧
          Relation.SN Step (Txn.mk b.1 .disposal ::ₘ b.2) ∧
          (∀ (avoidA avoidB : Finset (Addr α)), avoidB ⊆ avoidA →
            BoxSafe b.allAddrs b.boxAddrs avoidA avoidB →
            ∃ b₁ ∈ S, ∃ b₂ ∈ S,
              b₁.Safe b₂ ∧
              BoxSafe b₁.allAddrs b₁.boxAddrs avoidA avoidB ∧
              BoxSafe b₂.allAddrs b₂.boxAddrs avoidA avoidB ∧
              ∀ (R : Multiset (Txn α Coin)) (t u : Expr α Coin),
                multisetAllAddrs R ∪ t.allAddrs ∪ u.allAddrs ⊆ avoidA →
                multisetBoxAddrs R ∪ t.boxAddrs ∪ u.boxAddrs ⊆ avoidB →
                Relation.SN Step (Txn.mk b₁.1 t ::ₘ Txn.mk b₂.1 u ::ₘ (R + b₁.2 + b₂.2)) →
                Relation.SN Step (Txn.mk b.1 (.contract t u) ::ₘ (R + b.2))) }
  monotone' := by
    intro S₁ S₂ hsub b ⟨hread, hdisp, hcopy⟩
    refine ⟨hread, hdisp, fun avoidA avoidB hB hsafe ↦ ?_⟩
    obtain ⟨b₁, hb₁, b₂, hb₂, h12, h1, h2, htr⟩ := hcopy avoidA avoidB hB hsafe
    exact ⟨b₁, hsub hb₁, b₂, hsub hb₂, h12, h1, h2, htr⟩

/-- Coinductive `!`-candidate set defined as the greatest fixed point of `bangF X`. -/
def BangGen (X : Set (Comp α Coin)) : Set (Comp α Coin) :=
  (bangF X).gfp

theorem bangGen_le_unfold (X : Set (Comp α Coin)) : BangGen X ⊆ bangF X (BangGen X) := by
  rw [BangGen]
  exact le_of_eq ((bangF X).map_gfp).symm

theorem le_bangGen {X S : Set (Comp α Coin)} (h : S ⊆ bangF X S) : S ⊆ BangGen X :=
  OrderHom.le_gfp (bangF X) h

/-- Coinductive introduction principle for `bangF X S`. -/
theorem mem_bangF_intro {X S : Set (Comp α Coin)} {b : Comp α Coin}
    (hread : ∀ c ∈ orth X, b.Safe c →
      Relation.SN Step (Txn.mk b.1 (.storage c.1) ::ₘ (b.2 + c.2)))
    (hdisp : Relation.SN Step (Txn.mk b.1 .disposal ::ₘ b.2))
    (hcopy : ∀ (avoidA avoidB : Finset (Addr α)), avoidB ⊆ avoidA →
      BoxSafe b.allAddrs b.boxAddrs avoidA avoidB →
      ∃ b₁ ∈ S, ∃ b₂ ∈ S,
        b₁.Safe b₂ ∧
        BoxSafe b₁.allAddrs b₁.boxAddrs avoidA avoidB ∧
        BoxSafe b₂.allAddrs b₂.boxAddrs avoidA avoidB ∧
        ∀ (R : Multiset (Txn α Coin)) (t u : Expr α Coin),
          multisetAllAddrs R ∪ t.allAddrs ∪ u.allAddrs ⊆ avoidA →
          multisetBoxAddrs R ∪ t.boxAddrs ∪ u.boxAddrs ⊆ avoidB →
          Relation.SN Step (Txn.mk b₁.1 t ::ₘ Txn.mk b₂.1 u ::ₘ (R + b₁.2 + b₂.2)) →
          Relation.SN Step (Txn.mk b.1 (.contract t u) ::ₘ (R + b.2))) :
    b ∈ bangF X S :=
  ⟨hread, hdisp, hcopy⟩

theorem bangGen_readReady {X : Set (Comp α Coin)} {b : Comp α Coin} (hb : b ∈ BangGen X)
    {c : Comp α Coin} (hc : c ∈ orth X) (hsafe : b.Safe c) :
    Relation.SN Step (Txn.mk b.1 (.storage c.1) ::ₘ (b.2 + c.2)) :=
  (bangGen_le_unfold X hb).1 c hc hsafe

theorem bangGen_disposeReady {X : Set (Comp α Coin)} {b : Comp α Coin} (hb : b ∈ BangGen X) :
    Relation.SN Step (Txn.mk b.1 .disposal ::ₘ b.2) :=
  (bangGen_le_unfold X hb).2.1

theorem bangGen_copyStep {X : Set (Comp α Coin)} {b : Comp α Coin} (hb : b ∈ BangGen X)
    {avoidA avoidB : Finset (Addr α)} (hB : avoidB ⊆ avoidA)
    (hsafe : BoxSafe b.allAddrs b.boxAddrs avoidA avoidB) :
    ∃ b₁ ∈ BangGen X, ∃ b₂ ∈ BangGen X,
      b₁.Safe b₂ ∧
      BoxSafe b₁.allAddrs b₁.boxAddrs avoidA avoidB ∧
      BoxSafe b₂.allAddrs b₂.boxAddrs avoidA avoidB ∧
      ∀ (R : Multiset (Txn α Coin)) (t u : Expr α Coin),
        multisetAllAddrs R ∪ t.allAddrs ∪ u.allAddrs ⊆ avoidA →
        multisetBoxAddrs R ∪ t.boxAddrs ∪ u.boxAddrs ⊆ avoidB →
        Relation.SN Step (Txn.mk b₁.1 t ::ₘ Txn.mk b₂.1 u ::ₘ (R + b₁.2 + b₂.2)) →
        Relation.SN Step (Txn.mk b.1 (.contract t u) ::ₘ (R + b.2)) :=
  (bangGen_le_unfold X hb).2.2 avoidA avoidB hB hsafe

theorem bangGen_sn {X : Set (Comp α Coin)} {b : Comp α Coin} (hb : b ∈ BangGen X) :
    Relation.SN Step b.2 :=
  sn_of_le (Multiset.le_cons_self _ _) (bangGen_disposeReady hb)

/-- Every variable component `(.addr x, 0)` belongs to `BangGen X` (when `X` contains all
variable components and `α` is infinite). -/
theorem addr_mem_bangGen [Infinite α] {X : Set (Comp α Coin)}
    (hvar : ∀ x : Addr α, (.addr x, (0 : Multiset (Txn α Coin))) ∈ X)
    (x : Addr α) :
    (.addr x, (0 : Multiset (Txn α Coin))) ∈ BangGen X := by
  let S : Set (Comp α Coin) := { c | ∃ y : Addr α, c = (.addr y, 0) }
  suffices hsub : S ⊆ BangGen X from hsub ⟨x, rfl⟩
  apply le_bangGen
  rintro _ ⟨y, rfl⟩
  refine ⟨?_, ?_, ?_⟩
  · intro c hc hsafe
    have hsn : Relation.SN Step c.2 := sn_of_mem_orth hvar hc
    have hsafe' : BoxSafe {y} ∅ (multisetAllAddrs c.2 ∪ (Expr.storage c.1).allAddrs)
        (multisetBoxAddrs c.2 ∪ (Expr.storage c.1).boxAddrs) := by
      simpa [Comp.Safe, Comp.allAddrs, Comp.boxAddrs, Finset.union_comm] using hsafe
    simpa using sn_add_fresh_var hsn y (.storage c.1) hsafe'
  · have hsafe : BoxSafe {y} ∅ (multisetAllAddrs (0 : Multiset (Txn α Coin)) ∪
        (Expr.disposal : Expr α Coin).allAddrs)
        (multisetBoxAddrs (0 : Multiset (Txn α Coin)) ∪
        (Expr.disposal : Expr α Coin).boxAddrs) := by
      simpa using BoxSafe.empty_right (α := α) {y} ∅
    simpa using sn_add_fresh_var (sn_zero (α := α) (Coin := Coin)) y .disposal hsafe
  · intro avoidA avoidB hB hsafe
    obtain ⟨a₁, ha₁⟩ := exists_fresh_base avoidA
    let y₁ : Addr α := Addr.ofBase a₁
    obtain ⟨a₂, ha₂⟩ := exists_fresh_base (insert y₁ avoidA)
    let y₂ : Addr α := Addr.ofBase a₂
    have h12 : Comp.Safe (.addr y₁, (0 : Multiset (Txn α Coin)))
        (.addr y₂, (0 : Multiset (Txn α Coin))) := by
      refine BoxSafe.of_disjoint_bases (by simp) (by simp) ?_
      rw [Finset.disjoint_left]
      intro b hb₁ hb₂
      simp only [Comp.allAddrs_mk, Expr.allAddrs_addr, multisetAllAddrs_zero, Finset.union_empty,
        Finset.image_singleton, Finset.mem_singleton, y₁, y₂, Addr.ofBase_base] at hb₁ hb₂
      subst hb₁
      have hne := ha₂ y₁ (Finset.mem_insert_self y₁ avoidA)
      simp only [y₁, Addr.ofBase_base] at hne
      exact hne hb₂
    have hsafe1 : BoxSafe (Comp.allAddrs (.addr y₁, (0 : Multiset (Txn α Coin))))
        (Comp.boxAddrs (.addr y₁, (0 : Multiset (Txn α Coin)))) avoidA avoidB := by
      refine BoxSafe.of_disjoint_bases (by simp) hB ?_
      rw [Finset.disjoint_left]
      intro b hb₁ hb₂
      simp only [Comp.allAddrs_mk, Expr.allAddrs_addr, multisetAllAddrs_zero, Finset.union_empty,
        Finset.image_singleton, Finset.mem_singleton, y₁, Addr.ofBase_base] at hb₁
      subst hb₁
      rcases Finset.mem_image.mp hb₂ with ⟨z, hz, hzb⟩
      exact ha₁ z hz hzb
    have hsafe2 : BoxSafe (Comp.allAddrs (.addr y₂, (0 : Multiset (Txn α Coin))))
        (Comp.boxAddrs (.addr y₂, (0 : Multiset (Txn α Coin)))) avoidA avoidB := by
      refine BoxSafe.of_disjoint_bases (by simp) hB ?_
      rw [Finset.disjoint_left]
      intro b hb₁ hb₂
      simp only [Comp.allAddrs_mk, Expr.allAddrs_addr, multisetAllAddrs_zero, Finset.union_empty,
        Finset.image_singleton, Finset.mem_singleton, y₂, Addr.ofBase_base] at hb₁
      subst hb₁
      rcases Finset.mem_image.mp hb₂ with ⟨z, hz, hzb⟩
      exact ha₂ z (Finset.mem_insert_of_mem hz) hzb
    refine ⟨(.addr y₁, 0), ⟨y₁, rfl⟩, (.addr y₂, 0), ⟨y₂, rfl⟩, h12, hsafe1, hsafe2, ?_⟩
    intro R t u hsubA hsubB hsn
    have hsnR : Relation.SN Step R := by
      have hle : R ≤ Txn.mk (.addr y₁) t ::ₘ Txn.mk (.addr y₂) u ::ₘ (R + 0 + 0) := by
        simpa using le_trans (Multiset.le_cons_self _ _) (Multiset.le_cons_self _ _)
      exact sn_of_le hle hsn
    have hsafe_y : BoxSafe {y} ∅ (multisetAllAddrs R ∪ (Expr.contract t u).allAddrs)
        (multisetBoxAddrs R ∪ (Expr.contract t u).boxAddrs) := by
      have hsub1 : multisetAllAddrs R ∪ (t.allAddrs ∪ u.allAddrs) ⊆ avoidA := by
        simpa [Finset.union_assoc] using hsubA
      have hsub2 : multisetBoxAddrs R ∪ (t.boxAddrs ∪ u.boxAddrs) ⊆ avoidB := by
        simpa [Finset.union_assoc] using hsubB
      have hsafe' : BoxSafe {y} ∅ avoidA avoidB := by
        simpa [Comp.allAddrs, Comp.boxAddrs] using hsafe
      exact hsafe'.mono (Finset.Subset.refl _) (Finset.Subset.refl _)
        (by simpa [Expr.allAddrs_contract] using hsub1)
        (by simpa [Expr.boxAddrs_contract] using hsub2)
    simpa using sn_add_fresh_var hsnR y (.contract t u) hsafe_y

/-! ## Biorthogonal Type Interpretation (`interp`) -/

/-- Girard–Abramsky biorthogonal interpretation `⟦A⟧` of every `Cslib.Logic.CLL.Proposition`. -/
def interp : Proposition Coin → Set (Comp α Coin)
  | .atom c => orth (orth ({ p | ∃ x : Addr α, p = (.addr x, 0) } ∪ {(.currency c, 0)}))
  | .atomDual c => orth ({ p | ∃ x : Addr α, p = (.addr x, 0) } ∪ {(.currency c, 0)})
  | .one => orth (orth { p | ∃ x : Addr α, p = (.addr x, 0) })
  | .bot => orth { p | ∃ x : Addr α, p = (.addr x, 0) }
  | .zero => orth (orth { p | ∃ x : Addr α, p = (.addr x, 0) })
  | .top => orth { p | ∃ x : Addr α, p = (.addr x, 0) }
  | .tensor A B => orth (orth (tensorGen (interp A) (interp B)))
  | .parr A B => orth (tensorGen (interp (A⫠)) (interp (B⫠)))
  | .oplus A B => orth (orth (plusGen (interp A) (interp B)))
  | .with A B => orth (plusGen (interp (A⫠)) (interp (B⫠)))
  | .bang A => orth (orth (BangGen (interp A)))
  | .quest A => orth (BangGen (interp (A⫠)))
termination_by A => sizeOf A
decreasing_by all_goals first | (simp_wf; done) | (simp_wf; omega)

theorem interp_tensor (A B : Proposition Coin) :
    interp (α := α) (A ⊗ B) = orth (orth (tensorGen (interp A) (interp B))) := by
  rw [interp]

theorem interp_parr (A B : Proposition Coin) :
    interp (α := α) (A ⅋ B) = orth (tensorGen (interp (A⫠)) (interp (B⫠))) := by
  rw [interp]

theorem interp_oplus (A B : Proposition Coin) :
    interp (α := α) (A ⊕ B) = orth (orth (plusGen (interp A) (interp B))) := by
  rw [interp]

theorem interp_with (A B : Proposition Coin) :
    interp (α := α) (A & B) = orth (plusGen (interp (A⫠)) (interp (B⫠))) := by
  rw [interp]

theorem interp_bang (A : Proposition Coin) :
    interp (α := α) (!A) = orth (orth (BangGen (interp A))) := by
  rw [interp]

theorem interp_quest (A : Proposition Coin) :
    interp (α := α) (ʔA) = orth (BangGen (interp (A⫠))) := by
  rw [interp]

/-- Exact logical duality: `⟦A⫠⟧ = ⟦A⟧⊥` for every CLL proposition `A`. -/
theorem interp_dual (A : Proposition Coin) :
    interp (α := α) (A⫠) = orth (interp A) := by
  cases A with
  | atom c => rw [cll_dual_atom, interp, interp, orth_orth_orth]
  | atomDual c => rw [cll_dual_atomDual, interp, interp]
  | one => rw [cll_dual_one, interp, interp, orth_orth_orth]
  | bot => rw [cll_dual_bot, interp, interp]
  | zero => rw [cll_dual_zero, interp, interp, orth_orth_orth]
  | top => rw [cll_dual_top, interp, interp]
  | tensor A B =>
    rw [cll_dual_tensor, interp, interp, orth_orth_orth]
    simp only [Proposition.dual_involution]
  | parr A B => rw [cll_dual_parr, interp, interp]
  | oplus A B =>
    rw [cll_dual_oplus, interp, interp, orth_orth_orth]
    simp only [Proposition.dual_involution]
  | «with» A B => rw [cll_dual_with, interp, interp]
  | bang A =>
    rw [cll_dual_bang, interp, interp, orth_orth_orth]
    simp only [Proposition.dual_involution]
  | quest A => rw [cll_dual_quest, interp, interp]

/-- Every biorthogonal interpretation `⟦A⟧` is biorthogonally closed: `⟦A⟧⊥⊥ = ⟦A⟧`. -/
theorem orth_orth_interp (A : Proposition Coin) :
    orth (orth (interp (α := α) A)) = interp A := by
  rw [← interp_dual, ← interp_dual, Proposition.dual_involution]

/-- Two-sided adequacy invariant: every variable component `(.addr x, 0)` inhabits every type
`⟦A⟧`, and every component in `⟦A⟧` has strongly normalizing internal transactions. -/
theorem interp_var_and_sn [Infinite α] (A : Proposition Coin) :
    (∀ x : Addr α, (.addr x, (0 : Multiset (Txn α Coin))) ∈ interp A) ∧
      (∀ c ∈ interp (α := α) A, Relation.SN Step c.2) := by
  cases A with
  | atom c =>
    have hbase : ∀ x : Addr α, (Expr.addr x, (0 : Multiset (Txn α Coin))) ∈
        ({ p : Comp α Coin | ∃ y : Addr α, p = (Expr.addr y, 0) } ∪ {(Expr.currency c, 0)}) :=
      fun x ↦ Or.inl ⟨x, rfl⟩
    have hsn_base : ∀ d ∈ ({ p : Comp α Coin | ∃ y : Addr α, p = (Expr.addr y, 0) } ∪
        {(Expr.currency c, 0)}), Relation.SN Step d.2 := by
      rintro _ (⟨_, rfl⟩ | rfl) <;> exact sn_zero
    rw [interp]
    refine ⟨fun x ↦ subset_orth_orth _ (hbase x), ?_⟩
    intro d hd
    exact sn_of_mem_orth (addr_mem_orth_of_sn hsn_base) hd
  | atomDual c =>
    have hbase : ∀ x : Addr α, (Expr.addr x, (0 : Multiset (Txn α Coin))) ∈
        ({ p : Comp α Coin | ∃ y : Addr α, p = (Expr.addr y, 0) } ∪ {(Expr.currency c, 0)}) :=
      fun x ↦ Or.inl ⟨x, rfl⟩
    have hsn_base : ∀ d ∈ ({ p : Comp α Coin | ∃ y : Addr α, p = (Expr.addr y, 0) } ∪
        {(Expr.currency c, 0)}), Relation.SN Step d.2 := by
      rintro _ (⟨_, rfl⟩ | rfl) <;> exact sn_zero
    rw [interp]
    exact ⟨addr_mem_orth_of_sn hsn_base, fun _ hd ↦ sn_of_mem_orth hbase hd⟩
  | one =>
    have hsn_base : ∀ d ∈ { p : Comp α Coin | ∃ y : Addr α, p = (Expr.addr y, 0) },
        Relation.SN Step d.2 := by
      rintro _ ⟨_, rfl⟩; exact sn_zero
    rw [interp]
    exact ⟨fun x ↦ subset_orth_orth _ ⟨x, rfl⟩,
      fun _ hd ↦ sn_of_mem_orth (addr_mem_orth_of_sn hsn_base) hd⟩
  | bot =>
    have hsn_base : ∀ d ∈ { p : Comp α Coin | ∃ y : Addr α, p = (Expr.addr y, 0) },
        Relation.SN Step d.2 := by
      rintro _ ⟨_, rfl⟩; exact sn_zero
    have hvar_base : ∀ x : Addr α, (Expr.addr x, (0 : Multiset (Txn α Coin))) ∈
        { p : Comp α Coin | ∃ y : Addr α, p = (Expr.addr y, 0) } := fun x ↦ ⟨x, rfl⟩
    rw [interp]
    exact ⟨addr_mem_orth_of_sn hsn_base, fun _ hd ↦ sn_of_mem_orth hvar_base hd⟩
  | zero =>
    have hsn_base : ∀ d ∈ { p : Comp α Coin | ∃ y : Addr α, p = (Expr.addr y, 0) },
        Relation.SN Step d.2 := by
      rintro _ ⟨_, rfl⟩; exact sn_zero
    rw [interp]
    exact ⟨fun x ↦ subset_orth_orth _ ⟨x, rfl⟩,
      fun _ hd ↦ sn_of_mem_orth (addr_mem_orth_of_sn hsn_base) hd⟩
  | top =>
    have hsn_base : ∀ d ∈ { p : Comp α Coin | ∃ y : Addr α, p = (Expr.addr y, 0) },
        Relation.SN Step d.2 := by
      rintro _ ⟨_, rfl⟩; exact sn_zero
    have hvar_base : ∀ x : Addr α, (Expr.addr x, (0 : Multiset (Txn α Coin))) ∈
        { p : Comp α Coin | ∃ y : Addr α, p = (Expr.addr y, 0) } := fun x ↦ ⟨x, rfl⟩
    rw [interp]
    exact ⟨addr_mem_orth_of_sn hsn_base, fun _ hd ↦ sn_of_mem_orth hvar_base hd⟩
  | tensor A B =>
    have ihA := interp_var_and_sn A
    have ihB := interp_var_and_sn B
    have hsn_gen : ∀ d ∈ tensorGen (interp (α := α) A) (interp B), Relation.SN Step d.2 := by
      rintro _ (⟨_, rfl⟩ | ⟨a, ha, b, hb, hsafe, rfl⟩)
      · exact sn_zero
      · refine sn_add_of_boxSafe (ihA.2 a ha) (ihB.2 b hb) ?_
        exact hsafe.mono Finset.subset_union_right Finset.subset_union_right
          Finset.subset_union_right Finset.subset_union_right
    rw [interp]
    exact ⟨fun x ↦ subset_orth_orth _ (Or.inl ⟨x, rfl⟩),
      fun _ hd ↦ sn_of_mem_orth (addr_mem_orth_of_sn hsn_gen) hd⟩
  | parr A B =>
    have ihA := interp_var_and_sn (A⫠)
    have ihB := interp_var_and_sn (B⫠)
    have hsn_gen : ∀ d ∈ tensorGen (interp (α := α) (A⫠)) (interp (B⫠)),
        Relation.SN Step d.2 := by
      rintro _ (⟨_, rfl⟩ | ⟨a, ha, b, hb, hsafe, rfl⟩)
      · exact sn_zero
      · refine sn_add_of_boxSafe (ihA.2 a ha) (ihB.2 b hb) ?_
        exact hsafe.mono Finset.subset_union_right Finset.subset_union_right
          Finset.subset_union_right Finset.subset_union_right
    rw [interp]
    exact ⟨addr_mem_orth_of_sn hsn_gen,
      fun _ hd ↦ sn_of_mem_orth (fun x ↦ Or.inl ⟨x, rfl⟩) hd⟩
  | oplus A B =>
    have ihA := interp_var_and_sn A
    have ihB := interp_var_and_sn B
    have hsn_gen : ∀ d ∈ plusGen (interp (α := α) A) (interp B), Relation.SN Step d.2 := by
      rintro _ (⟨_, rfl⟩ | ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩)
      · exact sn_zero
      · exact ihA.2 a ha
      · exact ihB.2 b hb
    rw [interp]
    exact ⟨fun x ↦ subset_orth_orth _ (Or.inl ⟨x, rfl⟩),
      fun _ hd ↦ sn_of_mem_orth (addr_mem_orth_of_sn hsn_gen) hd⟩
  | «with» A B =>
    have ihA := interp_var_and_sn (A⫠)
    have ihB := interp_var_and_sn (B⫠)
    have hsn_gen : ∀ d ∈ plusGen (interp (α := α) (A⫠)) (interp (B⫠)),
        Relation.SN Step d.2 := by
      rintro _ (⟨_, rfl⟩ | ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩)
      · exact sn_zero
      · exact ihA.2 a ha
      · exact ihB.2 b hb
    rw [interp]
    exact ⟨addr_mem_orth_of_sn hsn_gen,
      fun _ hd ↦ sn_of_mem_orth (fun x ↦ Or.inl ⟨x, rfl⟩) hd⟩
  | bang A =>
    have ihA := interp_var_and_sn A
    have hsn_gen : ∀ d ∈ BangGen (interp (α := α) A), Relation.SN Step d.2 :=
      fun _ hd ↦ bangGen_sn hd
    rw [interp]
    exact ⟨fun x ↦ subset_orth_orth _ (addr_mem_bangGen ihA.1 x),
      fun _ hd ↦ sn_of_mem_orth (addr_mem_orth_of_sn hsn_gen) hd⟩
  | quest A =>
    have ihA := interp_var_and_sn (A⫠)
    have hsn_gen : ∀ d ∈ BangGen (interp (α := α) (A⫠)), Relation.SN Step d.2 :=
      fun _ hd ↦ bangGen_sn hd
    rw [interp]
    exact ⟨addr_mem_orth_of_sn hsn_gen,
      fun _ hd ↦ sn_of_mem_orth (addr_mem_bangGen ihA.1) hd⟩
termination_by sizeOf A
decreasing_by all_goals first | (simp_wf; done) | (simp_wf; omega)

/-- Every variable component `(.addr x, 0)` belongs to `interp A`. -/
theorem addr_mem_interp [Infinite α] (A : Proposition Coin) (x : Addr α) :
    (.addr x, (0 : Multiset (Txn α Coin))) ∈ interp A :=
  (interp_var_and_sn A).1 x

/-- Every component in `interp A` has strongly normalizing internal transactions. -/
theorem sn_of_mem_interp [Infinite α] {A : Proposition Coin} {c : Comp α Coin}
    (hc : c ∈ interp A) : Relation.SN Step c.2 :=
  (interp_var_and_sn A).2 c hc

/-- Every currency component `(.currency c, 0)` belongs to `interp (.atom c)`. -/
theorem currency_mem_interp_atom (c : Coin) :
    (.currency c, (0 : Multiset (Txn α Coin))) ∈ interp (Proposition.atom c) := by
  rw [interp]
  exact subset_orth_orth _ (Or.inr rfl)

/-- Prefix-freeness helper for `[Copy]`: no element of a prefix-free set `S` is a descendant of
any left or right child `y^l` / `y^r` of an element `y ∈ S`. -/
theorem PrefixFree.boxSafe_self_left_right {S : Finset (Addr α)} (hpf : PrefixFree S)
    {x : Addr α} (hx : x ∈ S) :
    BoxSafe {x} ∅ (S.image Addr.left ∪ S.image Addr.right)
      (S.image Addr.left ∪ S.image Addr.right) := by
  have hnot_desc : ∀ y ∈ S, ∀ b : Bool, ¬ Desc (y.renamePath [b]) x := by
    intro y hy b hdesc
    have hdyx : Desc y x := (Desc.renamePath [b] y).trans hdesc
    have hyx : y = x := hpf.eq_of_desc hy hx hdyx
    subst hyx
    have hlen := hdesc.length_le
    simp only [Addr.renamePath_path, List.length_append, List.length_cons, List.length_nil] at hlen
    omega
  refine BoxSafe.union_right ?_ ?_
  · apply BoxSafe.symm
    have hdisj : Disjoint (S.image Addr.left) {x} := by
      rw [Finset.disjoint_singleton_right]
      intro hmem
      rcases Finset.mem_image.mp hmem with ⟨y, hy, hyx⟩
      exact hnot_desc y hy false (by rw [← Addr.left_eq_renamePath, hyx]; exact Desc.refl x)
    have hnd : ∀ z ∈ S.image Addr.left, ∀ w ∈ ({x} : Finset (Addr α)), ¬ Desc z w := by
      intro z hz w hw
      rw [Finset.mem_singleton.mp hw]
      rcases Finset.mem_image.mp hz with ⟨y, hy, rfl⟩
      rw [Addr.left_eq_renamePath]
      exact hnot_desc y hy false
    exact BoxSafe.intro hdisj hnd (fun _ h ↦ (Finset.notMem_empty _ h).elim)
  · apply BoxSafe.symm
    have hdisj : Disjoint (S.image Addr.right) {x} := by
      rw [Finset.disjoint_singleton_right]
      intro hmem
      rcases Finset.mem_image.mp hmem with ⟨y, hy, hyx⟩
      exact hnot_desc y hy true (by rw [← Addr.right_eq_renamePath, hyx]; exact Desc.refl x)
    have hnd : ∀ z ∈ S.image Addr.right, ∀ w ∈ ({x} : Finset (Addr α)), ¬ Desc z w := by
      intro z hz w hw
      rw [Finset.mem_singleton.mp hw]
      rcases Finset.mem_image.mp hz with ⟨y, hy, rfl⟩
      rw [Addr.right_eq_renamePath]
      exact hnot_desc y hy true
    exact BoxSafe.intro hdisj hnd (fun _ h ↦ (Finset.notMem_empty _ h).elim)

end Orthogonality

end Papers.arxiv_1506_01001
