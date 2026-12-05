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

public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Multiset.Fold
import Mathlib.Data.List.Infix

/-! # Terminating Blockchain Scripting Language: Addresses, Syntax, and Footprints

Formalizes Appendix Section 4.1 of L. G. Meredith, *"Linear Types Can Change the Blockchain"*
(`arXiv:1506.01001`, `main.tex:860-945`), following Abramsky's proof expressions for Classical
Linear Logic (TCS 111, 1993, §7):

1. **Structured addresses** (`Addr α`) with injective disjoint renaming operations `(-)^l` and
   `(-)^r` (`main.tex:944`), descendant order `Desc`, prefix-freeness `PrefixFree`, and the
   reduction-invariant `BoxSafe` freshness predicate.
2. **Scripting syntax** (`Expr`, `Txn`, `Program`, `main.tex:869-882`), multiplicative polarity
   involution `e⊥` and lollipop sugar `e₁ ⊸ e₂ := e₁⊥ # e₂` (`main.tex:885-894`).
3. **Address footprints** (`allAddrs` and `!`-box `boxAddrs`) and their path-renaming API.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_1506_01001

/-! ## Structured Addresses and Renaming Operations (`main.tex:944`) -/

/-- A structured blockchain address consisting of a base identifier and a binary copy-path.
The operations `Addr.left` (`(-)^l`) and `Addr.right` (`(-)^r`) append `false` and `true`
respectively, ensuring `x^l`, `x^r` are distinct from `x` and from each other (`main.tex:944`). -/
@[ext]
structure Addr (α : Type*) where
  /-- Base address identifier. -/
  base : α
  /-- Binary duplication path appended by `(-)^l` and `(-)^r`. -/
  path : List Bool
deriving DecidableEq

section AddrTheory

variable {α : Type*}

/-- Lift a base identifier to a root address with empty duplication path. -/
def Addr.ofBase (a : α) : Addr α := ⟨a, []⟩

@[simp]
theorem Addr.ofBase_base (a : α) : (Addr.ofBase a).base = a := by rfl

@[simp]
theorem Addr.ofBase_path (a : α) : (Addr.ofBase a).path = [] := by rfl

/-- Left copy-renaming `x^l` (`main.tex:944`). -/
def Addr.left (x : Addr α) : Addr α := ⟨x.base, x.path ++ [false]⟩

/-- Right copy-renaming `x^r` (`main.tex:944`). -/
def Addr.right (x : Addr α) : Addr α := ⟨x.base, x.path ++ [true]⟩

/-- Append an arbitrary binary duplication path `π` to an address. -/
def Addr.renamePath (π : List Bool) (x : Addr α) : Addr α := ⟨x.base, x.path ++ π⟩

@[simp]
theorem Addr.renamePath_path (π : List Bool) (x : Addr α) :
    (x.renamePath π).path = x.path ++ π := by rfl

@[simp]
theorem Addr.renamePath_nil (x : Addr α) : x.renamePath [] = x := by
  simp [Addr.renamePath]

@[simp]
theorem Addr.renamePath_append (π₁ π₂ : List Bool) (x : Addr α) :
    (x.renamePath π₁).renamePath π₂ = x.renamePath (π₁ ++ π₂) := by
  simp [Addr.renamePath, List.append_assoc]

theorem Addr.left_eq_renamePath (x : Addr α) : x.left = x.renamePath [false] := by rfl

theorem Addr.right_eq_renamePath (x : Addr α) : x.right = x.renamePath [true] := by rfl

theorem Addr.left_ne_self (x : Addr α) : x.left ≠ x := by
  intro h
  have hlen := congrArg (fun a : Addr α ↦ a.path.length) h
  simp [Addr.left] at hlen

theorem Addr.right_ne_self (x : Addr α) : x.right ≠ x := by
  intro h
  have hlen := congrArg (fun a : Addr α ↦ a.path.length) h
  simp [Addr.right] at hlen

theorem Addr.left_ne_right (x y : Addr α) : x.left ≠ y.right := by
  intro h
  have hp := congrArg Addr.path h
  simp only [Addr.left, Addr.right] at hp
  have hlast := congrArg List.getLast? hp
  simp at hlast

theorem Addr.renamePath_injective (π : List Bool) :
    Function.Injective (Addr.renamePath (α := α) π) := by
  intro x y h
  have hbase := congrArg Addr.base h
  have hp := congrArg Addr.path h
  simp only [Addr.renamePath] at hbase hp
  exact Addr.ext hbase (List.append_cancel_right hp)

theorem Addr.left_injective : Function.Injective (Addr.left (α := α)) :=
  Addr.renamePath_injective [false]

theorem Addr.right_injective : Function.Injective (Addr.right (α := α)) :=
  Addr.renamePath_injective [true]

/-- Descendant relation: `y` is obtained from `x` by zero or more `(-)^l` / `(-)^r` renamings. -/
def Desc (x y : Addr α) : Prop :=
  x.base = y.base ∧ x.path <+: y.path

theorem Desc.refl (x : Addr α) : Desc x x := ⟨rfl, List.prefix_refl _⟩

theorem Desc.trans {x y z : Addr α} (hxy : Desc x y) (hyz : Desc y z) : Desc x z :=
  ⟨hxy.1.trans hyz.1, hxy.2.trans hyz.2⟩

theorem Desc.antisymm {x y : Addr α} (hxy : Desc x y) (hyx : Desc y x) : x = y :=
  Addr.ext hxy.1 (List.IsPrefix.eq_of_length hxy.2
    (Nat.le_antisymm hxy.2.length_le hyx.2.length_le))

theorem Desc.renamePath (π : List Bool) (x : Addr α) : Desc x (x.renamePath π) :=
  ⟨rfl, ⟨π, rfl⟩⟩

theorem Desc.left (x : Addr α) : Desc x x.left := Desc.renamePath [false] x

theorem Desc.right (x : Addr α) : Desc x x.right := Desc.renamePath [true] x

theorem Desc.length_le {x y : Addr α} (h : Desc x y) : x.path.length ≤ y.path.length :=
  h.2.length_le

private theorem list_prefix_comparable {β : Type*} {p q r : List β}
    (hp : p <+: r) (hq : q <+: r) : p <+: q ∨ q <+: p := by
  induction p generalizing q r with
  | nil => exact Or.inl List.nil_prefix
  | cons a p ih =>
    rcases hp with ⟨s₁, hs₁⟩
    cases q with
    | nil => exact Or.inr List.nil_prefix
    | cons b q =>
      rcases hq with ⟨s₂, hs₂⟩
      rw [← hs₁] at hs₂
      simp only [List.cons_append, List.cons.injEq] at hs₂
      rcases hs₂ with ⟨rfl, htail⟩
      rcases ih ⟨s₁, rfl⟩ ⟨s₂, htail⟩ with h | h
      · exact Or.inl (List.cons_prefix_cons.mpr ⟨rfl, h⟩)
      · exact Or.inr (List.cons_prefix_cons.mpr ⟨rfl, h⟩)

/-- Any two ancestors of a common descendant are comparable under `Desc`. -/
theorem Desc.comparable_of_common_desc {x y z : Addr α} (hx : Desc x z) (hy : Desc y z) :
    Desc x y ∨ Desc y x := by
  rcases list_prefix_comparable hx.2 hy.2 with h | h
  · exact Or.inl ⟨hx.1.trans hy.1.symm, h⟩
  · exact Or.inr ⟨hy.1.trans hx.1.symm, h⟩

private theorem list_prefix_of_append_single {β : Type*} {p q : List β} {b : β}
    (h : p ++ [b] <+: q ++ [b]) : p <+: q := by
  rcases h with ⟨s, hs⟩
  cases s with
  | nil =>
    simp only [List.append_nil] at hs
    exact (List.append_cancel_right hs) ▸ List.prefix_refl p
  | cons c s' =>
    have hlen : p.length + 1 ≤ q.length + 1 := by
      have := congrArg List.length hs
      simp only [List.length_append, List.length_cons, List.length_nil] at this
      omega
    have htake := congrArg (List.take p.length) hs
    rw [List.append_assoc, List.take_left, List.take_append_of_le_length (by omega)] at htake
    have htd := List.take_append_drop p.length q
    rw [← htake] at htd
    exact ⟨q.drop p.length, htd⟩

theorem Desc.of_renamePath_single {b : Bool} {x y : Addr α}
    (h : Desc (x.renamePath [b]) (y.renamePath [b])) : Desc x y :=
  ⟨h.1, list_prefix_of_append_single h.2⟩

theorem Desc.of_renamePath {π : List Bool} {x y : Addr α}
    (h : Desc (x.renamePath π) (y.renamePath π)) : Desc x y := by
  induction π generalizing x y with
  | nil => simpa using h
  | cons b π ih =>
    have h1 : Desc ((x.renamePath [b]).renamePath π) ((y.renamePath [b]).renamePath π) := by
      simpa only [Addr.renamePath_append, List.singleton_append] using h
    exact Desc.of_renamePath_single (ih h1)

/-- A finite set of addresses is prefix-free if no element is a proper descendant of another. -/
def PrefixFree (S : Finset (Addr α)) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, Desc x y → x = y

/-- `BoxSafe A₁ B₁ A₂ B₂` asserts that two address footprints `(A₁, B₁)` and `(A₂, B₂)`
(all addresses and `!`-box addresses respectively) are disjoint and no box address on either
side is an ancestor of any address on the other side. This invariant is preserved by all
seven operational reduction rules, including `[Copy]`. -/
def BoxSafe (A₁ B₁ A₂ B₂ : Finset (Addr α)) : Prop :=
  Disjoint A₁ A₂ ∧
  (∀ x ∈ B₁, ∀ y ∈ A₂, ¬ Desc x y) ∧
  (∀ x ∈ B₂, ∀ y ∈ A₁, ¬ Desc x y)

theorem BoxSafe.intro {A₁ B₁ A₂ B₂ : Finset (Addr α)}
    (h₁ : Disjoint A₁ A₂) (h₂ : ∀ x ∈ B₁, ∀ y ∈ A₂, ¬ Desc x y)
    (h₃ : ∀ x ∈ B₂, ∀ y ∈ A₁, ¬ Desc x y) : BoxSafe A₁ B₁ A₂ B₂ :=
  ⟨h₁, h₂, h₃⟩

theorem BoxSafe.symm {A₁ B₁ A₂ B₂ : Finset (Addr α)}
    (h : BoxSafe A₁ B₁ A₂ B₂) : BoxSafe A₂ B₂ A₁ B₁ :=
  ⟨h.1.symm, h.2.2, h.2.1⟩

theorem BoxSafe.disjoint {A₁ B₁ A₂ B₂ : Finset (Addr α)}
    (h : BoxSafe A₁ B₁ A₂ B₂) : Disjoint A₁ A₂ :=
  h.1

theorem BoxSafe.not_desc_left {A₁ B₁ A₂ B₂ : Finset (Addr α)}
    (h : BoxSafe A₁ B₁ A₂ B₂) {x y : Addr α} (hx : x ∈ B₁) (hy : y ∈ A₂) : ¬ Desc x y :=
  h.2.1 x hx y hy

theorem BoxSafe.not_desc_right {A₁ B₁ A₂ B₂ : Finset (Addr α)}
    (h : BoxSafe A₁ B₁ A₂ B₂) {x y : Addr α} (hx : x ∈ B₂) (hy : y ∈ A₁) : ¬ Desc x y :=
  h.2.2 x hx y hy

theorem PrefixFree.of_path_nil {S : Finset (Addr α)} (h : ∀ x ∈ S, x.path = []) :
    PrefixFree S := by
  intro x hx y hy hdesc
  exact Addr.ext hdesc.1 ((h x hx).trans (h y hy).symm)

theorem BoxSafe.mono {A₁ A₁' B₁ B₁' A₂ A₂' B₂ B₂' : Finset (Addr α)}
    (h : BoxSafe A₁ B₁ A₂ B₂)
    (hA₁ : A₁' ⊆ A₁) (hB₁ : B₁' ⊆ B₁) (hA₂ : A₂' ⊆ A₂) (hB₂ : B₂' ⊆ B₂) :
    BoxSafe A₁' B₁' A₂' B₂' :=
  ⟨Disjoint.mono hA₁ hA₂ h.1,
   fun x hx y hy ↦ h.2.1 x (hB₁ hx) y (hA₂ hy),
   fun x hx y hy ↦ h.2.2 x (hB₂ hx) y (hA₁ hy)⟩

theorem BoxSafe.empty_left (A₂ B₂ : Finset (Addr α)) :
    BoxSafe ∅ ∅ A₂ B₂ :=
  ⟨Finset.disjoint_empty_left _, fun _ h ↦ (Finset.notMem_empty _ h).elim,
   fun _ _ _ h ↦ (Finset.notMem_empty _ h).elim⟩

theorem BoxSafe.empty_right (A₁ B₁ : Finset (Addr α)) :
    BoxSafe A₁ B₁ ∅ ∅ :=
  (BoxSafe.empty_left A₁ B₁).symm

theorem BoxSafe.union_left [DecidableEq α] {A₁ A₁' B₁ B₁' A₂ B₂ : Finset (Addr α)}
    (h₁ : BoxSafe A₁ B₁ A₂ B₂) (h₂ : BoxSafe A₁' B₁' A₂ B₂) :
    BoxSafe (A₁ ∪ A₁') (B₁ ∪ B₁') A₂ B₂ := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro x hx hx₂
    rcases Finset.mem_union.mp hx with hx | hx
    · exact Finset.disjoint_left.mp h₁.1 hx hx₂
    · exact Finset.disjoint_left.mp h₂.1 hx hx₂
  · intro x hx y hy
    rcases Finset.mem_union.mp hx with hx | hx
    · exact h₁.2.1 x hx y hy
    · exact h₂.2.1 x hx y hy
  · intro x hx y hy
    rcases Finset.mem_union.mp hy with hy | hy
    · exact h₁.2.2 x hx y hy
    · exact h₂.2.2 x hx y hy

theorem BoxSafe.union_right [DecidableEq α] {A₁ B₁ A₂ A₂' B₂ B₂' : Finset (Addr α)}
    (h₁ : BoxSafe A₁ B₁ A₂ B₂) (h₂ : BoxSafe A₁ B₁ A₂' B₂') :
    BoxSafe A₁ B₁ (A₂ ∪ A₂') (B₂ ∪ B₂') :=
  (BoxSafe.union_left h₁.symm h₂.symm).symm

theorem BoxSafe.of_disjoint_bases [DecidableEq α] {A₁ B₁ A₂ B₂ : Finset (Addr α)}
    (hB₁ : B₁ ⊆ A₁) (hB₂ : B₂ ⊆ A₂)
    (hbase : Disjoint (A₁.image Addr.base) (A₂.image Addr.base)) :
    BoxSafe A₁ B₁ A₂ B₂ := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    exact Finset.disjoint_left.mp hbase (Finset.mem_image_of_mem _ hx₁)
      (Finset.mem_image_of_mem _ hx₂)
  · intro x hx y hy hdesc
    have hx' := Finset.mem_image_of_mem Addr.base (hB₁ hx)
    have hy' := Finset.mem_image_of_mem Addr.base hy
    rw [hdesc.1] at hx'
    exact Finset.disjoint_left.mp hbase hx' hy'
  · intro x hx y hy hdesc
    have hx' := Finset.mem_image_of_mem Addr.base (hB₂ hx)
    have hy' := Finset.mem_image_of_mem Addr.base hy
    rw [hdesc.1] at hx'
    exact Finset.disjoint_left.mp hbase hy' hx'

theorem BoxSafe.image_renamePath [DecidableEq α] {A₁ B₁ A₂ B₂ : Finset (Addr α)}
    (h : BoxSafe A₁ B₁ A₂ B₂) (π : List Bool) :
    BoxSafe (A₁.image (Addr.renamePath π)) (B₁.image (Addr.renamePath π))
      (A₂.image (Addr.renamePath π)) (B₂.image (Addr.renamePath π)) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro z hz₁ hz₂
    rcases Finset.mem_image.mp hz₁ with ⟨x, hx, rfl⟩
    rcases Finset.mem_image.mp hz₂ with ⟨y, hy, hyx⟩
    have := Addr.renamePath_injective π hyx
    subst this
    exact Finset.disjoint_left.mp h.1 hx hy
  · intro z₁ hz₁ z₂ hz₂ hdesc
    rcases Finset.mem_image.mp hz₁ with ⟨x, hx, rfl⟩
    rcases Finset.mem_image.mp hz₂ with ⟨y, hy, rfl⟩
    exact h.2.1 x hx y hy (Desc.of_renamePath hdesc)
  · intro z₁ hz₁ z₂ hz₂ hdesc
    rcases Finset.mem_image.mp hz₁ with ⟨x, hx, rfl⟩
    rcases Finset.mem_image.mp hz₂ with ⟨y, hy, rfl⟩
    exact h.2.2 x hx y hy (Desc.of_renamePath hdesc)

/-- Reduction-invariance of `BoxSafe`: replacing `(A₁, B₁)` by any footprint whose new addresses
are descendants of `B₁` preserves `BoxSafe` with `(A₂, B₂)`. -/
theorem BoxSafe.expand_left {A₁ B₁ A₁' B₁' A₂ B₂ : Finset (Addr α)}
    (h : BoxSafe A₁ B₁ A₂ B₂) (hB₁ : B₁ ⊆ A₁) (hB₂ : B₂ ⊆ A₂)
    (hA₁' : ∀ y ∈ A₁', y ∈ A₁ ∨ ∃ x ∈ B₁, Desc x y)
    (hB₁' : ∀ y ∈ B₁', y ∈ B₁ ∨ ∃ x ∈ B₁, Desc x y) :
    BoxSafe A₁' B₁' A₂ B₂ := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro y hy₁ hy₂
    rcases hA₁' y hy₁ with hy | ⟨x, hx, hxy⟩
    · exact Finset.disjoint_left.mp h.1 hy hy₂
    · exact h.2.1 x hx y hy₂ hxy
  · intro y hy₁ z hz₂ hyz
    rcases hB₁' y hy₁ with hy | ⟨x, hx, hxy⟩
    · exact h.2.1 y hy z hz₂ hyz
    · exact h.2.1 x hx z hz₂ (hxy.trans hyz)
  · intro w hw₂ y hy₁ hwy
    rcases hA₁' y hy₁ with hy | ⟨x, hx, hxy⟩
    · exact h.2.2 w hw₂ y hy hwy
    · rcases Desc.comparable_of_common_desc hxy hwy with hxw | hwx
      · exact h.2.1 x hx w (hB₂ hw₂) hxw
      · exact h.2.2 w hw₂ x (hB₁ hx) hwx

theorem PrefixFree.eq_of_desc {S : Finset (Addr α)} (h : PrefixFree S)
    {x y : Addr α} (hx : x ∈ S) (hy : y ∈ S) (hd : Desc x y) : x = y := h x hx y hy hd

theorem PrefixFree.mono {S₁ S₂ : Finset (Addr α)} (hsub : S₁ ⊆ S₂) (h : PrefixFree S₂) :
    PrefixFree S₁ :=
  fun x hx y hy ↦ h x (hsub hx) y (hsub hy)

theorem PrefixFree.image_renamePath [DecidableEq α] {S : Finset (Addr α)}
    (h : PrefixFree S) (π : List Bool) :
    PrefixFree (S.image (Addr.renamePath π)) := by
  intro x' hx' y' hy' hdesc
  rcases Finset.mem_image.mp hx' with ⟨x, hx, rfl⟩
  rcases Finset.mem_image.mp hy' with ⟨y, hy, rfl⟩
  exact congrArg (Addr.renamePath π) (h x hx y hy (Desc.of_renamePath hdesc))

private theorem not_prefix_left_right_of_prefixFree {S : Finset (Addr α)} (h : PrefixFree S)
    {x y : Addr α} (hx : x ∈ S) (hy : y ∈ S) : ¬ Desc x.left y.right := by
  intro hdesc
  rcases hdesc with ⟨hbase, hpref⟩
  rcases hpref with ⟨s, hs⟩
  cases s with
  | nil =>
    simp only [List.append_nil] at hs
    exact Addr.left_ne_right x y (Addr.ext hbase hs)
  | cons c s' =>
    have hlen : x.path.length < y.path.length := by
      have := congrArg List.length hs
      simp only [Addr.left, Addr.right, List.length_append, List.length_cons,
        List.length_nil] at this
      omega
    have htake := congrArg (List.take x.path.length) hs
    simp only [Addr.left, Addr.right] at htake
    rw [List.append_assoc, List.take_left, List.take_append_of_le_length (by omega)] at htake
    have htd := List.take_append_drop x.path.length y.path
    rw [← htake] at htd
    have hxy : Desc x y := ⟨hbase, ⟨y.path.drop x.path.length, htd⟩⟩
    have heq := h x hx y hy hxy
    subst heq
    omega

private theorem not_prefix_right_left_of_prefixFree {S : Finset (Addr α)} (h : PrefixFree S)
    {x y : Addr α} (hx : x ∈ S) (hy : y ∈ S) : ¬ Desc x.right y.left := by
  intro hdesc
  rcases hdesc with ⟨hbase, hpref⟩
  rcases hpref with ⟨s, hs⟩
  cases s with
  | nil =>
    simp only [List.append_nil] at hs
    exact Addr.left_ne_right y x (Addr.ext hbase.symm hs.symm)
  | cons c s' =>
    have hlen : x.path.length < y.path.length := by
      have := congrArg List.length hs
      simp only [Addr.left, Addr.right, List.length_append, List.length_cons,
        List.length_nil] at this
      omega
    have htake := congrArg (List.take x.path.length) hs
    simp only [Addr.left, Addr.right] at htake
    rw [List.append_assoc, List.take_left, List.take_append_of_le_length (by omega)] at htake
    have htd := List.take_append_drop x.path.length y.path
    rw [← htake] at htd
    have hxy : Desc x y := ⟨hbase, ⟨y.path.drop x.path.length, htd⟩⟩
    have heq := h x hx y hy hxy
    subst heq
    omega

/-- For any prefix-free set `S`, its left and right copies `S^l` and `S^r` are `BoxSafe`
from each other. -/
theorem PrefixFree.boxSafe_left_right [DecidableEq α] {S : Finset (Addr α)} (h : PrefixFree S) :
    BoxSafe (S.image Addr.left) (S.image Addr.left)
      (S.image Addr.right) (S.image Addr.right) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro z hz₁ hz₂
    rcases Finset.mem_image.mp hz₁ with ⟨x, _, rfl⟩
    rcases Finset.mem_image.mp hz₂ with ⟨y, _, hyx⟩
    exact Addr.left_ne_right x y hyx.symm
  · intro z₁ hz₁ z₂ hz₂
    rcases Finset.mem_image.mp hz₁ with ⟨x, hx, rfl⟩
    rcases Finset.mem_image.mp hz₂ with ⟨y, hy, rfl⟩
    exact not_prefix_left_right_of_prefixFree h hx hy
  · intro z₁ hz₁ z₂ hz₂
    rcases Finset.mem_image.mp hz₁ with ⟨x, hx, rfl⟩
    rcases Finset.mem_image.mp hz₂ with ⟨y, hy, rfl⟩
    exact not_prefix_right_left_of_prefixFree h hx hy

/-- For any prefix-free set `S` and `x ∈ S`, the bare address `{x}` (with empty box footprint)
is `BoxSafe` from `S^l ∪ S^r`. -/
theorem PrefixFree.boxSafe_singleton_left_right [DecidableEq α] {S : Finset (Addr α)}
    (h : PrefixFree S) {x : Addr α} (hx : x ∈ S) :
    BoxSafe {x} ∅ (S.image Addr.left ∪ S.image Addr.right)
      (S.image Addr.left ∪ S.image Addr.right) := by
  have not_desc : ∀ y ∈ S, ∀ b : Bool, ¬ Desc (y.renamePath [b]) x := by
    intro y hy b hdesc
    have hyx : Desc y x := (Desc.renamePath [b] y).trans hdesc
    have heq := h y hy x hx hyx
    subst heq
    have hlen := hdesc.length_le
    simp only [Addr.renamePath, List.length_append, List.length_cons, List.length_nil] at hlen
    omega
  refine ⟨?_, fun _ hm ↦ (Finset.notMem_empty _ hm).elim, ?_⟩
  · rw [Finset.disjoint_left]
    intro z hz₁ hz₂
    rw [Finset.mem_singleton] at hz₁
    subst hz₁
    rcases Finset.mem_union.mp hz₂ with hz | hz
    · rcases Finset.mem_image.mp hz with ⟨y, hy, hyx⟩
      exact not_desc y hy false (hyx ▸ Desc.refl z)
    · rcases Finset.mem_image.mp hz with ⟨y, hy, hyx⟩
      exact not_desc y hy true (hyx ▸ Desc.refl z)
  · intro z hz w hw hdesc
    rw [Finset.mem_singleton] at hw
    subst hw
    rcases Finset.mem_union.mp hz with hz | hz
    · rcases Finset.mem_image.mp hz with ⟨y, hy, rfl⟩
      exact not_desc y hy false hdesc
    · rcases Finset.mem_image.mp hz with ⟨y, hy, rfl⟩
      exact not_desc y hy true hdesc

end AddrTheory

/-! ## Appendix Section 4.1: Scripting Language Syntax (`main.tex:868-895`) -/

/-- Expressions of Meredith's linear-logic blockchain scripting language (`main.tex:869-882`).
The `choose` (additive `with`) and `bang` (exponential replication) constructors store the
bound interface addresses `xs`, the principal body expression, the remaining body expressions,
and the body transaction list directly. -/
inductive Expr (α Coin : Type*) where
  /-- Currency unit constant (e.g. `satoshi`, `ampere`, `main.tex:871`). -/
  | currency (c : Coin)
  /-- Blockchain address / linear variable (`main.tex:872`). -/
  | addr (x : Addr α)
  /-- Isolation / tensor product `e₁ * e₂` (`main.tex:873`). -/
  | tensor (e₁ e₂ : Expr α Coin)
  /-- Connection / par `e₁ # e₂` (`main.tex:874`). -/
  | parr (e₁ e₂ : Expr α Coin)
  /-- Menu / additive `choose(x₁, ..., xₙ){ (eL, esL){tsL} ; (eR, esR){tsR} }`
  (`main.tex:876`, `956`, `1092`). -/
  | choose (xs : List (Addr α))
      (eL : Expr α Coin) (esL : List (Expr α Coin)) (tsL : List (Expr α Coin × Expr α Coin))
      (eR : Expr α Coin) (esR : List (Expr α Coin)) (tsR : List (Expr α Coin × Expr α Coin))
  /-- Left selection `inl(e)` (`main.tex:877`). -/
  | inl (e : Expr α Coin)
  /-- Right selection `inr(e)` (`main.tex:877`). -/
  | inr (e : Expr α Coin)
  /-- Storage / dereliction `?e` (`main.tex:878`). -/
  | storage (e : Expr α Coin)
  /-- Disposal / weakening `_` (`main.tex:878`). -/
  | disposal
  /-- Contraction `e₁ @ e₂` (`main.tex:879`). -/
  | contract (e₁ e₂ : Expr α Coin)
  /-- Replication / promotion `!(x₁, ..., xₙ){ (e, es){ts} }` (`main.tex:880`, `964`, `1112`). -/
  | bang (xs : List (Addr α))
      (e : Expr α Coin) (es : List (Expr α Coin)) (ts : List (Expr α Coin × Expr α Coin))

/-- A transaction `txn(lhs, rhs)` connecting two dual expressions (`main.tex:881`). -/
@[ext]
structure Txn (α Coin : Type*) where
  /-- Left endpoint expression. -/
  lhs : Expr α Coin
  /-- Right endpoint expression. -/
  rhs : Expr α Coin

/-- A blockchain program `(e₁, ..., eₘ){ t₁ ; ... ; tₙ }` representing a blockchain state
(`main.tex:870`, `897-901`). -/
@[ext]
structure Program (α Coin : Type*) where
  /-- Exposed resource expressions `(e₁, ..., eₘ)`. -/
  outputs : List (Expr α Coin)
  /-- Active transactions `{ t₁ ; ... ; tₙ }` (as a multiset). -/
  txns : Multiset (Txn α Coin)

section SyntaxOps

variable {α Coin : Type*}

private theorem sizeOf_fst_lt_of_mem_list {β γ : Type*} [SizeOf β] [SizeOf γ]
    {p : β × γ} {l : List (β × γ)} (h : p ∈ l) : sizeOf p.1 < sizeOf l := by
  have h1 := List.sizeOf_lt_of_mem h
  cases p
  simp only [Prod.mk.sizeOf_spec] at h1 ⊢
  omega

private theorem sizeOf_snd_lt_of_mem_list {β γ : Type*} [SizeOf β] [SizeOf γ]
    {p : β × γ} {l : List (β × γ)} (h : p ∈ l) : sizeOf p.2 < sizeOf l := by
  have h1 := List.sizeOf_lt_of_mem h
  cases p
  simp only [Prod.mk.sizeOf_spec] at h1 ⊢
  omega

/-- Convert an expression pair to a `Txn`. -/
def Txn.ofPair (p : Expr α Coin × Expr α Coin) : Txn α Coin := ⟨p.1, p.2⟩

@[simp]
theorem Txn.ofPair_mk (a b : Expr α Coin) : Txn.ofPair (a, b) = Txn.mk a b := by rfl

/-- Convert a `Txn` to an expression pair. -/
def Txn.toPair (t : Txn α Coin) : Expr α Coin × Expr α Coin := (t.lhs, t.rhs)

@[simp]
theorem Txn.ofPair_toPair (t : Txn α Coin) : Txn.ofPair t.toPair = t := by
  cases t; rfl

/-- Unordered endpoint matching for a symmetric transaction `txn(a, b) ≡ txn(b, a)`. -/
def Txn.IsPair (t : Txn α Coin) (a b : Expr α Coin) : Prop :=
  (t.lhs = a ∧ t.rhs = b) ∨ (t.lhs = b ∧ t.rhs = a)

theorem Txn.isPair_iff {t : Txn α Coin} {a b : Expr α Coin} :
    t.IsPair a b ↔ (t.lhs = a ∧ t.rhs = b) ∨ (t.lhs = b ∧ t.rhs = a) := Iff.rfl

theorem Txn.isPair_mk (a b : Expr α Coin) : (Txn.mk a b).IsPair a b :=
  Or.inl ⟨rfl, rfl⟩

theorem Txn.isPair_mk_symm (a b : Expr α Coin) : (Txn.mk b a).IsPair a b :=
  Or.inr ⟨rfl, rfl⟩

theorem Txn.IsPair.symm {t : Txn α Coin} {a b : Expr α Coin} (h : t.IsPair a b) :
    t.IsPair b a :=
  h.elim Or.inr Or.inl

/-- Pairwise transaction multiset `txn(e⃗, e⃗')` (`main.tex:943`). -/
def zipTxns (es₁ es₂ : List (Expr α Coin)) : Multiset (Txn α Coin) :=
  Multiset.ofList (List.zipWith Txn.mk es₁ es₂)

@[simp]
theorem zipTxns_nil_left (es : List (Expr α Coin)) : zipTxns [] es = 0 := by
  simp [zipTxns]

@[simp]
theorem zipTxns_nil_right (es : List (Expr α Coin)) : zipTxns es [] = 0 := by
  simp [zipTxns]

@[simp]
theorem zipTxns_cons (e₁ : Expr α Coin) (es₁ : List (Expr α Coin))
    (e₂ : Expr α Coin) (es₂ : List (Expr α Coin)) :
    zipTxns (e₁ :: es₁) (e₂ :: es₂) = Txn.mk e₁ e₂ ::ₘ zipTxns es₁ es₂ := by
  simp [zipTxns]

theorem zipTxns_append {es₁ es₂ fs₁ fs₂ : List (Expr α Coin)} (h : es₁.length = es₂.length) :
    zipTxns (es₁ ++ fs₁) (es₂ ++ fs₂) = zipTxns es₁ es₂ + zipTxns fs₁ fs₂ := by
  simp only [zipTxns, List.zipWith_append h, Multiset.coe_add]

/-- Multiplicative polarity dual `e⊥` (`main.tex:885-894`): identity on addresses and currency
units, swapping `*` and `#` on multiplicative compounds. -/
def Expr.dual : Expr α Coin → Expr α Coin
  | .tensor e₁ e₂ => .parr e₁.dual e₂.dual
  | .parr e₁ e₂ => .tensor e₁.dual e₂.dual
  | e => e

@[simp]
theorem Expr.dual_addr (x : Addr α) : (Expr.addr x : Expr α Coin).dual = .addr x := by rfl

@[simp]
theorem Expr.dual_tensor (e₁ e₂ : Expr α Coin) :
    (Expr.tensor e₁ e₂).dual = .parr e₁.dual e₂.dual := by rfl

@[simp]
theorem Expr.dual_parr (e₁ e₂ : Expr α Coin) :
    (Expr.parr e₁ e₂).dual = .tensor e₁.dual e₂.dual := by rfl

/-- Syntactic polarity dual is an involution on all expressions (`main.tex:885-894`). -/
@[simp]
theorem Expr.dual_dual (e : Expr α Coin) : e.dual.dual = e := by
  cases e with
  | tensor e₁ e₂ => simp [Expr.dual, e₁.dual_dual, e₂.dual_dual]
  | parr e₁ e₂ => simp [Expr.dual, e₁.dual_dual, e₂.dual_dual]
  | _ => rfl
termination_by sizeOf e

/-- Obligation / lollipop syntactic sugar `e₁ ⊸ e₂ := e₁⊥ # e₂` (`main.tex:875`, `885-886`). -/
def Expr.lollipop (e₁ e₂ : Expr α Coin) : Expr α Coin :=
  .parr e₁.dual e₂

theorem Expr.lollipop_tensor_left (e₁ e₂ e₃ : Expr α Coin) :
    Expr.lollipop (.tensor e₁ e₂) e₃ = .parr (.parr e₁.dual e₂.dual) e₃ := by rfl

/-- Right-associated iterated tensor `e₁ * ⋯ * eₘ` of a non-empty list of expressions. -/
def Expr.tensorList : List (Expr α Coin) → Expr α Coin → Expr α Coin
  | [], e => e
  | e₁ :: es, e => .tensor e₁ (Expr.tensorList es e)

@[simp]
theorem Expr.tensorList_nil (e : Expr α Coin) : Expr.tensorList [] e = e := by rfl

@[simp]
theorem Expr.tensorList_cons (e₁ : Expr α Coin) (es : List (Expr α Coin)) (e : Expr α Coin) :
    Expr.tensorList (e₁ :: es) e = .tensor e₁ (Expr.tensorList es e) := by rfl

/-- Right-associated iterated par `e₁ # ⋯ # eₘ` of a non-empty list of expressions. -/
def Expr.parrList : List (Expr α Coin) → Expr α Coin → Expr α Coin
  | [], e => e
  | e₁ :: es, e => .parr e₁ (Expr.parrList es e)

@[simp]
theorem Expr.parrList_nil (e : Expr α Coin) : Expr.parrList [] e = e := by rfl

@[simp]
theorem Expr.parrList_cons (e₁ : Expr α Coin) (es : List (Expr α Coin)) (e : Expr α Coin) :
    Expr.parrList (e₁ :: es) e = .parr e₁ (Expr.parrList es e) := by rfl

theorem Expr.dual_tensorList (es : List (Expr α Coin)) (e : Expr α Coin) :
    (Expr.tensorList es e).dual = Expr.parrList (es.map Expr.dual) e.dual := by
  induction es with
  | nil => rfl
  | cons a es ih => simp [ih]

/-- Extend address path-renaming uniquely to expressions (`main.tex:944`). -/
def Expr.renamePath (π : List Bool) (e : Expr α Coin) : Expr α Coin :=
  match e with
  | .currency c => .currency c
  | .addr x => .addr (x.renamePath π)
  | .tensor e₁ e₂ => .tensor (e₁.renamePath π) (e₂.renamePath π)
  | .parr e₁ e₂ => .parr (e₁.renamePath π) (e₂.renamePath π)
  | .choose xs eL esL tsL eR esR tsR =>
      .choose (xs.map (Addr.renamePath π))
        (eL.renamePath π)
        (esL.attach.map fun ⟨a, _⟩ ↦ a.renamePath π)
        (tsL.attach.map fun ⟨p, _⟩ ↦ (p.1.renamePath π, p.2.renamePath π))
        (eR.renamePath π)
        (esR.attach.map fun ⟨a, _⟩ ↦ a.renamePath π)
        (tsR.attach.map fun ⟨p, _⟩ ↦ (p.1.renamePath π, p.2.renamePath π))
  | .inl e => .inl (e.renamePath π)
  | .inr e => .inr (e.renamePath π)
  | .storage e => .storage (e.renamePath π)
  | .disposal => .disposal
  | .contract e₁ e₂ => .contract (e₁.renamePath π) (e₂.renamePath π)
  | .bang xs e es ts =>
      .bang (xs.map (Addr.renamePath π))
        (e.renamePath π)
        (es.attach.map fun ⟨a, _⟩ ↦ a.renamePath π)
        (ts.attach.map fun ⟨p, _⟩ ↦ (p.1.renamePath π, p.2.renamePath π))
termination_by sizeOf e
decreasing_by
  all_goals first
    | decreasing_tactic
    | (have := List.sizeOf_lt_of_mem ‹_›; simp_wf; omega)
    | (have := sizeOf_fst_lt_of_mem_list ‹_›; simp_wf; omega)
    | (have := sizeOf_snd_lt_of_mem_list ‹_›; simp_wf; omega)

/-- Left copy-renaming `e^l` on expressions (`main.tex:944`). -/
def Expr.renameLeft (e : Expr α Coin) : Expr α Coin := e.renamePath [false]

theorem Expr.renameLeft_eq (e : Expr α Coin) : e.renameLeft = e.renamePath [false] := by rfl

/-- Right copy-renaming `e^r` on expressions (`main.tex:944`). -/
def Expr.renameRight (e : Expr α Coin) : Expr α Coin := e.renamePath [true]

theorem Expr.renameRight_eq (e : Expr α Coin) : e.renameRight = e.renamePath [true] := by rfl

/-- Path-renaming on transactions. -/
def Txn.renamePath (π : List Bool) (t : Txn α Coin) : Txn α Coin :=
  ⟨t.lhs.renamePath π, t.rhs.renamePath π⟩

/-- Path-renaming on transaction multisets. -/
def renamePathMultiset (π : List Bool) (S : Multiset (Txn α Coin)) : Multiset (Txn α Coin) :=
  S.map (Txn.renamePath π)

@[simp]
theorem Expr.renamePath_currency (π : List Bool) (c : Coin) :
    (Expr.currency c : Expr α Coin).renamePath π = .currency c := by
  simp [Expr.renamePath]

@[simp]
theorem Expr.renamePath_addr (π : List Bool) (x : Addr α) :
    (Expr.addr x : Expr α Coin).renamePath π = .addr (x.renamePath π) := by
  simp [Expr.renamePath]

@[simp]
theorem Expr.renamePath_tensor (π : List Bool) (e₁ e₂ : Expr α Coin) :
    (Expr.tensor e₁ e₂).renamePath π = .tensor (e₁.renamePath π) (e₂.renamePath π) := by
  simp [Expr.renamePath]

@[simp]
theorem Expr.renamePath_parr (π : List Bool) (e₁ e₂ : Expr α Coin) :
    (Expr.parr e₁ e₂).renamePath π = .parr (e₁.renamePath π) (e₂.renamePath π) := by
  simp [Expr.renamePath]

@[simp]
theorem Expr.renamePath_inl (π : List Bool) (e : Expr α Coin) :
    (Expr.inl e).renamePath π = .inl (e.renamePath π) := by
  simp [Expr.renamePath]

@[simp]
theorem Expr.renamePath_inr (π : List Bool) (e : Expr α Coin) :
    (Expr.inr e).renamePath π = .inr (e.renamePath π) := by
  simp [Expr.renamePath]

@[simp]
theorem Expr.renamePath_storage (π : List Bool) (e : Expr α Coin) :
    (Expr.storage e).renamePath π = .storage (e.renamePath π) := by
  simp [Expr.renamePath]

@[simp]
theorem Expr.renamePath_disposal (π : List Bool) :
    (Expr.disposal : Expr α Coin).renamePath π = .disposal := by
  simp [Expr.renamePath]

@[simp]
theorem Expr.renamePath_contract (π : List Bool) (e₁ e₂ : Expr α Coin) :
    (Expr.contract e₁ e₂).renamePath π = .contract (e₁.renamePath π) (e₂.renamePath π) := by
  simp [Expr.renamePath]

theorem Expr.renamePath_choose (π : List Bool) (xs : List (Addr α))
    (eL : Expr α Coin) (esL : List (Expr α Coin)) (tsL : List (Expr α Coin × Expr α Coin))
    (eR : Expr α Coin) (esR : List (Expr α Coin)) (tsR : List (Expr α Coin × Expr α Coin)) :
    (Expr.choose xs eL esL tsL eR esR tsR).renamePath π =
      .choose (xs.map (Addr.renamePath π))
        (eL.renamePath π) (esL.map (Expr.renamePath π))
        (tsL.map fun p ↦ (p.1.renamePath π, p.2.renamePath π))
        (eR.renamePath π) (esR.map (Expr.renamePath π))
        (tsR.map fun p ↦ (p.1.renamePath π, p.2.renamePath π)) := by
  rw [Expr.renamePath]
  simp only [List.map_attach_eq_pmap]
  congr 1 <;> rw [List.pmap_eq_map]

theorem Expr.renamePath_bang (π : List Bool) (xs : List (Addr α))
    (e : Expr α Coin) (es : List (Expr α Coin)) (ts : List (Expr α Coin × Expr α Coin)) :
    (Expr.bang xs e es ts).renamePath π =
      .bang (xs.map (Addr.renamePath π))
        (e.renamePath π) (es.map (Expr.renamePath π))
        (ts.map fun p ↦ (p.1.renamePath π, p.2.renamePath π)) := by
  rw [Expr.renamePath]
  simp only [List.map_attach_eq_pmap]
  congr 1 <;> rw [List.pmap_eq_map]

private theorem list_map_eq_self_of_forall {β : Type*} {f : β → β} {l : List β}
    (h : ∀ x ∈ l, f x = x) : l.map f = l :=
  (List.map_congr_left h).trans (List.map_id l)

theorem Expr.renamePath_nil (e : Expr α Coin) : e.renamePath [] = e := by
  cases e with
  | currency c => simp
  | addr x => simp
  | tensor e₁ e₂ => simp [e₁.renamePath_nil, e₂.renamePath_nil]
  | parr e₁ e₂ => simp [e₁.renamePath_nil, e₂.renamePath_nil]
  | choose xs eL esL tsL eR esR tsR =>
    rw [Expr.renamePath_choose, eL.renamePath_nil, eR.renamePath_nil]
    congr 1
    · exact list_map_eq_self_of_forall (fun x _ ↦ Addr.renamePath_nil x)
    · exact list_map_eq_self_of_forall (fun a ha ↦ a.renamePath_nil)
    · exact list_map_eq_self_of_forall
        (fun p hp ↦ Prod.ext p.1.renamePath_nil p.2.renamePath_nil)
    · exact list_map_eq_self_of_forall (fun a ha ↦ a.renamePath_nil)
    · exact list_map_eq_self_of_forall
        (fun p hp ↦ Prod.ext p.1.renamePath_nil p.2.renamePath_nil)
  | inl e => simp [e.renamePath_nil]
  | inr e => simp [e.renamePath_nil]
  | storage e => simp [e.renamePath_nil]
  | disposal => simp
  | contract e₁ e₂ => simp [e₁.renamePath_nil, e₂.renamePath_nil]
  | bang xs e es ts =>
    rw [Expr.renamePath_bang, e.renamePath_nil]
    congr 1
    · exact list_map_eq_self_of_forall (fun x _ ↦ Addr.renamePath_nil x)
    · exact list_map_eq_self_of_forall (fun a ha ↦ a.renamePath_nil)
    · exact list_map_eq_self_of_forall
        (fun p hp ↦ Prod.ext p.1.renamePath_nil p.2.renamePath_nil)
termination_by sizeOf e
decreasing_by
  all_goals first
    | decreasing_tactic
    | (have := List.sizeOf_lt_of_mem ‹_›; simp_wf; omega)
    | (have := sizeOf_fst_lt_of_mem_list ‹_›; simp_wf; omega)
    | (have := sizeOf_snd_lt_of_mem_list ‹_›; simp_wf; omega)

theorem Expr.renamePath_append (π₁ π₂ : List Bool) (e : Expr α Coin) :
    (e.renamePath π₁).renamePath π₂ = e.renamePath (π₁ ++ π₂) := by
  cases e with
  | currency c => simp
  | addr x => simp
  | tensor e₁ e₂ => simp [e₁.renamePath_append π₁ π₂, e₂.renamePath_append π₁ π₂]
  | parr e₁ e₂ => simp [e₁.renamePath_append π₁ π₂, e₂.renamePath_append π₁ π₂]
  | choose xs eL esL tsL eR esR tsR =>
    rw [Expr.renamePath_choose, Expr.renamePath_choose, Expr.renamePath_choose,
      eL.renamePath_append π₁ π₂, eR.renamePath_append π₁ π₂]
    simp only [List.map_map]
    congr 1
    · apply List.map_congr_left; intro x _; simp
    · apply List.map_congr_left; intro a ha; exact a.renamePath_append π₁ π₂
    · apply List.map_congr_left; intro p hp
      exact Prod.ext (p.1.renamePath_append π₁ π₂) (p.2.renamePath_append π₁ π₂)
    · apply List.map_congr_left; intro a ha; exact a.renamePath_append π₁ π₂
    · apply List.map_congr_left; intro p hp
      exact Prod.ext (p.1.renamePath_append π₁ π₂) (p.2.renamePath_append π₁ π₂)
  | inl e => simp [e.renamePath_append π₁ π₂]
  | inr e => simp [e.renamePath_append π₁ π₂]
  | storage e => simp [e.renamePath_append π₁ π₂]
  | disposal => simp
  | contract e₁ e₂ => simp [e₁.renamePath_append π₁ π₂, e₂.renamePath_append π₁ π₂]
  | bang xs e es ts =>
    rw [Expr.renamePath_bang, Expr.renamePath_bang, Expr.renamePath_bang,
      e.renamePath_append π₁ π₂]
    simp only [List.map_map]
    congr 1
    · apply List.map_congr_left; intro x _; simp
    · apply List.map_congr_left; intro a ha; exact a.renamePath_append π₁ π₂
    · apply List.map_congr_left; intro p hp
      exact Prod.ext (p.1.renamePath_append π₁ π₂) (p.2.renamePath_append π₁ π₂)
termination_by sizeOf e
decreasing_by
  all_goals first
    | decreasing_tactic
    | (have := List.sizeOf_lt_of_mem ‹_›; simp_wf; omega)
    | (have := sizeOf_fst_lt_of_mem_list ‹_›; simp_wf; omega)
    | (have := sizeOf_snd_lt_of_mem_list ‹_›; simp_wf; omega)

theorem renamePathMultiset_nil (S : Multiset (Txn α Coin)) :
    renamePathMultiset [] S = S := by
  unfold renamePathMultiset
  have h : Txn.renamePath (α := α) (Coin := Coin) [] = id := by
    funext ⟨a, b⟩
    simp [Txn.renamePath, Expr.renamePath_nil]
  rw [h, Multiset.map_id]

@[simp]
theorem Txn.renamePath_mk (π : List Bool) (a b : Expr α Coin) :
    (Txn.mk a b).renamePath π = Txn.mk (a.renamePath π) (b.renamePath π) := by rfl

@[simp]
theorem renamePathMultiset_zero (π : List Bool) :
    renamePathMultiset (α := α) (Coin := Coin) π 0 = 0 := by
  simp [renamePathMultiset]

@[simp]
theorem renamePathMultiset_cons (π : List Bool) (t : Txn α Coin) (S : Multiset (Txn α Coin)) :
    renamePathMultiset π (t ::ₘ S) = t.renamePath π ::ₘ renamePathMultiset π S := by
  simp [renamePathMultiset]

@[simp]
theorem renamePathMultiset_add (π : List Bool) (S₁ S₂ : Multiset (Txn α Coin)) :
    renamePathMultiset π (S₁ + S₂) = renamePathMultiset π S₁ + renamePathMultiset π S₂ := by
  simp [renamePathMultiset]

theorem renamePathMultiset_append (π₁ π₂ : List Bool) (S : Multiset (Txn α Coin)) :
    renamePathMultiset π₂ (renamePathMultiset π₁ S) = renamePathMultiset (π₁ ++ π₂) S := by
  unfold renamePathMultiset
  rw [Multiset.map_map]
  congr 1
  funext ⟨a, b⟩
  simp [Txn.renamePath, Expr.renamePath_append]

/-! ### Address Footprints (`allAddrs` and `boxAddrs`) -/

section Addrs

variable [DecidableEq α]

private theorem foldr_attach_eq {β γ : Type*} (l : List β) (f : β → γ → γ) (init : γ) :
    l.attach.foldr (fun x acc ↦ f x.1 acc) init = l.foldr f init := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.attach_cons, List.foldr_cons, List.foldr_map]
    exact congrArg (f a) ih

/-- All addresses occurring anywhere inside an expression `e`. -/
def Expr.allAddrs (e : Expr α Coin) : Finset (Addr α) :=
  match e with
  | .currency _ => ∅
  | .addr x => {x}
  | .tensor e₁ e₂ => e₁.allAddrs ∪ e₂.allAddrs
  | .parr e₁ e₂ => e₁.allAddrs ∪ e₂.allAddrs
  | .choose xs eL esL tsL eR esR tsR =>
      xs.toFinset ∪ eL.allAddrs ∪
        esL.attach.foldr (fun ⟨a, _⟩ s ↦ a.allAddrs ∪ s) ∅ ∪
        tsL.attach.foldr (fun ⟨p, _⟩ s ↦ p.1.allAddrs ∪ p.2.allAddrs ∪ s) ∅ ∪
        eR.allAddrs ∪
        esR.attach.foldr (fun ⟨a, _⟩ s ↦ a.allAddrs ∪ s) ∅ ∪
        tsR.attach.foldr (fun ⟨p, _⟩ s ↦ p.1.allAddrs ∪ p.2.allAddrs ∪ s) ∅
  | .inl e => e.allAddrs
  | .inr e => e.allAddrs
  | .storage e => e.allAddrs
  | .disposal => ∅
  | .contract e₁ e₂ => e₁.allAddrs ∪ e₂.allAddrs
  | .bang xs e es ts =>
      xs.toFinset ∪ e.allAddrs ∪
        es.attach.foldr (fun ⟨a, _⟩ s ↦ a.allAddrs ∪ s) ∅ ∪
        ts.attach.foldr (fun ⟨p, _⟩ s ↦ p.1.allAddrs ∪ p.2.allAddrs ∪ s) ∅
termination_by sizeOf e
decreasing_by
  all_goals first
    | decreasing_tactic
    | (have := List.sizeOf_lt_of_mem ‹_›; simp_wf; omega)
    | (have := sizeOf_fst_lt_of_mem_list ‹_›; simp_wf; omega)
    | (have := sizeOf_snd_lt_of_mem_list ‹_›; simp_wf; omega)

/-- All addresses occurring inside any `!`-replication box within `e` (the copyable addresses). -/
def Expr.boxAddrs (e : Expr α Coin) : Finset (Addr α) :=
  match e with
  | .currency _ => ∅
  | .addr _ => ∅
  | .tensor e₁ e₂ => e₁.boxAddrs ∪ e₂.boxAddrs
  | .parr e₁ e₂ => e₁.boxAddrs ∪ e₂.boxAddrs
  | .choose _ eL esL tsL eR esR tsR =>
      eL.boxAddrs ∪
        esL.attach.foldr (fun ⟨a, _⟩ s ↦ a.boxAddrs ∪ s) ∅ ∪
        tsL.attach.foldr (fun ⟨p, _⟩ s ↦ p.1.boxAddrs ∪ p.2.boxAddrs ∪ s) ∅ ∪
        eR.boxAddrs ∪
        esR.attach.foldr (fun ⟨a, _⟩ s ↦ a.boxAddrs ∪ s) ∅ ∪
        tsR.attach.foldr (fun ⟨p, _⟩ s ↦ p.1.boxAddrs ∪ p.2.boxAddrs ∪ s) ∅
  | .inl e => e.boxAddrs
  | .inr e => e.boxAddrs
  | .storage e => e.boxAddrs
  | .disposal => ∅
  | .contract e₁ e₂ => e₁.boxAddrs ∪ e₂.boxAddrs
  | .bang xs e es ts =>
      xs.toFinset ∪ e.allAddrs ∪
        es.attach.foldr (fun ⟨a, _⟩ s ↦ a.allAddrs ∪ s) ∅ ∪
        ts.attach.foldr (fun ⟨p, _⟩ s ↦ p.1.allAddrs ∪ p.2.allAddrs ∪ s) ∅
termination_by sizeOf e
decreasing_by
  all_goals first
    | decreasing_tactic
    | (have := List.sizeOf_lt_of_mem ‹_›; simp_wf; omega)
    | (have := sizeOf_fst_lt_of_mem_list ‹_›; simp_wf; omega)
    | (have := sizeOf_snd_lt_of_mem_list ‹_›; simp_wf; omega)

@[simp]
theorem Expr.allAddrs_currency (c : Coin) : (Expr.currency c : Expr α Coin).allAddrs = ∅ := by
  simp [Expr.allAddrs]

@[simp]
theorem Expr.boxAddrs_currency (c : Coin) : (Expr.currency c : Expr α Coin).boxAddrs = ∅ := by
  simp [Expr.boxAddrs]

@[simp]
theorem Expr.allAddrs_addr (x : Addr α) : (Expr.addr x : Expr α Coin).allAddrs = {x} := by
  simp [Expr.allAddrs]

@[simp]
theorem Expr.boxAddrs_addr (x : Addr α) : (Expr.addr x : Expr α Coin).boxAddrs = ∅ := by
  simp [Expr.boxAddrs]

@[simp]
theorem Expr.allAddrs_tensor (e₁ e₂ : Expr α Coin) :
    (Expr.tensor e₁ e₂).allAddrs = e₁.allAddrs ∪ e₂.allAddrs := by
  simp [Expr.allAddrs]

@[simp]
theorem Expr.boxAddrs_tensor (e₁ e₂ : Expr α Coin) :
    (Expr.tensor e₁ e₂).boxAddrs = e₁.boxAddrs ∪ e₂.boxAddrs := by
  simp [Expr.boxAddrs]

@[simp]
theorem Expr.allAddrs_parr (e₁ e₂ : Expr α Coin) :
    (Expr.parr e₁ e₂).allAddrs = e₁.allAddrs ∪ e₂.allAddrs := by
  simp [Expr.allAddrs]

@[simp]
theorem Expr.boxAddrs_parr (e₁ e₂ : Expr α Coin) :
    (Expr.parr e₁ e₂).boxAddrs = e₁.boxAddrs ∪ e₂.boxAddrs := by
  simp [Expr.boxAddrs]

@[simp]
theorem Expr.allAddrs_inl (e : Expr α Coin) : (Expr.inl e).allAddrs = e.allAddrs := by
  simp [Expr.allAddrs]

@[simp]
theorem Expr.boxAddrs_inl (e : Expr α Coin) : (Expr.inl e).boxAddrs = e.boxAddrs := by
  simp [Expr.boxAddrs]

@[simp]
theorem Expr.allAddrs_inr (e : Expr α Coin) : (Expr.inr e).allAddrs = e.allAddrs := by
  simp [Expr.allAddrs]

@[simp]
theorem Expr.boxAddrs_inr (e : Expr α Coin) : (Expr.inr e).boxAddrs = e.boxAddrs := by
  simp [Expr.boxAddrs]

@[simp]
theorem Expr.allAddrs_storage (e : Expr α Coin) : (Expr.storage e).allAddrs = e.allAddrs := by
  simp [Expr.allAddrs]

@[simp]
theorem Expr.boxAddrs_storage (e : Expr α Coin) : (Expr.storage e).boxAddrs = e.boxAddrs := by
  simp [Expr.boxAddrs]

@[simp]
theorem Expr.allAddrs_disposal : (Expr.disposal : Expr α Coin).allAddrs = ∅ := by
  simp [Expr.allAddrs]

@[simp]
theorem Expr.boxAddrs_disposal : (Expr.disposal : Expr α Coin).boxAddrs = ∅ := by
  simp [Expr.boxAddrs]

@[simp]
theorem Expr.allAddrs_contract (e₁ e₂ : Expr α Coin) :
    (Expr.contract e₁ e₂).allAddrs = e₁.allAddrs ∪ e₂.allAddrs := by
  simp [Expr.allAddrs]

@[simp]
theorem Expr.boxAddrs_contract (e₁ e₂ : Expr α Coin) :
    (Expr.contract e₁ e₂).boxAddrs = e₁.boxAddrs ∪ e₂.boxAddrs := by
  simp [Expr.boxAddrs]

/-- All addresses occurring in a list of expressions. -/
def listExprAllAddrs (es : List (Expr α Coin)) : Finset (Addr α) :=
  es.foldr (fun e s ↦ e.allAddrs ∪ s) ∅

@[simp]
theorem listExprAllAddrs_nil : listExprAllAddrs ([] : List (Expr α Coin)) = ∅ := by rfl

@[simp]
theorem listExprAllAddrs_cons (e : Expr α Coin) (es : List (Expr α Coin)) :
    listExprAllAddrs (e :: es) = e.allAddrs ∪ listExprAllAddrs es := by rfl

/-- All `!`-box addresses occurring in a list of expressions. -/
def listExprBoxAddrs (es : List (Expr α Coin)) : Finset (Addr α) :=
  es.foldr (fun e s ↦ e.boxAddrs ∪ s) ∅

@[simp]
theorem listExprBoxAddrs_nil : listExprBoxAddrs ([] : List (Expr α Coin)) = ∅ := by rfl

@[simp]
theorem listExprBoxAddrs_cons (e : Expr α Coin) (es : List (Expr α Coin)) :
    listExprBoxAddrs (e :: es) = e.boxAddrs ∪ listExprBoxAddrs es := by rfl

theorem Expr.allAddrs_choose (xs : List (Addr α))
    (eL : Expr α Coin) (esL : List (Expr α Coin)) (tsL : List (Expr α Coin × Expr α Coin))
    (eR : Expr α Coin) (esR : List (Expr α Coin)) (tsR : List (Expr α Coin × Expr α Coin)) :
    (Expr.choose xs eL esL tsL eR esR tsR).allAddrs =
      xs.toFinset ∪ eL.allAddrs ∪
        listExprAllAddrs esL ∪
        tsL.foldr (fun p s ↦ p.1.allAddrs ∪ p.2.allAddrs ∪ s) ∅ ∪
        eR.allAddrs ∪
        listExprAllAddrs esR ∪
        tsR.foldr (fun p s ↦ p.1.allAddrs ∪ p.2.allAddrs ∪ s) ∅ := by
  rw [Expr.allAddrs, listExprAllAddrs, listExprAllAddrs]
  rw [foldr_attach_eq esL (fun a s ↦ a.allAddrs ∪ s) ∅,
    foldr_attach_eq tsL (fun p s ↦ p.1.allAddrs ∪ p.2.allAddrs ∪ s) ∅,
    foldr_attach_eq esR (fun a s ↦ a.allAddrs ∪ s) ∅,
    foldr_attach_eq tsR (fun p s ↦ p.1.allAddrs ∪ p.2.allAddrs ∪ s) ∅]

theorem Expr.boxAddrs_choose (xs : List (Addr α))
    (eL : Expr α Coin) (esL : List (Expr α Coin)) (tsL : List (Expr α Coin × Expr α Coin))
    (eR : Expr α Coin) (esR : List (Expr α Coin)) (tsR : List (Expr α Coin × Expr α Coin)) :
    (Expr.choose xs eL esL tsL eR esR tsR).boxAddrs =
      eL.boxAddrs ∪
        listExprBoxAddrs esL ∪
        tsL.foldr (fun p s ↦ p.1.boxAddrs ∪ p.2.boxAddrs ∪ s) ∅ ∪
        eR.boxAddrs ∪
        listExprBoxAddrs esR ∪
        tsR.foldr (fun p s ↦ p.1.boxAddrs ∪ p.2.boxAddrs ∪ s) ∅ := by
  rw [Expr.boxAddrs, listExprBoxAddrs, listExprBoxAddrs]
  rw [foldr_attach_eq esL (fun a s ↦ a.boxAddrs ∪ s) ∅,
    foldr_attach_eq tsL (fun p s ↦ p.1.boxAddrs ∪ p.2.boxAddrs ∪ s) ∅,
    foldr_attach_eq esR (fun a s ↦ a.boxAddrs ∪ s) ∅,
    foldr_attach_eq tsR (fun p s ↦ p.1.boxAddrs ∪ p.2.boxAddrs ∪ s) ∅]

theorem Expr.allAddrs_bang (xs : List (Addr α)) (e : Expr α Coin)
    (es : List (Expr α Coin)) (ts : List (Expr α Coin × Expr α Coin)) :
    (Expr.bang xs e es ts).allAddrs =
      xs.toFinset ∪ e.allAddrs ∪
        listExprAllAddrs es ∪
        ts.foldr (fun p s ↦ p.1.allAddrs ∪ p.2.allAddrs ∪ s) ∅ := by
  rw [Expr.allAddrs, listExprAllAddrs]
  rw [foldr_attach_eq es (fun a s ↦ a.allAddrs ∪ s) ∅,
    foldr_attach_eq ts (fun p s ↦ p.1.allAddrs ∪ p.2.allAddrs ∪ s) ∅]

@[simp]
theorem Expr.boxAddrs_bang (xs : List (Addr α)) (e : Expr α Coin)
    (es : List (Expr α Coin)) (ts : List (Expr α Coin × Expr α Coin)) :
    (Expr.bang xs e es ts).boxAddrs = (Expr.bang xs e es ts).allAddrs := by
  rw [Expr.boxAddrs, Expr.allAddrs]

/-- Helper for monotone union folds over lists. -/
theorem foldr_union_subset {β : Type*} {f g : β → Finset (Addr α)}
    (l : List β) (h : ∀ a ∈ l, f a ⊆ g a) :
    l.foldr (fun a s ↦ f a ∪ s) ∅ ⊆ l.foldr (fun a s ↦ g a ∪ s) ∅ := by
  induction l with
  | nil => exact Finset.Subset.refl _
  | cons a l ih =>
    simp only [List.foldr_cons]
    exact Finset.union_subset_union (h a List.mem_cons_self)
      (ih fun b hb ↦ h b (List.mem_cons_of_mem a hb))

/-- Every box address of an expression is included in its full address footprint. -/
theorem Expr.boxAddrs_subset_allAddrs (e : Expr α Coin) : e.boxAddrs ⊆ e.allAddrs := by
  cases e with
  | currency _ => simp
  | addr _ => simp
  | tensor e₁ e₂ =>
    simp only [Expr.boxAddrs_tensor, Expr.allAddrs_tensor]
    exact Finset.union_subset_union e₁.boxAddrs_subset_allAddrs e₂.boxAddrs_subset_allAddrs
  | parr e₁ e₂ =>
    simp only [Expr.boxAddrs_parr, Expr.allAddrs_parr]
    exact Finset.union_subset_union e₁.boxAddrs_subset_allAddrs e₂.boxAddrs_subset_allAddrs
  | choose xs eL esL tsL eR esR tsR =>
    rw [Expr.boxAddrs_choose, Expr.allAddrs_choose]
    have hL := eL.boxAddrs_subset_allAddrs
    have hR := eR.boxAddrs_subset_allAddrs
    have hesL : listExprBoxAddrs esL ⊆ listExprAllAddrs esL :=
      foldr_union_subset esL (fun a _ ↦ a.boxAddrs_subset_allAddrs)
    have htsL : tsL.foldr (fun (p : Expr α Coin × Expr α Coin) s ↦
        p.1.boxAddrs ∪ p.2.boxAddrs ∪ s) ∅ ⊆
        tsL.foldr (fun (p : Expr α Coin × Expr α Coin) s ↦
          p.1.allAddrs ∪ p.2.allAddrs ∪ s) ∅ :=
      foldr_union_subset tsL (fun p _ ↦
        Finset.union_subset_union p.1.boxAddrs_subset_allAddrs p.2.boxAddrs_subset_allAddrs)
    have hesR : listExprBoxAddrs esR ⊆ listExprAllAddrs esR :=
      foldr_union_subset esR (fun a _ ↦ a.boxAddrs_subset_allAddrs)
    have htsR : tsR.foldr (fun (p : Expr α Coin × Expr α Coin) s ↦
        p.1.boxAddrs ∪ p.2.boxAddrs ∪ s) ∅ ⊆
        tsR.foldr (fun (p : Expr α Coin × Expr α Coin) s ↦
          p.1.allAddrs ∪ p.2.allAddrs ∪ s) ∅ :=
      foldr_union_subset tsR (fun p _ ↦
        Finset.union_subset_union p.1.boxAddrs_subset_allAddrs p.2.boxAddrs_subset_allAddrs)
    intro x hx
    simp only [Finset.mem_union] at hx ⊢
    rcases hx with (((((h | h) | h) | h) | h) | h)
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hL h))))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hesL h)))))
    · exact Or.inl (Or.inl (Or.inl (Or.inr (htsL h))))
    · exact Or.inl (Or.inl (Or.inr (hR h)))
    · exact Or.inl (Or.inr (hesR h))
    · exact Or.inr (htsR h)
  | inl e => simpa using e.boxAddrs_subset_allAddrs
  | inr e => simpa using e.boxAddrs_subset_allAddrs
  | storage e => simpa using e.boxAddrs_subset_allAddrs
  | disposal => simp
  | contract e₁ e₂ =>
    simp only [Expr.boxAddrs_contract, Expr.allAddrs_contract]
    exact Finset.union_subset_union e₁.boxAddrs_subset_allAddrs e₂.boxAddrs_subset_allAddrs
  | bang xs e es ts => simp
termination_by sizeOf e
decreasing_by
  all_goals first
    | decreasing_tactic
    | (have := List.sizeOf_lt_of_mem ‹_›; simp_wf; omega)
    | (have := sizeOf_fst_lt_of_mem_list ‹_›; simp_wf; omega)
    | (have := sizeOf_snd_lt_of_mem_list ‹_›; simp_wf; omega)

private theorem foldr_union_image {β γ : Type*} (f : β → Finset (Addr α))
    (g : γ → Finset (Addr α)) (m : β → γ) (π : List Bool) (l : List β)
    (h : ∀ a ∈ l, g (m a) = (f a).image (Addr.renamePath π)) :
    (l.map m).foldr (fun a s ↦ g a ∪ s) ∅ =
      (l.foldr (fun a s ↦ f a ∪ s) ∅).image (Addr.renamePath π) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons, Finset.image_union,
      h a List.mem_cons_self, ih (fun b hb ↦ h b (List.mem_cons_of_mem a hb))]

private theorem list_toFinset_map {β γ : Type*} [DecidableEq β] [DecidableEq γ]
    (f : β → γ) (l : List β) : (l.map f).toFinset = l.toFinset.image f := by
  ext y
  simp

theorem Expr.allAddrs_renamePath (π : List Bool) (e : Expr α Coin) :
    (e.renamePath π).allAddrs = e.allAddrs.image (Addr.renamePath π) := by
  cases e with
  | currency _ => simp
  | addr x => simp
  | tensor e₁ e₂ =>
    simp [Finset.image_union, e₁.allAddrs_renamePath π, e₂.allAddrs_renamePath π]
  | parr e₁ e₂ =>
    simp [Finset.image_union, e₁.allAddrs_renamePath π, e₂.allAddrs_renamePath π]
  | choose xs eL esL tsL eR esR tsR =>
    rw [Expr.renamePath_choose, Expr.allAddrs_choose, Expr.allAddrs_choose]
    simp only [Finset.image_union, list_toFinset_map, listExprAllAddrs,
      eL.allAddrs_renamePath π, eR.allAddrs_renamePath π]
    rw [foldr_union_image (fun a ↦ a.allAddrs) (fun a ↦ a.allAddrs)
      (Expr.renamePath π) π esL (fun a _ ↦ a.allAddrs_renamePath π)]
    rw [foldr_union_image (fun p ↦ p.1.allAddrs ∪ p.2.allAddrs)
      (fun p ↦ p.1.allAddrs ∪ p.2.allAddrs)
      (fun p ↦ (p.1.renamePath π, p.2.renamePath π)) π tsL
      (fun p _ ↦ by
        simp [Finset.image_union, p.1.allAddrs_renamePath π, p.2.allAddrs_renamePath π])]
    rw [foldr_union_image (fun a ↦ a.allAddrs) (fun a ↦ a.allAddrs)
      (Expr.renamePath π) π esR (fun a _ ↦ a.allAddrs_renamePath π)]
    rw [foldr_union_image (fun p ↦ p.1.allAddrs ∪ p.2.allAddrs)
      (fun p ↦ p.1.allAddrs ∪ p.2.allAddrs)
      (fun p ↦ (p.1.renamePath π, p.2.renamePath π)) π tsR
      (fun p _ ↦ by
        simp [Finset.image_union, p.1.allAddrs_renamePath π, p.2.allAddrs_renamePath π])]
  | inl e => simpa using e.allAddrs_renamePath π
  | inr e => simpa using e.allAddrs_renamePath π
  | storage e => simpa using e.allAddrs_renamePath π
  | disposal => simp
  | contract e₁ e₂ =>
    simp [Finset.image_union, e₁.allAddrs_renamePath π, e₂.allAddrs_renamePath π]
  | bang xs e es ts =>
    rw [Expr.renamePath_bang, Expr.allAddrs_bang, Expr.allAddrs_bang]
    simp only [Finset.image_union, list_toFinset_map, listExprAllAddrs, e.allAddrs_renamePath π]
    rw [foldr_union_image (fun a ↦ a.allAddrs) (fun a ↦ a.allAddrs)
      (Expr.renamePath π) π es (fun a _ ↦ a.allAddrs_renamePath π)]
    rw [foldr_union_image (fun p ↦ p.1.allAddrs ∪ p.2.allAddrs)
      (fun p ↦ p.1.allAddrs ∪ p.2.allAddrs)
      (fun p ↦ (p.1.renamePath π, p.2.renamePath π)) π ts
      (fun p _ ↦ by
        simp [Finset.image_union, p.1.allAddrs_renamePath π, p.2.allAddrs_renamePath π])]
termination_by sizeOf e
decreasing_by
  all_goals first
    | decreasing_tactic
    | (have := List.sizeOf_lt_of_mem ‹_›; simp_wf; omega)
    | (have := sizeOf_fst_lt_of_mem_list ‹_›; simp_wf; omega)
    | (have := sizeOf_snd_lt_of_mem_list ‹_›; simp_wf; omega)

theorem Expr.boxAddrs_renamePath (π : List Bool) (e : Expr α Coin) :
    (e.renamePath π).boxAddrs = e.boxAddrs.image (Addr.renamePath π) := by
  cases e with
  | currency _ => simp
  | addr _ => simp
  | tensor e₁ e₂ =>
    simp [Finset.image_union, e₁.boxAddrs_renamePath π, e₂.boxAddrs_renamePath π]
  | parr e₁ e₂ =>
    simp [Finset.image_union, e₁.boxAddrs_renamePath π, e₂.boxAddrs_renamePath π]
  | choose xs eL esL tsL eR esR tsR =>
    rw [Expr.renamePath_choose, Expr.boxAddrs_choose, Expr.boxAddrs_choose]
    simp only [Finset.image_union, listExprBoxAddrs,
      eL.boxAddrs_renamePath π, eR.boxAddrs_renamePath π]
    rw [foldr_union_image (fun a ↦ a.boxAddrs) (fun a ↦ a.boxAddrs)
      (Expr.renamePath π) π esL (fun a _ ↦ a.boxAddrs_renamePath π)]
    rw [foldr_union_image (fun p ↦ p.1.boxAddrs ∪ p.2.boxAddrs)
      (fun p ↦ p.1.boxAddrs ∪ p.2.boxAddrs)
      (fun p ↦ (p.1.renamePath π, p.2.renamePath π)) π tsL
      (fun p _ ↦ by
        simp [Finset.image_union, p.1.boxAddrs_renamePath π, p.2.boxAddrs_renamePath π])]
    rw [foldr_union_image (fun a ↦ a.boxAddrs) (fun a ↦ a.boxAddrs)
      (Expr.renamePath π) π esR (fun a _ ↦ a.boxAddrs_renamePath π)]
    rw [foldr_union_image (fun p ↦ p.1.boxAddrs ∪ p.2.boxAddrs)
      (fun p ↦ p.1.boxAddrs ∪ p.2.boxAddrs)
      (fun p ↦ (p.1.renamePath π, p.2.renamePath π)) π tsR
      (fun p _ ↦ by
        simp [Finset.image_union, p.1.boxAddrs_renamePath π, p.2.boxAddrs_renamePath π])]
  | inl e => simpa using e.boxAddrs_renamePath π
  | inr e => simpa using e.boxAddrs_renamePath π
  | storage e => simpa using e.boxAddrs_renamePath π
  | disposal => simp
  | contract e₁ e₂ =>
    simp [Finset.image_union, e₁.boxAddrs_renamePath π, e₂.boxAddrs_renamePath π]
  | bang xs e es ts =>
    rw [Expr.renamePath_bang, Expr.boxAddrs_bang, Expr.boxAddrs_bang]
    rw [← Expr.renamePath_bang]
    exact (Expr.bang xs e es ts).allAddrs_renamePath π
termination_by sizeOf e
decreasing_by
  all_goals first
    | decreasing_tactic
    | (have := List.sizeOf_lt_of_mem ‹_›; simp_wf; omega)
    | (have := sizeOf_fst_lt_of_mem_list ‹_›; simp_wf; omega)
    | (have := sizeOf_snd_lt_of_mem_list ‹_›; simp_wf; omega)

/-- All addresses occurring in a single transaction. -/
def Txn.allAddrs (t : Txn α Coin) : Finset (Addr α) :=
  t.lhs.allAddrs ∪ t.rhs.allAddrs

@[simp]
theorem Txn.allAddrs_mk (a b : Expr α Coin) :
    (Txn.mk a b).allAddrs = a.allAddrs ∪ b.allAddrs := by rfl

/-- All `!`-box addresses occurring in a single transaction. -/
def Txn.boxAddrs (t : Txn α Coin) : Finset (Addr α) :=
  t.lhs.boxAddrs ∪ t.rhs.boxAddrs

@[simp]
theorem Txn.boxAddrs_mk (a b : Expr α Coin) :
    (Txn.mk a b).boxAddrs = a.boxAddrs ∪ b.boxAddrs := by rfl

theorem Txn.boxAddrs_subset_allAddrs (t : Txn α Coin) : t.boxAddrs ⊆ t.allAddrs :=
  Finset.union_subset_union t.lhs.boxAddrs_subset_allAddrs t.rhs.boxAddrs_subset_allAddrs

theorem Txn.IsPair.allAddrs_eq {t : Txn α Coin} {a b : Expr α Coin} (h : t.IsPair a b) :
    t.allAddrs = a.allAddrs ∪ b.allAddrs := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact Finset.union_comm _ _

theorem Txn.IsPair.boxAddrs_eq {t : Txn α Coin} {a b : Expr α Coin} (h : t.IsPair a b) :
    t.boxAddrs = a.boxAddrs ∪ b.boxAddrs := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact Finset.union_comm _ _

/-- All addresses occurring in a multiset of transactions. -/
def multisetAllAddrs (S : Multiset (Txn α Coin)) : Finset (Addr α) :=
  (S.map Txn.allAddrs).fold (· ∪ ·) ∅

/-- All `!`-box addresses occurring in a multiset of transactions. -/
def multisetBoxAddrs (S : Multiset (Txn α Coin)) : Finset (Addr α) :=
  (S.map Txn.boxAddrs).fold (· ∪ ·) ∅

@[simp]
theorem multisetAllAddrs_zero : multisetAllAddrs (0 : Multiset (Txn α Coin)) = ∅ := by
  simp [multisetAllAddrs]

@[simp]
theorem multisetBoxAddrs_zero : multisetBoxAddrs (0 : Multiset (Txn α Coin)) = ∅ := by
  simp [multisetBoxAddrs]

@[simp]
theorem multisetAllAddrs_cons (t : Txn α Coin) (S : Multiset (Txn α Coin)) :
    multisetAllAddrs (t ::ₘ S) = t.allAddrs ∪ multisetAllAddrs S := by
  simp [multisetAllAddrs]

@[simp]
theorem multisetBoxAddrs_cons (t : Txn α Coin) (S : Multiset (Txn α Coin)) :
    multisetBoxAddrs (t ::ₘ S) = t.boxAddrs ∪ multisetBoxAddrs S := by
  simp [multisetBoxAddrs]

@[simp]
theorem multisetAllAddrs_add (S₁ S₂ : Multiset (Txn α Coin)) :
    multisetAllAddrs (S₁ + S₂) = multisetAllAddrs S₁ ∪ multisetAllAddrs S₂ := by
  induction S₁ using Multiset.induction_on with
  | empty => simp
  | cons t S₁ ih => simp [ih, Finset.union_assoc]

@[simp]
theorem multisetBoxAddrs_add (S₁ S₂ : Multiset (Txn α Coin)) :
    multisetBoxAddrs (S₁ + S₂) = multisetBoxAddrs S₁ ∪ multisetBoxAddrs S₂ := by
  induction S₁ using Multiset.induction_on with
  | empty => simp
  | cons t S₁ ih => simp [ih, Finset.union_assoc]

theorem multisetBoxAddrs_subset_allAddrs (S : Multiset (Txn α Coin)) :
    multisetBoxAddrs S ⊆ multisetAllAddrs S := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons t S ih =>
    simp only [multisetBoxAddrs_cons, multisetAllAddrs_cons]
    exact Finset.union_subset_union t.boxAddrs_subset_allAddrs ih

theorem multisetAllAddrs_mono {S₁ S₂ : Multiset (Txn α Coin)} (h : S₁ ≤ S₂) :
    multisetAllAddrs S₁ ⊆ multisetAllAddrs S₂ := by
  obtain ⟨R, rfl⟩ := Multiset.le_iff_exists_add.mp h
  rw [multisetAllAddrs_add]
  exact Finset.subset_union_left

theorem multisetBoxAddrs_mono {S₁ S₂ : Multiset (Txn α Coin)} (h : S₁ ≤ S₂) :
    multisetBoxAddrs S₁ ⊆ multisetBoxAddrs S₂ := by
  obtain ⟨R, rfl⟩ := Multiset.le_iff_exists_add.mp h
  rw [multisetBoxAddrs_add]
  exact Finset.subset_union_left

theorem multisetAllAddrs_ofList_pairs (ts : List (Expr α Coin × Expr α Coin)) :
    multisetAllAddrs (Multiset.ofList (ts.map Txn.ofPair)) =
      ts.foldr (fun p s ↦ p.1.allAddrs ∪ p.2.allAddrs ∪ s) ∅ := by
  induction ts with
  | nil => simp
  | cons p ts ih =>
    rw [List.map_cons, ← Multiset.cons_coe, multisetAllAddrs_cons, ih]
    rfl

theorem multisetBoxAddrs_ofList_pairs (ts : List (Expr α Coin × Expr α Coin)) :
    multisetBoxAddrs (Multiset.ofList (ts.map Txn.ofPair)) =
      ts.foldr (fun p s ↦ p.1.boxAddrs ∪ p.2.boxAddrs ∪ s) ∅ := by
  induction ts with
  | nil => simp
  | cons p ts ih =>
    rw [List.map_cons, ← Multiset.cons_coe, multisetBoxAddrs_cons, ih]
    rfl

theorem multisetAllAddrs_zipTxns_subset (es₁ es₂ : List (Expr α Coin)) :
    multisetAllAddrs (zipTxns es₁ es₂) ⊆ listExprAllAddrs es₁ ∪ listExprAllAddrs es₂ := by
  induction es₁ generalizing es₂ with
  | nil => simp
  | cons e₁ es₁ ih =>
    cases es₂ with
    | nil => simp
    | cons e₂ es₂ =>
      simp only [zipTxns_cons, multisetAllAddrs_cons, Txn.allAddrs, listExprAllAddrs,
        List.foldr_cons]
      intro x hx
      have hsub := ih es₂
      simp only [Finset.mem_union] at hx ⊢
      rcases hx with (h | h) | h
      · exact Or.inl (Or.inl h)
      · exact Or.inr (Or.inl h)
      · rcases Finset.mem_union.mp (hsub h) with h₁ | h₂
        · exact Or.inl (Or.inr h₁)
        · exact Or.inr (Or.inr h₂)

theorem multisetBoxAddrs_zipTxns_subset (es₁ es₂ : List (Expr α Coin)) :
    multisetBoxAddrs (zipTxns es₁ es₂) ⊆ listExprBoxAddrs es₁ ∪ listExprBoxAddrs es₂ := by
  induction es₁ generalizing es₂ with
  | nil => simp
  | cons e₁ es₁ ih =>
    cases es₂ with
    | nil => simp
    | cons e₂ es₂ =>
      simp only [zipTxns_cons, multisetBoxAddrs_cons, Txn.boxAddrs, listExprBoxAddrs,
        List.foldr_cons]
      intro x hx
      have hsub := ih es₂
      simp only [Finset.mem_union] at hx ⊢
      rcases hx with (h | h) | h
      · exact Or.inl (Or.inl h)
      · exact Or.inr (Or.inl h)
      · rcases Finset.mem_union.mp (hsub h) with h₁ | h₂
        · exact Or.inl (Or.inr h₁)
        · exact Or.inr (Or.inr h₂)

theorem listExprAllAddrs_map_addr (xs : List (Addr α)) :
    listExprAllAddrs (xs.map (Expr.addr (Coin := Coin))) = xs.toFinset := by
  induction xs with
  | nil => simp [listExprAllAddrs]
  | cons x xs ih =>
    simp only [List.map_cons, listExprAllAddrs, List.foldr_cons, Expr.allAddrs_addr,
      List.toFinset_cons]
    rw [show List.foldr (fun e s ↦ e.allAddrs ∪ s) ∅ (xs.map Expr.addr) = xs.toFinset from ih]
    ext y
    simp

theorem listExprBoxAddrs_map_addr (xs : List (Addr α)) :
    listExprBoxAddrs (xs.map (Expr.addr (Coin := Coin))) = ∅ := by
  induction xs with
  | nil => simp [listExprBoxAddrs]
  | cons x xs ih =>
    simp only [List.map_cons, listExprBoxAddrs, List.foldr_cons, Expr.boxAddrs_addr,
      Finset.empty_union]
    exact ih

theorem multisetAllAddrs_renamePath (π : List Bool) (S : Multiset (Txn α Coin)) :
    multisetAllAddrs (renamePathMultiset π S) =
      (multisetAllAddrs S).image (Addr.renamePath π) := by
  induction S using Multiset.induction_on with
  | empty => simp [renamePathMultiset]
  | cons t S ih =>
    simp [renamePathMultiset, multisetAllAddrs_cons, Txn.renamePath, Txn.allAddrs,
      Expr.allAddrs_renamePath, Finset.image_union, ← ih]

theorem multisetBoxAddrs_renamePath (π : List Bool) (S : Multiset (Txn α Coin)) :
    multisetBoxAddrs (renamePathMultiset π S) =
      (multisetBoxAddrs S).image (Addr.renamePath π) := by
  induction S using Multiset.induction_on with
  | empty => simp [renamePathMultiset]
  | cons t S ih =>
    simp [renamePathMultiset, multisetBoxAddrs_cons, Txn.renamePath, Txn.boxAddrs,
      Expr.boxAddrs_renamePath, Finset.image_union, ← ih]

theorem listExprBoxAddrs_subset_allAddrs (es : List (Expr α Coin)) :
    listExprBoxAddrs es ⊆ listExprAllAddrs es := by
  induction es with
  | nil => exact Finset.Subset.refl _
  | cons e es ih =>
    simp only [listExprBoxAddrs, listExprAllAddrs, List.foldr_cons]
    exact Finset.union_subset_union e.boxAddrs_subset_allAddrs ih

theorem listExprAllAddrs_renamePath (π : List Bool) (es : List (Expr α Coin)) :
    listExprAllAddrs (es.map (Expr.renamePath π)) =
      (listExprAllAddrs es).image (Addr.renamePath π) :=
  foldr_union_image Expr.allAddrs Expr.allAddrs (Expr.renamePath π) π es
    (fun a _ ↦ a.allAddrs_renamePath π)

theorem listExprBoxAddrs_renamePath (π : List Bool) (es : List (Expr α Coin)) :
    listExprBoxAddrs (es.map (Expr.renamePath π)) =
      (listExprBoxAddrs es).image (Addr.renamePath π) :=
  foldr_union_image Expr.boxAddrs Expr.boxAddrs (Expr.renamePath π) π es
    (fun a _ ↦ a.boxAddrs_renamePath π)

end Addrs

end SyntaxOps

end Papers.arxiv_1506_01001
