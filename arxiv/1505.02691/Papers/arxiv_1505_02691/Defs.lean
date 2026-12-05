module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miguel Couceiro, Lucien Haddad, Maurice
   Pouzet, Karsten Schölzel, "Hereditarily rigid relations", arXiv:1505.02691 (v1),
   https://arxiv.org/abs/1505.02691v1. Original paper copyright (c) 2015 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Universal.Clone.AlgebraicGeometry
public import PaperLib.Algebra.Universal.PartialClone
public import PaperLib.Combinatorics.Enumerative.Twelvefold
public import PaperLib.Combinatorics.SetFamily.Sperner
public import Mathlib.Data.Finset.Card

import Mathlib.Combinatorics.SetFamily.LYM
import Mathlib.Data.Finset.Interval
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Nat.Choose.Basic

/-!
# Basic Definitions, Rigidity Predicates, and Tuple Enumeration (`arXiv:1505.02691`)

This module formalizes Section 1 and the tuple-counting and Sperner preliminaries of Section 2 from
Miguel Couceiro, Lucien Haddad, Maurice Pouzet, and Karsten Schölzel,
*Hereditarily rigid relations* (`arXiv:1505.02691`, `arXiv:1505.02691v1`):

1. **Unary partial function classes and rigidity predicates**: defines finite domain/range supports
   (`domFinset`, `ranFinset`), classical total-function rigidity predicates (`unaryPol`, `IsRigid`,
   `IsStronglyRigid`, `IsSemirigid`, `IsStronglySemirigid`), the unary partial function class
   $\Omega_{<\ell}(\mathbf{k})$ (`omegaLT`), hereditarily $\ell$-rigid relations
   (`IsHereditarilyLRigid`, `IsHereditarilyRigid`, Definition 4), and hereditarily strongly rigid
   families and relations (`IsHereditarilyStronglyRigidFamily`, `IsHereditarilyStronglyRigid`,
   Definition 6).
2. **Section 1 structural properties**: establishes vacuous preservation without matrix witnesses
   (Remark 1), existence of a non-projection partial constant unary polymorphism for every relation
   on $\mathbf{k}$ with $k \ge 2$ (Remark 2), non-existence of hereditarily $1$-rigid relations on
   $\mathbf{k}$ (Proposition 5), equivalence of hereditary strong rigidity with preservation
   solely by partial projections and partial constants, and containment of the constant diagonal
   $\{(x, \dots, x) \mid x \in \mathbf{k}\}$ in every non-empty hereditarily $\ell$-rigid
   ($\ell \ge 2$) or hereditarily strongly rigid relation.
3. **Sperner's theorem, tuple image stratification, and surjection counts**: states Sperner's
   antichain bound and equality characterization (Theorem 7, `sperner_antichain_bound`,
   `sperner_antichain_eq_iff`), defines $\beta_m^n(X)$ (`betaEq`), $\beta_{<m}^n(X)$ (`betaLT`),
   and $s(n, \ell)$ (`surjCount`), and proves $|\beta_n^n(X)| = |X|^{\underline{n}}$ and
   $|\beta_\ell^n([\ell])| = s(n, \ell) = \sum_{j=1}^{\ell} (-1)^{\ell - j} \binom{\ell}{j} j^n$.

## Main declarations

- `domFinset`, `ranFinset`, `unaryPol`, `IsRigid`, `IsStronglyRigid`, `isStronglyRigid_iff`,
  `IsSemirigid`, `IsStronglySemirigid`, `isStronglySemirigid_iff_le_constClone`, `omegaLT`,
  `IsHereditarilyLRigid`, `IsHereditarilyRigid`, `IsHereditarilyStronglyRigidFamily`,
  `IsHereditarilyStronglyRigid`: core definitions from Section 1.
- `preservesPFun_of_no_matrix`, `unaryPPol_of_no_witness`,
  `exists_unaryConst_not_subId_mem_unaryPPol`, `not_isHereditarilyLRigid_one`,
  `isHereditarilyStronglyRigid_iff_proj_or_const`,
  `isHereditarilyStronglyRigidFamily_iff_proj_or_const`,
  `diag_mem_of_isHereditarilyLRigid`, `diag_mem_of_isHereditarilyStronglyRigid`: Section 1 remarks,
  Proposition 5, and diagonal containment.
- `sperner_antichain_bound`, `sperner_antichain_eq_iff`, `tupleImage`, `tupleCard`, `betaEq`,
  `betaLT`, `betaEqFinset`, `betaLTFinset`, `surjCount`, `card_betaEqFinset_self`,
  `card_betaEqFinset_fin`, `surjCount_eq_alternating_sum`: Section 2 Theorem 7 (Sperner), tuple
  stratification, and Stirling/falling-factorial identities.

## Source correspondence

From `main.tex` (`arXiv:1505.02691v1`):
- Section 1, Remark 1 (L206–208): `preservesPFun_of_no_matrix`, `unaryPPol_of_no_witness`.
- Section 1, Remark 2 (L210–216): `exists_unaryConst_not_subId_mem_unaryPPol`.
- Section 1, Definitions of rigid, strongly rigid, semirigid, strongly semirigid,
  $\Omega_{<\ell}(\mathbf{k})$, and Definition 4 (hereditary $\ell$-rigidity, L228–249):
  `unaryPol`, `IsRigid`, `IsStronglyRigid`, `isStronglyRigid_iff`, `IsSemirigid`,
  `IsStronglySemirigid`, `isStronglySemirigid_iff_le_constClone`, `omegaLT`,
  `IsHereditarilyLRigid`, `IsHereditarilyRigid`.
- Section 1, Proposition 5 (L256–258): `not_isHereditarilyLRigid_one`.
- Section 1, Definition 6 and diagonal remark (L267–275):
  `IsHereditarilyStronglyRigidFamily`, `IsHereditarilyStronglyRigid`,
  `isHereditarilyStronglyRigidFamily_iff_partialClone`,
  `isHereditarilyStronglyRigidFamily_iff_proj_or_const`,
  `isHereditarilyStronglyRigid_iff_proj_or_const`,
  `diag_mem_of_isHereditarilyLRigid`, `diag_mem_of_isHereditarilyStronglyRigid`.
- Section 2, Theorem 7 (Sperner, L285–288): `sperner_antichain_bound`, `sperner_antichain_eq_iff`.
- Section 2, Definitions of $\beta_m^n(X)$, $\beta_{<m}^n(X)$, and $s(n, \ell)$ (L292–297):
  `tupleImage`, `tupleCard`, `betaEq`, `betaLT`, `betaEqFinset`, `betaLTFinset`, `surjCount`,
  `card_betaEqFinset_self`, `card_betaEqFinset_fin`, `surjCount_eq_alternating_sum`.
-/

public section

namespace Papers.arxiv_1505_02691

open Finset PaperLib UniversalAlgebra

section UnaryClasses

variable {α : Type*} [Fintype α]

/-- The finite domain of a unary partial function `f : α →. α` on a finite type `α`. -/
noncomputable def domFinset (f : α →. α) : Finset α := by
  classical
  exact Finset.univ.filter fun a => a ∈ f.Dom

@[simp]
theorem mem_domFinset (f : α →. α) (a : α) : a ∈ domFinset f ↔ a ∈ f.Dom := by
  classical
  simp [domFinset]

/-- The finite image (range) of a unary partial function `f : α →. α` on a finite type `α`. -/
noncomputable def ranFinset (f : α →. α) : Finset α := by
  classical
  exact (domFinset f).attach.image fun x => f.fn x.1 ((mem_domFinset f x.1).mp x.2)

@[simp]
theorem mem_ranFinset (f : α →. α) (b : α) : b ∈ ranFinset f ↔ b ∈ f.ran := by
  classical
  simp only [ranFinset, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
    mem_domFinset, PFun.ran, Set.mem_ofPred_eq]
  refine ⟨fun ⟨a, ha, hval⟩ => ⟨a, ?_⟩, fun ⟨a, hba⟩ => ?_⟩
  · rw [← hval]
    exact Part.get_mem ha
  · have ha : a ∈ f.Dom := (PFun.mem_dom f a).mpr ⟨b, hba⟩
    exact ⟨a, ha, Part.mem_unique (Part.get_mem ha) hba⟩

/-- For any unary partial function `f` on a finite type, `#(ranFinset f) ≤ #(domFinset f)`. -/
theorem card_ranFinset_le_card_domFinset (f : α →. α) : #(ranFinset f) ≤ #(domFinset f) := by
  classical
  simpa [ranFinset] using
    (Finset.card_image_le (s := (domFinset f).attach)
      (f := fun x : {a // a ∈ domFinset f} => f.fn x.1 ((mem_domFinset f x.1).mp x.2)))

/-- `ranFinset f` has cardinality at most `1` if and only if `f` is constant. -/
theorem ranFinset_subsingleton_iff (f : α →. α) : #(ranFinset f) ≤ 1 ↔ PFun.IsConst f := by
  rw [Finset.card_le_one, PFun.isConst_def, Set.Subsingleton]
  simp only [mem_ranFinset]

/-- Taking a subfunction cannot increase `#(ranFinset ·)`. -/
theorem card_ranFinset_of_isSubfunction {f g : α →. α} (hfg : PFun.IsSubfunction f g) :
    #(ranFinset f) ≤ #(ranFinset g) := by
  refine Finset.card_le_card fun b hb => ?_
  rw [mem_ranFinset] at hb ⊢
  exact hfg.ran_subset hb

/-- Taking a subfunction cannot increase `#(domFinset ·)`. -/
theorem card_domFinset_of_isSubfunction {f g : α →. α} (hfg : PFun.IsSubfunction f g) :
    #(domFinset f) ≤ #(domFinset g) := by
  refine Finset.card_le_card fun a ha => ?_
  rw [mem_domFinset] at ha ⊢
  exact hfg.dom_subset ha

@[simp]
theorem domFinset_restrict (f : α →. α) {s : Finset α} (hs : (s : Set α) ⊆ f.Dom) :
    domFinset (f.restrict hs) = s := by
  ext a
  rw [mem_domFinset, PFun.mem_dom]
  simp only [PFun.mem_restrict, Finset.mem_coe]
  refine ⟨fun ⟨_, ha, _⟩ => ha, fun ha => ?_⟩
  obtain ⟨b, hb⟩ := (PFun.mem_dom f a).mp (hs ha)
  exact ⟨b, ha, hb⟩

end UnaryClasses

section RigidityPredicates

/-- The set `Pol^{(1)} ρ` of total unary functions `α → α` preserving `ρ`. -/
def unaryPol {α : Type*} {h : ℕ} (ρ : Set (Fin h → α)) : Set (α → α) :=
  {f | PFun.lift f ∈ Set.unaryPPol ρ}

@[simp]
theorem mem_unaryPol_iff {α : Type*} {h : ℕ} (ρ : Set (Fin h → α)) (f : α → α) :
    f ∈ unaryPol ρ ↔ ∀ x ∈ ρ, (f ∘ x) ∈ ρ := by
  change PFun.lift f ∈ Set.unaryPPol ρ ↔ _
  rw [Set.mem_unaryPPol_iff]
  refine ⟨fun hf x hx => hf x (f ∘ x) hx fun i => ?_, fun hf x y hx hy => ?_⟩
  · simp [PFun.coe_val]
  · have hyx : y = f ∘ x := funext fun i => by
      have hi := hy i
      simp only [PFun.coe_val, Part.mem_some_iff] at hi
      simpa [Function.comp] using hi
    rw [hyx]
    exact hf x hx

/-- A relation `ρ` is *rigid* if `Pol^{(1)} ρ = {id}`. -/
def IsRigid {α : Type*} {h : ℕ} (ρ : Set (Fin h → α)) : Prop :=
  unaryPol ρ = {id}

theorem isRigid_def {α : Type*} {h : ℕ} (ρ : Set (Fin h → α)) :
    IsRigid ρ ↔ unaryPol ρ = {id} := by
  rfl

/-- A relation `ρ` is *strongly rigid* if its total polymorphism clone `Clone.polRel ρ` equals the
projection clone `⊥`. -/
def IsStronglyRigid {α : Type*} {h : ℕ} (ρ : Set (Fin h → α)) : Prop :=
  Clone.polRel ρ = ⊥

theorem isStronglyRigid_def {α : Type*} {h : ℕ} (ρ : Set (Fin h → α)) :
    IsStronglyRigid ρ ↔ Clone.polRel ρ = ⊥ := by
  rfl

/-- Characterization of `IsStronglyRigid`: every positive-arity total operation preserving `ρ` is a
coordinate projection. -/
theorem isStronglyRigid_iff {α : Type*} {h : ℕ} (ρ : Set (Fin h → α)) :
    IsStronglyRigid ρ ↔
      ∀ (n : ℕ) (f : (Fin n → α) → α),
        f ∈ (Clone.polRel ρ).ops n → ∃ i : Fin n, f = fun x => x i := by
  rw [isStronglyRigid_def, le_antisymm_iff]
  simp only [bot_le, and_true, Clone.le_iff]
  rfl

/-- A relation `ρ` is *semirigid* if every total unary function preserving `ρ` is `id` or
constant. -/
def IsSemirigid {α : Type*} {h : ℕ} (ρ : Set (Fin h → α)) : Prop :=
  ∀ f ∈ unaryPol ρ, f = id ∨ ∃ c : α, f = fun _ => c

theorem isSemirigid_def {α : Type*} {h : ℕ} (ρ : Set (Fin h → α)) :
    IsSemirigid ρ ↔ ∀ f ∈ unaryPol ρ, f = id ∨ ∃ c : α, f = fun _ => c := by
  rfl

/-- A relation `ρ` is *strongly semirigid* if every positive-arity total function preserving `ρ` is
a projection or constant. -/
def IsStronglySemirigid {α : Type*} {h : ℕ} (ρ : Set (Fin h → α)) : Prop :=
  ∀ (n : ℕ) (f : (Fin n → α) → α),
    f ∈ (Clone.polRel ρ).ops n → (∃ i : Fin n, f = fun x => x i) ∨ ∃ c : α, f = fun _ => c

theorem isStronglySemirigid_def {α : Type*} {h : ℕ} (ρ : Set (Fin h → α)) :
    IsStronglySemirigid ρ ↔
      ∀ (n : ℕ) (f : (Fin n → α) → α),
        f ∈ (Clone.polRel ρ).ops n →
          (∃ i : Fin n, f = fun x => x i) ∨ ∃ c : α, f = fun _ => c := by
  rfl

/-- Equivalence between `IsStronglySemirigid ρ` and containment of `Clone.polRel ρ` in the
constant-generated total clone `Clone.constClone α`. -/
theorem isStronglySemirigid_iff_le_constClone {α : Type*} {h : ℕ} (ρ : Set (Fin h → α)) :
    IsStronglySemirigid ρ ↔ Clone.polRel ρ ≤ Clone.constClone α := by
  rw [isStronglySemirigid_def, Clone.le_iff]
  refine forall_congr' fun n => ⟨fun hpol f hf => ?_, fun hle f hf => ?_⟩
  · have hn : 0 < n := (Clone.polRel ρ).pos_of_mem hf
    rcases hpol f hf with ⟨i, rfl⟩ | ⟨c, rfl⟩
    · exact (Clone.constClone α).proj_mem i
    · exact (Clone.constClone α).comp_mem
        (Clone.isConstantive_iff.mp (Clone.isConstantive_constClone α) c)
        (fun _ => (Clone.constClone α).proj_mem ⟨0, hn⟩)
  · have hgen : Clone.CloneGen
        (fun m => if m = 1 then {g : (Fin m → α) → α | ∃ a : α, g = fun _ => a} else ∅) f := by
      simpa [Clone.constClone_def] using hle hf
    cases hgen with
    | proj i => exact Or.inl ⟨i, rfl⟩
    | @comp m _ hm f₀ hf₀ _ _ =>
      by_cases hm1 : m = 1
      · subst hm1
        rcases (by simpa using hf₀ : ∃ a : α, f₀ = fun _ => a) with ⟨c, rfl⟩
        exact Or.inr ⟨c, rfl⟩
      · simp [hm1] at hf₀

/-- The class $\Omega_{<\ell}(\alpha)$ of unary partial functions on `α` that are either
subfunctions of the identity map or have image size strictly less than `l`. -/
def omegaLT (l : ℕ) (α : Type*) [Fintype α] : Set (α →. α) :=
  {f | PFun.IsSubfunction f (PFun.id α) ∨ #(ranFinset f) < l}

@[simp]
theorem mem_omegaLT_iff {α : Type*} [Fintype α] (l : ℕ) (f : α →. α) :
    f ∈ omegaLT l α ↔ PFun.IsSubfunction f (PFun.id α) ∨ #(ranFinset f) < l := by
  rfl

/-- `omegaLT l α` is closed under taking subfunctions. -/
theorem omegaLT_closed_subfunction {α : Type*} [Fintype α] {l : ℕ} {f g : α →. α}
    (hg : g ∈ omegaLT l α) (hfg : PFun.IsSubfunction f g) : f ∈ omegaLT l α := by
  rw [mem_omegaLT_iff] at hg ⊢
  rcases hg with hsub | hcard
  · exact Or.inl (hfg.trans hsub)
  · exact Or.inr ((card_ranFinset_of_isSubfunction hfg).trans_lt hcard)

/-- An `h`-ary relation `ρ` on `α` is *hereditarily `l`-rigid* (`1 ≤ l ≤ |α|`) if the unary
partial functions preserving `ρ` are precisely $\Omega_{<\ell}(\alpha)$. -/
def IsHereditarilyLRigid {α : Type*} [Fintype α] (l : ℕ) {h : ℕ} (ρ : Set (Fin h → α)) : Prop :=
  Set.unaryPPol ρ = omegaLT l α

theorem isHereditarilyLRigid_def {α : Type*} [Fintype α] (l : ℕ) {h : ℕ} (ρ : Set (Fin h → α)) :
    IsHereditarilyLRigid l ρ ↔ Set.unaryPPol ρ = omegaLT l α := by
  rfl

/-- An `h`-ary relation `ρ` on `α` is *hereditarily rigid* if it is hereditarily `2`-rigid. -/
def IsHereditarilyRigid {α : Type*} [Fintype α] {h : ℕ} (ρ : Set (Fin h → α)) : Prop :=
  IsHereditarilyLRigid 2 ρ

theorem isHereditarilyRigid_def {α : Type*} [Fintype α] {h : ℕ} (ρ : Set (Fin h → α)) :
    IsHereditarilyRigid ρ ↔ IsHereditarilyLRigid 2 ρ := by
  rfl

/-- A family of relations `(ρ_i)_{i ∈ ι}` on `α` is *hereditarily strongly rigid* if the
intersection of their partial polymorphism clones equals the partial clone (equivalently, strong
partial clone) generated by all constant partial operations on `α`. -/
def IsHereditarilyStronglyRigidFamily {α ι : Type*} (h : ι → ℕ)
    (ρ : ∀ i : ι, Set (Fin (h i) → α)) : Prop :=
  (Set.iInterPPol h ρ : Set (PartialOp α)) =
    (StrongPartialClone.generated (StrongPartialClone.allConstOps α) : Set (PartialOp α))

theorem isHereditarilyStronglyRigidFamily_def {α ι : Type*} (h : ι → ℕ)
    (ρ : ∀ i : ι, Set (Fin (h i) → α)) :
    IsHereditarilyStronglyRigidFamily h ρ ↔
      (Set.iInterPPol h ρ : Set (PartialOp α)) =
        (StrongPartialClone.generated (StrongPartialClone.allConstOps α) : Set (PartialOp α)) := by
  rfl

/-- Equivalence of `IsHereditarilyStronglyRigidFamily` with generation as a plain `PartialClone`. -/
theorem isHereditarilyStronglyRigidFamily_iff_partialClone {α ι : Type*} (h : ι → ℕ)
    (ρ : ∀ i : ι, Set (Fin (h i) → α)) :
    IsHereditarilyStronglyRigidFamily h ρ ↔
      (Set.iInterPPol h ρ : Set (PartialOp α)) =
        (PartialClone.generated (StrongPartialClone.allConstOps α) : Set (PartialOp α)) := by
  rw [isHereditarilyStronglyRigidFamily_def, PartialClone.coe_generated_allConstOps]

/-- Characterization of `IsHereditarilyStronglyRigidFamily`: a positive-arity partial operation
preserves every `ρ i` if and only if it is a partial projection or a partial constant. -/
theorem isHereditarilyStronglyRigidFamily_iff_proj_or_const {α ι : Type*} (h : ι → ℕ)
    (ρ : ∀ i : ι, Set (Fin (h i) → α)) :
    IsHereditarilyStronglyRigidFamily h ρ ↔
      ∀ p : PartialOp α,
        (∀ i : ι, Set.PreservesPFun p.op (ρ i)) ↔
          PFun.IsPartialProj p.op ∨ PFun.IsConst p.op := by
  rw [isHereditarilyStronglyRigidFamily_def, Set.ext_iff]
  refine forall_congr' fun p => ?_
  rw [SetLike.mem_coe, Set.mem_iInterPPol_iff, SetLike.mem_coe,
    StrongPartialClone.mem_generated_const_iff]

/-- A single `h`-ary relation `ρ` on `α` is *hereditarily strongly rigid* if `pPol ρ` equals the
partial clone (equivalently, strong partial clone) generated by all constant partial operations on
`α`. -/
def IsHereditarilyStronglyRigid {α : Type*} {h : ℕ} (ρ : Set (Fin h → α)) : Prop :=
  (Set.pPol ρ : Set (PartialOp α)) =
    (StrongPartialClone.generated (StrongPartialClone.allConstOps α) : Set (PartialOp α))

theorem isHereditarilyStronglyRigid_def {α : Type*} {h : ℕ} (ρ : Set (Fin h → α)) :
    IsHereditarilyStronglyRigid ρ ↔
      (Set.pPol ρ : Set (PartialOp α)) =
        (StrongPartialClone.generated (StrongPartialClone.allConstOps α) : Set (PartialOp α)) := by
  rfl

/-- Characterization of `IsHereditarilyStronglyRigid`: a positive-arity partial operation preserves
`ρ` if and only if it is a partial projection or a partial constant. -/
theorem isHereditarilyStronglyRigid_iff_proj_or_const {α : Type*} {h : ℕ} (ρ : Set (Fin h → α)) :
    IsHereditarilyStronglyRigid ρ ↔
      ∀ p : PartialOp α,
        Set.PreservesPFun p.op ρ ↔ PFun.IsPartialProj p.op ∨ PFun.IsConst p.op := by
  rw [isHereditarilyStronglyRigid_def, Set.ext_iff]
  refine forall_congr' fun p => ?_
  rw [SetLike.mem_coe, Set.mem_pPol_iff, SetLike.mem_coe,
    StrongPartialClone.mem_generated_const_iff]

end RigidityPredicates

section SectionOneResults

/-- If there is no `m × n` matrix `M` whose columns belong to `ρ` and whose rows belong to
`f.Dom`, then `f` preserves `ρ`. -/
theorem preservesPFun_of_no_matrix {α : Type*} {m n : ℕ} {f : (Fin n → α) →. α}
    {ρ : Set (Fin m → α)}
    (hno : ¬ ∃ M : Fin m → Fin n → α,
      (∀ j : Fin n, (fun i : Fin m => M i j) ∈ ρ) ∧ ∀ i : Fin m, M i ∈ f.Dom) :
    Set.PreservesPFun f ρ := by
  rw [Set.preservesPFun_iff]
  intro M _ hcol hy
  refine False.elim (hno ⟨M, hcol, fun i => (PFun.mem_dom f (M i)).mpr ⟨_, hy i⟩⟩)

/-- If no tuple `x ∈ ρ` has all coordinates in `f.Dom`, then `f ∈ Set.unaryPPol ρ`. -/
theorem unaryPPol_of_no_witness {α : Type*} {h : ℕ} {ρ : Set (Fin h → α)}
    {f : α →. α} (hno : ∀ x ∈ ρ, ¬ ∀ i : Fin h, x i ∈ f.Dom) :
    f ∈ Set.unaryPPol ρ := by
  rw [Set.mem_unaryPPol_iff_dom]
  exact fun x hx hdom => False.elim (hno x hx hdom)

/-- For `k ≥ 2` and any `h`-ary relation `ρ` on `Fin k`, there exists a unary partial constant
function `f` with non-empty domain that is not a subfunction of `PFun.id (Fin k)` and preserves
`ρ`. -/
theorem exists_unaryConst_not_subId_mem_unaryPPol {k h : ℕ} (hk : 2 ≤ k)
    (ρ : Set (Fin h → Fin k)) :
    ∃ f : Fin k →. Fin k,
      f.Dom.Nonempty ∧ PFun.IsConst f ∧ ¬ PFun.IsSubfunction f (PFun.id (Fin k)) ∧
        f ∈ Set.unaryPPol ρ := by
  let a : Fin k := ⟨0, by omega⟩
  let b : Fin k := ⟨1, by omega⟩
  have hab : a ≠ b := by
    intro h_eq
    have := congrArg Fin.val h_eq
    simp [a, b] at this
  by_cases hb_in : (fun _ : Fin h => b) ∈ ρ
  · let fb : Fin k →. Fin k := PFun.res (fun _ => b) {a}
    refine ⟨fb, ⟨a, ?_⟩, PFun.isConst_res_const b {a}, fun hsub => ?_, ?_⟩
    · exact (PFun.mem_dom fb a).mpr ⟨b, (PFun.mem_res _ _ a b).mpr ⟨Set.mem_singleton a, rfl⟩⟩
    · have hmem : b ∈ fb a := (PFun.mem_res (fun _ => b) {a} a b).mpr ⟨Set.mem_singleton a, rfl⟩
      have hid := (PFun.isSubfunction_def _ _).mp hsub a b hmem
      simp only [PFun.id_apply, Part.mem_some_iff] at hid
      exact hab hid.symm
    · rw [Set.mem_unaryPPol_iff]
      intro x y _ hy
      have hyb : y = fun _ : Fin h => b :=
        funext fun i => ((PFun.mem_res (fun _ => b) {a} (x i) (y i)).mp (hy i)).2.symm
      rwa [hyb]
  · let fa : Fin k →. Fin k := PFun.res (fun _ => a) {b}
    refine ⟨fa, ⟨b, ?_⟩, PFun.isConst_res_const a {b}, fun hsub => ?_, ?_⟩
    · exact (PFun.mem_dom fa b).mpr ⟨a, (PFun.mem_res _ _ b a).mpr ⟨Set.mem_singleton b, rfl⟩⟩
    · have hmem : a ∈ fa b := (PFun.mem_res (fun _ => a) {b} b a).mpr ⟨Set.mem_singleton b, rfl⟩
      have hid := (PFun.isSubfunction_def _ _).mp hsub b a hmem
      simp only [PFun.id_apply, Part.mem_some_iff] at hid
      exact hab hid
    · rw [Set.mem_unaryPPol_iff]
      intro x y hx hy
      have hxb : x = fun _ : Fin h => b :=
        funext fun i => ((PFun.mem_res (fun _ => a) {b} (x i) (y i)).mp (hy i)).1
      exact False.elim (hb_in (hxb ▸ hx))

/-- For `k ≥ 2`, there is no hereditarily `1`-rigid `h`-ary relation on `Fin k`. -/
theorem not_isHereditarilyLRigid_one {k h : ℕ} (hk : 2 ≤ k) (ρ : Set (Fin h → Fin k)) :
    ¬ IsHereditarilyLRigid 1 ρ := by
  intro hrig
  obtain ⟨f, ⟨x₀, hx₀⟩, _, hnsub, hfpol⟩ := exists_unaryConst_not_subId_mem_unaryPPol hk ρ
  rw [isHereditarilyLRigid_def] at hrig
  rw [hrig, mem_omegaLT_iff] at hfpol
  rcases hfpol with hsub | hlt
  · exact hnsub hsub
  · obtain ⟨y₀, hy₀⟩ := (PFun.mem_dom f x₀).mp hx₀
    have hy_ran : y₀ ∈ ranFinset f := (mem_ranFinset f y₀).mpr ⟨x₀, hy₀⟩
    have hpos : 0 < #(ranFinset f) := Finset.card_pos.mpr ⟨y₀, hy_ran⟩
    omega

/-- Every non-empty hereditarily `l`-rigid relation (`l ≥ 2`) on a finite type `α` contains the
constant diagonal `{(c, ..., c) | c ∈ α}`. -/
theorem diag_mem_of_isHereditarilyLRigid {α : Type*} [Fintype α] {l h : ℕ} (hl : 2 ≤ l)
    {ρ : Set (Fin h → α)} (hρ : ρ.Nonempty) (hrig : IsHereditarilyLRigid l ρ) (c : α) :
    (fun _ : Fin h => c) ∈ ρ := by
  obtain ⟨u, hu⟩ := hρ
  let fc : α →. α := PFun.pure c
  have hfc_const : PFun.IsConst fc := PFun.isConst_pure c
  have hfc_card : #(ranFinset fc) ≤ 1 := (ranFinset_subsingleton_iff fc).mpr hfc_const
  have hfc_omega : fc ∈ omegaLT l α := (mem_omegaLT_iff l fc).mpr (Or.inr (by omega))
  rw [isHereditarilyLRigid_def] at hrig
  have hfc_pol : fc ∈ Set.unaryPPol ρ := hrig.symm ▸ hfc_omega
  exact (Set.mem_unaryPPol_iff ρ fc).mp hfc_pol u (fun _ => c) hu fun _ => Part.mem_some_iff.mpr rfl

/-- Every non-empty hereditarily strongly rigid relation on `α` contains the constant diagonal
`{(c, ..., c) | c ∈ α}`. -/
theorem diag_mem_of_isHereditarilyStronglyRigid {α : Type*} {h : ℕ} {ρ : Set (Fin h → α)}
    (hρ : ρ.Nonempty) (hrig : IsHereditarilyStronglyRigid ρ) (c : α) :
    (fun _ : Fin h => c) ∈ ρ := by
  obtain ⟨u, hu⟩ := hρ
  let p : PartialOp α := ⟨1, le_rfl, PFun.pure c⟩
  have hp_pres : Set.PreservesPFun p.op ρ :=
    ((isHereditarilyStronglyRigid_iff_proj_or_const ρ).mp hrig p).mpr
      (Or.inr (PFun.isConst_pure c))
  exact (Set.preservesPFun_iff p.op ρ).mp hp_pres (fun i _ => u i) (fun _ => c)
    (fun _ => hu) (fun _ => Part.mem_some_iff.mpr rfl)

end SectionOneResults

section SectionTwoPreliminaries

/-- Any antichain `𝒜` of subsets of an `n`-element finite type `α` has cardinality at most
$\binom{n}{\lfloor n/2 \rfloor}$. -/
theorem sperner_antichain_bound {α : Type*} [Fintype α] {𝒜 : Finset (Finset α)}
    (h𝒜 : IsAntichain (· ⊆ ·) (𝒜 : Set (Finset α))) :
    #𝒜 ≤ (Fintype.card α).choose (Fintype.card α / 2) := by
  exact h𝒜.sperner

/-- An antichain `𝒜` of subsets of an `n`-element finite type `α` attains cardinality
$\binom{n}{\lfloor n/2 \rfloor}$ if and only if `𝒜` is the `⌊n/2⌋`-uniform or `⌈n/2⌉`-uniform
layer of the power set of `α`. -/
theorem sperner_antichain_eq_iff {α : Type*} [Fintype α] {𝒜 : Finset (Finset α)}
    (h𝒜 : IsAntichain (· ⊆ ·) (𝒜 : Set (Finset α))) :
    #𝒜 = (Fintype.card α).choose (Fintype.card α / 2) ↔
      𝒜 = powersetCard (Fintype.card α / 2) univ ∨
        𝒜 = powersetCard ((Fintype.card α + 1) / 2) univ := by
  exact IsAntichain.sperner_eq_iff h𝒜

/-- The finite image `img(x) = {x_0, ..., x_{n-1}}` of an `n`-tuple `x : Fin n → α`. -/
noncomputable def tupleImage {α : Type*} {n : ℕ} (x : Fin n → α) : Finset α := by
  classical
  exact Finset.univ.image x

@[simp]
theorem mem_tupleImage {α : Type*} {n : ℕ} (x : Fin n → α) (a : α) :
    a ∈ tupleImage x ↔ ∃ i : Fin n, x i = a := by
  classical
  simp [tupleImage]

/-- The number of distinct entries `|x| := |img(x)|` of an `n`-tuple `x : Fin n → α`. -/
noncomputable def tupleCard {α : Type*} {n : ℕ} (x : Fin n → α) : ℕ :=
  #(tupleImage x)

theorem tupleCard_def {α : Type*} {n : ℕ} (x : Fin n → α) :
    tupleCard x = #(tupleImage x) := by
  rfl

/-- An `n`-tuple has at most `n` distinct entries. -/
theorem tupleCard_le_arity {α : Type*} {n : ℕ} (x : Fin n → α) : tupleCard x ≤ n := by
  classical
  simpa [tupleCard, tupleImage] using (Finset.card_image_le (s := (Finset.univ : Finset (Fin n)))
    (f := x))

/-- Post-composing a tuple with a total function `g : α → β` cannot increase `tupleCard`. -/
theorem tupleCard_comp_le {α β : Type*} {n : ℕ} (g : α → β) (x : Fin n → α) :
    tupleCard (g ∘ x) ≤ tupleCard x := by
  classical
  have hsub : tupleImage (g ∘ x) = (tupleImage x).image g := by
    ext b
    simp [Function.comp]
  rw [tupleCard_def, tupleCard_def, hsub]
  exact Finset.card_image_le

/-- Post-composing a tuple with an injective function preserves `tupleCard`. -/
theorem tupleCard_comp_eq_of_injective {α β : Type*} {n : ℕ} {g : α → β}
    (hg : Function.Injective g) (x : Fin n → α) :
    tupleCard (g ∘ x) = tupleCard x := by
  classical
  have hsub : tupleImage (g ∘ x) = (tupleImage x).image g := by
    ext b
    simp [Function.comp]
  rw [tupleCard_def, tupleCard_def, hsub, Finset.card_image_of_injective _ hg]

/-- `tupleCard x = n` if and only if `x : Fin n → α` is injective. -/
theorem tupleCard_eq_arity_iff_injective {α : Type*} {n : ℕ} (x : Fin n → α) :
    tupleCard x = n ↔ Function.Injective x := by
  classical
  have hcard : #(Finset.univ.image x) = #(Finset.univ : Finset (Fin n)) ↔ Function.Injective x := by
    rw [Finset.card_image_iff]
    simp [Set.InjOn, Function.Injective]
  simpa [tupleCard, tupleImage] using hcard

/-- On a finite type `α`, `tupleCard x = Fintype.card α` if and only if `x` is surjective. -/
theorem tupleCard_eq_card_iff_surjective {α : Type*} [Fintype α] {n : ℕ} (x : Fin n → α) :
    tupleCard x = Fintype.card α ↔ Function.Surjective x := by
  classical
  have hcard : #(tupleImage x) = #(Finset.univ : Finset α) ↔ tupleImage x = Finset.univ :=
    Finset.card_eq_iff_eq_univ (tupleImage x)
  rw [tupleCard_def, ← Finset.card_univ, hcard, Finset.eq_univ_iff_forall]
  simp [Function.Surjective]

/-- The set $\beta_m^n(\alpha)$ of `n`-tuples on `α` with exactly `m` distinct entries. -/
def betaEq (m n : ℕ) (α : Type*) : Set (Fin n → α) :=
  {x | tupleCard x = m}

@[simp]
theorem mem_betaEq_iff {α : Type*} {m n : ℕ} (x : Fin n → α) :
    x ∈ betaEq m n α ↔ tupleCard x = m := by
  rfl

/-- Membership in $\beta_n^n(\alpha)$ is equivalent to injectivity of `x : Fin n → α`. -/
theorem mem_betaEq_self_iff_injective {α : Type*} {n : ℕ} (x : Fin n → α) :
    x ∈ betaEq n n α ↔ Function.Injective x := by
  rw [mem_betaEq_iff, tupleCard_eq_arity_iff_injective]

/-- On a finite type `α` of cardinality `m`, membership in $\beta_m^n(\alpha)$ is equivalent to
surjectivity of `x : Fin n → α`. -/
theorem mem_betaEq_card_iff_surjective {α : Type*} [Fintype α] {n : ℕ} (x : Fin n → α) :
    x ∈ betaEq (Fintype.card α) n α ↔ Function.Surjective x := by
  rw [mem_betaEq_iff, tupleCard_eq_card_iff_surjective]

/-- The set $\beta_{<m}^n(\alpha) = \bigcup_{m' < m} \beta_{m'}^n(\alpha)$ of `n`-tuples on `α`
with strictly fewer than `m` distinct entries. -/
def betaLT (m n : ℕ) (α : Type*) : Set (Fin n → α) :=
  {x | tupleCard x < m}

@[simp]
theorem mem_betaLT_iff {α : Type*} {m n : ℕ} (x : Fin n → α) :
    x ∈ betaLT m n α ↔ tupleCard x < m := by
  rfl

/-- $\beta_{<m}^n(\alpha)$ equals $\bigcup_{m' < m} \beta_{m'}^n(\alpha)$. -/
theorem betaLT_eq_biUnion_betaEq (m n : ℕ) (α : Type*) :
    betaLT m n α = ⋃ m' < m, betaEq m' n α := by
  ext x
  simp

/-- Finite set version of $\beta_m^n(\alpha)$ when `α` is finite. -/
noncomputable def betaEqFinset (m n : ℕ) (α : Type*) [Fintype α] : Finset (Fin n → α) := by
  classical
  exact Finset.univ.filter fun x => x ∈ betaEq m n α

@[simp]
theorem mem_betaEqFinset {α : Type*} [Fintype α] {m n : ℕ} (x : Fin n → α) :
    x ∈ betaEqFinset m n α ↔ x ∈ betaEq m n α := by
  classical
  simp [betaEqFinset]

/-- Finite set version of $\beta_{<m}^n(\alpha)$ when `α` is finite. -/
noncomputable def betaLTFinset (m n : ℕ) (α : Type*) [Fintype α] : Finset (Fin n → α) := by
  classical
  exact Finset.univ.filter fun x => x ∈ betaLT m n α

@[simp]
theorem mem_betaLTFinset {α : Type*} [Fintype α] {m n : ℕ} (x : Fin n → α) :
    x ∈ betaLTFinset m n α ↔ x ∈ betaLT m n α := by
  classical
  simp [betaLTFinset]

/-- The cardinality of $\beta_n^n(\alpha)$ equals the falling factorial
$|\alpha|^{\underline{n}}$. -/
theorem card_betaEqFinset_self (n : ℕ) (α : Type*) [Fintype α] :
    #(betaEqFinset n n α) = (Fintype.card α).descFactorial n := by
  classical
  have hcard : #(betaEqFinset n n α) = Fintype.card {x : Fin n → α // Function.Injective x} := by
    symm
    exact Fintype.card_of_subtype (betaEqFinset n n α) fun x => by
      rw [mem_betaEqFinset, mem_betaEq_self_iff_injective]
  have hemb : {x : Fin n → α // Function.Injective x} ≃ (Fin n ↪ α) :=
    ⟨fun x => ⟨x.1, x.2⟩, fun e => ⟨e, e.injective⟩, fun _ => rfl, fun _ => rfl⟩
  rw [hcard, Fintype.card_congr hemb, Fintype.card_embedding_eq, Fintype.card_fin]

/-- The number $s(n, \ell)$ of surjective maps from `Fin n` onto `Fin l`. -/
noncomputable def surjCount (n l : ℕ) : ℕ := by
  classical
  exact #{x : Fin n → Fin l | Function.Surjective x}

/-- The cardinality of $\beta_\ell^n([\ell])$ equals $s(n, \ell)$. -/
theorem card_betaEqFinset_fin (n l : ℕ) :
    #(betaEqFinset l n (Fin l)) = surjCount n l := by
  classical
  have hmem : ∀ x : Fin n → Fin l, x ∈ betaEq l n (Fin l) ↔ Function.Surjective x := fun x => by
    simpa [Fintype.card_fin] using (mem_betaEq_card_iff_surjective (α := Fin l) x)
  simp only [surjCount]
  congr 1
  ext x
  simp [hmem]

/-- $s(n, \ell) = \ell! \cdot S(n, \ell)$ via `Finset.card_filter_surjective`. -/
theorem surjCount_eq_factorial_mul_stirlingSecond (n l : ℕ) :
    surjCount n l = l.factorial * n.stirlingSecond l := by
  classical
  simpa [surjCount, Fintype.card_fin] using
    (Finset.card_filter_surjective (α := Fin n) (β := Fin l))

/-- Explicit alternating binomial formula: for `n ≥ 1`,
$s(n, \ell) = \sum_{j=1}^{\ell} (-1)^{\ell - j} \binom{\ell}{j} j^n$. -/
theorem surjCount_eq_alternating_sum {n : ℕ} (hn : 1 ≤ n) (l : ℕ) :
    (surjCount n l : ℤ) =
      ∑ j ∈ Finset.Icc 1 l, (-1 : ℤ) ^ (l - j) * (l.choose j : ℤ) * (j : ℤ) ^ n := by
  rw [surjCount_eq_factorial_mul_stirlingSecond,
    Nat.factorial_mul_stirlingSecond_eq_alternating_sum]
  have hrange : Finset.range (l + 1) = insert 0 (Finset.Icc 1 l) := by
    ext j
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [hrange, Finset.sum_insert (by simp)]
  have hn0 : n ≠ 0 := by omega
  simp [zero_pow hn0]

end SectionTwoPreliminaries

end Papers.arxiv_1505_02691
