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

public import Cslib.Logics.LinearLogic.CLL.Basic
public import Papers.arxiv_1506_01001.Semantics
import Mathlib.Data.List.Perm.Basic

/-! # Type Assignment and Curry–Howard Correspondence

Formalizes Appendix Section 4.3 of L. G. Meredith, *"Linear Types Can Change the Blockchain"*
(`arXiv:1506.01001`, `main.tex:1071-1125`), connecting Meredith's scripting language to
`Cslib.Logic.CLL`:

1. **Type assignment** (`Typed g Γ S` and `TypedProgram g p AΓ`) parameterized by
   `g : Bool`: `g = false` is pure Classical Linear Logic (Abramsky 1993, §7), while
   `g = true` additionally admits genesis currency axioms `⊢ (c : atom c){}` (`main.tex:500-502`).
2. **Path-renaming invariance (`Typed.renamePath`)**: applying `(-)^l`, `(-)^r`, or any binary
   copy-path `π` preserves typing derivations.
3. **Exact Curry–Howard correspondence**:
   - **Soundness / Erasure (`Typed.toCLLProof`)**: every pure well-typed program (`Typed false`)
     erases to a genuine `Cslib.Logic.CLL.Proof` of its multiset sequent.
   - **Completeness / Extraction (`cllProof_to_typed`)**: every unit-free `Cslib.Logic.CLL.Proof`
     lifts to a well-typed blockchain program (over `Addr ℕ`).
4. **Genesis block typing (`genesisProgram_typed`)**: Meredith's genesis state (`main.tex:918-927`)
   is well-typed under `TypedProgram true`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_1506_01001

open Cslib.Logic.CLL
open Cslib.Logic.CLL.Proposition
open Cslib.Logic.InferenceSystem

/-! ## CLL Duality Equations -/

section CLLDualAPI

variable {Coin : Type*}

theorem cll_dual_atom (c : Coin) : (Proposition.atom c)⫠ = .atomDual c := rfl

theorem cll_dual_atomDual (c : Coin) : (Proposition.atomDual c)⫠ = .atom c := rfl

theorem cll_dual_one : (Proposition.one (Atom := Coin))⫠ = .bot := rfl

theorem cll_dual_bot : (Proposition.bot (Atom := Coin))⫠ = .one := rfl

theorem cll_dual_zero : (Proposition.zero (Atom := Coin))⫠ = .top := rfl

theorem cll_dual_top : (Proposition.top (Atom := Coin))⫠ = .zero := rfl

theorem cll_dual_tensor (A B : Proposition Coin) : (A ⊗ B)⫠ = (A⫠ ⅋ B⫠) := rfl

theorem cll_dual_parr (A B : Proposition Coin) : (A ⅋ B)⫠ = (A⫠ ⊗ B⫠) := rfl

theorem cll_dual_oplus (A B : Proposition Coin) : (A ⊕ B)⫠ = (A⫠ & B⫠) := rfl

theorem cll_dual_with (A B : Proposition Coin) : (A & B)⫠ = (A⫠ ⊕ B⫠) := rfl

theorem cll_dual_bang (A : Proposition Coin) : (!A)⫠ = ʔ(A⫠) := rfl

theorem cll_dual_quest (A : Proposition Coin) : (ʔA)⫠ = !(A⫠) := rfl

end CLLDualAPI

/-! ## Judgment Footprints and Type Assignment (`main.tex:1071-1113`) -/

section Footprints

variable {α Coin : Type*} [DecidableEq α]

/-- All addresses occurring in the exposed expression-type context `Γ`. -/
def ctxAllAddrs (Γ : List (Expr α Coin × Proposition Coin)) : Finset (Addr α) :=
  listExprAllAddrs (Γ.map Prod.fst)

/-- All `!`-box addresses occurring in the exposed expression-type context `Γ`. -/
def ctxBoxAddrs (Γ : List (Expr α Coin × Proposition Coin)) : Finset (Addr α) :=
  listExprBoxAddrs (Γ.map Prod.fst)

/-- Full address footprint of a typing judgment `(Γ, S)`. -/
def judgAllAddrs (Γ : List (Expr α Coin × Proposition Coin)) (S : Multiset (Txn α Coin)) :
    Finset (Addr α) :=
  ctxAllAddrs Γ ∪ multisetAllAddrs S

/-- `!`-box address footprint of a typing judgment `(Γ, S)`. -/
def judgBoxAddrs (Γ : List (Expr α Coin × Proposition Coin)) (S : Multiset (Txn α Coin)) :
    Finset (Addr α) :=
  ctxBoxAddrs Γ ∪ multisetBoxAddrs S

theorem judgAllAddrs_eq (Γ : List (Expr α Coin × Proposition Coin)) (S : Multiset (Txn α Coin)) :
    judgAllAddrs Γ S = ctxAllAddrs Γ ∪ multisetAllAddrs S := by rfl

theorem judgBoxAddrs_eq (Γ : List (Expr α Coin × Proposition Coin)) (S : Multiset (Txn α Coin)) :
    judgBoxAddrs Γ S = ctxBoxAddrs Γ ∪ multisetBoxAddrs S := by rfl

@[simp]
theorem ctxAllAddrs_nil : ctxAllAddrs ([] : List (Expr α Coin × Proposition Coin)) = ∅ := by
  simp [ctxAllAddrs]

@[simp]
theorem ctxBoxAddrs_nil : ctxBoxAddrs ([] : List (Expr α Coin × Proposition Coin)) = ∅ := by
  simp [ctxBoxAddrs]

@[simp]
theorem ctxAllAddrs_cons (p : Expr α Coin × Proposition Coin)
    (Γ : List (Expr α Coin × Proposition Coin)) :
    ctxAllAddrs (p :: Γ) = p.1.allAddrs ∪ ctxAllAddrs Γ := by
  simp [ctxAllAddrs]

@[simp]
theorem ctxBoxAddrs_cons (p : Expr α Coin × Proposition Coin)
    (Γ : List (Expr α Coin × Proposition Coin)) :
    ctxBoxAddrs (p :: Γ) = p.1.boxAddrs ∪ ctxBoxAddrs Γ := by
  simp [ctxBoxAddrs]

@[simp]
theorem ctxAllAddrs_append (Γ Δ : List (Expr α Coin × Proposition Coin)) :
    ctxAllAddrs (Γ ++ Δ) = ctxAllAddrs Γ ∪ ctxAllAddrs Δ := by
  induction Γ with
  | nil => simp
  | cons p Γ ih => simp [ih, Finset.union_assoc]

@[simp]
theorem ctxBoxAddrs_append (Γ Δ : List (Expr α Coin × Proposition Coin)) :
    ctxBoxAddrs (Γ ++ Δ) = ctxBoxAddrs Γ ∪ ctxBoxAddrs Δ := by
  induction Γ with
  | nil => simp
  | cons p Γ ih => simp [ih, Finset.union_assoc]

theorem ctxBoxAddrs_subset_allAddrs (Γ : List (Expr α Coin × Proposition Coin)) :
    ctxBoxAddrs Γ ⊆ ctxAllAddrs Γ :=
  listExprBoxAddrs_subset_allAddrs _

theorem judgBoxAddrs_subset_allAddrs (Γ : List (Expr α Coin × Proposition Coin))
    (S : Multiset (Txn α Coin)) :
    judgBoxAddrs Γ S ⊆ judgAllAddrs Γ S :=
  Finset.union_subset_union (ctxBoxAddrs_subset_allAddrs Γ) (multisetBoxAddrs_subset_allAddrs S)

@[simp]
theorem judgAllAddrs_zero (Γ : List (Expr α Coin × Proposition Coin)) :
    judgAllAddrs Γ (0 : Multiset (Txn α Coin)) = ctxAllAddrs Γ := by
  simp [judgAllAddrs]

@[simp]
theorem judgBoxAddrs_zero (Γ : List (Expr α Coin × Proposition Coin)) :
    judgBoxAddrs Γ (0 : Multiset (Txn α Coin)) = ctxBoxAddrs Γ := by
  simp [judgBoxAddrs]

theorem mem_judgAllAddrs {x : Addr α} {Γ : List (Expr α Coin × Proposition Coin)}
    {S : Multiset (Txn α Coin)} :
    x ∈ judgAllAddrs Γ S ↔ x ∈ ctxAllAddrs Γ ∨ x ∈ multisetAllAddrs S := by
  simp [judgAllAddrs]

theorem mem_judgBoxAddrs {x : Addr α} {Γ : List (Expr α Coin × Proposition Coin)}
    {S : Multiset (Txn α Coin)} :
    x ∈ judgBoxAddrs Γ S ↔ x ∈ ctxBoxAddrs Γ ∨ x ∈ multisetBoxAddrs S := by
  simp [judgBoxAddrs]

theorem ctxAllAddrs_perm {Γ₁ Γ₂ : List (Expr α Coin × Proposition Coin)} (h : Γ₁.Perm Γ₂) :
    ctxAllAddrs Γ₁ = ctxAllAddrs Γ₂ := by
  induction h with
  | nil => rfl
  | cons p _ ih => simp [ih]
  | swap p q l =>
    simp only [ctxAllAddrs_cons, ← Finset.union_assoc]
    rw [Finset.union_comm p.1.allAddrs q.1.allAddrs]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem ctxBoxAddrs_perm {Γ₁ Γ₂ : List (Expr α Coin × Proposition Coin)} (h : Γ₁.Perm Γ₂) :
    ctxBoxAddrs Γ₁ = ctxBoxAddrs Γ₂ := by
  induction h with
  | nil => rfl
  | cons p _ ih => simp [ih]
  | swap p q l =>
    simp only [ctxBoxAddrs_cons, ← Finset.union_assoc]
    rw [Finset.union_comm p.1.boxAddrs q.1.boxAddrs]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

omit [DecidableEq α] in
/-- Rename all addresses in a typed context by appending path `π`. -/
def renamePathCtx (π : List Bool) (Γ : List (Expr α Coin × Proposition Coin)) :
    List (Expr α Coin × Proposition Coin) :=
  Γ.map fun p ↦ (p.1.renamePath π, p.2)

omit [DecidableEq α] in
@[simp]
theorem renamePathCtx_nil (π : List Bool) :
    renamePathCtx π ([] : List (Expr α Coin × Proposition Coin)) = [] := by
  simp [renamePathCtx]

omit [DecidableEq α] in
@[simp]
theorem renamePathCtx_cons (π : List Bool) (p : Expr α Coin × Proposition Coin)
    (Γ : List (Expr α Coin × Proposition Coin)) :
    renamePathCtx π (p :: Γ) = (p.1.renamePath π, p.2) :: renamePathCtx π Γ := by
  simp [renamePathCtx]

omit [DecidableEq α] in
@[simp]
theorem renamePathCtx_append (π : List Bool) (Γ Δ : List (Expr α Coin × Proposition Coin)) :
    renamePathCtx π (Γ ++ Δ) = renamePathCtx π Γ ++ renamePathCtx π Δ := by
  simp [renamePathCtx]

theorem ctxAllAddrs_renamePathCtx (π : List Bool) (Γ : List (Expr α Coin × Proposition Coin)) :
    ctxAllAddrs (renamePathCtx π Γ) = (ctxAllAddrs Γ).image (Addr.renamePath π) := by
  induction Γ with
  | nil => simp
  | cons p Γ ih =>
    simp [ih, Finset.image_union, Expr.allAddrs_renamePath]

theorem ctxBoxAddrs_renamePathCtx (π : List Bool) (Γ : List (Expr α Coin × Proposition Coin)) :
    ctxBoxAddrs (renamePathCtx π Γ) = (ctxBoxAddrs Γ).image (Addr.renamePath π) := by
  induction Γ with
  | nil => simp
  | cons p Γ ih =>
    simp [ih, Finset.image_union, Expr.boxAddrs_renamePath]

theorem judgAllAddrs_renamePath (π : List Bool) (Γ : List (Expr α Coin × Proposition Coin))
    (S : Multiset (Txn α Coin)) :
    judgAllAddrs (renamePathCtx π Γ) (renamePathMultiset π S) =
      (judgAllAddrs Γ S).image (Addr.renamePath π) := by
  simp [judgAllAddrs, ctxAllAddrs_renamePathCtx, multisetAllAddrs_renamePath, Finset.image_union]

theorem judgBoxAddrs_renamePath (π : List Bool) (Γ : List (Expr α Coin × Proposition Coin))
    (S : Multiset (Txn α Coin)) :
    judgBoxAddrs (renamePathCtx π Γ) (renamePathMultiset π S) =
      (judgBoxAddrs Γ S).image (Addr.renamePath π) := by
  simp [judgBoxAddrs, ctxBoxAddrs_renamePathCtx, multisetBoxAddrs_renamePath, Finset.image_union]

theorem ctxAllAddrs_zip_eq (es : List (Expr α Coin)) (Gs : List (Proposition Coin))
    (hlen : es.length = Gs.length) :
    ctxAllAddrs (es.zip Gs) = listExprAllAddrs es := by
  simp only [ctxAllAddrs, List.map_fst_zip (Nat.le_of_eq hlen)]

theorem ctxBoxAddrs_zip_eq (es : List (Expr α Coin)) (Gs : List (Proposition Coin))
    (hlen : es.length = Gs.length) :
    ctxBoxAddrs (es.zip Gs) = listExprBoxAddrs es := by
  simp only [ctxBoxAddrs, List.map_fst_zip (Nat.le_of_eq hlen)]

theorem judgAllAddrs_bang_eq (xs : List (Addr α)) (t : Expr α Coin)
    (es : List (Expr α Coin)) (ts : List (Expr α Coin × Expr α Coin))
    (A : Proposition Coin) (Gs : List (Proposition Coin)) (hlen : es.length = Gs.length) :
    (Expr.bang xs t es ts).allAddrs =
      xs.toFinset ∪ judgAllAddrs ((t, A) :: es.zip (Gs.map Proposition.quest))
        (Multiset.ofList (ts.map Txn.ofPair)) := by
  have hlen' : es.length = (Gs.map Proposition.quest).length := by simpa using hlen
  rw [Expr.allAddrs_bang, judgAllAddrs, ctxAllAddrs_cons, ctxAllAddrs_zip_eq _ _ hlen',
    multisetAllAddrs_ofList_pairs]
  simp only [Finset.union_assoc]

end Footprints

/-! ### Typing Judgment (`main.tex:1079-1113`) -/

/-- Type assignment `⊢ (e₁ : A₁, ..., eₘ : Aₘ){ S }` for Meredith's linear-logic scripting
language (`main.tex:1079-1113`, plus `[Cut]` from §2 `main.tex:486, 531, 605` and `[Exchange]`).
When `allowGenesis = false`, the system is pure Classical Linear Logic (Abramsky 1993, §7);
when `allowGenesis = true`, genesis currency axioms `⊢ (c : atom c){}` are additionally
admitted (`main.tex:500-502`). -/
inductive Typed {α Coin : Type*} [DecidableEq α] (allowGenesis : Bool) :
    List (Expr α Coin × Proposition Coin) → Multiset (Txn α Coin) → Prop where
  /-- `[Axiom]` (`main.tex:1080`): `⊢ (x : A⊥, x : A){}`. -/
  | ax (x : Addr α) (A : Proposition Coin) :
      Typed allowGenesis [(.addr x, A⫠), (.addr x, A)] 0
  /-- Genesis coin axiom (`main.tex:500-502`), available when `allowGenesis = true`. -/
  | genesisCoin (c : Coin) (h : allowGenesis = true) :
      Typed allowGenesis [(.currency c, .atom c)] 0
  /-- Structural exchange permuting the exposed expression-type context. -/
  | exchange {Γ₁ Γ₂ : List (Expr α Coin × Proposition Coin)} {S : Multiset (Txn α Coin)} :
      Γ₁.Perm Γ₂ → Typed allowGenesis Γ₁ S → Typed allowGenesis Γ₂ S
  /-- `[Cut]` / transaction formation (§2 `main.tex:486, 531, 605`). -/
  | cut {t u : Expr α Coin} {A : Proposition Coin}
      {Γ Δ : List (Expr α Coin × Proposition Coin)} {S₁ S₂ : Multiset (Txn α Coin)} :
      Typed allowGenesis ((t, A) :: Γ) S₁ →
      Typed allowGenesis ((u, A⫠) :: Δ) S₂ →
      BoxSafe (judgAllAddrs ((t, A) :: Γ) S₁) (judgBoxAddrs ((t, A) :: Γ) S₁)
        (judgAllAddrs ((u, A⫠) :: Δ) S₂) (judgBoxAddrs ((u, A⫠) :: Δ) S₂) →
      Typed allowGenesis (Γ ++ Δ) (Txn.mk t u ::ₘ (S₁ + S₂))
  /-- `[Tensor]` (`main.tex:1084`). -/
  | tensor {t u : Expr α Coin} {A B : Proposition Coin}
      {Γ Δ : List (Expr α Coin × Proposition Coin)} {S₁ S₂ : Multiset (Txn α Coin)} :
      Typed allowGenesis ((t, A) :: Γ) S₁ →
      Typed allowGenesis ((u, B) :: Δ) S₂ →
      BoxSafe (judgAllAddrs ((t, A) :: Γ) S₁) (judgBoxAddrs ((t, A) :: Γ) S₁)
        (judgAllAddrs ((u, B) :: Δ) S₂) (judgBoxAddrs ((u, B) :: Δ) S₂) →
      Typed allowGenesis ((.tensor t u, A ⊗ B) :: (Γ ++ Δ)) (S₁ + S₂)
  /-- `[Par]` (`main.tex:1088`). -/
  | parr {t u : Expr α Coin} {A B : Proposition Coin}
      {Γ : List (Expr α Coin × Proposition Coin)} {S : Multiset (Txn α Coin)} :
      Typed allowGenesis ((t, A) :: (u, B) :: Γ) S →
      Typed allowGenesis ((.parr t u, A ⅋ B) :: Γ) S
  /-- `[With]` (`main.tex:1092`). -/
  | with {xs : List (Addr α)} {t u : Expr α Coin} {A B : Proposition Coin}
      {esL esR : List (Expr α Coin)} {tsL tsR : List (Expr α Coin × Expr α Coin)}
      {Gs : List (Proposition Coin)} :
      Typed allowGenesis ((t, A) :: esL.zip Gs) (Multiset.ofList (tsL.map Txn.ofPair)) →
      Typed allowGenesis ((u, B) :: esR.zip Gs) (Multiset.ofList (tsR.map Txn.ofPair)) →
      esL.length = Gs.length →
      esR.length = Gs.length →
      xs.length = Gs.length →
      xs.Nodup →
      BoxSafe xs.toFinset ∅
        (judgAllAddrs ((t, A) :: esL.zip Gs) (Multiset.ofList (tsL.map Txn.ofPair)))
        (judgBoxAddrs ((t, A) :: esL.zip Gs) (Multiset.ofList (tsL.map Txn.ofPair))) →
      BoxSafe xs.toFinset ∅
        (judgAllAddrs ((u, B) :: esR.zip Gs) (Multiset.ofList (tsR.map Txn.ofPair)))
        (judgBoxAddrs ((u, B) :: esR.zip Gs) (Multiset.ofList (tsR.map Txn.ofPair))) →
      Typed allowGenesis ((.choose xs t esL tsL u esR tsR, A & B) :: (xs.map Expr.addr).zip Gs) 0
  /-- `[Left]` (`main.tex:1096`). -/
  | inl {t : Expr α Coin} {A B : Proposition Coin}
      {Γ : List (Expr α Coin × Proposition Coin)} {S : Multiset (Txn α Coin)} :
      Typed allowGenesis ((t, A) :: Γ) S →
      Typed allowGenesis ((.inl t, A ⊕ B) :: Γ) S
  /-- `[Right]` (`main.tex:1098`). -/
  | inr {u : Expr α Coin} {A B : Proposition Coin}
      {Γ : List (Expr α Coin × Proposition Coin)} {S : Multiset (Txn α Coin)} :
      Typed allowGenesis ((u, B) :: Γ) S →
      Typed allowGenesis ((.inr u, A ⊕ B) :: Γ) S
  /-- `[Storage]` / dereliction (`main.tex:1102`). -/
  | storage {t : Expr α Coin} {A : Proposition Coin}
      {Γ : List (Expr α Coin × Proposition Coin)} {S : Multiset (Txn α Coin)} :
      Typed allowGenesis ((t, A) :: Γ) S →
      Typed allowGenesis ((.storage t, ʔA) :: Γ) S
  /-- `[Disposal]` / weakening (`main.tex:1104`, repaired CLL weakening; see
  `README.md` `## Formalization Notes`). -/
  | disposal {A : Proposition Coin}
      {Γ : List (Expr α Coin × Proposition Coin)} {S : Multiset (Txn α Coin)} :
      Typed allowGenesis Γ S →
      Typed allowGenesis ((.disposal, ʔA) :: Γ) S
  /-- `[Contraction]` (`main.tex:1108`). -/
  | contraction {t u : Expr α Coin} {A : Proposition Coin}
      {Γ : List (Expr α Coin × Proposition Coin)} {S : Multiset (Txn α Coin)} :
      Typed allowGenesis ((t, ʔA) :: (u, ʔA) :: Γ) S →
      Typed allowGenesis ((.contract t u, ʔA) :: Γ) S
  /-- `[Replication]` / promotion (`main.tex:1112`, repaired CLL promotion without stray `Γ`;
  see `README.md` `## Formalization Notes`). -/
  | replication {xs : List (Addr α)} {t : Expr α Coin} {A : Proposition Coin}
      {es : List (Expr α Coin)} {ts : List (Expr α Coin × Expr α Coin)}
      {Gs : List (Proposition Coin)} :
      Typed allowGenesis ((t, A) :: es.zip (Gs.map Proposition.quest))
        (Multiset.ofList (ts.map Txn.ofPair)) →
      es.length = Gs.length →
      xs.length = Gs.length →
      xs.Nodup →
      PrefixFree ((Expr.bang xs t es ts).allAddrs) →
      Disjoint xs.toFinset
        (judgAllAddrs ((t, A) :: es.zip (Gs.map Proposition.quest))
          (Multiset.ofList (ts.map Txn.ofPair))) →
      Typed allowGenesis
        ((.bang xs t es ts, !A) :: (xs.map Expr.addr).zip (Gs.map Proposition.quest)) 0

/-- Program-level typing judgment `⊢ p : Γ` pairing `p.outputs` 1:1 with types `Γ`. -/
def TypedProgram {α Coin : Type*} [DecidableEq α] (allowGenesis : Bool)
    (p : Program α Coin) (Γ : List (Proposition Coin)) : Prop :=
  p.outputs.length = Γ.length ∧ Typed allowGenesis (p.outputs.zip Γ) p.txns

theorem TypedProgram.intro {α Coin : Type*} [DecidableEq α] {g : Bool}
    {p : Program α Coin} {Γ : List (Proposition Coin)}
    (hlen : p.outputs.length = Γ.length) (ht : Typed g (p.outputs.zip Γ) p.txns) :
    TypedProgram g p Γ :=
  ⟨hlen, ht⟩

theorem TypedProgram.length_eq {α Coin : Type*} [DecidableEq α] {g : Bool}
    {p : Program α Coin} {Γ : List (Proposition Coin)} (h : TypedProgram g p Γ) :
    p.outputs.length = Γ.length := h.1

theorem TypedProgram.typed {α Coin : Type*} [DecidableEq α] {g : Bool}
    {p : Program α Coin} {Γ : List (Proposition Coin)} (h : TypedProgram g p Γ) :
    Typed g (p.outputs.zip Γ) p.txns := h.2

/-! ## Path-Renaming Invariance (`Typed.renamePath`) -/

section RenamingInvariance

variable {α Coin : Type*} [DecidableEq α]

omit [DecidableEq α] in
private theorem zip_renamePath_eq (π : List Bool) (es : List (Expr α Coin))
    (Gs : List (Proposition Coin)) :
    (es.map (Expr.renamePath π)).zip Gs = renamePathCtx π (es.zip Gs) := by
  induction es generalizing Gs with
  | nil => simp
  | cons e es ih =>
    cases Gs with
    | nil => simp
    | cons G Gs => simp [ih]

omit [DecidableEq α] in
private theorem map_ofPair_renamePath (π : List Bool) (ts : List (Expr α Coin × Expr α Coin)) :
    Multiset.ofList ((ts.map fun p ↦ (p.1.renamePath π, p.2.renamePath π)).map Txn.ofPair) =
      renamePathMultiset π (Multiset.ofList (ts.map Txn.ofPair)) := by
  induction ts with
  | nil => simp
  | cons p ts ih =>
    cases p with
    | mk a b =>
      simp only [List.map_cons, Txn.ofPair_mk, ← Multiset.cons_coe, renamePathMultiset_cons,
        Txn.renamePath_mk, ih]

private theorem list_toFinset_map_addr (π : List Bool) (xs : List (Addr α)) :
    (xs.map (Addr.renamePath π)).toFinset = xs.toFinset.image (Addr.renamePath π) := by
  ext y
  simp

/-- Any typing derivation is preserved under path-renaming `π` (and in particular `(-)^l`
and `(-)^r`). -/
theorem Typed.renamePath {g : Bool} {Γ : List (Expr α Coin × Proposition Coin)}
    {S : Multiset (Txn α Coin)} (h : Typed g Γ S) (π : List Bool) :
    Typed g (renamePathCtx π Γ) (renamePathMultiset π S) := by
  induction h with
  | ax x A =>
    simpa [renamePathCtx] using Typed.ax (allowGenesis := g) (x.renamePath π) A
  | genesisCoin c hg =>
    simpa [renamePathCtx] using Typed.genesisCoin c hg
  | exchange hperm _ ih =>
    exact Typed.exchange (hperm.map _) ih
  | @cut t u A Γ Δ S₁ S₂ _ _ hsafe ih₁ ih₂ =>
    have hsafe' := hsafe.image_renamePath π
    rw [← judgAllAddrs_renamePath, ← judgBoxAddrs_renamePath,
      ← judgAllAddrs_renamePath, ← judgBoxAddrs_renamePath] at hsafe'
    have hres := Typed.cut ih₁ ih₂ hsafe'
    simpa [renamePathCtx] using hres
  | @tensor t u A B Γ Δ S₁ S₂ _ _ hsafe ih₁ ih₂ =>
    have hsafe' := hsafe.image_renamePath π
    rw [← judgAllAddrs_renamePath, ← judgBoxAddrs_renamePath,
      ← judgAllAddrs_renamePath, ← judgBoxAddrs_renamePath] at hsafe'
    have hres := Typed.tensor ih₁ ih₂ hsafe'
    simpa [renamePathCtx] using hres
  | parr _ ih =>
    simpa [renamePathCtx] using Typed.parr ih
  | @«with» xs t u A B esL esR tsL tsR Gs _ _ hlenL hlenR hlenx hnd hsafeL hsafeR ihL ihR =>
    have ihL' : Typed g ((t.renamePath π, A) :: (esL.map (Expr.renamePath π)).zip Gs)
        (Multiset.ofList ((tsL.map fun p ↦ (p.1.renamePath π, p.2.renamePath π)).map
          Txn.ofPair)) := by
      rwa [renamePathCtx_cons, ← zip_renamePath_eq, ← map_ofPair_renamePath] at ihL
    have ihR' : Typed g ((u.renamePath π, B) :: (esR.map (Expr.renamePath π)).zip Gs)
        (Multiset.ofList ((tsR.map fun p ↦ (p.1.renamePath π, p.2.renamePath π)).map
          Txn.ofPair)) := by
      rwa [renamePathCtx_cons, ← zip_renamePath_eq, ← map_ofPair_renamePath] at ihR
    have hnd' : (xs.map (Addr.renamePath π)).Nodup :=
      hnd.map (Addr.renamePath_injective π)
    have hsafeL' := hsafeL.image_renamePath π
    rw [← list_toFinset_map_addr, Finset.image_empty, ← judgAllAddrs_renamePath,
      ← judgBoxAddrs_renamePath, renamePathCtx_cons, ← zip_renamePath_eq,
      ← map_ofPair_renamePath] at hsafeL'
    have hsafeR' := hsafeR.image_renamePath π
    rw [← list_toFinset_map_addr, Finset.image_empty, ← judgAllAddrs_renamePath,
      ← judgBoxAddrs_renamePath, renamePathCtx_cons, ← zip_renamePath_eq,
      ← map_ofPair_renamePath] at hsafeR'
    have hres := Typed.with ihL' ihR' (by simpa using hlenL) (by simpa using hlenR)
      (by simpa using hlenx) hnd' hsafeL' hsafeR'
    have hmap_xs : ((xs.map (Addr.renamePath π)).map (Expr.addr (Coin := Coin))).zip Gs =
        renamePathCtx π ((xs.map Expr.addr).zip Gs) := by
      rw [← zip_renamePath_eq, List.map_map, List.map_map]
      simp [Function.comp_def]
    rw [renamePathCtx_cons, Expr.renamePath_choose, renamePathMultiset_zero, ← hmap_xs]
    exact hres
  | inl _ ih => simpa [renamePathCtx] using Typed.inl ih
  | inr _ ih => simpa [renamePathCtx] using Typed.inr ih
  | storage _ ih => simpa [renamePathCtx] using Typed.storage ih
  | disposal _ ih => simpa [renamePathCtx] using Typed.disposal ih
  | contraction _ ih => simpa [renamePathCtx] using Typed.contraction ih
  | @replication xs t A es ts Gs _ hlene hlenx hnd hpf hdisj ih =>
    have ih' : Typed g ((t.renamePath π, A) ::
          (es.map (Expr.renamePath π)).zip (Gs.map Proposition.quest))
        (Multiset.ofList ((ts.map fun p ↦ (p.1.renamePath π, p.2.renamePath π)).map
          Txn.ofPair)) := by
      rwa [renamePathCtx_cons, ← zip_renamePath_eq, ← map_ofPair_renamePath] at ih
    have hnd' : (xs.map (Addr.renamePath π)).Nodup :=
      hnd.map (Addr.renamePath_injective π)
    have hpf' : PrefixFree ((Expr.bang (xs.map (Addr.renamePath π)) (t.renamePath π)
        (es.map (Expr.renamePath π))
        (ts.map fun p ↦ (p.1.renamePath π, p.2.renamePath π))).allAddrs) := by
      rw [← Expr.renamePath_bang, Expr.allAddrs_renamePath]
      exact hpf.image_renamePath π
    have hdisj' : Disjoint (xs.map (Addr.renamePath π)).toFinset
        (judgAllAddrs ((t.renamePath π, A) ::
            (es.map (Expr.renamePath π)).zip (Gs.map Proposition.quest))
          (Multiset.ofList ((ts.map fun p ↦ (p.1.renamePath π, p.2.renamePath π)).map
            Txn.ofPair))) := by
      rw [list_toFinset_map_addr, zip_renamePath_eq, ← renamePathCtx_cons π (t, A),
        map_ofPair_renamePath, judgAllAddrs_renamePath]
      rw [Finset.disjoint_left]
      intro z hz₁ hz₂
      rcases Finset.mem_image.mp hz₁ with ⟨x, hx, rfl⟩
      rcases Finset.mem_image.mp hz₂ with ⟨y, hy, hyx⟩
      have := Addr.renamePath_injective π hyx
      subst this
      exact Finset.disjoint_left.mp hdisj hx hy
    have hres := Typed.replication ih' (by simpa using hlene) (by simpa using hlenx)
      hnd' hpf' hdisj'
    have hmap_xs : ((xs.map (Addr.renamePath π)).map (Expr.addr (Coin := Coin))).zip
        (Gs.map Proposition.quest) =
        renamePathCtx π ((xs.map Expr.addr).zip (Gs.map Proposition.quest)) := by
      rw [← zip_renamePath_eq, List.map_map, List.map_map]
      simp [Function.comp_def]
    rw [renamePathCtx_cons, Expr.renamePath_bang, renamePathMultiset_zero, ← hmap_xs]
    exact hres

end RenamingInvariance

/-! ## Curry–Howard Correspondence with `Cslib.Logic.CLL.Proof` -/

section CurryHoward

variable {α Coin : Type*} [DecidableEq α]

private theorem allQuest_cons (a : Proposition Coin) (Γ : Sequent Coin) :
    Sequent.allQuest (a ::ₘ Γ) = ((a matches ʔ_) && Sequent.allQuest Γ) := by
  change ((a ::ₘ Γ).map (· matches ʔ_)).fold Bool.and true =
    ((a matches ʔ_) && (Γ.map (· matches ʔ_)).fold Bool.and true)
  rw [Multiset.map_cons, Multiset.fold_cons_left]

private theorem allQuest_ofList_map_quest (Gs : List (Proposition Coin)) :
    Sequent.allQuest (Multiset.ofList (Gs.map Proposition.quest)) = true := by
  induction Gs with
  | nil => rfl
  | cons G Gs ih =>
    rw [List.map_cons, ← Multiset.cons_coe, allQuest_cons]
    exact ih

/-- **Curry–Howard Soundness / Erasure**: every pure well-typed blockchain scripting program
(`Typed false Γ S`) erases to a genuine `Cslib.Logic.CLL.Proof` of its sequent of types. -/
theorem Typed.toCLLProof {Γ : List (Expr α Coin × Proposition Coin)}
    {S : Multiset (Txn α Coin)} (h : Typed false Γ S) :
    Nonempty (⇓(Multiset.ofList (Γ.map Prod.snd))) := by
  induction h with
  | ax _ A =>
    refine ⟨Proof.rwConclusion ?_ (Proof.ax' (a := A))⟩
    simp [← Multiset.cons_coe]
  | genesisCoin _ hg => cases hg
  | exchange hperm _ ih =>
    obtain ⟨p⟩ := ih
    have heq : Multiset.ofList (List.map Prod.snd _) = Multiset.ofList (List.map Prod.snd _) :=
      Multiset.coe_eq_coe.mpr (hperm.map Prod.snd)
    exact ⟨Proof.rwConclusion heq p⟩
  | @cut _ _ A Γ Δ _ _ _ _ _ ih₁ ih₂ =>
    obtain ⟨p₁⟩ := ih₁
    obtain ⟨p₂⟩ := ih₂
    have p₁' : ⇓(A ::ₘ Multiset.ofList (Γ.map Prod.snd)) :=
      Proof.rwConclusion (by simp [← Multiset.cons_coe]) p₁
    have p₂' : ⇓(A⫠ ::ₘ Multiset.ofList (Δ.map Prod.snd)) :=
      Proof.rwConclusion (by simp [← Multiset.cons_coe]) p₂
    exact ⟨Proof.rwConclusion (by simp) (Proof.cut p₁' p₂')⟩
  | @tensor _ _ A B Γ Δ _ _ _ _ _ ih₁ ih₂ =>
    obtain ⟨p₁⟩ := ih₁
    obtain ⟨p₂⟩ := ih₂
    have p₁' : ⇓(A ::ₘ Multiset.ofList (Γ.map Prod.snd)) :=
      Proof.rwConclusion (by simp [← Multiset.cons_coe]) p₁
    have p₂' : ⇓(B ::ₘ Multiset.ofList (Δ.map Prod.snd)) :=
      Proof.rwConclusion (by simp [← Multiset.cons_coe]) p₂
    exact ⟨Proof.rwConclusion (by simp [← Multiset.cons_coe]) (Proof.tensor p₁' p₂')⟩
  | @parr _ _ A B Γ _ _ ih =>
    obtain ⟨p⟩ := ih
    have p' : ⇓(A ::ₘ B ::ₘ Multiset.ofList (Γ.map Prod.snd)) :=
      Proof.rwConclusion (by simp [← Multiset.cons_coe]) p
    exact ⟨Proof.rwConclusion (by simp [← Multiset.cons_coe]) (Proof.parr p')⟩
  | @«with» xs t u A B esL esR tsL tsR Gs _ _ hlenL hlenR hlenx _ _ _ ihL ihR =>
    obtain ⟨pL⟩ := ihL
    obtain ⟨pR⟩ := ihR
    have hL' : (esL.zip Gs).map Prod.snd = Gs := List.map_snd_zip (Nat.le_of_eq hlenL.symm)
    have hR' : (esR.zip Gs).map Prod.snd = Gs := List.map_snd_zip (Nat.le_of_eq hlenR.symm)
    have hx' : ((xs.map (Expr.addr (Coin := Coin))).zip Gs).map Prod.snd = Gs :=
      List.map_snd_zip (by simpa using Nat.le_of_eq hlenx.symm)
    have pL' : ⇓(A ::ₘ Multiset.ofList Gs) :=
      Proof.rwConclusion (by simp [hL', ← Multiset.cons_coe]) pL
    have pR' : ⇓(B ::ₘ Multiset.ofList Gs) :=
      Proof.rwConclusion (by simp [hR', ← Multiset.cons_coe]) pR
    exact ⟨Proof.rwConclusion (by simp [hx', ← Multiset.cons_coe]) (Proof.with pL' pR')⟩
  | @inl _ A B Γ _ _ ih =>
    obtain ⟨p⟩ := ih
    have p' : ⇓(A ::ₘ Multiset.ofList (Γ.map Prod.snd)) :=
      Proof.rwConclusion (by simp [← Multiset.cons_coe]) p
    exact ⟨Proof.rwConclusion (by simp [← Multiset.cons_coe]) (Proof.oplus₁ (b := B) p')⟩
  | @inr _ A B Γ _ _ ih =>
    obtain ⟨p⟩ := ih
    have p' : ⇓(B ::ₘ Multiset.ofList (Γ.map Prod.snd)) :=
      Proof.rwConclusion (by simp [← Multiset.cons_coe]) p
    exact ⟨Proof.rwConclusion (by simp [← Multiset.cons_coe]) (Proof.oplus₂ (a := A) p')⟩
  | @storage _ A Γ _ _ ih =>
    obtain ⟨p⟩ := ih
    have p' : ⇓(A ::ₘ Multiset.ofList (Γ.map Prod.snd)) :=
      Proof.rwConclusion (by simp [← Multiset.cons_coe]) p
    exact ⟨Proof.rwConclusion (by simp [← Multiset.cons_coe]) (Proof.quest p')⟩
  | @disposal A Γ _ _ ih =>
    obtain ⟨p⟩ := ih
    exact ⟨Proof.rwConclusion (by simp [← Multiset.cons_coe]) (Proof.weaken (a := A) p)⟩
  | @contraction _ _ A Γ _ _ ih =>
    obtain ⟨p⟩ := ih
    have p' : ⇓(ʔA ::ₘ ʔA ::ₘ Multiset.ofList (Γ.map Prod.snd)) :=
      Proof.rwConclusion (by simp [← Multiset.cons_coe]) p
    exact ⟨Proof.rwConclusion (by simp [← Multiset.cons_coe]) (Proof.contract p')⟩
  | @replication xs t A es ts Gs _ hlene hlenx _ _ _ ih =>
    obtain ⟨p⟩ := ih
    have he' : (es.zip (Gs.map Proposition.quest)).map Prod.snd = Gs.map Proposition.quest :=
      List.map_snd_zip (by simpa using Nat.le_of_eq hlene.symm)
    have hx' : ((xs.map (Expr.addr (Coin := Coin))).zip (Gs.map Proposition.quest)).map Prod.snd =
        Gs.map Proposition.quest :=
      List.map_snd_zip (by simpa using Nat.le_of_eq hlenx.symm)
    have p' : ⇓(A ::ₘ Multiset.ofList (Gs.map Proposition.quest)) :=
      Proof.rwConclusion (by simp [he', ← Multiset.cons_coe]) p
    exact ⟨Proof.rwConclusion (by simp [hx', ← Multiset.cons_coe])
      (Proof.bang (allQuest_ofList_map_quest Gs) p')⟩

/-- Predicate identifying unit-free `Cslib.Logic.CLL.Proof` derivations (the fragment
corresponding to Meredith's scripting language grammar `main.tex:869-882`, without the
multiplicative/additive units `1, ⊥, ⊤, 0`). -/
def isUnitFree {Γ : Sequent Coin} : ⇓Γ → Prop
  | .ax => True
  | .cut p q => isUnitFree p ∧ isUnitFree q
  | .one => False
  | .bot _ => False
  | .parr p => isUnitFree p
  | .tensor p q => isUnitFree p ∧ isUnitFree q
  | .oplus₁ p => isUnitFree p
  | .oplus₂ p => isUnitFree p
  | .with p q => isUnitFree p ∧ isUnitFree q
  | .top => False
  | .quest p => isUnitFree p
  | .weaken p => isUnitFree p
  | .contract p => isUnitFree p
  | .bang _ p => isUnitFree p

private def freshAddrs (start n : ℕ) : List (Addr ℕ) :=
  (List.range n).map fun i ↦ Addr.ofBase (start + i)

private theorem freshAddrs_length (start n : ℕ) : (freshAddrs start n).length = n := by
  simp [freshAddrs]

private theorem freshAddrs_nodup (start n : ℕ) : (freshAddrs start n).Nodup := by
  unfold freshAddrs
  refine List.nodup_range.map ?_
  intro i j h
  have := congrArg Addr.base h
  simp only [Addr.ofBase_base] at this
  omega

private theorem mem_freshAddrs_range {start n : ℕ} {x : Addr ℕ}
    (hx : x ∈ freshAddrs start n) :
    start ≤ x.base ∧ x.base < start + n ∧ x.path = [] := by
  simp only [freshAddrs, List.mem_map, List.mem_range] at hx
  obtain ⟨i, hi, rfl⟩ := hx
  exact ⟨by simp, by simp; omega, by simp⟩

private theorem multiset_eq_ofList_map_quest {Γ : Sequent Coin}
    (h : Sequent.allQuest Γ = true) :
    ∃ Gs : List (Proposition Coin), Γ = Multiset.ofList (Gs.map Proposition.quest) := by
  induction Γ using Multiset.induction_on with
  | empty => exact ⟨[], rfl⟩
  | cons a Γ ih =>
    rw [allQuest_cons, Bool.and_eq_true] at h
    rcases h with ⟨ha, hΓ⟩
    cases a with
    | quest A =>
      obtain ⟨Gs, rfl⟩ := ih hΓ
      exact ⟨A :: Gs, by simp⟩
    | _ => simp at ha

private theorem lift_perm_context_aux {Γ : List (Expr ℕ Coin × Proposition Coin)}
    {As Bs : List (Proposition Coin)} (hmap : Γ.map Prod.snd = As) (h : As.Perm Bs) :
    ∃ Γ' : List (Expr ℕ Coin × Proposition Coin), Γ.Perm Γ' ∧ Γ'.map Prod.snd = Bs := by
  induction h generalizing Γ with
  | nil =>
    cases Γ with
    | nil => exact ⟨[], .nil, rfl⟩
    | cons _ _ => simp at hmap
  | cons a _ ih =>
    cases Γ with
    | nil => simp at hmap
    | cons p Γ =>
      simp only [List.map_cons, List.cons.injEq] at hmap
      rcases hmap with ⟨hp, hΓ⟩
      obtain ⟨Γ', hperm, hmap'⟩ := ih hΓ
      exact ⟨p :: Γ', hperm.cons p, by simp [hp, hmap']⟩
  | swap a b l =>
    cases Γ with
    | nil => simp at hmap
    | cons p Γ =>
      cases Γ with
      | nil => simp at hmap
      | cons q Γ =>
        simp only [List.map_cons, List.cons.injEq] at hmap
        rcases hmap with ⟨hp, hq, hΓ⟩
        exact ⟨q :: p :: Γ, .swap q p Γ, by simp [hp, hq, hΓ]⟩
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨Γ₁, hp₁, hm₁⟩ := ih₁ hmap
    obtain ⟨Γ₂, hp₂, hm₂⟩ := ih₂ hm₁
    exact ⟨Γ₂, hp₁.trans hp₂, hm₂⟩

private theorem lift_perm_context {Γ : List (Expr ℕ Coin × Proposition Coin)}
    {As : List (Proposition Coin)} (h : (Γ.map Prod.snd).Perm As) :
    ∃ Γ' : List (Expr ℕ Coin × Proposition Coin), Γ.Perm Γ' ∧ Γ'.map Prod.snd = As :=
  lift_perm_context_aux rfl h

private theorem list_eq_zip_map_fst {α β : Type*} (l : List (α × β)) (bs : List β)
    (h : l.map Prod.snd = bs) : l = (l.map Prod.fst).zip bs := by
  induction l generalizing bs with
  | nil =>
    cases bs with
    | nil => rfl
    | cons _ _ => simp at h
  | cons p l ih =>
    cases bs with
    | nil => simp at h
    | cons b bs =>
      simp only [List.map_cons, List.cons.injEq] at h
      rcases h with ⟨rfl, hl⟩
      simp only [List.map_cons, List.zip_cons_cons, List.cons.injEq, true_and]
      exact ih bs hl

private theorem multiset_exists_ofList_ofPair {α Coin : Type*} (S : Multiset (Txn α Coin)) :
    ∃ ts : List (Expr α Coin × Expr α Coin), S = Multiset.ofList (ts.map Txn.ofPair) := by
  induction S using Quot.ind with
  | _ l =>
    refine ⟨l.map Txn.toPair, ?_⟩
    have hmap : (l.map Txn.toPair).map Txn.ofPair = l := by
      simp [List.map_map, Function.comp_def]
    rw [hmap]
    rfl

private theorem boxSafe_of_lt_range {A₁ B₁ A₂ B₂ : Finset (Addr ℕ)} {k : ℕ}
    (hB₁ : B₁ ⊆ A₁) (hB₂ : B₂ ⊆ A₂)
    (h₁ : ∀ x ∈ A₁, x.base < k) (h₂ : ∀ x ∈ A₂, k ≤ x.base) :
    BoxSafe A₁ B₁ A₂ B₂ := by
  refine BoxSafe.of_disjoint_bases hB₁ hB₂ ?_
  rw [Finset.disjoint_left]
  intro b hb₁ hb₂
  rcases Finset.mem_image.mp hb₁ with ⟨x, hx, rfl⟩
  rcases Finset.mem_image.mp hb₂ with ⟨y, hy, hyx⟩
  have hlt := h₁ x hx
  have hge := h₂ y hy
  omega

private theorem cllProof_to_typed_aux {Γ : Sequent Coin} (p : ⇓Γ) (huf : isUnitFree p)
    (start : ℕ) :
    ∃ (Γ' : List (Expr ℕ Coin × Proposition Coin)) (S : Multiset (Txn ℕ Coin)) (next : ℕ),
      start ≤ next ∧
      Typed false Γ' S ∧
      Multiset.ofList (Γ'.map Prod.snd) = Γ ∧
      (∀ x ∈ judgAllAddrs Γ' S, start ≤ x.base ∧ x.base < next ∧ x.path = []) := by
  induction p generalizing start with
  | @ax a =>
    refine ⟨[(.addr (Addr.ofBase start), a⫠), (.addr (Addr.ofBase start), a)], 0, start + 1,
      by omega, Typed.ax (Addr.ofBase start) a, ?_, ?_⟩
    · simp only [List.map_cons, List.map_nil, ← Multiset.cons_coe, Multiset.coe_nil]
      exact Multiset.pair_comm (a⫠) a
    · intro x hx
      simp only [judgAllAddrs, ctxAllAddrs_cons, ctxAllAddrs_nil, multisetAllAddrs_zero,
        Expr.allAddrs_addr, Finset.union_empty, Finset.union_idempotent,
        Finset.mem_singleton] at hx
      subst hx
      exact ⟨by simp, by simp, by simp⟩
  | @cut a Γ₁ Γ₂ p₁ p₂ ih₁ ih₂ =>
    rcases huf with ⟨huf₁, huf₂⟩
    obtain ⟨Γ₁', S₁, mid, hle₁, ht₁, hm₁, hr₁⟩ := ih₁ huf₁ start
    obtain ⟨Γ₂', S₂, next, hle₂, ht₂, hm₂, hr₂⟩ := ih₂ huf₂ mid
    induction Γ₁ using Quot.ind with
    | _ As₁ =>
      induction Γ₂ using Quot.ind with
      | _ As₂ =>
        have hperm₁ : (Γ₁'.map Prod.snd).Perm (a :: As₁) := by
          apply Multiset.coe_eq_coe.mp
          simpa [← Multiset.cons_coe] using hm₁
        obtain ⟨Γ₁'', hp₁, hmap₁⟩ := lift_perm_context hperm₁
        cases Γ₁'' with
        | nil => simp at hmap₁
        | cons hd₁ tl₁ =>
          simp only [List.map_cons, List.cons.injEq] at hmap₁
          rcases hmap₁ with ⟨h1eq, htl₁⟩
          have hperm₂ : (Γ₂'.map Prod.snd).Perm (a⫠ :: As₂) := by
            apply Multiset.coe_eq_coe.mp
            simpa [← Multiset.cons_coe] using hm₂
          obtain ⟨Γ₂'', hp₂, hmap₂⟩ := lift_perm_context hperm₂
          cases Γ₂'' with
          | nil => simp at hmap₂
          | cons hd₂ tl₂ =>
            simp only [List.map_cons, List.cons.injEq] at hmap₂
            rcases hmap₂ with ⟨h2eq, htl₂⟩
            have hhd₁ : hd₁ = (hd₁.1, a) := by cases hd₁; cases h1eq; rfl
            have hhd₂ : hd₂ = (hd₂.1, a⫠) := by cases hd₂; cases h2eq; rfl
            have ht₁' : Typed false ((hd₁.1, a) :: tl₁) S₁ := by
              rw [← hhd₁]; exact Typed.exchange hp₁ ht₁
            have ht₂' : Typed false ((hd₂.1, a⫠) :: tl₂) S₂ := by
              rw [← hhd₂]; exact Typed.exchange hp₂ ht₂
            have haddr₁ : judgAllAddrs ((hd₁.1, a) :: tl₁) S₁ = judgAllAddrs Γ₁' S₁ := by
              rw [← hhd₁]; simp [judgAllAddrs, ctxAllAddrs_perm hp₁]
            have haddr₂ : judgAllAddrs ((hd₂.1, a⫠) :: tl₂) S₂ = judgAllAddrs Γ₂' S₂ := by
              rw [← hhd₂]; simp [judgAllAddrs, ctxAllAddrs_perm hp₂]
            have hsafe : BoxSafe
                (judgAllAddrs ((hd₁.1, a) :: tl₁) S₁)
                (judgBoxAddrs ((hd₁.1, a) :: tl₁) S₁)
                (judgAllAddrs ((hd₂.1, a⫠) :: tl₂) S₂)
                (judgBoxAddrs ((hd₂.1, a⫠) :: tl₂) S₂) := by
              refine boxSafe_of_lt_range (k := mid)
                (judgBoxAddrs_subset_allAddrs _ _) (judgBoxAddrs_subset_allAddrs _ _) ?_ ?_
              · intro x hx
                rw [haddr₁] at hx
                exact (hr₁ x hx).2.1
              · intro x hx
                rw [haddr₂] at hx
                exact (hr₂ x hx).1
            refine ⟨tl₁ ++ tl₂, Txn.mk hd₁.1 hd₂.1 ::ₘ (S₁ + S₂), next, le_trans hle₁ hle₂,
              Typed.cut ht₁' ht₂' hsafe, ?_, ?_⟩
            · simp [htl₁, htl₂]
            · intro x hx
              simp only [judgAllAddrs, ctxAllAddrs_append, multisetAllAddrs_cons,
                multisetAllAddrs_add, Txn.allAddrs_mk, Finset.mem_union] at hx
              have hx' : x ∈ judgAllAddrs ((hd₁.1, a) :: tl₁) S₁ ∨
                  x ∈ judgAllAddrs ((hd₂.1, a⫠) :: tl₂) S₂ := by
                simp only [judgAllAddrs, ctxAllAddrs_cons, Finset.mem_union]
                tauto
              rcases hx' with hx₁ | hx₂
              · rw [haddr₁] at hx₁
                obtain ⟨h1, h2, h3⟩ := hr₁ x hx₁
                exact ⟨h1, lt_of_lt_of_le h2 hle₂, h3⟩
              · rw [haddr₂] at hx₂
                obtain ⟨h1, h2, h3⟩ := hr₂ x hx₂
                exact ⟨le_trans hle₁ h1, h2, h3⟩
  | one => cases huf
  | bot _ => cases huf
  | @parr a b Δ p ih =>
    obtain ⟨Γ', S, next, hle, ht, hm, hr⟩ := ih huf start
    induction Δ using Quot.ind with
    | _ As =>
      have hperm : (Γ'.map Prod.snd).Perm (a :: b :: As) := by
        apply Multiset.coe_eq_coe.mp
        simpa [← Multiset.cons_coe] using hm
      obtain ⟨Γ'', hp, hmap⟩ := lift_perm_context hperm
      cases Γ'' with
      | nil => simp at hmap
      | cons hd₁ tl =>
        cases tl with
        | nil => simp at hmap
        | cons hd₂ tl =>
          simp only [List.map_cons, List.cons.injEq] at hmap
          rcases hmap with ⟨rfl, rfl, htl⟩
          have ht' : Typed false ((hd₁.1, hd₁.2) :: (hd₂.1, hd₂.2) :: tl) S :=
            Typed.exchange hp ht
          refine ⟨(.parr hd₁.1 hd₂.1, hd₁.2 ⅋ hd₂.2) :: tl, S, next, hle, Typed.parr ht', ?_, ?_⟩
          · simp [htl]
          · intro x hx
            apply hr
            have haddr : judgAllAddrs ((.parr hd₁.1 hd₂.1, hd₁.2 ⅋ hd₂.2) :: tl) S =
                judgAllAddrs Γ' S := by
              rw [judgAllAddrs, judgAllAddrs, ctxAllAddrs_perm hp]
              simp [Expr.allAddrs_parr, Finset.union_assoc]
            rwa [haddr] at hx
  | @tensor a Γ₁ b Γ₂ p₁ p₂ ih₁ ih₂ =>
    rcases huf with ⟨huf₁, huf₂⟩
    obtain ⟨Γ₁', S₁, mid, hle₁, ht₁, hm₁, hr₁⟩ := ih₁ huf₁ start
    obtain ⟨Γ₂', S₂, next, hle₂, ht₂, hm₂, hr₂⟩ := ih₂ huf₂ mid
    induction Γ₁ using Quot.ind with
    | _ As₁ =>
      induction Γ₂ using Quot.ind with
      | _ As₂ =>
        have hperm₁ : (Γ₁'.map Prod.snd).Perm (a :: As₁) := by
          apply Multiset.coe_eq_coe.mp
          simpa [← Multiset.cons_coe] using hm₁
        obtain ⟨Γ₁'', hp₁, hmap₁⟩ := lift_perm_context hperm₁
        cases Γ₁'' with
        | nil => simp at hmap₁
        | cons hd₁ tl₁ =>
          simp only [List.map_cons, List.cons.injEq] at hmap₁
          rcases hmap₁ with ⟨rfl, htl₁⟩
          have hperm₂ : (Γ₂'.map Prod.snd).Perm (b :: As₂) := by
            apply Multiset.coe_eq_coe.mp
            simpa [← Multiset.cons_coe] using hm₂
          obtain ⟨Γ₂'', hp₂, hmap₂⟩ := lift_perm_context hperm₂
          cases Γ₂'' with
          | nil => simp at hmap₂
          | cons hd₂ tl₂ =>
            simp only [List.map_cons, List.cons.injEq] at hmap₂
            rcases hmap₂ with ⟨rfl, htl₂⟩
            have ht₁' : Typed false ((hd₁.1, hd₁.2) :: tl₁) S₁ :=
              Typed.exchange hp₁ ht₁
            have ht₂' : Typed false ((hd₂.1, hd₂.2) :: tl₂) S₂ :=
              Typed.exchange hp₂ ht₂
            have haddr₁ : judgAllAddrs ((hd₁.1, hd₁.2) :: tl₁) S₁ = judgAllAddrs Γ₁' S₁ := by
              simp [judgAllAddrs, ctxAllAddrs_perm hp₁]
            have haddr₂ : judgAllAddrs ((hd₂.1, hd₂.2) :: tl₂) S₂ = judgAllAddrs Γ₂' S₂ := by
              simp [judgAllAddrs, ctxAllAddrs_perm hp₂]
            have hsafe : BoxSafe
                (judgAllAddrs ((hd₁.1, hd₁.2) :: tl₁) S₁)
                (judgBoxAddrs ((hd₁.1, hd₁.2) :: tl₁) S₁)
                (judgAllAddrs ((hd₂.1, hd₂.2) :: tl₂) S₂)
                (judgBoxAddrs ((hd₂.1, hd₂.2) :: tl₂) S₂) := by
              refine boxSafe_of_lt_range (k := mid)
                (judgBoxAddrs_subset_allAddrs _ _) (judgBoxAddrs_subset_allAddrs _ _) ?_ ?_
              · intro x hx; rw [haddr₁] at hx; exact (hr₁ x hx).2.1
              · intro x hx; rw [haddr₂] at hx; exact (hr₂ x hx).1
            refine ⟨(.tensor hd₁.1 hd₂.1, hd₁.2 ⊗ hd₂.2) :: (tl₁ ++ tl₂), S₁ + S₂, next,
              le_trans hle₁ hle₂, Typed.tensor ht₁' ht₂' hsafe, ?_, ?_⟩
            · simp [htl₁, htl₂]
            · intro x hx
              simp only [judgAllAddrs, ctxAllAddrs_cons, ctxAllAddrs_append, Expr.allAddrs_tensor,
                multisetAllAddrs_add, Finset.mem_union] at hx
              have hx' : x ∈ judgAllAddrs ((hd₁.1, hd₁.2) :: tl₁) S₁ ∨
                  x ∈ judgAllAddrs ((hd₂.1, hd₂.2) :: tl₂) S₂ := by
                simp only [judgAllAddrs, ctxAllAddrs_cons, Finset.mem_union]
                tauto
              rcases hx' with hx₁ | hx₂
              · rw [haddr₁] at hx₁
                obtain ⟨h1, h2, h3⟩ := hr₁ x hx₁
                exact ⟨h1, lt_of_lt_of_le h2 hle₂, h3⟩
              · rw [haddr₂] at hx₂
                obtain ⟨h1, h2, h3⟩ := hr₂ x hx₂
                exact ⟨le_trans hle₁ h1, h2, h3⟩
  | @oplus₁ a Δ b p ih =>
    obtain ⟨Γ', S, next, hle, ht, hm, hr⟩ := ih huf start
    induction Δ using Quot.ind with
    | _ As =>
      have hperm : (Γ'.map Prod.snd).Perm (a :: As) := by
        apply Multiset.coe_eq_coe.mp
        simpa [← Multiset.cons_coe] using hm
      obtain ⟨Γ'', hp, hmap⟩ := lift_perm_context hperm
      cases Γ'' with
      | nil => simp at hmap
      | cons hd tl =>
        simp only [List.map_cons, List.cons.injEq] at hmap
        rcases hmap with ⟨rfl, htl⟩
        refine ⟨(.inl hd.1, hd.2 ⊕ b) :: tl, S, next, hle,
          Typed.inl (Typed.exchange hp ht), ?_, ?_⟩
        · simp [htl]
        · intro x hx
          apply hr
          have haddr : judgAllAddrs ((.inl hd.1, hd.2 ⊕ b) :: tl) S = judgAllAddrs Γ' S := by
            rw [judgAllAddrs, judgAllAddrs, ctxAllAddrs_perm hp]
            simp [Expr.allAddrs_inl]
          rwa [haddr] at hx
  | @oplus₂ b Δ a p ih =>
    obtain ⟨Γ', S, next, hle, ht, hm, hr⟩ := ih huf start
    induction Δ using Quot.ind with
    | _ As =>
      have hperm : (Γ'.map Prod.snd).Perm (b :: As) := by
        apply Multiset.coe_eq_coe.mp
        simpa [← Multiset.cons_coe] using hm
      obtain ⟨Γ'', hp, hmap⟩ := lift_perm_context hperm
      cases Γ'' with
      | nil => simp at hmap
      | cons hd tl =>
        simp only [List.map_cons, List.cons.injEq] at hmap
        rcases hmap with ⟨rfl, htl⟩
        refine ⟨(.inr hd.1, a ⊕ hd.2) :: tl, S, next, hle,
          Typed.inr (Typed.exchange hp ht), ?_, ?_⟩
        · simp [htl]
        · intro x hx
          apply hr
          have haddr : judgAllAddrs ((.inr hd.1, a ⊕ hd.2) :: tl) S = judgAllAddrs Γ' S := by
            rw [judgAllAddrs, judgAllAddrs, ctxAllAddrs_perm hp]
            simp [Expr.allAddrs_inr]
          rwa [haddr] at hx
  | @«with» a Δ b pL pR ihL ihR =>
    rcases huf with ⟨hufL, hufR⟩
    obtain ⟨ΓL', SL, mid, hleL, htL, hmL, hrL⟩ := ihL hufL start
    obtain ⟨ΓR', SR, next₁, hleR, htR, hmR, hrR⟩ := ihR hufR mid
    induction Δ using Quot.ind with
    | _ Gs =>
      have hpermL : (ΓL'.map Prod.snd).Perm (a :: Gs) := by
        apply Multiset.coe_eq_coe.mp
        simpa [← Multiset.cons_coe] using hmL
      obtain ⟨ΓL'', hpL, hmapL⟩ := lift_perm_context hpermL
      cases ΓL'' with
      | nil => simp at hmapL
      | cons hdL tlL =>
        simp only [List.map_cons, List.cons.injEq] at hmapL
        rcases hmapL with ⟨rfl, htlL⟩
        have hpermR : (ΓR'.map Prod.snd).Perm (b :: Gs) := by
          apply Multiset.coe_eq_coe.mp
          simpa [← Multiset.cons_coe] using hmR
        obtain ⟨ΓR'', hpR, hmapR⟩ := lift_perm_context hpermR
        cases ΓR'' with
        | nil => simp at hmapR
        | cons hdR tlR =>
          simp only [List.map_cons, List.cons.injEq] at hmapR
          rcases hmapR with ⟨rfl, htlR⟩
          obtain ⟨tsL, rfl⟩ := multiset_exists_ofList_ofPair SL
          obtain ⟨tsR, rfl⟩ := multiset_exists_ofList_ofPair SR
          let esL := tlL.map Prod.fst
          let esR := tlR.map Prod.fst
          have htlL_eq : tlL = esL.zip Gs := list_eq_zip_map_fst tlL Gs htlL
          have htlR_eq : tlR = esR.zip Gs := list_eq_zip_map_fst tlR Gs htlR
          have hlenL : esL.length = Gs.length := by
            simp [esL, ← htlL]
          have hlenR : esR.length = Gs.length := by
            simp [esR, ← htlR]
          let xs := freshAddrs next₁ Gs.length
          have hlenx : xs.length = Gs.length := freshAddrs_length next₁ Gs.length
          have hnd : xs.Nodup := freshAddrs_nodup next₁ Gs.length
          have htL' : Typed false ((hdL.1, hdL.2) :: esL.zip Gs)
              (Multiset.ofList (tsL.map Txn.ofPair)) := by
            rw [← htlL_eq]
            exact Typed.exchange hpL htL
          have htR' : Typed false ((hdR.1, hdR.2) :: esR.zip Gs)
              (Multiset.ofList (tsR.map Txn.ofPair)) := by
            rw [← htlR_eq]
            exact Typed.exchange hpR htR
          have haddrL : judgAllAddrs ((hdL.1, hdL.2) :: esL.zip Gs)
              (Multiset.ofList (tsL.map Txn.ofPair)) =
              judgAllAddrs ΓL' (Multiset.ofList (tsL.map Txn.ofPair)) := by
            rw [← htlL_eq]
            simp [judgAllAddrs, ctxAllAddrs_perm hpL]
          have haddrR : judgAllAddrs ((hdR.1, hdR.2) :: esR.zip Gs)
              (Multiset.ofList (tsR.map Txn.ofPair)) =
              judgAllAddrs ΓR' (Multiset.ofList (tsR.map Txn.ofPair)) := by
            rw [← htlR_eq]
            simp [judgAllAddrs, ctxAllAddrs_perm hpR]
          have hsafeL : BoxSafe xs.toFinset ∅
              (judgAllAddrs ((hdL.1, hdL.2) :: esL.zip Gs)
                (Multiset.ofList (tsL.map Txn.ofPair)))
              (judgBoxAddrs ((hdL.1, hdL.2) :: esL.zip Gs)
                (Multiset.ofList (tsL.map Txn.ofPair))) := by
            apply BoxSafe.symm
            refine boxSafe_of_lt_range (k := next₁)
              (judgBoxAddrs_subset_allAddrs _ _) (Finset.empty_subset _) ?_ ?_
            · intro x hx
              rw [haddrL] at hx
              exact lt_of_lt_of_le (hrL x hx).2.1 hleR
            · intro x hx
              exact (mem_freshAddrs_range (List.mem_toFinset.mp hx)).1
          have hsafeR : BoxSafe xs.toFinset ∅
              (judgAllAddrs ((hdR.1, hdR.2) :: esR.zip Gs)
                (Multiset.ofList (tsR.map Txn.ofPair)))
              (judgBoxAddrs ((hdR.1, hdR.2) :: esR.zip Gs)
                (Multiset.ofList (tsR.map Txn.ofPair))) := by
            apply BoxSafe.symm
            refine boxSafe_of_lt_range (k := next₁)
              (judgBoxAddrs_subset_allAddrs _ _) (Finset.empty_subset _) ?_ ?_
            · intro x hx
              rw [haddrR] at hx
              exact (hrR x hx).2.1
            · intro x hx
              exact (mem_freshAddrs_range (List.mem_toFinset.mp hx)).1
          refine ⟨(.choose xs hdL.1 esL tsL hdR.1 esR tsR, hdL.2 & hdR.2) ::
              (xs.map Expr.addr).zip Gs, 0, next₁ + Gs.length, by omega,
            Typed.with htL' htR' hlenL hlenR hlenx hnd hsafeL hsafeR, ?_, ?_⟩
          · have hmapx : ((xs.map (Expr.addr (Coin := Coin))).zip Gs).map Prod.snd = Gs :=
              List.map_snd_zip (by simpa using Nat.le_of_eq hlenx.symm)
            simp [hmapx]
          · intro x hx
            have hctx_xs : ctxAllAddrs ((xs.map (Expr.addr (Coin := Coin))).zip Gs) =
                xs.toFinset := by
              rw [ctxAllAddrs_zip_eq _ _ (by simpa using hlenx)]
              exact listExprAllAddrs_map_addr xs
            simp only [judgAllAddrs, ctxAllAddrs_cons, hctx_xs, multisetAllAddrs_zero,
              Finset.union_empty, Expr.allAddrs_choose, Finset.mem_union] at hx
            have hLmem : x ∈ xs.toFinset ∨
                x ∈ judgAllAddrs ((hdL.1, hdL.2) :: esL.zip Gs)
                  (Multiset.ofList (tsL.map Txn.ofPair)) ∨
                x ∈ judgAllAddrs ((hdR.1, hdR.2) :: esR.zip Gs)
                  (Multiset.ofList (tsR.map Txn.ofPair)) := by
              simp only [judgAllAddrs, ctxAllAddrs_cons, ctxAllAddrs_zip_eq _ _ hlenL,
                ctxAllAddrs_zip_eq _ _ hlenR, multisetAllAddrs_ofList_pairs, Finset.mem_union]
              rcases hx with ((((((h | h) | h) | h) | h) | h) | h) | h
              · exact Or.inl h
              · exact Or.inr (Or.inl (Or.inl (Or.inl h)))
              · exact Or.inr (Or.inl (Or.inl (Or.inr h)))
              · exact Or.inr (Or.inl (Or.inr h))
              · exact Or.inr (Or.inr (Or.inl (Or.inl h)))
              · exact Or.inr (Or.inr (Or.inl (Or.inr h)))
              · exact Or.inr (Or.inr (Or.inr h))
              · exact Or.inl h
            rcases hLmem with hxs | hL | hR
            · obtain ⟨h1, h2, h3⟩ := mem_freshAddrs_range (List.mem_toFinset.mp hxs)
              exact ⟨by omega, h2, h3⟩
            · rw [haddrL] at hL
              obtain ⟨h1, h2, h3⟩ := hrL x hL
              exact ⟨h1, by omega, h3⟩
            · rw [haddrR] at hR
              obtain ⟨h1, h2, h3⟩ := hrR x hR
              exact ⟨by omega, by omega, h3⟩
  | top => cases huf
  | @quest a Δ p ih =>
    obtain ⟨Γ', S, next, hle, ht, hm, hr⟩ := ih huf start
    induction Δ using Quot.ind with
    | _ As =>
      have hperm : (Γ'.map Prod.snd).Perm (a :: As) := by
        apply Multiset.coe_eq_coe.mp
        simpa [← Multiset.cons_coe] using hm
      obtain ⟨Γ'', hp, hmap⟩ := lift_perm_context hperm
      cases Γ'' with
      | nil => simp at hmap
      | cons hd tl =>
        simp only [List.map_cons, List.cons.injEq] at hmap
        rcases hmap with ⟨rfl, htl⟩
        refine ⟨(.storage hd.1, ʔhd.2) :: tl, S, next, hle,
          Typed.storage (Typed.exchange hp ht), ?_, ?_⟩
        · simp [htl]
        · intro x hx
          apply hr
          have haddr : judgAllAddrs ((.storage hd.1, ʔhd.2) :: tl) S = judgAllAddrs Γ' S := by
            rw [judgAllAddrs, judgAllAddrs, ctxAllAddrs_perm hp]
            simp [Expr.allAddrs_storage]
          rwa [haddr] at hx
  | @weaken Δ a p ih =>
    obtain ⟨Γ', S, next, hle, ht, hm, hr⟩ := ih huf start
    refine ⟨(.disposal, ʔa) :: Γ', S, next, hle, Typed.disposal ht, ?_, ?_⟩
    · simp only [List.map_cons, ← Multiset.cons_coe, hm]
    · intro x hx
      apply hr
      simpa [judgAllAddrs, Expr.allAddrs_disposal] using hx
  | @contract a Δ p ih =>
    obtain ⟨Γ', S, next, hle, ht, hm, hr⟩ := ih huf start
    induction Δ using Quot.ind with
    | _ As =>
      have hperm : (Γ'.map Prod.snd).Perm (ʔa :: ʔa :: As) := by
        apply Multiset.coe_eq_coe.mp
        simpa [← Multiset.cons_coe] using hm
      obtain ⟨Γ'', hp, hmap⟩ := lift_perm_context hperm
      cases Γ'' with
      | nil => simp at hmap
      | cons hd₁ tl =>
        cases tl with
        | nil => simp at hmap
        | cons hd₂ tl =>
          simp only [List.map_cons, List.cons.injEq] at hmap
          rcases hmap with ⟨h1eq, h2eq, htl⟩
          have hhd₁ : hd₁ = (hd₁.1, ʔa) := by cases hd₁; cases h1eq; rfl
          have hhd₂ : hd₂ = (hd₂.1, ʔa) := by cases hd₂; cases h2eq; rfl
          have ht' : Typed false ((hd₁.1, ʔa) :: (hd₂.1, ʔa) :: tl) S := by
            rw [← hhd₁, ← hhd₂]
            exact Typed.exchange hp ht
          refine ⟨(.contract hd₁.1 hd₂.1, ʔa) :: tl, S, next, hle,
            Typed.contraction ht', ?_, ?_⟩
          · simp [htl]
          · intro x hx
            apply hr
            have haddr : judgAllAddrs ((.contract hd₁.1 hd₂.1, ʔa) :: tl) S =
                judgAllAddrs Γ' S := by
              rw [judgAllAddrs, judgAllAddrs, ctxAllAddrs_perm hp]
              simp [Expr.allAddrs_contract, Finset.union_assoc]
            rwa [haddr] at hx
  | @bang Δ a hq p ih =>
    obtain ⟨Gs, rfl⟩ := multiset_eq_ofList_map_quest hq
    obtain ⟨Γ', S, mid, hle, ht, hm, hr⟩ := ih huf start
    have hperm : (Γ'.map Prod.snd).Perm (a :: Gs.map Proposition.quest) := by
      apply Multiset.coe_eq_coe.mp
      simpa [← Multiset.cons_coe] using hm
    obtain ⟨Γ'', hp, hmap⟩ := lift_perm_context hperm
    cases Γ'' with
    | nil => simp at hmap
    | cons hd tl =>
      simp only [List.map_cons, List.cons.injEq] at hmap
      rcases hmap with ⟨rfl, htl⟩
      obtain ⟨ts, rfl⟩ := multiset_exists_ofList_ofPair S
      let es := tl.map Prod.fst
      have htl_eq : tl = es.zip (Gs.map Proposition.quest) :=
        list_eq_zip_map_fst tl (Gs.map Proposition.quest) htl
      have hlene : es.length = Gs.length := by
        have hlen := congrArg List.length htl
        simpa [es] using hlen
      let xs := freshAddrs mid Gs.length
      have hlenx : xs.length = Gs.length := freshAddrs_length mid Gs.length
      have hnd : xs.Nodup := freshAddrs_nodup mid Gs.length
      have ht' : Typed false ((hd.1, hd.2) :: es.zip (Gs.map Proposition.quest))
          (Multiset.ofList (ts.map Txn.ofPair)) := by
        rw [← htl_eq]
        exact Typed.exchange hp ht
      have haddr : judgAllAddrs ((hd.1, hd.2) :: es.zip (Gs.map Proposition.quest))
          (Multiset.ofList (ts.map Txn.ofPair)) =
          judgAllAddrs Γ' (Multiset.ofList (ts.map Txn.ofPair)) := by
        rw [← htl_eq]
        simp [judgAllAddrs, ctxAllAddrs_perm hp]
      have hpf : PrefixFree ((Expr.bang xs hd.1 es ts).allAddrs) := by
        apply PrefixFree.of_path_nil
        intro x hx
        rw [judgAllAddrs_bang_eq xs hd.1 es ts hd.2 Gs hlene, Finset.mem_union] at hx
        rcases hx with hxs | hbody
        · exact (mem_freshAddrs_range (List.mem_toFinset.mp hxs)).2.2
        · rw [haddr] at hbody
          exact (hr x hbody).2.2
      have hdisj : Disjoint xs.toFinset
          (judgAllAddrs ((hd.1, hd.2) :: es.zip (Gs.map Proposition.quest))
            (Multiset.ofList (ts.map Txn.ofPair))) := by
        rw [Finset.disjoint_left]
        intro x hx₁ hx₂
        rw [haddr] at hx₂
        have hge := (mem_freshAddrs_range (List.mem_toFinset.mp hx₁)).1
        have hlt := (hr x hx₂).2.1
        omega
      refine ⟨(.bang xs hd.1 es ts, !hd.2) ::
          (xs.map Expr.addr).zip (Gs.map Proposition.quest), 0, mid + Gs.length, by omega,
        Typed.replication ht' hlene hlenx hnd hpf hdisj, ?_, ?_⟩
      · have hmapx : ((xs.map (Expr.addr (Coin := Coin))).zip
            (Gs.map Proposition.quest)).map Prod.snd = Gs.map Proposition.quest :=
          List.map_snd_zip (by rw [List.length_map, List.length_map, hlenx])
        simp only [List.map_cons, hmapx, ← Multiset.cons_coe]
      · intro x hx
        have hctx_xs : ctxAllAddrs ((xs.map (Expr.addr (Coin := Coin))).zip
            (Gs.map Proposition.quest)) = xs.toFinset := by
          rw [ctxAllAddrs_zip_eq _ _ (by rw [List.length_map, List.length_map, hlenx])]
          exact listExprAllAddrs_map_addr xs
        have hmem_union : x ∈ (Expr.bang xs hd.1 es ts).allAddrs ∨ x ∈ xs.toFinset := by
          rw [judgAllAddrs, ctxAllAddrs_cons, hctx_xs, multisetAllAddrs_zero,
            Finset.union_empty, Finset.mem_union] at hx
          exact hx
        rcases hmem_union with hbang | hxs
        · rw [judgAllAddrs_bang_eq xs hd.1 es ts hd.2 Gs hlene, Finset.mem_union] at hbang
          rcases hbang with hxs | hbody
          · obtain ⟨h1, h2, h3⟩ := mem_freshAddrs_range (List.mem_toFinset.mp hxs)
            exact ⟨by omega, h2, h3⟩
          · rw [haddr] at hbody
            obtain ⟨h1, h2, h3⟩ := hr x hbody
            exact ⟨h1, by omega, h3⟩
        · obtain ⟨h1, h2, h3⟩ := mem_freshAddrs_range (List.mem_toFinset.mp hxs)
          exact ⟨by omega, h2, h3⟩

/-- **Curry–Howard Completeness / Extraction**: every unit-free `Cslib.Logic.CLL.Proof` of a
sequent `Γ` lifts to a well-typed blockchain program over `Addr ℕ` whose multiset of output types
equals `Γ`. -/
theorem cllProof_to_typed {Γ : Sequent Coin} (p : ⇓Γ) (huf : isUnitFree p) :
    ∃ (prog : Program ℕ Coin) (As : List (Proposition Coin)),
      TypedProgram false prog As ∧ Multiset.ofList As = Γ := by
  obtain ⟨Γ', S, _, _, ht, hm, _⟩ := cllProof_to_typed_aux p huf 0
  refine ⟨⟨Γ'.map Prod.fst, S⟩, Γ'.map Prod.snd, ?_, hm⟩
  refine ⟨by simp, ?_⟩
  simpa [← list_eq_zip_map_fst Γ' (Γ'.map Prod.snd) rfl] using ht

end CurryHoward

/-! ## Genesis Block Typing (`main.tex:918-927`) -/

section GenesisTyping

variable {α Coin : Type*} [DecidableEq α]

/-- Right-associated tensor type `A₁ ⊗ (A₂ ⊗ ⋯ ⊗ Aₙ)` matching `Expr.tensorList`. -/
def tensorPropList (As : List (Proposition Coin)) (last : Proposition Coin) : Proposition Coin :=
  match As with
  | [] => last
  | A :: As => A ⊗ tensorPropList As last

/-- A single genesis-coin allocation `⊢ (a : atom coin){ txn(a, coin) }` is well-typed under
`Typed true`. -/
theorem typed_single_genesis_addr (coin : Coin) (a : Addr α) :
    Typed true [(.addr a, .atom coin)] {Txn.mk (.addr a) (.currency coin)} := by
  have hax : Typed true [(.addr a, (.atom coin)⫠), (.addr a, .atom coin)] 0 :=
    Typed.ax a (.atom coin)
  have hgen : Typed (α := α) true [(.currency coin, (.atom coin)⫠⫠)] 0 := by
    simpa [Proposition.dual_involution] using
      Typed.genesisCoin (α := α) (Coin := Coin) coin rfl
  have hsafe : BoxSafe
      (judgAllAddrs [(.addr a, (.atom coin)⫠), (.addr a, .atom coin)] 0)
      (judgBoxAddrs [(.addr a, (.atom coin)⫠), (.addr a, .atom coin)] 0)
      (judgAllAddrs [(.currency coin, (.atom coin)⫠⫠)] 0)
      (judgBoxAddrs [(.currency coin, (.atom coin)⫠⫠)] 0) := by
    have hemptyA : judgAllAddrs [(.currency coin, (.atom coin)⫠⫠)] (0 : Multiset (Txn α Coin)) =
        ∅ := by
      simp [judgAllAddrs, Expr.allAddrs_currency]
    have hemptyB : judgBoxAddrs [(.currency coin, (.atom coin)⫠⫠)] (0 : Multiset (Txn α Coin)) =
        ∅ := by
      simp [judgBoxAddrs, Expr.boxAddrs_currency]
    rw [hemptyA, hemptyB]
    exact BoxSafe.empty_right (α := α) _ _
  have hcut := Typed.cut hax hgen hsafe
  simpa using hcut

private theorem multisetAllAddrs_singleton (t : Txn α Coin) :
    multisetAllAddrs ({t} : Multiset (Txn α Coin)) = t.allAddrs := by
  rw [show ({t} : Multiset (Txn α Coin)) = t ::ₘ 0 from rfl, multisetAllAddrs_cons,
    multisetAllAddrs_zero, Finset.union_empty]

private theorem genesis_addrs_sub (coin : Coin) (addrs : List (Addr α)) (lastAddr : Addr α) :
    judgAllAddrs
      [(Expr.tensorList (addrs.map Expr.addr) (.addr lastAddr),
        tensorPropList (addrs.map fun _ ↦ Proposition.atom coin) (.atom coin))]
      (Multiset.ofList ((addrs ++ [lastAddr]).map fun a ↦ Txn.mk (.addr a) (.currency coin))) ⊆
      (addrs ++ [lastAddr]).toFinset := by
  induction addrs with
  | nil =>
    intro x hx
    simp only [List.map_nil, Expr.tensorList_nil, List.nil_append, List.map_cons,
      ← Multiset.cons_coe, Multiset.coe_nil, judgAllAddrs, ctxAllAddrs_cons, ctxAllAddrs_nil,
      multisetAllAddrs_cons, multisetAllAddrs_zero, Txn.allAddrs_mk, Expr.allAddrs_addr,
      Expr.allAddrs_currency, Finset.union_empty, Finset.union_idempotent,
      Finset.mem_singleton] at hx
    simp [hx]
  | cons a addrs ih =>
    intro x hx
    simp only [List.map_cons, Expr.tensorList_cons, List.cons_append, ← Multiset.cons_coe,
      judgAllAddrs, ctxAllAddrs_cons, ctxAllAddrs_nil, multisetAllAddrs_cons,
      Expr.allAddrs_tensor, Expr.allAddrs_addr, Txn.allAddrs_mk, Expr.allAddrs_currency,
      Finset.union_empty, Finset.mem_union, Finset.mem_singleton] at hx
    rcases hx with (rfl | hrest) | (rfl | hrest)
    · simp
    · have hmem : x ∈ judgAllAddrs
          [(Expr.tensorList (addrs.map Expr.addr) (.addr lastAddr),
            tensorPropList (addrs.map fun _ ↦ Proposition.atom coin) (.atom coin))]
          (Multiset.ofList ((addrs ++ [lastAddr]).map fun b ↦
            Txn.mk (.addr b) (.currency coin))) := by
        rw [judgAllAddrs, ctxAllAddrs_cons, ctxAllAddrs_nil, Finset.union_empty, Finset.mem_union]
        exact Or.inl hrest
      have hsub := ih hmem
      simp only [List.mem_toFinset, List.mem_append, List.mem_cons] at hsub ⊢
      tauto
    · simp
    · have hmem : x ∈ judgAllAddrs
          [(Expr.tensorList (addrs.map Expr.addr) (.addr lastAddr),
            tensorPropList (addrs.map fun _ ↦ Proposition.atom coin) (.atom coin))]
          (Multiset.ofList ((addrs ++ [lastAddr]).map fun b ↦
            Txn.mk (.addr b) (.currency coin))) := by
        rw [judgAllAddrs, Finset.mem_union]
        exact Or.inr hrest
      have hsub := ih hmem
      simp only [List.mem_toFinset, List.mem_append, List.mem_cons] at hsub ⊢
      tauto

/-- Meredith's `genesisProgram` (`main.tex:918-927`) is well-typed under `TypedProgram true`
whenever its addresses have pairwise distinct base identifiers. -/
theorem genesisProgram_typed (coin : Coin) (addrs : List (Addr α)) (lastAddr : Addr α)
    (hbase : ((addrs ++ [lastAddr]).map Addr.base).Nodup) :
    TypedProgram true (genesisProgram coin addrs lastAddr)
      [tensorPropList (addrs.map fun _ ↦ Proposition.atom coin) (.atom coin)] := by
  refine ⟨by simp, ?_⟩
  simp only [genesisProgram_outputs, genesisProgram_txns, List.zip_cons_cons, List.zip_nil_right]
  induction addrs with
  | nil =>
    simpa [Expr.tensorList_nil, tensorPropList] using typed_single_genesis_addr coin lastAddr
  | cons a addrs ih =>
    simp only [List.cons_append, List.map_cons, List.nodup_cons] at hbase
    rcases hbase with ⟨hanot, hbase'⟩
    have ht_head := typed_single_genesis_addr coin a
    have ht_tail := ih hbase'
    have hsafe : BoxSafe
        (judgAllAddrs [(.addr a, .atom coin)] {Txn.mk (.addr a) (.currency coin)})
        (judgBoxAddrs [(.addr a, .atom coin)] {Txn.mk (.addr a) (.currency coin)})
        (judgAllAddrs
          [(Expr.tensorList (addrs.map Expr.addr) (.addr lastAddr),
            tensorPropList (addrs.map fun _ ↦ Proposition.atom coin) (.atom coin))]
          (Multiset.ofList ((addrs ++ [lastAddr]).map fun b ↦
            Txn.mk (.addr b) (.currency coin))))
        (judgBoxAddrs
          [(Expr.tensorList (addrs.map Expr.addr) (.addr lastAddr),
            tensorPropList (addrs.map fun _ ↦ Proposition.atom coin) (.atom coin))]
          (Multiset.ofList ((addrs ++ [lastAddr]).map fun b ↦
            Txn.mk (.addr b) (.currency coin)))) := by
      refine BoxSafe.of_disjoint_bases
        (judgBoxAddrs_subset_allAddrs _ _) (judgBoxAddrs_subset_allAddrs _ _) ?_
      rw [Finset.disjoint_left]
      intro b hb₁ hb₂
      rcases Finset.mem_image.mp hb₁ with ⟨x, hx, rfl⟩
      rcases Finset.mem_image.mp hb₂ with ⟨y, hy, hyx⟩
      have hxa : x = a := by
        simpa [judgAllAddrs, multisetAllAddrs_singleton, Expr.allAddrs_addr,
          Expr.allAddrs_currency, Txn.allAddrs_mk] using hx
      subst hxa
      have hy_mem : y ∈ addrs ++ [lastAddr] := List.mem_toFinset.mp (genesis_addrs_sub _ _ _ hy)
      exact hanot (List.mem_map.mpr ⟨y, hy_mem, hyx⟩)
    have hten := Typed.tensor ht_head ht_tail hsafe
    simpa [Expr.tensorList_cons, tensorPropList] using hten

end GenesisTyping

end Papers.arxiv_1506_01001
