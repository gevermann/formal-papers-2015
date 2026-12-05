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
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Fintype.Fin
import Mathlib.Data.List.FinRange
import Mathlib.Tactic.FinCases

/-! # Linear Logic Blockchain Interpretation and Proof-of-Work Chain Composition

Formalizes Sections 2 and 3.1 of L. G. Meredith, *"Linear Types Can Change the Blockchain"*
(`arXiv:1506.01001`, `main.tex:450-637` and `main.tex:754-845`):

1. **Classical Linear Logic interpretation of blockchain operations** (§2, reusing
   `Cslib.Logic.CLL`): multi-unit resource tensors, lollipop transaction-link formation,
   cut-based transaction execution, and concurrent tensor composition of isolated transactions.
2. **Proof-of-Work blockchain composition** (§3.1): height-aligned chain tensor product
   `C₁ ⊗ C₂` with balance-checked ledger execution, Meredith's counterexample showing blockwise
   address isolation does not imply whole-chain isolation (and fails on double-spend across
   heights, `main.tex:773-790`), whole-chain isolation guaranteeing cross-height disjointness,
   commutativity, and independent projection (`main.tex:791-825`), and prefix-rewiring isolation
   (`main.tex:827-845`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_1506_01001

open Cslib.Logic.CLL
open Cslib.Logic.CLL.Proposition
open Cslib.Logic.InferenceSystem

/-! ## Section 2: Classical Linear Logic Interpretation of Blockchain Transactions -/

section LinearBlockchain

variable {Coin : Type*}

/-- Multi-unit resource tensor `A ⊗ ⋯ ⊗ A` (`main.tex:471`).
Returns `1` for `0` units, `A` for `1` unit, and iterates tensor for `n + 2` units. -/
def resourceTensor (A : Proposition Coin) : ℕ → Proposition Coin
  | 0 => 1
  | 1 => A
  | n + 2 => resourceTensor A (n + 1) ⊗ A

@[simp]
theorem resourceTensor_zero (A : Proposition Coin) : resourceTensor A 0 = 1 := by rfl

@[simp]
theorem resourceTensor_one (A : Proposition Coin) : resourceTensor A 1 = A := by rfl

@[simp]
theorem resourceTensor_add_two (A : Proposition Coin) (n : ℕ) :
    resourceTensor A (n + 2) = (resourceTensor A (n + 1) ⊗ A) := by rfl

/-- Lollipop link formation (`main.tex:519-527`): from `⊢ Γ, A⊥, B`, forming a transaction link
yields `⊢ Γ, A ⊸ B` using `A ⊸ B = A⊥ ⅋ B` (`main.tex:510`). -/
def lollipopLinkFormation {Γ : Sequent Coin} {A B : Proposition Coin}
    (h : ⇓(A⫠ ::ₘ B ::ₘ Γ)) : ⇓((A ⊸ B) ::ₘ Γ) :=
  Proof.parr h

/-- Transaction execution via cut (`main.tex:486-490`, `531-535`): cutting a resource proof
`⊢ Δ, A` with a transaction link `⊢ Γ, A ⊸ B` produces `⊢ Γ, Δ, B`. -/
def txnCutExecution {Γ Δ : Sequent Coin} {A B : Proposition Coin}
    (hres : ⇓(A ::ₘ Δ)) (htxn : ⇓((A ⊸ B) ::ₘ Γ)) : ⇓(B ::ₘ (Γ + Δ)) :=
  have heq : Δ + (B ::ₘ Γ) = B ::ₘ (Γ + Δ) := by
    rw [Multiset.add_cons, Multiset.add_comm]
  Proof.rwConclusion heq (Proof.cut hres htxn.parrInversion)

/-- Resource-bundle transaction execution (`main.tex:471-490`): given `M` units of `A` and a
transaction `M·A ⊸ N·B`, cut execution yields `N` units of `B`. -/
def resourceTxnExecution {A B : Proposition Coin} {M N : ℕ}
    (hres : ⇓({resourceTensor A M} : Sequent Coin))
    (htxn : ⇓({resourceTensor A M ⊸ resourceTensor B N} : Sequent Coin)) :
    ⇓({resourceTensor B N} : Sequent Coin) :=
  have heq : resourceTensor B N ::ₘ ((0 : Sequent Coin) + 0) = {resourceTensor B N} := by simp
  Proof.rwConclusion heq (txnCutExecution (Γ := 0) (Δ := 0) hres htxn)

/-- Concurrent composition of isolated transactions (`main.tex:450-461`, `581`):
if `T₁ : B₁ ⊸ B₁'` and `T₂ : B₂ ⊸ B₂'` act on isolated blockchain projections, then
`T₁ ⊗ T₂` witnesses `(B₁ ⊗ B₂) ⊸ (B₁' ⊗ B₂')`. -/
def isolatedConcurrentTxn {B₁ B₁' B₂ B₂' : Proposition Coin}
    (ht₁ : ⇓({B₁ ⊸ B₁'} : Sequent Coin)) (ht₂ : ⇓({B₂ ⊸ B₂'} : Sequent Coin)) :
    ⇓({(B₁ ⊗ B₂) ⊸ (B₁' ⊗ B₂')} : Sequent Coin) := by
  have h₁ : ⇓(B₁' ::ₘ ({B₁⫠} : Sequent Coin)) := by
    refine Proof.rwConclusion ?_ ht₁.parrInversion
    exact Multiset.pair_comm B₁⫠ B₁'
  have h₂ : ⇓(B₂' ::ₘ ({B₂⫠} : Sequent Coin)) := by
    refine Proof.rwConclusion ?_ ht₂.parrInversion
    exact Multiset.pair_comm B₂⫠ B₂'
  have ht : ⇓((B₁' ⊗ B₂') ::ₘ ({B₁⫠} + {B₂⫠})) := Proof.tensor h₁ h₂
  have ht' : ⇓(B₁⫠ ::ₘ B₂⫠ ::ₘ ({B₁' ⊗ B₂'} : Sequent Coin)) := by
    refine Proof.rwConclusion ?_ ht
    rw [Multiset.singleton_add, Multiset.cons_swap]
    congr 1
    exact Multiset.pair_comm (B₁' ⊗ B₂') B₂⫠
  have hp : ⇓((B₁⫠ ⅋ B₂⫠) ::ₘ ({B₁' ⊗ B₂'} : Sequent Coin)) := Proof.parr ht'
  exact Proof.parr hp

/-- Non-vacuity witness for Section 2: concrete concurrent transaction proof on distinct
currency atoms. -/
theorem section2_nonvacuous :
    Nonempty (⇓({(Proposition.atom (0 : ℕ) ⊗ Proposition.atom 1) ⊸
      (Proposition.atom 0 ⊗ Proposition.atom 1)} : Sequent ℕ)) :=
  ⟨isolatedConcurrentTxn
    (Proof.parr (Proof.rwConclusion (by simp) (Proof.ax' (a := Proposition.atom (0 : ℕ)))))
    (Proof.parr (Proof.rwConclusion (by simp) (Proof.ax' (a := Proposition.atom (1 : ℕ)))))⟩

end LinearBlockchain

/-! ## Section 3.1: Proof-of-Work Blockchain Composition -/

section PoWComposition

/-- A single asset transfer `src --(amount asset)--> dst` within a block (`main.tex:779-782`). -/
@[ext]
structure Transfer (Addr Asset : Type*) where
  /-- Sending address. -/
  src : Addr
  /-- Receiving address. -/
  dst : Addr
  /-- Asset type transferred. -/
  asset : Asset
  /-- Quantity of the asset transferred. -/
  amount : ℕ
deriving DecidableEq

/-- A block is a finite ordered sequence of asset transfers (`main.tex:779-821`). -/
@[ext]
structure Block (Addr Asset : Type*) where
  /-- Transfers recorded in the block. -/
  txns : List (Transfer Addr Asset)
deriving DecidableEq

/-- A blockchain of height `N` indexed from genesis (`0`) to tip (`N - 1`) (`main.tex:762-763`). -/
abbrev Blockchain (Addr Asset : Type*) (N : ℕ) := Fin N → Block Addr Asset

/-- A ledger records non-negative asset balances for each address and asset type. -/
abbrev Ledger (Addr Asset : Type*) := Addr → Asset → ℕ

/-- The finite set of addresses touched by a single transfer. -/
def Transfer.addresses {Addr Asset : Type*} [DecidableEq Addr]
    (t : Transfer Addr Asset) : Finset Addr :=
  {t.src, t.dst}

@[simp]
theorem Transfer.mem_addresses {Addr Asset : Type*} [DecidableEq Addr]
    {t : Transfer Addr Asset} {a : Addr} :
    a ∈ t.addresses ↔ a = t.src ∨ a = t.dst := by
  simp [Transfer.addresses]

/-- The finite set of addresses appearing in any transfer of a block. -/
def Block.addresses {Addr Asset : Type*} [DecidableEq Addr]
    (b : Block Addr Asset) : Finset Addr :=
  b.txns.foldr (fun t s ↦ t.addresses ∪ s) ∅

theorem Block.mem_addresses_iff {Addr Asset : Type*} [DecidableEq Addr]
    {b : Block Addr Asset} {a : Addr} :
    a ∈ b.addresses ↔ ∃ t ∈ b.txns, a ∈ t.addresses := by
  rcases b with ⟨txns⟩
  induction txns with
  | nil => simp [Block.addresses]
  | cons t ts ih =>
    simp only [Block.addresses, List.foldr_cons, Finset.mem_union, List.mem_cons] at ih ⊢
    constructor
    · intro h
      rcases h with h | h
      · exact ⟨t, Or.inl rfl, h⟩
      · obtain ⟨t', ht', ha⟩ := ih.mp h
        exact ⟨t', Or.inr ht', ha⟩
    · rintro ⟨t', rfl | ht', ha⟩
      · exact Or.inl ha
      · exact Or.inr (ih.mpr ⟨t', ht', ha⟩)

/-- Parallel block combination `B₁ ⊗ B₂` concatenating transfers (`main.tex:770`, `813-820`). -/
def Block.tensor {Addr Asset : Type*} (b₁ b₂ : Block Addr Asset) : Block Addr Asset :=
  ⟨b₁.txns ++ b₂.txns⟩

@[simp]
theorem Block.addresses_tensor {Addr Asset : Type*} [DecidableEq Addr]
    (b₁ b₂ : Block Addr Asset) :
    (b₁.tensor b₂).addresses = b₁.addresses ∪ b₂.addresses := by
  ext a
  simp only [Finset.mem_union, Block.mem_addresses_iff, Block.tensor, List.mem_append]
  aesop

/-- The finite set of all addresses touched across all blocks of a blockchain (`main.tex:809`). -/
def Blockchain.addresses {Addr Asset : Type*} [DecidableEq Addr] {N : ℕ}
    (C : Blockchain Addr Asset N) : Finset Addr :=
  Finset.univ.biUnion fun i ↦ (C i).addresses

theorem Blockchain.mem_addresses_iff {Addr Asset : Type*} [DecidableEq Addr] {N : ℕ}
    {C : Blockchain Addr Asset N} {a : Addr} :
    a ∈ C.addresses ↔ ∃ i : Fin N, a ∈ (C i).addresses := by
  simp [Blockchain.addresses]

/-- Height-aligned chain tensor product `C₁ ⊗ C₂` (`main.tex:770`). -/
def Blockchain.tensor {Addr Asset : Type*} {N : ℕ}
    (C₁ C₂ : Blockchain Addr Asset N) : Blockchain Addr Asset N :=
  fun i ↦ (C₁ i).tensor (C₂ i)

@[simp]
theorem Blockchain.tensor_apply_block {Addr Asset : Type*} {N : ℕ}
    (C₁ C₂ : Blockchain Addr Asset N) (i : Fin N) :
    (C₁.tensor C₂) i = (C₁ i).tensor (C₂ i) := by
  rfl

@[simp]
theorem Blockchain.addresses_tensor {Addr Asset : Type*} [DecidableEq Addr] {N : ℕ}
    (C₁ C₂ : Blockchain Addr Asset N) :
    (C₁.tensor C₂).addresses = C₁.addresses ∪ C₂.addresses := by
  ext a
  simp only [Finset.mem_union, Blockchain.mem_addresses_iff, Blockchain.tensor_apply_block,
    Block.addresses_tensor]
  exact ⟨fun ⟨i, h⟩ ↦ h.imp (fun h₁ ↦ ⟨i, h₁⟩) (fun h₂ ↦ ⟨i, h₂⟩),
    fun h ↦ h.elim (fun ⟨i, h₁⟩ ↦ ⟨i, Or.inl h₁⟩) (fun ⟨i, h₂⟩ ↦ ⟨i, Or.inr h₂⟩)⟩

/-- Blockwise address isolation: at every height `i`, `B₁ᵢ` and `B₂ᵢ` have disjoint address
spaces (`main.tex:773-774`). -/
def BlockwiseIsolated {Addr Asset : Type*} [DecidableEq Addr] {N : ℕ}
    (C₁ C₂ : Blockchain Addr Asset N) : Prop :=
  ∀ i : Fin N, Disjoint (C₁ i).addresses (C₂ i).addresses

/-- Whole-chain address isolation `addresses(C₁) # addresses(C₂)` (`main.tex:791-792`, `809`). -/
def ChainIsolated {Addr Asset : Type*} [DecidableEq Addr] {N : ℕ}
    (C₁ C₂ : Blockchain Addr Asset N) : Prop :=
  Disjoint C₁.addresses C₂.addresses

/-- Whole-chain isolation implies address disjointness across every pair of heights `(i, j)`
(both same-height and cross-height) (`main.tex:791-797`). -/
theorem chainIsolated_imp_all_pairs_disjoint {Addr Asset : Type*} [DecidableEq Addr] {N : ℕ}
    {C₁ C₂ : Blockchain Addr Asset N} (h : ChainIsolated C₁ C₂) (i j : Fin N) :
    Disjoint (C₁ i).addresses (C₂ j).addresses := by
  rw [ChainIsolated, Finset.disjoint_left] at h
  rw [Finset.disjoint_left]
  intro a ha₁ ha₂
  exact h (Blockchain.mem_addresses_iff.mpr ⟨i, ha₁⟩) (Blockchain.mem_addresses_iff.mpr ⟨j, ha₂⟩)

/-- Whole-chain isolation implies blockwise isolation. -/
theorem ChainIsolated.to_blockwiseIsolated {Addr Asset : Type*} [DecidableEq Addr] {N : ℕ}
    {C₁ C₂ : Blockchain Addr Asset N} (h : ChainIsolated C₁ C₂) :
    BlockwiseIsolated C₁ C₂ :=
  fun i ↦ chainIsolated_imp_all_pairs_disjoint h i i

/-- Balance-checked transfer execution: debits `src` and credits `dst` by `amount` of `asset`
when `src` has sufficient balance, and returns `none` on insufficient funds (preventing
double-spends). -/
def Transfer.exec {Addr Asset : Type*} [DecidableEq Addr] [DecidableEq Asset]
    (t : Transfer Addr Asset) (L : Ledger Addr Asset) : Option (Ledger Addr Asset) :=
  if t.amount ≤ L t.src t.asset then
    some fun a c ↦
      if c = t.asset then
        (if a = t.dst then L a c + t.amount else L a c) - (if a = t.src then t.amount else 0)
      else L a c
  else none

theorem Transfer.exec_eq_of_not_mem {Addr Asset : Type*} [DecidableEq Addr] [DecidableEq Asset]
    {t : Transfer Addr Asset} {L L' : Ledger Addr Asset} (h : t.exec L = some L')
    {a : Addr} (ha : a ∉ t.addresses) (c : Asset) :
    L' a c = L a c := by
  rw [Transfer.mem_addresses, not_or] at ha
  unfold Transfer.exec at h
  split_ifs at h with hle
  cases h
  simp [ha.1, ha.2]

/-- Two address-disjoint balance-checked transfers commute on every ledger. -/
theorem Transfer.exec_comm_of_disjoint {Addr Asset : Type*} [DecidableEq Addr] [DecidableEq Asset]
    {t₁ t₂ : Transfer Addr Asset} (h : Disjoint t₁.addresses t₂.addresses)
    (L : Ledger Addr Asset) :
    (t₁.exec L >>= t₂.exec) = (t₂.exec L >>= t₁.exec) := by
  have h12_src : t₂.src ∉ t₁.addresses :=
    Finset.disjoint_right.mp h (by simp)
  have h21_src : t₁.src ∉ t₂.addresses :=
    Finset.disjoint_left.mp h (by simp)
  have h12_dst : t₂.dst ∉ t₁.addresses :=
    Finset.disjoint_right.mp h (by simp)
  have h21_dst : t₁.dst ∉ t₂.addresses :=
    Finset.disjoint_left.mp h (by simp)
  rw [Transfer.mem_addresses, not_or] at h12_src h21_src h12_dst h21_dst
  unfold Transfer.exec
  by_cases h₁ : t₁.amount ≤ L t₁.src t₁.asset <;> by_cases h₂ : t₂.amount ≤ L t₂.src t₂.asset
  · simp only [h₁, h₂, ↓reduceIte, bind, Option.bind]
    have h₁' : t₁.amount ≤ (if t₁.asset = t₂.asset then
        (if t₁.src = t₂.dst then L t₁.src t₁.asset + t₂.amount else L t₁.src t₁.asset) -
          if t₁.src = t₂.src then t₂.amount else 0
      else L t₁.src t₁.asset) := by
      simpa [h21_src.1, h21_src.2] using h₁
    have h₂' : t₂.amount ≤ (if t₂.asset = t₁.asset then
        (if t₂.src = t₁.dst then L t₂.src t₂.asset + t₁.amount else L t₂.src t₂.asset) -
          if t₂.src = t₁.src then t₁.amount else 0
      else L t₂.src t₂.asset) := by
      simpa [h12_src.1, h12_src.2] using h₂
    simp only [h₁', h₂', ↓reduceIte, Option.some.injEq]
    funext a c
    by_cases ha₁ : a = t₁.src
    · subst ha₁
      have hn2s : t₁.src ≠ t₂.src := h21_src.1
      have hn2d : t₁.src ≠ t₂.dst := h21_src.2
      simp [hn2s, hn2d]
    · by_cases ha₁d : a = t₁.dst
      · subst ha₁d
        have hn2s : t₁.dst ≠ t₂.src := h21_dst.1
        have hn2d : t₁.dst ≠ t₂.dst := h21_dst.2
        simp [hn2s, hn2d]
      · simp [ha₁, ha₁d]
  · simp only [h₁, h₂, ↓reduceIte, bind, Option.bind]
    have h₂' : ¬ t₂.amount ≤ (if t₂.asset = t₁.asset then
        (if t₂.src = t₁.dst then L t₂.src t₂.asset + t₁.amount else L t₂.src t₂.asset) -
          if t₂.src = t₁.src then t₁.amount else 0
      else L t₂.src t₂.asset) := by
      simpa [h12_src.1, h12_src.2] using h₂
    simp [h₂']
  · simp only [h₁, h₂, ↓reduceIte, bind, Option.bind]
    have h₁' : ¬ t₁.amount ≤ (if t₁.asset = t₂.asset then
        (if t₁.src = t₂.dst then L t₁.src t₁.asset + t₂.amount else L t₁.src t₁.asset) -
          if t₁.src = t₂.src then t₂.amount else 0
      else L t₁.src t₁.asset) := by
      simpa [h21_src.1, h21_src.2] using h₁
    simp [h₁']
  · simp [h₁, h₂]

/-- Execute all transfers of a block sequentially against a ledger. -/
def Block.exec {Addr Asset : Type*} [DecidableEq Addr] [DecidableEq Asset]
    (b : Block Addr Asset) (L : Ledger Addr Asset) : Option (Ledger Addr Asset) :=
  b.txns.foldlM (fun acc t ↦ t.exec acc) L

theorem Block.exec_tensor {Addr Asset : Type*} [DecidableEq Addr] [DecidableEq Asset]
    (b₁ b₂ : Block Addr Asset) (L : Ledger Addr Asset) :
    (b₁.tensor b₂).exec L = (b₁.exec L >>= b₂.exec) := by
  simp only [Block.exec, Block.tensor, List.foldlM_append]
  rfl

private theorem foldlM_transfer_exec_eq_of_not_mem {Addr Asset : Type*} [DecidableEq Addr]
    [DecidableEq Asset] (ts : List (Transfer Addr Asset)) {L L' : Ledger Addr Asset}
    (h : ts.foldlM (fun acc t ↦ t.exec acc) L = some L')
    {a : Addr} (ha : ∀ t ∈ ts, a ∉ t.addresses) (c : Asset) :
    L' a c = L a c := by
  induction ts generalizing L with
  | nil =>
    simp only [List.foldlM_nil, pure, Option.some.injEq] at h
    exact congrFun (congrFun h.symm a) c
  | cons t ts ih =>
    simp only [List.foldlM_cons] at h
    cases ht : t.exec L with
    | none => simp [ht] at h
    | some L₁ =>
      simp only [ht, bind, Option.bind] at h
      rw [ih h (fun t' ht' ↦ ha t' (List.mem_cons_of_mem t ht'))]
      exact Transfer.exec_eq_of_not_mem ht (ha t List.mem_cons_self) c

/-- A block leaves balances of every address outside its address set unchanged. -/
theorem Block.exec_eq_of_not_mem {Addr Asset : Type*} [DecidableEq Addr] [DecidableEq Asset]
    {b : Block Addr Asset} {L L' : Ledger Addr Asset} (h : b.exec L = some L')
    {a : Addr} (ha : a ∉ b.addresses) (c : Asset) :
    L' a c = L a c := by
  apply foldlM_transfer_exec_eq_of_not_mem b.txns h
  intro t ht hta
  exact ha (Block.mem_addresses_iff.mpr ⟨t, ht, hta⟩)

private theorem foldlM_transfer_comm_one {Addr Asset : Type*} [DecidableEq Addr]
    [DecidableEq Asset] (ts : List (Transfer Addr Asset)) (t₀ : Transfer Addr Asset)
    (h : ∀ t ∈ ts, Disjoint t₀.addresses t.addresses) (L : Ledger Addr Asset) :
    (t₀.exec L >>= fun L₁ ↦ ts.foldlM (fun acc t ↦ t.exec acc) L₁) =
      (ts.foldlM (fun acc t ↦ t.exec acc) L >>= t₀.exec) := by
  induction ts generalizing L with
  | nil => simp
  | cons t ts ih =>
    simp only [List.foldlM_cons]
    have hcomm := Transfer.exec_comm_of_disjoint (h t List.mem_cons_self) L
    calc
      (t₀.exec L >>= fun L₁ ↦ t.exec L₁ >>= fun L₂ ↦ ts.foldlM (fun acc t ↦ t.exec acc) L₂)
        = ((t₀.exec L >>= t.exec) >>= fun L₂ ↦ ts.foldlM (fun acc t ↦ t.exec acc) L₂) := by
            rw [bind_assoc]
      _ = ((t.exec L >>= t₀.exec) >>= fun L₂ ↦ ts.foldlM (fun acc t ↦ t.exec acc) L₂) := by
            rw [hcomm]
      _ = (t.exec L >>= fun L₁ ↦ t₀.exec L₁ >>=
            fun L₂ ↦ ts.foldlM (fun acc t ↦ t.exec acc) L₂) := by
            rw [bind_assoc]
      _ = (t.exec L >>= fun L₁ ↦ ts.foldlM (fun acc t ↦ t.exec acc) L₁ >>= t₀.exec) := by
            congr 1
            funext L₁
            exact ih (fun t' ht' ↦ h t' (List.mem_cons_of_mem t ht')) L₁
      _ = ((t.exec L >>= fun L₁ ↦ ts.foldlM (fun acc t ↦ t.exec acc) L₁) >>= t₀.exec) := by
            rw [bind_assoc]

/-- Two address-disjoint blocks commute on every ledger. -/
theorem Block.exec_comm_of_disjoint {Addr Asset : Type*} [DecidableEq Addr] [DecidableEq Asset]
    {b₁ b₂ : Block Addr Asset} (h : Disjoint b₁.addresses b₂.addresses) (L : Ledger Addr Asset) :
    (b₁.exec L >>= b₂.exec) = (b₂.exec L >>= b₁.exec) := by
  rcases b₁ with ⟨ts₁⟩
  revert h
  induction ts₁ generalizing L with
  | nil =>
    intro _
    simp only [Block.exec, List.foldlM_nil, pure, bind, Option.bind]
    cases List.foldlM (fun acc t ↦ t.exec acc) L b₂.txns <;> rfl
  | cons t₁ ts₁ ih =>
    intro h
    have ht₁_disj : ∀ t₂ ∈ b₂.txns, Disjoint t₁.addresses t₂.addresses := by
      intro t₂ ht₂
      rw [Finset.disjoint_left] at h ⊢
      intro a ha₁ ha₂
      exact h (Block.mem_addresses_iff.mpr ⟨t₁, List.mem_cons_self, ha₁⟩)
        (Block.mem_addresses_iff.mpr ⟨t₂, ht₂, ha₂⟩)
    have hts₁_disj : Disjoint (Block.mk ts₁).addresses b₂.addresses := by
      rw [Finset.disjoint_left] at h ⊢
      intro a ha₁ ha₂
      obtain ⟨t, ht, hat⟩ := Block.mem_addresses_iff.mp ha₁
      exact h (Block.mem_addresses_iff.mpr ⟨t, List.mem_cons_of_mem t₁ ht, hat⟩) ha₂
    simp only [Block.exec, List.foldlM_cons]
    calc
      ((t₁.exec L >>= fun L₁ ↦ ts₁.foldlM (fun acc t ↦ t.exec acc) L₁) >>=
          fun L₂ ↦ b₂.txns.foldlM (fun acc t ↦ t.exec acc) L₂)
        = (t₁.exec L >>= fun L₁ ↦
            ts₁.foldlM (fun acc t ↦ t.exec acc) L₁ >>= fun L₂ ↦
              b₂.txns.foldlM (fun acc t ↦ t.exec acc) L₂) := by
            rw [bind_assoc]
      _ = (t₁.exec L >>= fun L₁ ↦
            b₂.txns.foldlM (fun acc t ↦ t.exec acc) L₁ >>= fun L₂ ↦
              ts₁.foldlM (fun acc t ↦ t.exec acc) L₂) := by
            congr 1
            funext L₁
            exact ih L₁ hts₁_disj
      _ = ((t₁.exec L >>= fun L₁ ↦ b₂.txns.foldlM (fun acc t ↦ t.exec acc) L₁) >>=
            fun L₂ ↦ ts₁.foldlM (fun acc t ↦ t.exec acc) L₂) := by
            rw [bind_assoc]
      _ = ((b₂.txns.foldlM (fun acc t ↦ t.exec acc) L >>= t₁.exec) >>=
            fun L₂ ↦ ts₁.foldlM (fun acc t ↦ t.exec acc) L₂) := by
            rw [foldlM_transfer_comm_one b₂.txns t₁ ht₁_disj L]
      _ = (b₂.txns.foldlM (fun acc t ↦ t.exec acc) L >>= fun L₁ ↦
            t₁.exec L₁ >>= fun L₂ ↦ ts₁.foldlM (fun acc t ↦ t.exec acc) L₂) := by
            rw [bind_assoc]

/-- Execute all blocks of a blockchain in chronological order `0, 1, ..., N - 1`. -/
def Blockchain.exec {Addr Asset : Type*} [DecidableEq Addr] [DecidableEq Asset] {N : ℕ}
    (C : Blockchain Addr Asset N) (L : Ledger Addr Asset) : Option (Ledger Addr Asset) :=
  (List.finRange N).foldlM (fun acc i ↦ (C i).exec acc) L

private theorem foldlM_block_exec_eq_of_not_mem {Addr Asset : Type*} [DecidableEq Addr]
    [DecidableEq Asset] {N : ℕ} (C : Blockchain Addr Asset N) (is : List (Fin N))
    {L L' : Ledger Addr Asset} (h : is.foldlM (fun acc i ↦ (C i).exec acc) L = some L')
    {a : Addr} (ha : ∀ i ∈ is, a ∉ (C i).addresses) (c : Asset) :
    L' a c = L a c := by
  induction is generalizing L with
  | nil =>
    simp only [List.foldlM_nil, pure, Option.some.injEq] at h
    exact congrFun (congrFun h.symm a) c
  | cons i is ih =>
    simp only [List.foldlM_cons] at h
    cases hi : (C i).exec L with
    | none => simp [hi] at h
    | some L₁ =>
      simp only [hi, bind, Option.bind] at h
      rw [ih h (fun j hj ↦ ha j (List.mem_cons_of_mem i hj))]
      exact Block.exec_eq_of_not_mem hi (ha i List.mem_cons_self) c

/-- A blockchain never alters balances of addresses outside its address space. -/
theorem Blockchain.exec_eq_of_not_mem {Addr Asset : Type*} [DecidableEq Addr] [DecidableEq Asset]
    {N : ℕ} {C : Blockchain Addr Asset N} {L L' : Ledger Addr Asset} (h : C.exec L = some L')
    {a : Addr} (ha : a ∉ C.addresses) (c : Asset) :
    L' a c = L a c := by
  apply foldlM_block_exec_eq_of_not_mem C (List.finRange N) h
  intro i _ hia
  exact ha (Blockchain.mem_addresses_iff.mpr ⟨i, hia⟩)

private theorem foldlM_block_comm_one {Addr Asset : Type*} [DecidableEq Addr] [DecidableEq Asset]
    {N : ℕ} (C : Blockchain Addr Asset N) (is : List (Fin N)) (b : Block Addr Asset)
    (h : ∀ i ∈ is, Disjoint b.addresses (C i).addresses) (L : Ledger Addr Asset) :
    (b.exec L >>= fun L₁ ↦ is.foldlM (fun acc i ↦ (C i).exec acc) L₁) =
      (is.foldlM (fun acc i ↦ (C i).exec acc) L >>= b.exec) := by
  induction is generalizing L with
  | nil => simp
  | cons i is ih =>
    simp only [List.foldlM_cons]
    calc
      (b.exec L >>= fun L₁ ↦ (C i).exec L₁ >>= fun L₂ ↦
          is.foldlM (fun acc j ↦ (C j).exec acc) L₂)
        = ((b.exec L >>= (C i).exec) >>= fun L₂ ↦ is.foldlM (fun acc j ↦ (C j).exec acc) L₂) := by
            rw [bind_assoc]
      _ = (((C i).exec L >>= b.exec) >>= fun L₂ ↦ is.foldlM (fun acc j ↦ (C j).exec acc) L₂) := by
            rw [Block.exec_comm_of_disjoint (h i List.mem_cons_self) L]
      _ = ((C i).exec L >>= fun L₁ ↦ b.exec L₁ >>= fun L₂ ↦
            is.foldlM (fun acc j ↦ (C j).exec acc) L₂) := by
            rw [bind_assoc]
      _ = ((C i).exec L >>= fun L₁ ↦ is.foldlM (fun acc j ↦ (C j).exec acc) L₁ >>= b.exec) := by
            congr 1
            funext L₁
            exact ih (fun j hj ↦ h j (List.mem_cons_of_mem i hj)) L₁
      _ = (((C i).exec L >>= fun L₁ ↦ is.foldlM (fun acc j ↦ (C j).exec acc) L₁) >>= b.exec) := by
            rw [bind_assoc]

private theorem foldlM_chainTensor_eq_compose {Addr Asset : Type*} [DecidableEq Addr]
    [DecidableEq Asset] {N : ℕ} (C₁ C₂ : Blockchain Addr Asset N) (is : List (Fin N))
    (h : ∀ i ∈ is, ∀ j ∈ is, Disjoint (C₁ i).addresses (C₂ j).addresses)
    (L : Ledger Addr Asset) :
    is.foldlM (fun acc i ↦ ((C₁.tensor C₂) i).exec acc) L =
      (is.foldlM (fun acc i ↦ (C₁ i).exec acc) L >>=
        fun L₁ ↦ is.foldlM (fun acc i ↦ (C₂ i).exec acc) L₁) := by
  induction is generalizing L with
  | nil => simp
  | cons i is ih =>
    have hsub : ∀ a ∈ is, ∀ b ∈ is, Disjoint (C₁ a).addresses (C₂ b).addresses :=
      fun a ha b hb ↦ h a (List.mem_cons_of_mem i ha) b (List.mem_cons_of_mem i hb)
    have hcomm : ∀ j ∈ is, Disjoint (C₂ i).addresses (C₁ j).addresses :=
      fun j hj ↦ (h j (List.mem_cons_of_mem i hj) i List.mem_cons_self).symm
    simp only [List.foldlM_cons]
    rw [Blockchain.tensor_apply_block, Block.exec_tensor, bind_assoc]
    calc
      ((C₁ i).exec L >>= fun L₁ ↦ (C₂ i).exec L₁ >>=
          fun L₂ ↦ is.foldlM (fun acc j ↦ ((C₁.tensor C₂) j).exec acc) L₂)
        = ((C₁ i).exec L >>= fun L₁ ↦ (C₂ i).exec L₁ >>= fun L₂ ↦
            is.foldlM (fun acc j ↦ (C₁ j).exec acc) L₂ >>=
              fun L₃ ↦ is.foldlM (fun acc j ↦ (C₂ j).exec acc) L₃) := by
            congr 1; funext L₁; congr 1; funext L₂
            exact ih hsub L₂
      _ = ((C₁ i).exec L >>= fun L₁ ↦
            ((C₂ i).exec L₁ >>= fun L₂ ↦ is.foldlM (fun acc j ↦ (C₁ j).exec acc) L₂) >>=
              fun L₃ ↦ is.foldlM (fun acc j ↦ (C₂ j).exec acc) L₃) := by
            congr 1; funext L₁; rw [bind_assoc]
      _ = ((C₁ i).exec L >>= fun L₁ ↦
            (is.foldlM (fun acc j ↦ (C₁ j).exec acc) L₁ >>= (C₂ i).exec) >>=
              fun L₃ ↦ is.foldlM (fun acc j ↦ (C₂ j).exec acc) L₃) := by
            congr 1; funext L₁
            rw [foldlM_block_comm_one C₁ is (C₂ i) hcomm L₁]
      _ = (((C₁ i).exec L >>= fun L₁ ↦ is.foldlM (fun acc j ↦ (C₁ j).exec acc) L₁) >>=
            fun L₂ ↦ (C₂ i).exec L₂ >>= fun L₃ ↦ is.foldlM (fun acc j ↦ (C₂ j).exec acc) L₃) := by
            simp only [bind_assoc]

/-- Safe composition of address-isolated blockchains (`main.tex:791-825`):
when `addresses(C₁) # addresses(C₂)`, executing the composite chain `C₁ ⊗ C₂` yields the exact
same outcome as executing `C₁` followed by `C₂`. -/
theorem chainTensor_exec_eq_compose {Addr Asset : Type*} [DecidableEq Addr] [DecidableEq Asset]
    {N : ℕ} {C₁ C₂ : Blockchain Addr Asset N} (h : ChainIsolated C₁ C₂) (L : Ledger Addr Asset) :
    (C₁.tensor C₂).exec L = (C₁.exec L >>= C₂.exec) :=
  foldlM_chainTensor_eq_compose C₁ C₂ (List.finRange N)
    (fun i _ j _ ↦ chainIsolated_imp_all_pairs_disjoint h i j) L

/-- Address-isolated blockchains commute on every ledger (`main.tex:791-825`). -/
theorem chainIsolated_exec_comm {Addr Asset : Type*} [DecidableEq Addr] [DecidableEq Asset]
    {N : ℕ} {C₁ C₂ : Blockchain Addr Asset N} (h : ChainIsolated C₁ C₂) (L : Ledger Addr Asset) :
    (C₁.exec L >>= C₂.exec) = (C₂.exec L >>= C₁.exec) := by
  have h1 := chainTensor_exec_eq_compose h L
  have h2 := chainTensor_exec_eq_compose h.symm L
  have htensor : ∀ i : Fin N, ((C₁.tensor C₂) i).exec = ((C₂.tensor C₁) i).exec := by
    intro i
    funext L'
    rw [Blockchain.tensor_apply_block, Blockchain.tensor_apply_block,
      Block.exec_tensor, Block.exec_tensor]
    exact Block.exec_comm_of_disjoint (chainIsolated_imp_all_pairs_disjoint h i i) L'
  have hEq : (C₁.tensor C₂).exec L = (C₂.tensor C₁).exec L := by
    simp only [Blockchain.exec]
    congr 1
    funext acc i
    exact congrFun (htensor i) acc
  exact h1.symm.trans (hEq.trans h2)

/-- Projection theorem for `C₁ ⊗ C₂` (`main.tex:454-461`, `791-825`): on every address belonging
to `C₁`, executing `C₁ ⊗ C₂` agrees identically with executing `C₁` in isolation. -/
theorem chainTensor_exec_left_proj {Addr Asset : Type*} [DecidableEq Addr] [DecidableEq Asset]
    {N : ℕ} {C₁ C₂ : Blockchain Addr Asset N} (h : ChainIsolated C₁ C₂)
    {L L₁ L₁₂ : Ledger Addr Asset}
    (h1 : C₁.exec L = some L₁) (h12 : (C₁.tensor C₂).exec L = some L₁₂)
    {a : Addr} (ha : a ∈ C₁.addresses) (c : Asset) :
    L₁₂ a c = L₁ a c := by
  rw [chainTensor_exec_eq_compose h L, h1] at h12
  simp only [bind, Option.bind] at h12
  exact Blockchain.exec_eq_of_not_mem h12 (Finset.disjoint_left.mp h ha) c

/-- Projection theorem for `C₁ ⊗ C₂` on addresses belonging to `C₂`. -/
theorem chainTensor_exec_right_proj {Addr Asset : Type*} [DecidableEq Addr] [DecidableEq Asset]
    {N : ℕ} {C₁ C₂ : Blockchain Addr Asset N} (h : ChainIsolated C₁ C₂)
    {L L₂ L₁₂ : Ledger Addr Asset}
    (h2 : C₂.exec L = some L₂) (h12 : (C₁.tensor C₂).exec L = some L₁₂)
    {a : Addr} (ha : a ∈ C₂.addresses) (c : Asset) :
    L₁₂ a c = L₂ a c := by
  rw [chainTensor_exec_eq_compose h L, chainIsolated_exec_comm h L, h2] at h12
  simp only [bind, Option.bind] at h12
  exact Blockchain.exec_eq_of_not_mem h12 (Finset.disjoint_right.mp h ha) c

/-! ### Meredith's Counterexample and Isolated Example (`main.tex:773-822`) -/

/-- Sample addresses for Meredith's Section 3.1 examples (`main.tex:779-821`). -/
inductive SampleAddr where
  | alice1 | allan1 | bob1 | betty1
  | alice2 | allan2 | bob2 | betty2
deriving DecidableEq

/-- First chain of Meredith's counterexample (`main.tex:779-780`):
`Block{1AliceAddr --5btc--> 1AllanAddr} ← Block{1BobAddr --7btc--> 1BettyAddr}`. -/
def meredithCounterC1 : Blockchain SampleAddr Unit 2
  | ⟨0, _⟩ => ⟨[⟨.bob1, .betty1, (), 7⟩]⟩
  | ⟨1, _⟩ => ⟨[⟨.alice1, .allan1, (), 5⟩]⟩

/-- Second chain of Meredith's counterexample (`main.tex:781-782`):
`Block{1BobAddr --7btc--> 1BettyAddr} ← Block{1AliceAddr --5btc--> 1AllanAddr}`. -/
def meredithCounterC2 : Blockchain SampleAddr Unit 2
  | ⟨0, _⟩ => ⟨[⟨.alice1, .allan1, (), 5⟩]⟩
  | ⟨1, _⟩ => ⟨[⟨.bob1, .betty1, (), 7⟩]⟩

/-- Initial ledger giving `1AliceAddr` 5 btc and `1BobAddr` 7 btc. -/
def meredithCounterInitLedger : Ledger SampleAddr Unit
  | .alice1, () => 5
  | .bob1, () => 7
  | _, () => 0

/-- Meredith's counterexample (`main.tex:773-790`): blockwise isolation (`B₁ᵢ # B₂ᵢ` at every
height `i`) does **not** imply whole-chain address isolation (`addresses(C₁) # addresses(C₂)`),
nor cross-height isolation, and on the funded initial ledger each chain succeeds individually
while their blockwise tensor `C₁ ⊗ C₂` fails due to cross-height double-spending. -/
theorem blockwise_isolation_not_implies_chain_isolation :
    BlockwiseIsolated meredithCounterC1 meredithCounterC2 ∧
    ¬ ChainIsolated meredithCounterC1 meredithCounterC2 ∧
    ¬ Disjoint (meredithCounterC1 0).addresses (meredithCounterC2 1).addresses ∧
    ¬ Disjoint (meredithCounterC2 0).addresses (meredithCounterC1 1).addresses ∧
    (meredithCounterC1.exec meredithCounterInitLedger).isSome ∧
    (meredithCounterC2.exec meredithCounterInitLedger).isSome ∧
    (meredithCounterC1.tensor meredithCounterC2).exec meredithCounterInitLedger = none := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> decide
  · intro h
    have hmem1 : SampleAddr.alice1 ∈ meredithCounterC1.addresses := by
      rw [Blockchain.mem_addresses_iff]
      exact ⟨1, by decide⟩
    have hmem2 : SampleAddr.alice1 ∈ meredithCounterC2.addresses := by
      rw [Blockchain.mem_addresses_iff]
      exact ⟨0, by decide⟩
    exact Finset.disjoint_left.mp h hmem1 hmem2
  · intro h
    exact Finset.disjoint_left.mp h (by decide : SampleAddr.bob1 ∈ _)
      (by decide : SampleAddr.bob1 ∈ _)
  · intro h
    exact Finset.disjoint_left.mp h (by decide : SampleAddr.alice1 ∈ _)
      (by decide : SampleAddr.alice1 ∈ _)
  · simp [Blockchain.exec, List.finRange, Block.exec, Transfer.exec,
      meredithCounterC1, meredithCounterInitLedger]
  · simp [Blockchain.exec, List.finRange, Block.exec, Transfer.exec,
      meredithCounterC2, meredithCounterInitLedger]
  · simp [Blockchain.exec, List.finRange, Blockchain.tensor, Block.tensor, Block.exec,
      Transfer.exec, meredithCounterC1, meredithCounterC2, meredithCounterInitLedger]

/-- First chain of Meredith's isolated example (`main.tex:801-802`). -/
def meredithIsolatedC1 : Blockchain SampleAddr Unit 2
  | ⟨0, _⟩ => ⟨[⟨.bob2, .betty2, (), 7⟩]⟩
  | ⟨1, _⟩ => ⟨[⟨.alice1, .allan1, (), 5⟩]⟩

/-- Second chain of Meredith's isolated example (`main.tex:803-804`). -/
def meredithIsolatedC2 : Blockchain SampleAddr Unit 2
  | ⟨0, _⟩ => ⟨[⟨.alice2, .allan2, (), 5⟩]⟩
  | ⟨1, _⟩ => ⟨[⟨.bob1, .betty1, (), 7⟩]⟩

/-- Verification of Meredith's isolated chain example (`main.tex:799-825`):
the chains have disjoint address spaces and compose safely on every ledger. -/
theorem meredith_isolated_example_safe (L : Ledger SampleAddr Unit) :
    ChainIsolated meredithIsolatedC1 meredithIsolatedC2 ∧
    (meredithIsolatedC1.tensor meredithIsolatedC2).exec L =
      (meredithIsolatedC1.exec L >>= meredithIsolatedC2.exec) := by
  have hiso : ChainIsolated meredithIsolatedC1 meredithIsolatedC2 := by
    rw [ChainIsolated, Finset.disjoint_left]
    intro a ha₁ ha₂
    rw [Blockchain.mem_addresses_iff] at ha₁ ha₂
    obtain ⟨i, hi⟩ := ha₁
    obtain ⟨j, hj⟩ := ha₂
    fin_cases i <;> fin_cases j <;> cases a <;>
      simp_all [meredithIsolatedC1, meredithIsolatedC2, Block.addresses, Transfer.addresses]
  exact ⟨hiso, chainTensor_exec_eq_compose hiso L⟩

/-! ### Rewiring Interpretation (`main.tex:827-845`) -/

/-- Map all addresses in a transfer via `f`. -/
def Transfer.mapAddr {Addr Addr' Asset : Type*} (f : Addr → Addr')
    (t : Transfer Addr Asset) : Transfer Addr' Asset :=
  ⟨f t.src, f t.dst, t.asset, t.amount⟩

/-- Map all addresses in a block via `f`. -/
def Block.mapAddr {Addr Addr' Asset : Type*} (f : Addr → Addr')
    (b : Block Addr Asset) : Block Addr' Asset :=
  ⟨b.txns.map (Transfer.mapAddr f)⟩

/-- Map all addresses in a blockchain via `f`. -/
def Blockchain.mapAddr {Addr Addr' Asset : Type*} {N : ℕ} (f : Addr → Addr')
    (C : Blockchain Addr Asset N) : Blockchain Addr' Asset N :=
  fun i ↦ (C i).mapAddr f

/-- Rewire a blockchain into the left (`0`-prefixed) namespace `Addr ⊕ Addr`
(`main.tex:839-842`). -/
def Blockchain.rewireLeft {Addr Asset : Type*} {N : ℕ}
    (C : Blockchain Addr Asset N) : Blockchain (Addr ⊕ Addr) Asset N :=
  C.mapAddr Sum.inl

/-- Rewire a blockchain into the right (`1`-prefixed) namespace `Addr ⊕ Addr`
(`main.tex:839-842`). -/
def Blockchain.rewireRight {Addr Asset : Type*} {N : ℕ}
    (C : Blockchain Addr Asset N) : Blockchain (Addr ⊕ Addr) Asset N :=
  C.mapAddr Sum.inr

private theorem mem_addresses_mapAddr {Addr Addr' Asset : Type*}
    [DecidableEq Addr] [DecidableEq Addr'] {f : Addr → Addr'} {b : Block Addr Asset} {a' : Addr'}
    (h : a' ∈ (b.mapAddr f).addresses) : ∃ a ∈ b.addresses, f a = a' := by
  rw [Block.mem_addresses_iff] at h
  obtain ⟨t', ht', ha'⟩ := h
  simp only [Block.mapAddr, List.mem_map] at ht'
  obtain ⟨t, ht, rfl⟩ := ht'
  rw [Transfer.mem_addresses] at ha'
  rcases ha' with rfl | rfl
  · exact ⟨t.src, Block.mem_addresses_iff.mpr ⟨t, ht, by simp⟩, rfl⟩
  · exact ⟨t.dst, Block.mem_addresses_iff.mpr ⟨t, ht, by simp⟩, rfl⟩

/-- Rewiring isolation theorem (`main.tex:827-845`): tagging the addresses of `C₁` and `C₂` into
disjoint namespaces unconditionally guarantees whole-chain isolation and safe composition. -/
theorem rewired_chains_isolated {Addr Asset : Type*} [DecidableEq Addr] {N : ℕ}
    (C₁ C₂ : Blockchain Addr Asset N) :
    ChainIsolated C₁.rewireLeft C₂.rewireRight := by
  rw [ChainIsolated, Finset.disjoint_left]
  intro a ha₁ ha₂
  rw [Blockchain.mem_addresses_iff] at ha₁ ha₂
  obtain ⟨i, hi⟩ := ha₁
  obtain ⟨j, hj⟩ := ha₂
  obtain ⟨a₁, _, h₁⟩ := mem_addresses_mapAddr hi
  obtain ⟨a₂, _, h₂⟩ := mem_addresses_mapAddr hj
  exact Sum.inl_ne_inr (h₁.trans h₂.symm)

/-- Under the rewiring interpretation, even Meredith's counterexample chains become safely
composable (`main.tex:830-844`). -/
theorem rewired_counterexample_safe (L : Ledger (SampleAddr ⊕ SampleAddr) Unit) :
    ChainIsolated meredithCounterC1.rewireLeft meredithCounterC2.rewireRight ∧
    (meredithCounterC1.rewireLeft.tensor meredithCounterC2.rewireRight).exec L =
      (meredithCounterC1.rewireLeft.exec L >>= meredithCounterC2.rewireRight.exec) :=
  let h := rewired_chains_isolated meredithCounterC1 meredithCounterC2
  ⟨h, chainTensor_exec_eq_compose h L⟩

end PoWComposition

end Papers.arxiv_1506_01001
