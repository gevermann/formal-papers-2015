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

public import Cslib.Foundations.Relation.Termination
public import Papers.arxiv_1506_01001.Syntax
import Mathlib.Tactic.Tauto

/-! # Terminating Blockchain Scripting Language: Operational Semantics

Formalizes Appendix Section 4.2 of L. G. Meredith, *"Linear Types Can Change the Blockchain"*
(`arXiv:1506.01001`, `main.tex:918-1070`), following Abramsky's proof expressions for Classical
Linear Logic (TCS 111, 1993, §7):

1. Concrete `genesisProgram` and `burnProgram` states (`main.tex:918-936`).
2. Single-step operational semantics `Step` on transaction multisets and `ProgramStep` on
   blockchain programs (`main.tex:947-973`) covering all seven rewrite rules (`Transaction`,
   `Pair`, `Left`, `Right`, `Read`, `Dispose`, `Copy`), frame closure, and `BoxSafe` invariance.
3. Multi-step execution trace `spend_from_genesis_reduces` (`main.tex:980-1060`) and normal-form
   verification `ledger_normal_of_nodup`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_1506_01001

variable {α Coin : Type*}

/-! ## Appendix Section 4.1.1: Genesis and Burn Programs (`main.tex:918-936`) -/

/-- The `genesis` blockchain state assigning one unit of `coin` to each address in `addrs`
(`main.tex:918-927`): `(addr₁ * ⋯ * addr_M){ txn(addr₁, coin) ; ... ; txn(addr_M, coin) }`. -/
def genesisProgram (coin : Coin) (addrs : List (Addr α)) (lastAddr : Addr α) :
    Program α Coin where
  outputs := [Expr.tensorList (addrs.map Expr.addr) (.addr lastAddr)]
  txns := Multiset.ofList ((addrs ++ [lastAddr]).map fun a ↦ Txn.mk (.addr a) (.currency coin))

@[simp]
theorem genesisProgram_outputs (coin : Coin) (addrs : List (Addr α)) (lastAddr : Addr α) :
    (genesisProgram coin addrs lastAddr).outputs =
      [Expr.tensorList (addrs.map Expr.addr) (.addr lastAddr)] := by rfl

@[simp]
theorem genesisProgram_txns (coin : Coin) (addrs : List (Addr α)) (lastAddr : Addr α) :
    (genesisProgram coin addrs lastAddr).txns =
      Multiset.ofList ((addrs ++ [lastAddr]).map fun a ↦ Txn.mk (.addr a) (.currency coin)) := by
  rfl

/-- The `burn` blockchain state disposing of the resources at `addrs` (`main.tex:930-936`):
`(addr₁ * ⋯ * addr_M){ txn(addr₁, _) ; ... ; txn(addr_M, _) }`. -/
def burnProgram (addrs : List (Addr α)) (lastAddr : Addr α) : Program α Coin where
  outputs := [Expr.tensorList (addrs.map Expr.addr) (.addr lastAddr)]
  txns := Multiset.ofList ((addrs ++ [lastAddr]).map fun a ↦ Txn.mk (.addr a) .disposal)

/-! ## Appendix Section 4.2: Operational Semantics (`main.tex:938-973`) -/

/-- Single-step operational semantics on transaction multisets implementing all seven rewrite
rules of Appendix Section 4.2 (`main.tex:947-973`, with Abramsky's `Read` retaining internal
transactions `\vec{t}`; see `README.md` `## Formalization Notes` regarding `main.tex:964`). -/
inductive Step : Multiset (Txn α Coin) → Multiset (Txn α Coin) → Prop where
  /-- `[Transaction]` (`main.tex:948`): `txn(e₁, x); txn(x, e₂) → txn(e₁, e₂)`. -/
  | transaction {R : Multiset (Txn α Coin)} {t₁ t₂ : Txn α Coin} {e₁ e₂ : Expr α Coin}
      {x : Addr α} :
      t₁.IsPair e₁ (.addr x) → t₂.IsPair (.addr x) e₂ →
      Step (t₁ ::ₘ t₂ ::ₘ R) (Txn.mk e₁ e₂ ::ₘ R)
  /-- `[Pair]` (`main.tex:952`): `txn(e₁ * e₁', e₂ # e₂') → txn(e₁, e₂); txn(e₁', e₂')`. -/
  | pair {R : Multiset (Txn α Coin)} {t : Txn α Coin} {e₁ e₁' e₂ e₂' : Expr α Coin} :
      t.IsPair (.tensor e₁ e₁') (.parr e₂ e₂') →
      Step (t ::ₘ R) (Txn.mk e₁ e₂ ::ₘ Txn.mk e₁' e₂' ::ₘ R)
  /-- `[Left]` (`main.tex:956`): selects the left branch of `choose`. -/
  | left {R : Multiset (Txn α Coin)} {t : Txn α Coin} {xs : List (Addr α)}
      {eL eR e' : Expr α Coin} {esL esR : List (Expr α Coin)}
      {tsL tsR : List (Expr α Coin × Expr α Coin)} :
      t.IsPair (.choose xs eL esL tsL eR esR tsR) (.inl e') →
      xs.length = esL.length →
      Step (t ::ₘ R)
        (Txn.mk eL e' ::ₘ (Multiset.ofList (tsL.map Txn.ofPair) +
          zipTxns (xs.map Expr.addr) esL + R))
  /-- `[Right]` (`main.tex:960`): selects the right branch of `choose`. -/
  | right {R : Multiset (Txn α Coin)} {t : Txn α Coin} {xs : List (Addr α)}
      {eL eR e' : Expr α Coin} {esL esR : List (Expr α Coin)}
      {tsL tsR : List (Expr α Coin × Expr α Coin)} :
      t.IsPair (.choose xs eL esL tsL eR esR tsR) (.inr e') →
      xs.length = esR.length →
      Step (t ::ₘ R)
        (Txn.mk eR e' ::ₘ (Multiset.ofList (tsR.map Txn.ofPair) +
          zipTxns (xs.map Expr.addr) esR + R))
  /-- `[Read]` (`main.tex:964`, Abramsky 1993): unfolds a replicated box against `?e'`. -/
  | read {R : Multiset (Txn α Coin)} {t : Txn α Coin} {xs : List (Addr α)}
      {e e' : Expr α Coin} {es : List (Expr α Coin)}
      {ts : List (Expr α Coin × Expr α Coin)} :
      t.IsPair (.bang xs e es ts) (.storage e') →
      xs.length = es.length →
      Step (t ::ₘ R)
        (Txn.mk e e' ::ₘ (Multiset.ofList (ts.map Txn.ofPair) +
          zipTxns (xs.map Expr.addr) es + R))
  /-- `[Dispose]` (`main.tex:968`): disposes a replicated box against `_`. -/
  | dispose {R : Multiset (Txn α Coin)} {t : Txn α Coin} {xs : List (Addr α)}
      {e : Expr α Coin} {es : List (Expr α Coin)}
      {ts : List (Expr α Coin × Expr α Coin)} :
      t.IsPair (.bang xs e es ts) .disposal →
      Step (t ::ₘ R)
        (Multiset.ofList (xs.map fun x ↦ Txn.mk (.addr x) .disposal) + R)
  /-- `[Copy]` (`main.tex:972`): duplicates a replicated box into `(-)^l` and `(-)^r` copies. -/
  | copy {R : Multiset (Txn α Coin)} {t : Txn α Coin} {xs : List (Addr α)}
      {e e₁ e₂ : Expr α Coin} {es : List (Expr α Coin)}
      {ts : List (Expr α Coin × Expr α Coin)} :
      t.IsPair (.bang xs e es ts) (.contract e₁ e₂) →
      Step (t ::ₘ R)
        (Txn.mk ((Expr.bang xs e es ts).renameLeft) e₁ ::ₘ
          Txn.mk ((Expr.bang xs e es ts).renameRight) e₂ ::ₘ
          (Multiset.ofList (xs.map fun x ↦
            Txn.mk (.addr x) (.contract (.addr x.left) (.addr x.right))) + R))

/-- Program-level single-step reduction preserving exposed outputs (`main.tex:1045-1060`). -/
def ProgramStep (p q : Program α Coin) : Prop :=
  p.outputs = q.outputs ∧ Step p.txns q.txns

/-- Multi-step reduction `→*` on transaction multisets. -/
abbrev StepStar : Multiset (Txn α Coin) → Multiset (Txn α Coin) → Prop :=
  Relation.ReflTransGen Step

/-- Multi-step reduction `→*` on blockchain programs (`main.tex:1051`). -/
abbrev ProgramStepStar : Program α Coin → Program α Coin → Prop :=
  Relation.ReflTransGen ProgramStep

/-- Frame rule: any reduction step lifts across parallel composition with an ambient multiset. -/
theorem Step.add_right {S₁ S₂ : Multiset (Txn α Coin)} (h : Step S₁ S₂)
    (U : Multiset (Txn α Coin)) : Step (S₁ + U) (S₂ + U) := by
  cases h with
  | transaction h₁ h₂ =>
    simpa only [Multiset.cons_add] using Step.transaction h₁ h₂ (R := _ + U)
  | pair h₁ =>
    simpa only [Multiset.cons_add] using Step.pair h₁ (R := _ + U)
  | left h₁ hlen =>
    simpa only [Multiset.cons_add, Multiset.add_assoc] using Step.left h₁ hlen (R := _ + U)
  | right h₁ hlen =>
    simpa only [Multiset.cons_add, Multiset.add_assoc] using Step.right h₁ hlen (R := _ + U)
  | read h₁ hlen =>
    simpa only [Multiset.cons_add, Multiset.add_assoc] using Step.read h₁ hlen (R := _ + U)
  | dispose h₁ =>
    simpa only [Multiset.cons_add, Multiset.add_assoc] using Step.dispose h₁ (R := _ + U)
  | copy h₁ =>
    simpa only [Multiset.cons_add, Multiset.add_assoc] using Step.copy h₁ (R := _ + U)

theorem Step.add_left (U : Multiset (Txn α Coin)) {S₁ S₂ : Multiset (Txn α Coin)}
    (h : Step S₁ S₂) : Step (U + S₁) (U + S₂) := by
  rw [Multiset.add_comm U S₁, Multiset.add_comm U S₂]
  exact h.add_right U

theorem Step.cons (t : Txn α Coin) {S₁ S₂ : Multiset (Txn α Coin)} (h : Step S₁ S₂) :
    Step (t ::ₘ S₁) (t ::ₘ S₂) := by
  simpa only [Multiset.singleton_add] using h.add_left {t}

theorem StepStar.add_right {S₁ S₂ : Multiset (Txn α Coin)} (h : StepStar S₁ S₂)
    (U : Multiset (Txn α Coin)) : StepStar (S₁ + U) (S₂ + U) := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact ih.tail (hstep.add_right U)

theorem StepStar.add_left (U : Multiset (Txn α Coin)) {S₁ S₂ : Multiset (Txn α Coin)}
    (h : StepStar S₁ S₂) : StepStar (U + S₁) (U + S₂) := by
  rw [Multiset.add_comm U S₁, Multiset.add_comm U S₂]
  exact h.add_right U

/-- Lift a multi-step transaction reduction to a multi-step program reduction. -/
theorem ProgramStepStar.of_stepStar {outs : List (Expr α Coin)} {S₁ S₂ : Multiset (Txn α Coin)}
    (h : StepStar S₁ S₂) : ProgramStepStar ⟨outs, S₁⟩ ⟨outs, S₂⟩ := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact ih.tail ⟨rfl, hstep⟩

/-- Strong normalization of `ProgramStep` follows directly from strong normalization of
`Step` on the program's transaction multiset. -/
theorem program_sn_of_step_sn {p : Program α Coin} (h : Relation.SN Step p.txns) :
    Relation.SN ProgramStep p := by
  have hle : ProgramStep (α := α) (Coin := Coin) ≤ Function.onFun Step Program.txns :=
    fun _ _ hstep ↦ hstep.2
  exact (Relation.SN.onFun_of_image h).of_le hle

/-! ### Address Preservation and `BoxSafe` Invariance Under `Step` -/

section StepAddrs

variable [DecidableEq α]

private theorem multisetAllAddrs_map_dispose (xs : List (Addr α)) :
    multisetAllAddrs (Multiset.ofList (xs.map fun x ↦ Txn.mk (.addr x) (.disposal : Expr α Coin))) =
      xs.toFinset := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons, ← Multiset.cons_coe, multisetAllAddrs_cons, ih]
    ext y
    simp

private theorem multisetBoxAddrs_map_dispose (xs : List (Addr α)) :
    multisetBoxAddrs (Multiset.ofList (xs.map fun x ↦ Txn.mk (.addr x) (.disposal : Expr α Coin))) =
      ∅ := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons, ← Multiset.cons_coe, multisetBoxAddrs_cons, ih]
    simp

private theorem multisetAllAddrs_map_copy_xs (xs : List (Addr α)) :
    ∀ y ∈ multisetAllAddrs (Multiset.ofList (xs.map fun x ↦
        Txn.mk (.addr x) (.contract (.addr x.left) (.addr x.right) : Expr α Coin))),
      ∃ x ∈ xs.toFinset, Desc x y := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    intro y hy
    rw [List.map_cons, ← Multiset.cons_coe, multisetAllAddrs_cons] at hy
    simp only [Txn.allAddrs_mk, Expr.allAddrs_addr, Expr.allAddrs_contract, Finset.mem_union,
      Finset.mem_singleton] at hy
    rcases hy with (rfl | (rfl | rfl)) | hy
    · exact ⟨y, by simp, Desc.refl y⟩
    · exact ⟨x, by simp, Desc.left x⟩
    · exact ⟨x, by simp, Desc.right x⟩
    · obtain ⟨z, hz, hzy⟩ := ih y hy
      exact ⟨z, by simp [hz], hzy⟩

private theorem multisetBoxAddrs_map_copy_xs (xs : List (Addr α)) :
    multisetBoxAddrs (Multiset.ofList (xs.map fun x ↦
      Txn.mk (.addr x) (.contract (.addr x.left) (.addr x.right) : Expr α Coin))) = ∅ := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons, ← Multiset.cons_coe, multisetBoxAddrs_cons, ih]
    simp

/-- Every address present after a reduction step either was already present beforehand or is
a descendant of a `!`-box address present beforehand. -/
theorem Step.mem_allAddrs_or_desc {S₁ S₂ : Multiset (Txn α Coin)} (h : Step S₁ S₂)
    {y : Addr α} (hy : y ∈ multisetAllAddrs S₂) :
    y ∈ multisetAllAddrs S₁ ∨ ∃ x ∈ multisetBoxAddrs S₁, Desc x y := by
  cases h with
  | transaction h₁ h₂ =>
    left
    rw [multisetAllAddrs_cons, multisetAllAddrs_cons, h₁.allAddrs_eq, h₂.allAddrs_eq]
    rw [multisetAllAddrs_cons] at hy
    simp only [Txn.allAddrs_mk, Finset.mem_union] at hy ⊢
    tauto
  | pair h₁ =>
    left
    rw [multisetAllAddrs_cons, h₁.allAddrs_eq]
    rw [multisetAllAddrs_cons, multisetAllAddrs_cons] at hy
    simp only [Txn.allAddrs_mk, Expr.allAddrs_tensor, Expr.allAddrs_parr, Finset.mem_union] at hy ⊢
    tauto
  | left h₁ _ =>
    left
    rw [multisetAllAddrs_cons, h₁.allAddrs_eq]
    rw [multisetAllAddrs_cons, multisetAllAddrs_add, multisetAllAddrs_add] at hy
    simp only [Txn.allAddrs_mk, Expr.allAddrs_choose, Expr.allAddrs_inl,
      multisetAllAddrs_ofList_pairs, Finset.mem_union] at hy ⊢
    rcases hy with (h | h) | ((h | h) | h)
    · tauto
    · tauto
    · tauto
    · have hzip := multisetAllAddrs_zipTxns_subset _ _ h
      rw [listExprAllAddrs_map_addr, Finset.mem_union] at hzip
      tauto
    · tauto
  | right h₁ _ =>
    left
    rw [multisetAllAddrs_cons, h₁.allAddrs_eq]
    rw [multisetAllAddrs_cons, multisetAllAddrs_add, multisetAllAddrs_add] at hy
    simp only [Txn.allAddrs_mk, Expr.allAddrs_choose, Expr.allAddrs_inr,
      multisetAllAddrs_ofList_pairs, Finset.mem_union] at hy ⊢
    rcases hy with (h | h) | ((h | h) | h)
    · tauto
    · tauto
    · tauto
    · have hzip := multisetAllAddrs_zipTxns_subset _ _ h
      rw [listExprAllAddrs_map_addr, Finset.mem_union] at hzip
      tauto
    · tauto
  | read h₁ _ =>
    left
    rw [multisetAllAddrs_cons, h₁.allAddrs_eq]
    rw [multisetAllAddrs_cons, multisetAllAddrs_add, multisetAllAddrs_add] at hy
    simp only [Txn.allAddrs_mk, Expr.allAddrs_bang, Expr.allAddrs_storage,
      multisetAllAddrs_ofList_pairs, Finset.mem_union] at hy ⊢
    rcases hy with (h | h) | ((h | h) | h)
    · tauto
    · tauto
    · tauto
    · have hzip := multisetAllAddrs_zipTxns_subset _ _ h
      rw [listExprAllAddrs_map_addr, Finset.mem_union] at hzip
      tauto
    · tauto
  | dispose h₁ =>
    left
    rw [multisetAllAddrs_cons, h₁.allAddrs_eq]
    rw [multisetAllAddrs_add] at hy
    simp only [multisetAllAddrs_map_dispose, Expr.allAddrs_bang, Expr.allAddrs_disposal,
      Finset.mem_union] at hy ⊢
    tauto
  | @copy R t xs e e₁ e₂ es ts h₁ =>
    rw [multisetAllAddrs_cons, multisetAllAddrs_cons, multisetAllAddrs_add] at hy
    simp only [Txn.allAddrs_mk, Expr.renameLeft_eq, Expr.renameRight_eq, Expr.allAddrs_renamePath,
      Finset.mem_union] at hy
    rcases hy with (hL | he₁) | ((hR | he₂) | (hxs | hR'))
    · right
      rcases Finset.mem_image.mp hL with ⟨x, hx, rfl⟩
      refine ⟨x, ?_, Desc.renamePath [false] x⟩
      rw [multisetBoxAddrs_cons, h₁.boxAddrs_eq, Expr.boxAddrs_bang]
      exact Finset.mem_union_left _ (Finset.mem_union_left _ hx)
    · left
      rw [multisetAllAddrs_cons, h₁.allAddrs_eq, Expr.allAddrs_contract]
      exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_left _ he₁))
    · right
      rcases Finset.mem_image.mp hR with ⟨x, hx, rfl⟩
      refine ⟨x, ?_, Desc.renamePath [true] x⟩
      rw [multisetBoxAddrs_cons, h₁.boxAddrs_eq, Expr.boxAddrs_bang]
      exact Finset.mem_union_left _ (Finset.mem_union_left _ hx)
    · left
      rw [multisetAllAddrs_cons, h₁.allAddrs_eq, Expr.allAddrs_contract]
      exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_right _ he₂))
    · right
      obtain ⟨x, hx, hxy⟩ := multisetAllAddrs_map_copy_xs xs y hxs
      refine ⟨x, ?_, hxy⟩
      rw [multisetBoxAddrs_cons, h₁.boxAddrs_eq, Expr.boxAddrs_bang, Expr.allAddrs_bang]
      simp only [Finset.mem_union]
      tauto
    · left
      rw [multisetAllAddrs_cons]
      exact Finset.mem_union_right _ hR'

/-- Every `!`-box address present after a reduction step either was already a `!`-box address
beforehand or is a descendant of one. -/
theorem Step.mem_boxAddrs_or_desc {S₁ S₂ : Multiset (Txn α Coin)} (h : Step S₁ S₂)
    {y : Addr α} (hy : y ∈ multisetBoxAddrs S₂) :
    y ∈ multisetBoxAddrs S₁ ∨ ∃ x ∈ multisetBoxAddrs S₁, Desc x y := by
  cases h with
  | transaction h₁ h₂ =>
    left
    rw [multisetBoxAddrs_cons, multisetBoxAddrs_cons, h₁.boxAddrs_eq, h₂.boxAddrs_eq]
    rw [multisetBoxAddrs_cons] at hy
    simp only [Txn.boxAddrs_mk, Finset.mem_union] at hy ⊢
    tauto
  | pair h₁ =>
    left
    rw [multisetBoxAddrs_cons, h₁.boxAddrs_eq]
    rw [multisetBoxAddrs_cons, multisetBoxAddrs_cons] at hy
    simp only [Txn.boxAddrs_mk, Expr.boxAddrs_tensor, Expr.boxAddrs_parr, Finset.mem_union] at hy ⊢
    tauto
  | left h₁ _ =>
    left
    rw [multisetBoxAddrs_cons, h₁.boxAddrs_eq]
    rw [multisetBoxAddrs_cons, multisetBoxAddrs_add, multisetBoxAddrs_add] at hy
    simp only [Txn.boxAddrs_mk, Expr.boxAddrs_choose, Expr.boxAddrs_inl,
      multisetBoxAddrs_ofList_pairs, Finset.mem_union] at hy ⊢
    rcases hy with (h | h) | ((h | h) | h)
    · tauto
    · tauto
    · tauto
    · have hzip := multisetBoxAddrs_zipTxns_subset _ _ h
      rw [listExprBoxAddrs_map_addr, Finset.empty_union] at hzip
      tauto
    · tauto
  | right h₁ _ =>
    left
    rw [multisetBoxAddrs_cons, h₁.boxAddrs_eq]
    rw [multisetBoxAddrs_cons, multisetBoxAddrs_add, multisetBoxAddrs_add] at hy
    simp only [Txn.boxAddrs_mk, Expr.boxAddrs_choose, Expr.boxAddrs_inr,
      multisetBoxAddrs_ofList_pairs, Finset.mem_union] at hy ⊢
    rcases hy with (h | h) | ((h | h) | h)
    · tauto
    · tauto
    · tauto
    · have hzip := multisetBoxAddrs_zipTxns_subset _ _ h
      rw [listExprBoxAddrs_map_addr, Finset.empty_union] at hzip
      tauto
    · tauto
  | read h₁ _ =>
    left
    rw [multisetBoxAddrs_cons, h₁.boxAddrs_eq]
    rw [multisetBoxAddrs_cons, multisetBoxAddrs_add, multisetBoxAddrs_add] at hy
    simp only [Txn.boxAddrs_mk, Expr.boxAddrs_bang, Expr.allAddrs_bang, Expr.boxAddrs_storage,
      multisetBoxAddrs_ofList_pairs, Finset.mem_union] at hy ⊢
    rcases hy with (h | h) | ((h | h) | h)
    · have := Expr.boxAddrs_subset_allAddrs _ h; tauto
    · tauto
    · have := foldr_union_subset _ (fun p _ ↦
        Finset.union_subset_union p.1.boxAddrs_subset_allAddrs p.2.boxAddrs_subset_allAddrs) h
      tauto
    · have hzip := multisetBoxAddrs_zipTxns_subset _ _ h
      rw [listExprBoxAddrs_map_addr, Finset.empty_union] at hzip
      have := listExprBoxAddrs_subset_allAddrs _ hzip
      tauto
    · tauto
  | dispose h₁ =>
    left
    rw [multisetBoxAddrs_cons]
    rw [multisetBoxAddrs_add, multisetBoxAddrs_map_dispose, Finset.empty_union] at hy
    exact Finset.mem_union_right _ hy
  | @copy R t xs e e₁ e₂ es ts h₁ =>
    rw [multisetBoxAddrs_cons, multisetBoxAddrs_cons, multisetBoxAddrs_add,
      multisetBoxAddrs_map_copy_xs, Finset.empty_union] at hy
    simp only [Txn.boxAddrs_mk, Expr.renameLeft_eq, Expr.renameRight_eq,
      Expr.boxAddrs_renamePath, Finset.mem_union] at hy
    rcases hy with (hL | he₁) | ((hR | he₂) | hR')
    · right
      rcases Finset.mem_image.mp hL with ⟨x, hx, rfl⟩
      refine ⟨x, ?_, Desc.renamePath [false] x⟩
      rw [multisetBoxAddrs_cons, h₁.boxAddrs_eq]
      exact Finset.mem_union_left _ (Finset.mem_union_left _ hx)
    · left
      rw [multisetBoxAddrs_cons, h₁.boxAddrs_eq, Expr.boxAddrs_contract]
      exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_left _ he₁))
    · right
      rcases Finset.mem_image.mp hR with ⟨x, hx, rfl⟩
      refine ⟨x, ?_, Desc.renamePath [true] x⟩
      rw [multisetBoxAddrs_cons, h₁.boxAddrs_eq]
      exact Finset.mem_union_left _ (Finset.mem_union_left _ hx)
    · left
      rw [multisetBoxAddrs_cons, h₁.boxAddrs_eq, Expr.boxAddrs_contract]
      exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_right _ he₂))
    · left
      rw [multisetBoxAddrs_cons]
      exact Finset.mem_union_right _ hR'

/-- Reduction preserves `BoxSafe` with any disjoint ambient footprint. -/
theorem Step.boxSafe_left {S₁ S₂ : Multiset (Txn α Coin)} {A₂ B₂ : Finset (Addr α)}
    (hstep : Step S₁ S₂) (hB₂ : B₂ ⊆ A₂)
    (hsafe : BoxSafe (multisetAllAddrs S₁) (multisetBoxAddrs S₁) A₂ B₂) :
    BoxSafe (multisetAllAddrs S₂) (multisetBoxAddrs S₂) A₂ B₂ :=
  hsafe.expand_left (multisetBoxAddrs_subset_allAddrs S₁) hB₂
    (fun _ hy ↦ hstep.mem_allAddrs_or_desc hy)
    (fun _ hy ↦ hstep.mem_boxAddrs_or_desc hy)

end StepAddrs

/-! ## Appendix Section 4.2.1: Spend-from-Genesis Reduction Trace (`main.tex:980-1060`) -/

section SpendExample

/-- Repeated `[Pair]` reduction on iterated tensors against iterated pars. -/
theorem stepStar_tensorList_parrList (es₁ es₂ : List (Expr α Coin))
    (e₁ e₂ : Expr α Coin) (hlen : es₁.length = es₂.length) :
    StepStar {Txn.mk (Expr.tensorList es₁ e₁) (Expr.parrList es₂ e₂)}
      (Txn.mk e₁ e₂ ::ₘ zipTxns es₁ es₂) := by
  induction es₁ generalizing es₂ with
  | nil =>
    cases es₂ with
    | nil =>
      simp only [Expr.tensorList_nil, Expr.parrList_nil, zipTxns_nil_right, Multiset.cons_zero]
      exact .refl
    | cons _ _ => simp at hlen
  | cons a es₁ ih =>
    cases es₂ with
    | nil => simp at hlen
    | cons b es₂ =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      have h1 : Step {Txn.mk (Expr.tensorList (a :: es₁) e₁) (Expr.parrList (b :: es₂) e₂)}
          (Txn.mk a b ::ₘ {Txn.mk (Expr.tensorList es₁ e₁) (Expr.parrList es₂ e₂)}) := by
        simpa only [Expr.tensorList_cons, Expr.parrList_cons, Multiset.cons_zero] using
          Step.pair (R := 0) (Txn.isPair_mk (.tensor a (Expr.tensorList es₁ e₁))
            (.parr b (Expr.parrList es₂ e₂)))
      have h2 := (ih es₂ hlen).add_left {Txn.mk a b}
      have heq : {Txn.mk a b} + (Txn.mk e₁ e₂ ::ₘ zipTxns es₁ es₂) =
          Txn.mk e₁ e₂ ::ₘ zipTxns (a :: es₁) (b :: es₂) := by
        simp only [zipTxns_cons, Multiset.singleton_add]
        exact Multiset.cons_swap _ _ _
      rw [← heq]
      exact Relation.ReflTransGen.head h1 (by simpa only [Multiset.singleton_add] using h2)

/-- Repeated `[Transaction]` reduction forwarding coin assignments from `srcs` to `dsts`. -/
theorem stepStar_forward_coins (coin : Coin) (srcs dsts : List (Addr α))
    (hlen : srcs.length = dsts.length) :
    StepStar
      (zipTxns (srcs.map Expr.addr) (dsts.map Expr.addr) +
        Multiset.ofList (srcs.map fun a ↦ Txn.mk (.addr a) (.currency coin)))
      (Multiset.ofList (dsts.map fun b ↦ Txn.mk (.addr b) (.currency coin))) := by
  induction srcs generalizing dsts with
  | nil =>
    cases dsts with
    | nil =>
      simp only [List.map_nil, zipTxns_nil_right, Multiset.coe_nil, Multiset.add_zero]
      exact .refl
    | cons _ _ => simp at hlen
  | cons s srcs ih =>
    cases dsts with
    | nil => simp at hlen
    | cons d dsts =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      have hstep :
          Step
            (Txn.mk (.addr s) (.addr d) ::ₘ Txn.mk (.addr s) (.currency coin) ::ₘ
              (zipTxns (srcs.map Expr.addr) (dsts.map Expr.addr) +
                Multiset.ofList (srcs.map fun a ↦ Txn.mk (.addr a) (.currency coin))))
            (Txn.mk (.addr d) (.currency coin) ::ₘ
              (zipTxns (srcs.map Expr.addr) (dsts.map Expr.addr) +
                Multiset.ofList (srcs.map fun a ↦ Txn.mk (.addr a) (.currency coin)))) :=
        Step.transaction (Txn.isPair_mk_symm (.addr d) (.addr s))
          (Txn.isPair_mk (.addr s) (.currency coin))
      have hrew :
          zipTxns ((s :: srcs).map Expr.addr) ((d :: dsts).map Expr.addr) +
              Multiset.ofList ((s :: srcs).map fun a ↦ Txn.mk (.addr a) (.currency coin)) =
            Txn.mk (.addr s) (.addr d) ::ₘ Txn.mk (.addr s) (.currency coin) ::ₘ
              (zipTxns (srcs.map Expr.addr) (dsts.map Expr.addr) +
                Multiset.ofList (srcs.map fun a ↦ Txn.mk (.addr a) (.currency coin))) := by
        simp only [List.map_cons, zipTxns_cons, ← Multiset.cons_coe, Multiset.cons_add,
          Multiset.add_cons]
        exact Multiset.cons_swap _ _ _
      rw [hrew]
      have hrest := (ih dsts hlen).add_left {Txn.mk (.addr d) (.currency coin)}
      rw [List.map_cons, ← Multiset.cons_coe]
      exact Relation.ReflTransGen.head hstep (by simpa only [Multiset.singleton_add] using hrest)

/-- Formalization of Meredith's spend-from-genesis execution trace (`main.tex:980-1060`):
selecting the `genesis` branch from `choose(){ genesis ; burn }` and applying a spend
expression transferring coins from `srcs` (length `I`) to `dsts` (length `I`) while keeping
`keep ++ [lastAddr]` reduces in multi-step `→*` to the ledger assigning `coin` to
`dsts ++ keep ++ [lastAddr]`. -/
theorem spend_from_genesis_reduces (coin : Coin)
    (srcs dsts keep : List (Addr α)) (lastAddr : Addr α)
    (hlen : srcs.length = dsts.length) :
    let initAddrs := srcs ++ keep
    let outExpr := Expr.tensorList ((dsts ++ keep).map Expr.addr) (.addr lastAddr)
    let genExpr := Expr.tensorList (initAddrs.map Expr.addr) (.addr lastAddr)
    let genTxns := (initAddrs ++ [lastAddr]).map fun a ↦ (Expr.addr a, Expr.currency coin)
    let burnTxns := (initAddrs ++ [lastAddr]).map fun a ↦ (Expr.addr a, Expr.disposal)
    let spendMenu := Expr.choose [] genExpr [] genTxns genExpr [] burnTxns
    let spendArg := Expr.parrList ((dsts ++ keep).map Expr.addr) (.addr lastAddr)
    ProgramStepStar
      ⟨[outExpr], {Txn.mk spendMenu (.inl spendArg)}⟩
      ⟨[outExpr],
        Multiset.ofList (((dsts ++ keep) ++ [lastAddr]).map fun a ↦
          Txn.mk (.addr a) (.currency coin))⟩ := by
  intro initAddrs outExpr genExpr genTxns burnTxns spendMenu spendArg
  apply ProgramStepStar.of_stepStar
  -- Step 1: `[Left]` selects the genesis branch
  have h1 : Step {Txn.mk spendMenu (.inl spendArg)}
      (Txn.mk genExpr spendArg ::ₘ
        Multiset.ofList ((initAddrs ++ [lastAddr]).map fun a ↦
          Txn.mk (.addr a) (.currency coin))) := by
    have hraw := Step.left (R := 0)
      (Txn.isPair_mk spendMenu (.inl spendArg)) (by rfl)
    have hmap : genTxns.map Txn.ofPair =
        (initAddrs ++ [lastAddr]).map fun a ↦ Txn.mk (.addr a) (.currency coin) := by
      simp [genTxns, Function.comp_def]
    simpa only [hmap, List.map_nil, zipTxns_nil_left, Multiset.add_zero, Multiset.cons_zero]
      using hraw
  -- Step 2: repeated `[Pair]` unpacks the tensor against the par
  have hlen_all : (initAddrs.map (Expr.addr (Coin := Coin))).length =
      ((dsts ++ keep).map (Expr.addr (Coin := Coin))).length := by
    simp [initAddrs, hlen]
  have h2 := (stepStar_tensorList_parrList (initAddrs.map Expr.addr)
    ((dsts ++ keep).map Expr.addr) (.addr lastAddr) (.addr lastAddr) hlen_all).add_right
    (Multiset.ofList ((initAddrs ++ [lastAddr]).map fun a ↦ Txn.mk (.addr a) (.currency coin)))
  -- Step 3: repeated `[Transaction]` forwards coin assignments to `dsts ++ keep ++ [lastAddr]`
  have hlen_full : (initAddrs ++ [lastAddr]).length = ((dsts ++ keep) ++ [lastAddr]).length := by
    simp [initAddrs, hlen]
  have h3 := stepStar_forward_coins coin (initAddrs ++ [lastAddr])
    ((dsts ++ keep) ++ [lastAddr]) hlen_full
  have hbridge :
      (Txn.mk (.addr lastAddr) (.addr lastAddr) ::ₘ
          zipTxns (initAddrs.map Expr.addr) ((dsts ++ keep).map Expr.addr)) +
        Multiset.ofList ((initAddrs ++ [lastAddr]).map fun a ↦ Txn.mk (.addr a) (.currency coin)) =
      zipTxns ((initAddrs ++ [lastAddr]).map Expr.addr)
          (((dsts ++ keep) ++ [lastAddr]).map Expr.addr) +
        Multiset.ofList ((initAddrs ++ [lastAddr]).map fun a ↦
          Txn.mk (.addr a) (.currency coin)) := by
    congr 1
    have hmap1 : (initAddrs ++ [lastAddr]).map (Expr.addr (Coin := Coin)) =
        initAddrs.map Expr.addr ++ [Expr.addr lastAddr] := by simp
    have hmap2 : ((dsts ++ keep) ++ [lastAddr]).map (Expr.addr (Coin := Coin)) =
        (dsts ++ keep).map Expr.addr ++ [Expr.addr lastAddr] := by simp
    rw [hmap1, hmap2, zipTxns_append hlen_all, zipTxns_cons, zipTxns_nil_left,
      Multiset.cons_zero, Multiset.add_comm, Multiset.singleton_add]
  refine Relation.ReflTransGen.head h1 ?_
  have h12 : StepStar
      (Txn.mk genExpr spendArg ::ₘ
        Multiset.ofList ((initAddrs ++ [lastAddr]).map fun a ↦ Txn.mk (.addr a) (.currency coin)))
      ((Txn.mk (.addr lastAddr) (.addr lastAddr) ::ₘ
          zipTxns (initAddrs.map Expr.addr) ((dsts ++ keep).map Expr.addr)) +
        Multiset.ofList ((initAddrs ++ [lastAddr]).map fun a ↦
          Txn.mk (.addr a) (.currency coin))) := by
    simpa only [Multiset.singleton_add] using h2
  exact h12.trans (hbridge ▸ h3)

/-- The ledger output of `spend_from_genesis_reduces` is a normal form (no further reductions
exist) whenever the resulting recipient addresses are pairwise distinct. -/
theorem ledger_normal_of_nodup (coin : Coin) (addrs : List (Addr α)) (hnodup : addrs.Nodup) :
    Relation.Normal Step
      (Multiset.ofList (addrs.map fun a ↦ Txn.mk (.addr a) (.currency coin))) := by
  rintro ⟨S', hstep⟩
  generalize hS : Multiset.ofList (addrs.map fun a ↦ Txn.mk (.addr a) (.currency coin)) = S at hstep
  cases hstep with
  | @transaction R t₁ t₂ e₁ e₂ x h₁ h₂ =>
    have ht1 : t₁ ∈ Multiset.ofList (addrs.map fun a ↦ Txn.mk (.addr a) (.currency coin)) := by
      rw [hS]; exact Multiset.mem_cons_self _ _
    have ht12 : t₁ ::ₘ t₂ ::ₘ 0 ≤
        Multiset.ofList (addrs.map fun a ↦ Txn.mk (.addr a) (.currency coin)) := by
      rw [hS]
      exact Multiset.cons_le_cons t₁ (Multiset.cons_le_cons t₂ (Multiset.zero_le R))
    have hx₁ : t₁ = Txn.mk (.addr x) (.currency coin) := by
      rw [Multiset.mem_coe, List.mem_map] at ht1
      obtain ⟨a, _, rfl⟩ := ht1
      rcases Txn.isPair_iff.mp h₁ with ⟨_, h⟩ | ⟨h, _⟩
      · cases h
      · cases h; rfl
    have ht2 : t₂ ∈ Multiset.ofList (addrs.map fun a ↦ Txn.mk (.addr a) (.currency coin)) := by
      rw [hS]; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)
    have hx₂ : t₂ = Txn.mk (.addr x) (.currency coin) := by
      rw [Multiset.mem_coe, List.mem_map] at ht2
      obtain ⟨a, _, rfl⟩ := ht2
      rcases Txn.isPair_iff.mp h₂ with ⟨h, _⟩ | ⟨_, h⟩
      · cases h; rfl
      · cases h
    subst hx₁; subst hx₂
    have hnd : (Multiset.ofList (addrs.map fun a ↦ Txn.mk (.addr a) (.currency coin))).Nodup := by
      rw [Multiset.coe_nodup]
      refine hnodup.map ?_
      intro a b hab
      have := congrArg Txn.lhs hab
      simpa using this
    have hnd2 := Multiset.nodup_of_le ht12 hnd
    simp at hnd2
  | @pair R t _ _ _ _ h₁ =>
    have ht : t ∈ Multiset.ofList (addrs.map fun a ↦ Txn.mk (.addr a) (.currency coin)) := by
      rw [hS]; exact Multiset.mem_cons_self _ _
    rw [Multiset.mem_coe, List.mem_map] at ht
    obtain ⟨a, _, rfl⟩ := ht
    rcases Txn.isPair_iff.mp h₁ with ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
  | @left R t _ _ _ _ _ _ _ _ h₁ _ =>
    have ht : t ∈ Multiset.ofList (addrs.map fun a ↦ Txn.mk (.addr a) (.currency coin)) := by
      rw [hS]; exact Multiset.mem_cons_self _ _
    rw [Multiset.mem_coe, List.mem_map] at ht
    obtain ⟨a, _, rfl⟩ := ht
    rcases Txn.isPair_iff.mp h₁ with ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
  | @right R t _ _ _ _ _ _ _ _ h₁ _ =>
    have ht : t ∈ Multiset.ofList (addrs.map fun a ↦ Txn.mk (.addr a) (.currency coin)) := by
      rw [hS]; exact Multiset.mem_cons_self _ _
    rw [Multiset.mem_coe, List.mem_map] at ht
    obtain ⟨a, _, rfl⟩ := ht
    rcases Txn.isPair_iff.mp h₁ with ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
  | @read R t _ _ _ _ _ h₁ _ =>
    have ht : t ∈ Multiset.ofList (addrs.map fun a ↦ Txn.mk (.addr a) (.currency coin)) := by
      rw [hS]; exact Multiset.mem_cons_self _ _
    rw [Multiset.mem_coe, List.mem_map] at ht
    obtain ⟨a, _, rfl⟩ := ht
    rcases Txn.isPair_iff.mp h₁ with ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
  | @dispose R t _ _ _ _ h₁ =>
    have ht : t ∈ Multiset.ofList (addrs.map fun a ↦ Txn.mk (.addr a) (.currency coin)) := by
      rw [hS]; exact Multiset.mem_cons_self _ _
    rw [Multiset.mem_coe, List.mem_map] at ht
    obtain ⟨a, _, rfl⟩ := ht
    rcases Txn.isPair_iff.mp h₁ with ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
  | @copy R t _ _ _ _ _ _ h₁ =>
    have ht : t ∈ Multiset.ofList (addrs.map fun a ↦ Txn.mk (.addr a) (.currency coin)) := by
      rw [hS]; exact Multiset.mem_cons_self _ _
    rw [Multiset.mem_coe, List.mem_map] at ht
    obtain ⟨a, _, rfl⟩ := ht
    rcases Txn.isPair_iff.mp h₁ with ⟨h, _⟩ | ⟨h, _⟩ <;> cases h

end SpendExample

end Papers.arxiv_1506_01001
