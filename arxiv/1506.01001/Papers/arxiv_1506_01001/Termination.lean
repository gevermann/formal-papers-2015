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
public import Papers.arxiv_1506_01001.SemTypedBoxes
import Mathlib.Data.Fintype.Order

/-! # Strong Normalization and Termination of Linearly Typed Blockchain Scripts

Main theorem of L. G. Meredith, *"Linear Types Can Change the Blockchain"* (`arXiv:1506.01001`,
§1–§2 and Appendix Section 4; Abramsky 1993, §7):

1. **Fundamental Theorem of Logical Relations (`Typed.semTyped`)**: every typing derivation
   `Typed g Γ S` is semantically valid under arbitrary binary copy-path renamings `π`.
2. **Strong Normalization (`well_typed_strongly_normalizing`)**: over any infinite address type
   `α`, every well-typed transaction multiset (pure CLL `g = false` or genesis-seeded `g = true`)
   is strongly normalizing (`Relation.SN Step S`).
3. **Program-Level Termination on `Cslib.Foundations.Relation.Termination`**:
   - `well_typed_program_strongly_normalizing`: `TypedProgram g p Γ → Relation.SN ProgramStep p`
   - `well_typed_program_normalizable`: `TypedProgram g p Γ → Relation.Normalizable ProgramStep p`
   - `well_typed_no_infinite_execution`: no infinite reduction chain starts from a well-typed
     blockchain program (`Relation.SN.iff_isEmpty_chain`)
   - `well_typed_terminating`: `Relation.Terminating` on the subtype of well-typed programs
   - `genesisProgram_strongly_normalizing`: Meredith's genesis block (`main.tex:918-927`) is
     strongly normalizing.
4. **Non-Degenerate End-to-End Witness**: `replicatedSpendProgram`, a concrete well-typed program
   exercising `[Replication]`, `[Contraction]` (`[Copy]`), `[Storage]` (`[Read]`), `[Disposal]`
   (`[Dispose]`), `[Cut]` (`[Transaction]`), and genesis currency, together with its 3-step
   reduction trace and strong normalization theorem.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_1506_01001

open Cslib.Logic.CLL
open Cslib.Logic.CLL.Proposition

section Termination

variable {α Coin : Type*} [DecidableEq α]

/-- **Fundamental Theorem of Logical Relations**: every typing derivation `Typed g Γ S` is
semantically valid under arbitrary binary copy-path renamings `π`. -/
theorem Typed.semTyped [Infinite α] {g : Bool} {Γ : List (Expr α Coin × Proposition Coin)}
    {S : Multiset (Txn α Coin)} (h : Typed g Γ S) :
    ∀ π : List Bool, SemTyped (renamePathCtx π Γ) (renamePathMultiset π S) := by
  induction h with
  | ax x A => exact semTyped_ax x A
  | genesisCoin c _ => exact semTyped_genesisCoin c
  | exchange hperm _ ih => intro π; exact semTyped_exchange hperm π (ih π)
  | cut _ _ hsafe ih₁ ih₂ => intro π; exact semTyped_cut hsafe π (ih₁ π) (ih₂ π)
  | tensor _ _ hsafe ih₁ ih₂ => intro π; exact semTyped_tensor hsafe π (ih₁ π) (ih₂ π)
  | parr _ ih => intro π; exact semTyped_parr π (ih π)
  | «with» _ _ hL hR hX hnd hsL hsR ihL ihR =>
    intro π; exact semTyped_with hL hR hX hnd hsL hsR π (ihL π) (ihR π)
  | inl _ ih => intro π; exact semTyped_inl π (ih π)
  | inr _ ih => intro π; exact semTyped_inr π (ih π)
  | storage _ ih => intro π; exact semTyped_storage π (ih π)
  | disposal _ ih => intro π; exact semTyped_disposal π (ih π)
  | contraction _ ih => intro π; exact semTyped_contraction π (ih π)
  | replication _ hE hX hnd hpf hdisj ih =>
    exact semTyped_replication hE hX hnd hpf hdisj ih

private theorem exists_fresh_var_comps [Infinite α] (As : List (Proposition Coin))
    (avoidA avoidB : Finset (Addr α)) (hB : avoidB ⊆ avoidA) :
    ∃ cs : List (Comp α Coin),
      CompListTyped cs As ∧
      cs.Pairwise Comp.Safe ∧
      BoxSafe avoidA avoidB (compListAllAddrs cs) (compListBoxAddrs cs) := by
  induction As generalizing avoidA avoidB with
  | nil =>
    exact ⟨[], .nil, .nil, by simpa using BoxSafe.empty_right avoidA avoidB⟩
  | cons A As ih =>
    obtain ⟨a, ha⟩ := exists_fresh_base avoidA
    let x : Addr α := Addr.ofBase a
    have hsafe_ax : BoxSafe avoidA avoidB {x} ∅ := by
      refine BoxSafe.of_disjoint_bases hB (Finset.empty_subset _) ?_
      rw [Finset.disjoint_left]
      intro b hb1 hb2
      simp only [Finset.image_singleton, Finset.mem_singleton, x, Addr.ofBase_base] at hb2
      subst hb2
      rcases Finset.mem_image.mp hb1 with ⟨z, hz, hzb⟩
      exact ha z hz hzb
    obtain ⟨cs, hct, hpw, hsafe_cs⟩ := ih (insert x avoidA) avoidB
      (hB.trans (Finset.subset_insert x avoidA))
    refine ⟨(.addr x, 0) :: cs, .cons (addr_mem_interp A x) hct, ?_, ?_⟩
    · rw [List.pairwise_cons]
      refine ⟨fun d hd ↦ Comp.Safe.of_boxSafe ?_, hpw⟩
      have h1 := hsafe_cs.mono (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self x avoidA))
        (Finset.empty_subset _) (mem_compListAllAddrs_of_mem hd) (mem_compListBoxAddrs_of_mem hd)
      simpa [Comp.allAddrs_mk, Comp.boxAddrs_mk] using h1
    · simp only [compListAllAddrs_cons, compListBoxAddrs_cons, Comp.allAddrs_mk, Comp.boxAddrs_mk,
        Expr.allAddrs_addr, Expr.boxAddrs_addr, multisetAllAddrs_zero, multisetBoxAddrs_zero,
        Finset.union_empty]
      exact hsafe_ax.union_right
        (hsafe_cs.mono (Finset.subset_insert x avoidA) (Finset.Subset.refl _)
          (Finset.Subset.refl _) (Finset.Subset.refl _))

/-- **Main Theorem (Strong Normalization)**: over any infinite address type `α`, every
well-typed transaction multiset `S` (pure CLL `g = false` or genesis-seeded `g = true`) is
strongly normalizing under Meredith's operational semantics (`arXiv:1506.01001`, §1–§2, §4). -/
theorem well_typed_strongly_normalizing [Infinite α] {g : Bool}
    {Γ : List (Expr α Coin × Proposition Coin)} {S : Multiset (Txn α Coin)}
    (h : Typed g Γ S) : Relation.SN Step S := by
  have hsem : SemTyped Γ S := by
    simpa [renamePathCtx_nil_path, renamePathMultiset_nil] using h.semTyped []
  obtain ⟨cs, hct, hpw, hsafe⟩ := exists_fresh_var_comps (Γ.map fun p ↦ p.2⫠)
    (judgAllAddrs Γ S) (judgBoxAddrs Γ S) (judgBoxAddrs_subset_allAddrs Γ S)
  have hsn := hsem.apply hct hpw hsafe
  exact sn_of_le (le_trans (Multiset.le_add_right S (compListSum cs))
    (Multiset.le_add_right _ _)) hsn

/-- **Program-Level Strong Normalization**: every well-typed blockchain program strongly normalizes
under `ProgramStep` (`Cslib.Foundations.Relation.Termination`). -/
theorem well_typed_program_strongly_normalizing [Infinite α] {g : Bool}
    {p : Program α Coin} {Γ : List (Proposition Coin)} (h : TypedProgram g p Γ) :
    Relation.SN ProgramStep p :=
  program_sn_of_step_sn (well_typed_strongly_normalizing h.typed)

/-- **Program-Level Normalizability**: every well-typed blockchain program reaches an irreducible
normal form in finitely many steps (`Relation.SN.normalizable`). -/
theorem well_typed_program_normalizable [Infinite α] {g : Bool}
    {p : Program α Coin} {Γ : List (Proposition Coin)} (h : TypedProgram g p Γ) :
    Relation.Normalizable ProgramStep p :=
  (well_typed_program_strongly_normalizing h).normalizable

/-- **No Infinite Execution Chains**: there is no infinite sequence of `ProgramStep` reductions
starting from any well-typed blockchain program (`Relation.SN.iff_isEmpty_chain`). -/
theorem well_typed_no_infinite_execution [Infinite α] {g : Bool}
    {p : Program α Coin} {Γ : List (Proposition Coin)} (h : TypedProgram g p Γ) :
    IsEmpty { f : ℕ → Program α Coin | f 0 = p ∧ ∀ n, ProgramStep (f n) (f (n + 1)) } :=
  (Relation.SN.iff_isEmpty_chain (r := ProgramStep) (x := p)).mp
    (well_typed_program_strongly_normalizing h)

end Termination

/-- **Well-Foundedness (`Relation.Terminating`)**: `ProgramStep` is a terminating relation on the
subtype of well-typed blockchain programs (`Cslib.Foundations.Relation.Termination`). -/
theorem well_typed_terminating (α Coin : Type*) [DecidableEq α] [Infinite α] (g : Bool) :
    Relation.Terminating
      (α := { p : Program α Coin // ∃ Γ, TypedProgram g p Γ })
      (fun p q ↦ ProgramStep p.1 q.1) := by
  rw [Relation.Terminating.iff_forall_sn]
  rintro ⟨p, Γ, hp⟩
  exact (well_typed_program_strongly_normalizing hp).onFun_of_image

/-- **Genesis Block Strong Normalization**: Meredith's genesis block (`main.tex:918-927`) is
strongly normalizing under `ProgramStep` over any infinite address type `α`. -/
theorem genesisProgram_strongly_normalizing {α Coin : Type*} [Infinite α] (coin : Coin)
    (addrs : List (Addr α)) (lastAddr : Addr α)
    (hbase : ((addrs ++ [lastAddr]).map Addr.base).Nodup) :
    Relation.SN ProgramStep (genesisProgram coin addrs lastAddr) := by
  classical
  exact well_typed_program_strongly_normalizing (genesisProgram_typed coin addrs lastAddr hbase)

/-! ## Concrete Non-Degenerate End-to-End Witness -/

section Witness

open Cslib.Logic.CLL.Proposition

/-- Concrete replicated box `!( ){ coin 0 }[]` (`!atom 0`) paired against a contraction
`copy(read(x₁), _)` (`?(atom 0)⊥`) via `[Cut]`: exercises `[Replication]`, `[Contraction]`,
`[Storage]`, `[Disposal]`, `[Cut]`, and `[genesisCoin]` simultaneously. -/
def replicatedSpendProgram : Program ℕ ℕ :=
  { outputs := [.addr (Addr.ofBase 1)]
    txns :=
      {Txn.mk (.bang [] (.currency 0) [] [])
        (.contract (.storage (.addr (Addr.ofBase 1))) .disposal)} }

/-- `replicatedSpendProgram` is well-typed (`TypedProgram true`) with output type `atom 0`. -/
theorem replicatedSpendProgram_typed :
    TypedProgram true replicatedSpendProgram [.atom 0] := by
  refine TypedProgram.intro rfl ?_
  have hgen : Typed (α := ℕ) true [(.currency 0, .atom 0)] 0 := .genesisCoin 0 rfl
  have hbox : Typed (α := ℕ) true [(.bang [] (.currency 0) [] [], !.atom 0)] 0 := by
    simpa using Typed.replication (xs := []) (es := []) (ts := []) (Gs := []) hgen
      rfl rfl List.nodup_nil
      (PrefixFree.of_path_nil fun x hx ↦ by simp [Expr.allAddrs_bang, listExprAllAddrs_nil] at hx)
      (by simp)
  have hax : Typed (α := ℕ) true
      [(.addr (Addr.ofBase 1), (.atom 0)⫠), (.addr (Addr.ofBase 1), .atom 0)] 0 :=
    .ax (Addr.ofBase 1) (.atom 0)
  have hsto : Typed (α := ℕ) true
      [(.storage (.addr (Addr.ofBase 1)), ʔ((.atom 0)⫠)), (.addr (Addr.ofBase 1), .atom 0)] 0 :=
    .storage hax
  have hdisp : Typed (α := ℕ) true
      [(.disposal, ʔ((.atom 0)⫠)),
       (.storage (.addr (Addr.ofBase 1)), ʔ((.atom 0)⫠)),
       (.addr (Addr.ofBase 1), .atom 0)] 0 :=
    .disposal hsto
  have hswap : Typed (α := ℕ) true
      [(.storage (.addr (Addr.ofBase 1)), ʔ((.atom 0)⫠)),
       (.disposal, ʔ((.atom 0)⫠)),
       (.addr (Addr.ofBase 1), .atom 0)] 0 :=
    .exchange (List.Perm.swap _ _ _) hdisp
  have hcon : Typed (α := ℕ) true
      [(.contract (.storage (.addr (Addr.ofBase 1))) .disposal, ʔ((.atom 0)⫠)),
       (.addr (Addr.ofBase 1), .atom 0)] 0 :=
    .contraction hswap
  have hcut := Typed.cut hbox hcon (by
    simp only [judgAllAddrs_zero, judgBoxAddrs_zero, ctxAllAddrs_cons, ctxAllAddrs_nil,
      ctxBoxAddrs_cons, ctxBoxAddrs_nil, Expr.allAddrs_bang, Expr.boxAddrs_bang,
      Expr.allAddrs_currency, listExprAllAddrs_nil, List.toFinset_nil, List.foldr_nil,
      Finset.union_empty]
    exact BoxSafe.empty_left _ _)
  simpa [replicatedSpendProgram] using hcut

/-- `replicatedSpendProgram` executes cleanly in 3 steps (`[Copy]`, `[Read]`, `[Dispose]`) to
deliver `coin 0` to `Addr.ofBase 1`, and is strongly normalizing by
`well_typed_program_strongly_normalizing`. -/
theorem replicatedSpendProgram_reduces_and_sn :
    ProgramStepStar replicatedSpendProgram
      { outputs := [.addr (Addr.ofBase 1)]
        txns := {Txn.mk (.currency 0) (.addr (Addr.ofBase 1))} } ∧
    Relation.SN ProgramStep replicatedSpendProgram := by
  refine ⟨?_, well_typed_program_strongly_normalizing replicatedSpendProgram_typed⟩
  let box : Expr ℕ ℕ := .bang [] (.currency 0) [] []
  have h1 : Step {Txn.mk box (.contract (.storage (.addr (Addr.ofBase 1))) .disposal)}
      (Txn.mk box (.storage (.addr (Addr.ofBase 1))) ::ₘ Txn.mk box .disposal ::ₘ 0) := by
    have hcopy := Step.copy (R := (0 : Multiset (Txn ℕ ℕ)))
      (xs := []) (e := .currency 0) (e₁ := .storage (.addr (Addr.ofBase 1)))
      (e₂ := .disposal) (es := []) (ts := []) (Txn.isPair_mk _ _)
    have hL : box.renameLeft = box := by
      simp [box, Expr.renameLeft_eq, Expr.renamePath_bang]
    have hR : box.renameRight = box := by
      simp [box, Expr.renameRight_eq, Expr.renamePath_bang]
    simpa [box, hL, hR] using hcopy
  have h2 : Step
      (Txn.mk box (.storage (.addr (Addr.ofBase 1))) ::ₘ Txn.mk box .disposal ::ₘ 0)
      (Txn.mk (.currency 0) (.addr (Addr.ofBase 1)) ::ₘ Txn.mk box .disposal ::ₘ 0) := by
    have hread := Step.read (R := Txn.mk box .disposal ::ₘ 0)
      (xs := []) (e := .currency 0) (e' := .addr (Addr.ofBase 1))
      (es := []) (ts := []) (Txn.isPair_mk _ _) rfl
    simpa [box] using hread
  have h3 : Step
      (Txn.mk (.currency 0) (.addr (Addr.ofBase 1)) ::ₘ Txn.mk box .disposal ::ₘ 0)
      {Txn.mk (.currency 0) (.addr (Addr.ofBase 1))} := by
    rw [Multiset.cons_swap]
    have hdisp := Step.dispose (R := {Txn.mk (.currency 0) (.addr (Addr.ofBase 1))})
      (xs := []) (e := .currency 0) (es := []) (ts := []) (Txn.isPair_mk _ _)
    simpa [box] using hdisp
  exact ProgramStepStar.of_stepStar (Relation.ReflTransGen.head h1
    (Relation.ReflTransGen.head h2 (Relation.ReflTransGen.single h3)))

end Witness

end Papers.arxiv_1506_01001
