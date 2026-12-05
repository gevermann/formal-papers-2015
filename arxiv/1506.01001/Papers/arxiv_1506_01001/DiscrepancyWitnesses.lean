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
public import Papers.arxiv_1506_01001.Typing

/-! # Soundness Models and Source Discrepancy Witnesses

Formal Lean 4 witnesses backing `Papers/arxiv-1506.01001/README.md` (`## Formalization Notes`)
for the typographical discrepancies in Appendix Section 4 of L. G. Meredith, *"Linear Types Can
Change the Blockchain"* (`arXiv:1506.01001`):

1. **`main.tex:1112` (`[Replication]`):** Boolean soundness (`cll_sound_bool`) establishes that
   `⊢ !atom c` is unprovable in `Cslib.Logic.CLL.Proof` (`not_provable_bang_atom`), whereas
   keeping the stray `, Γ` in the premise of `[Replication]` makes `⊢ (!(){(x){}} : !atom c){}`
   derivable (`literal_replication_unsound`).
2. **`main.tex:1104` (`[Disposal]`):** A three-valued relevant phase semantics (`TriVal`,
   `evalTri`, `ValidTri`) shows that replacing standard CLL weakening with the verbatim premise
   `(t : A, Γ)` renders `⊢ ?(atom d), atom c, (atom c)⫠` (`c ≠ d`) underivable despite being
   provable in `Cslib.Logic.CLL.Proof` (`literal_disposal_breaks_weakening`).
3. **`main.tex:964` (`[Read]`):** Inside a well-typed genesis-backed replicated box
   `!(){(x){txn(x, coin)}}`, Abramsky's `[Read]` retains the internal transaction `txn(x, coin)`
   and delivers `coin` to address `z`, whereas the literal RHS omitting `; \vec{t}` drops
   `txn(x, coin)` (`literal_read_drops_internal_txns`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_1506_01001

open Cslib.Logic.CLL
open Cslib.Logic.CLL.Proposition
open Cslib.Logic.InferenceSystem

section BooleanSoundness

variable {Coin : Type*}

/-- Standard 2-element Boolean interpretation of `Cslib.Logic.CLL.Proposition`. -/
def evalBool : Proposition Coin → Bool
  | .atom _ => false
  | .atomDual _ => true
  | .one => true
  | .bot => false
  | .top => true
  | .zero => false
  | .tensor a b => evalBool a && evalBool b
  | .parr a b => evalBool a || evalBool b
  | .oplus a b => evalBool a || evalBool b
  | .with a b => evalBool a && evalBool b
  | .bang a => evalBool a
  | .quest a => evalBool a

theorem evalBool_dual (a : Proposition Coin) : evalBool (a⫠) = !(evalBool a) := by
  induction a with
  | atom _ => rfl
  | atomDual _ => rfl
  | one => rfl
  | bot => rfl
  | top => rfl
  | zero => rfl
  | tensor a b iha ihb => simp [cll_dual_tensor, evalBool, iha, ihb]
  | parr a b iha ihb => simp [cll_dual_parr, evalBool, iha, ihb]
  | oplus a b iha ihb => simp [cll_dual_oplus, evalBool, iha, ihb]
  | «with» a b iha ihb => simp [cll_dual_with, evalBool, iha, ihb]
  | bang a iha => simp [cll_dual_bang, evalBool, iha]
  | quest a iha => simp [cll_dual_quest, evalBool, iha]

/-- Boolean soundness of `Cslib.Logic.CLL.Proof`: every provable sequent contains a formula
evaluating to `true` under `evalBool`. -/
theorem cll_sound_bool {Γ : Sequent Coin} (p : ⇓Γ) : ∃ a ∈ Γ, evalBool a = true := by
  induction p with
  | @ax a =>
    cases h : evalBool a
    · exact ⟨a⫠, by simp, by simp [evalBool_dual, h]⟩
    · exact ⟨a, by simp, h⟩
  | @cut a Γ Δ _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨x, hx, htx⟩
    rcases ih₂ with ⟨y, hy, hty⟩
    simp only [Multiset.mem_cons] at hx hy
    rcases hx with rfl | hxΓ
    · rcases hy with rfl | hyΔ
      · rw [evalBool_dual, htx] at hty
        cases hty
      · exact ⟨y, Multiset.mem_add.mpr (.inr hyΔ), hty⟩
    · exact ⟨x, Multiset.mem_add.mpr (.inl hxΓ), htx⟩
  | one => exact ⟨1, by simp, rfl⟩
  | bot _ ih =>
    rcases ih with ⟨x, hx, htx⟩
    exact ⟨x, Multiset.mem_cons_of_mem hx, htx⟩
  | @parr a b Γ _ ih =>
    rcases ih with ⟨x, hx, htx⟩
    simp only [Multiset.mem_cons] at hx
    rcases hx with rfl | rfl | hxΓ
    · exact ⟨x ⅋ b, Multiset.mem_cons_self _ _, by simp [evalBool, htx]⟩
    · exact ⟨a ⅋ x, Multiset.mem_cons_self _ _, by simp [evalBool, htx]⟩
    · exact ⟨x, Multiset.mem_cons_of_mem hxΓ, htx⟩
  | @tensor a Γ b Δ _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨x, hx, htx⟩
    rcases ih₂ with ⟨y, hy, hty⟩
    simp only [Multiset.mem_cons] at hx hy
    rcases hx with rfl | hxΓ
    · rcases hy with rfl | hyΔ
      · exact ⟨x ⊗ y, Multiset.mem_cons_self _ _, by simp [evalBool, htx, hty]⟩
      · exact ⟨y, Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (.inr hyΔ)), hty⟩
    · exact ⟨x, Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (.inl hxΓ)), htx⟩
  | @oplus₁ a Γ b _ ih =>
    rcases ih with ⟨x, hx, htx⟩
    simp only [Multiset.mem_cons] at hx
    rcases hx with rfl | hxΓ
    · exact ⟨x ⊕ b, Multiset.mem_cons_self _ _, by simp [evalBool, htx]⟩
    · exact ⟨x, Multiset.mem_cons_of_mem hxΓ, htx⟩
  | @oplus₂ b Γ a _ ih =>
    rcases ih with ⟨x, hx, htx⟩
    simp only [Multiset.mem_cons] at hx
    rcases hx with rfl | hxΓ
    · exact ⟨a ⊕ x, Multiset.mem_cons_self _ _, by simp [evalBool, htx]⟩
    · exact ⟨x, Multiset.mem_cons_of_mem hxΓ, htx⟩
  | @«with» a Γ b _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨x, hx, htx⟩
    rcases ih₂ with ⟨y, hy, hty⟩
    simp only [Multiset.mem_cons] at hx hy
    rcases hx with rfl | hxΓ
    · rcases hy with rfl | hyΓ
      · exact ⟨x & y, Multiset.mem_cons_self _ _, by simp [evalBool, htx, hty]⟩
      · exact ⟨y, Multiset.mem_cons_of_mem hyΓ, hty⟩
    · exact ⟨x, Multiset.mem_cons_of_mem hxΓ, htx⟩
  | top => exact ⟨⊤, Multiset.mem_cons_self _ _, rfl⟩
  | @quest a Γ _ ih =>
    rcases ih with ⟨x, hx, htx⟩
    simp only [Multiset.mem_cons] at hx
    rcases hx with rfl | hxΓ
    · exact ⟨ʔx, Multiset.mem_cons_self _ _, by simpa [evalBool] using htx⟩
    · exact ⟨x, Multiset.mem_cons_of_mem hxΓ, htx⟩
  | weaken _ ih =>
    rcases ih with ⟨x, hx, htx⟩
    exact ⟨x, Multiset.mem_cons_of_mem hx, htx⟩
  | @contract a Γ _ ih =>
    rcases ih with ⟨x, hx, htx⟩
    simp only [Multiset.mem_cons] at hx
    rcases hx with rfl | rfl | hxΓ
    · exact ⟨ʔa, Multiset.mem_cons_self _ _, htx⟩
    · exact ⟨ʔa, Multiset.mem_cons_self _ _, htx⟩
    · exact ⟨x, Multiset.mem_cons_of_mem hxΓ, htx⟩
  | @bang Γ a _ _ ih =>
    rcases ih with ⟨x, hx, htx⟩
    simp only [Multiset.mem_cons] at hx
    rcases hx with rfl | hxΓ
    · exact ⟨!x, Multiset.mem_cons_self _ _, by simpa [evalBool] using htx⟩
    · exact ⟨x, Multiset.mem_cons_of_mem hxΓ, htx⟩

/-- In Classical Linear Logic, the singleton sequent `⊢ !atom c` is unprovable. -/
theorem not_provable_bang_atom (c : Coin) :
    ¬ Nonempty (⇓({!Proposition.atom c} : Sequent Coin)) := by
  rintro ⟨p⟩
  obtain ⟨a, ha, ht⟩ := cll_sound_bool p
  simp only [Multiset.mem_singleton] at ha
  subst ha
  simp [evalBool] at ht

/-- Verbatim `[Replication]` extension matching `main.tex:1112`, where the premise carries an
arbitrary stray context `Γ` that is silently dropped in the conclusion. -/
inductive TypedLiteralRepl {α Coin : Type*} [DecidableEq α] :
    List (Expr α Coin × Proposition Coin) → Multiset (Txn α Coin) → Prop where
  | ofTyped {Γ S} : Typed false Γ S → TypedLiteralRepl Γ S
  | literalReplication {xs : List (Addr α)} {t : Expr α Coin} {A : Proposition Coin}
      {es : List (Expr α Coin)} {ts : List (Expr α Coin × Expr α Coin)}
      {Gs : List (Proposition Coin)} {Γ : List (Expr α Coin × Proposition Coin)} :
      TypedLiteralRepl ((t, A) :: (es.zip (Gs.map Proposition.quest) ++ Γ))
        (Multiset.ofList (ts.map Txn.ofPair)) →
      es.length = Gs.length →
      xs.length = Gs.length →
      TypedLiteralRepl
        ((.bang xs t es ts, !A) :: (xs.map Expr.addr).zip (Gs.map Proposition.quest)) 0

/-- **Discrepancy witness (`main.tex:1112`, `[Replication]`)**: keeping the stray context `, Γ`
in the premise of `[Replication]` derives `⊢ (!(){(x){}} : !atom c){}` from `[Axiom]`, even
though `⊢ !atom c` is unprovable in Classical Linear Logic. -/
theorem literal_replication_unsound {α : Type*} [DecidableEq α] (x : Addr α) (c : Coin) :
    TypedLiteralRepl [(.bang [] (.addr x) [] [], !Proposition.atom c)] 0 ∧
      ¬ Nonempty (⇓({!Proposition.atom c} : Sequent Coin)) := by
  refine ⟨?_, not_provable_bang_atom c⟩
  have hax : Typed false [(.addr x, Proposition.atom c), (.addr x, (Proposition.atom c)⫠)] 0 :=
    Typed.exchange (List.Perm.swap _ _ []) (Typed.ax x (.atom c))
  exact TypedLiteralRepl.literalReplication (xs := []) (es := []) (ts := []) (Gs := [])
    (Γ := [(.addr x, (Proposition.atom c)⫠)]) (TypedLiteralRepl.ofTyped hax) rfl rfl

end BooleanSoundness

section RelevantModel

variable {Coin : Type*}

/-- Three-valued relevant phase semantics (`F < N < T`, from the monoid `(Bool, &&)` with
`⊥ = {true}`) used to show that literal `[Disposal]` (`main.tex:1104`) cannot express CLL
weakening. -/
inductive TriVal where
  | F
  | N
  | T
  deriving DecidableEq

/-- Dual on `TriVal`. -/
def TriVal.dual : TriVal → TriVal
  | .F => .T
  | .N => .N
  | .T => .F

/-- Tensor on `TriVal` (`(⟦A⟧ · ⟦B⟧)⊥⊥` in `(Bool, &&, {true})`). -/
def TriVal.tensor : TriVal → TriVal → TriVal
  | .F, _ => .F
  | _, .F => .F
  | .N, .N => .N
  | .N, .T => .T
  | .T, .N => .T
  | .T, .T => .T

/-- Par on `TriVal` (`(A⊥ ⊗ B⊥)⊥`). -/
def TriVal.parr (a b : TriVal) : TriVal := (a.dual.tensor b.dual).dual

/-- Additive conjunction (`min` in `F < N < T`). -/
def TriVal.with : TriVal → TriVal → TriVal
  | .F, _ => .F
  | _, .F => .F
  | .N, _ => .N
  | _, .N => .N
  | .T, .T => .T

/-- Additive disjunction (`max` in `F < N < T`). -/
def TriVal.oplus : TriVal → TriVal → TriVal
  | .T, _ => .T
  | _, .T => .T
  | .N, _ => .N
  | _, .N => .N
  | .F, .F => .F

/-- Evaluation of CLL formulas in `TriVal`, assigning `F` to `atom d` and `N` to all other
atoms. -/
def evalTri [DecidableEq Coin] (d : Coin) : Proposition Coin → TriVal
  | .atom c => if c = d then .F else .N
  | .atomDual c => if c = d then .T else .N
  | .one => .N
  | .bot => .N
  | .top => .T
  | .zero => .F
  | .tensor a b => (evalTri d a).tensor (evalTri d b)
  | .parr a b => (evalTri d a).parr (evalTri d b)
  | .oplus a b => (evalTri d a).oplus (evalTri d b)
  | .with a b => (evalTri d a).with (evalTri d b)
  | .bang a => evalTri d a
  | .quest a => evalTri d a

private theorem triVal_dual_invol (v : TriVal) : v.dual.dual = v := by
  cases v <;> rfl

private theorem evalTri_dual [DecidableEq Coin] (d : Coin) (a : Proposition Coin) :
    evalTri d (a⫠) = (evalTri d a).dual := by
  induction a with
  | atom c => by_cases h : c = d <;> simp [cll_dual_atom, evalTri, TriVal.dual, h]
  | atomDual c => by_cases h : c = d <;> simp [cll_dual_atomDual, evalTri, TriVal.dual, h]
  | one => rfl
  | bot => rfl
  | top => rfl
  | zero => rfl
  | tensor a b iha ihb =>
    simp only [cll_dual_tensor, evalTri, iha, ihb, TriVal.parr, triVal_dual_invol]
  | parr a b iha ihb =>
    simp only [cll_dual_parr, evalTri, iha, ihb, TriVal.parr]
    cases evalTri d a <;> cases evalTri d b <;> rfl
  | oplus a b iha ihb =>
    simp only [cll_dual_oplus, evalTri, iha, ihb]
    cases evalTri d a <;> cases evalTri d b <;> rfl
  | «with» a b iha ihb =>
    simp only [cll_dual_with, evalTri, iha, ihb]
    cases evalTri d a <;> cases evalTri d b <;> rfl
  | bang a iha => simp only [cll_dual_bang, evalTri, iha]
  | quest a iha => simp only [cll_dual_quest, evalTri, iha]

/-- Sequent validity in the 3-valued relevant phase model: either some formula evaluates to `T`,
or all formulas evaluate to `N`. -/
def ValidTri [DecidableEq Coin] (d : Coin) (Γ : List (Proposition Coin)) : Prop :=
  (∃ A ∈ Γ, evalTri d A = .T) ∨ (∀ A ∈ Γ, evalTri d A = .N)

/-- Type assignment using the verbatim `[Disposal]` premise `(t : A, Γ)` of `main.tex:1104`
(without genuine CLL weakening). -/
inductive TypedLiteralDisposal {α Coin : Type*} :
    List (Expr α Coin × Proposition Coin) → Multiset (Txn α Coin) → Prop where
  | ax (x : Addr α) (A : Proposition Coin) :
      TypedLiteralDisposal [(.addr x, A⫠), (.addr x, A)] 0
  | exchange {Γ₁ Γ₂ S} :
      Γ₁.Perm Γ₂ → TypedLiteralDisposal Γ₁ S → TypedLiteralDisposal Γ₂ S
  | cut {t u A Γ Δ S₁ S₂} :
      TypedLiteralDisposal ((t, A) :: Γ) S₁ →
      TypedLiteralDisposal ((u, A⫠) :: Δ) S₂ →
      TypedLiteralDisposal (Γ ++ Δ) (Txn.mk t u ::ₘ (S₁ + S₂))
  | tensor {t u A B Γ Δ S₁ S₂} :
      TypedLiteralDisposal ((t, A) :: Γ) S₁ →
      TypedLiteralDisposal ((u, B) :: Δ) S₂ →
      TypedLiteralDisposal ((.tensor t u, A ⊗ B) :: (Γ ++ Δ)) (S₁ + S₂)
  | parr {t u A B Γ S} :
      TypedLiteralDisposal ((t, A) :: (u, B) :: Γ) S →
      TypedLiteralDisposal ((.parr t u, A ⅋ B) :: Γ) S
  | with {xs : List (Addr α)} {t u : Expr α Coin} {A B : Proposition Coin}
      {esL esR : List (Expr α Coin)} {tsL tsR : List (Expr α Coin × Expr α Coin)}
      {Gs : List (Proposition Coin)} :
      TypedLiteralDisposal ((t, A) :: esL.zip Gs) (Multiset.ofList (tsL.map Txn.ofPair)) →
      TypedLiteralDisposal ((u, B) :: esR.zip Gs) (Multiset.ofList (tsR.map Txn.ofPair)) →
      esL.length = Gs.length → esR.length = Gs.length → xs.length = Gs.length →
      TypedLiteralDisposal ((.choose xs t esL tsL u esR tsR, A & B) :: (xs.map Expr.addr).zip Gs) 0
  | inl {t A B Γ S} :
      TypedLiteralDisposal ((t, A) :: Γ) S → TypedLiteralDisposal ((.inl t, A ⊕ B) :: Γ) S
  | inr {u A B Γ S} :
      TypedLiteralDisposal ((u, B) :: Γ) S → TypedLiteralDisposal ((.inr u, A ⊕ B) :: Γ) S
  | storage {t A Γ S} :
      TypedLiteralDisposal ((t, A) :: Γ) S → TypedLiteralDisposal ((.storage t, ʔA) :: Γ) S
  | literalDisposal {t A Γ S} :
      TypedLiteralDisposal ((t, A) :: Γ) S → TypedLiteralDisposal ((.disposal, ʔA) :: Γ) S
  | contraction {t u A Γ S} :
      TypedLiteralDisposal ((t, ʔA) :: (u, ʔA) :: Γ) S →
      TypedLiteralDisposal ((.contract t u, ʔA) :: Γ) S
  | replication {xs : List (Addr α)} {t : Expr α Coin} {A : Proposition Coin}
      {es : List (Expr α Coin)} {ts : List (Expr α Coin × Expr α Coin)}
      {Gs : List (Proposition Coin)} :
      TypedLiteralDisposal ((t, A) :: es.zip (Gs.map Proposition.quest))
        (Multiset.ofList (ts.map Txn.ofPair)) →
      es.length = Gs.length → xs.length = Gs.length →
      TypedLiteralDisposal
        ((.bang xs t es ts, !A) :: (xs.map Expr.addr).zip (Gs.map Proposition.quest)) 0

private theorem validTri_cons_iff [DecidableEq Coin] {d : Coin} {A : Proposition Coin}
    {Γ : List (Proposition Coin)} :
    ValidTri d (A :: Γ) ↔
      evalTri d A = .T ∨ (∃ X ∈ Γ, evalTri d X = .T) ∨
        (evalTri d A = .N ∧ ∀ X ∈ Γ, evalTri d X = .N) := by
  unfold ValidTri
  constructor
  · rintro (⟨X, hX, hT⟩ | hall)
    · rcases List.mem_cons.mp hX with rfl | hX
      · exact Or.inl hT
      · exact Or.inr (Or.inl ⟨X, hX, hT⟩)
    · exact Or.inr (Or.inr ⟨hall A List.mem_cons_self,
        fun X hX ↦ hall X (List.mem_cons_of_mem _ hX)⟩)
  · rintro (hT | ⟨X, hX, hT⟩ | ⟨hN, hall⟩)
    · exact Or.inl ⟨A, List.mem_cons_self, hT⟩
    · exact Or.inl ⟨X, List.mem_cons_of_mem _ hX, hT⟩
    · refine Or.inr fun X hX ↦ ?_
      rcases List.mem_cons.mp hX with rfl | hX
      · exact hN
      · exact hall X hX

private theorem typedLiteralDisposal_validTri {α Coin : Type*} [DecidableEq Coin]
    (d : Coin) {Γ : List (Expr α Coin × Proposition Coin)} {S : Multiset (Txn α Coin)}
    (h : TypedLiteralDisposal Γ S) : ValidTri d (Γ.map Prod.snd) := by
  induction h with
  | ax _ A =>
    cases hA : evalTri d A
    · left; exact ⟨A⫠, by simp, by simp [evalTri_dual, hA, TriVal.dual]⟩
    · right
      intro B hB
      simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hB
      rcases hB with rfl | rfl
      · simp [evalTri_dual, hA, TriVal.dual]
      · exact hA
    · left; exact ⟨A, by simp, hA⟩
  | exchange hp _ ih =>
    rcases ih with ⟨A, hA, hT⟩ | hall
    · left; exact ⟨A, (hp.map Prod.snd).subset hA, hT⟩
    · right; intro A hA; exact hall A ((hp.symm.map Prod.snd).subset hA)
  | @cut _ _ A Γ Δ _ _ _ _ ih₁ ih₂ =>
    rw [List.map_cons, validTri_cons_iff] at ih₁ ih₂
    rcases ih₁ with hA | ⟨X, hX, hT⟩ | ⟨hA, hall₁⟩
    · rcases ih₂ with hAd | ⟨Y, hY, hT⟩ | ⟨hAd, _⟩
      · simp [evalTri_dual, hA, TriVal.dual] at hAd
      · exact Or.inl ⟨Y, by simp [hY], hT⟩
      · simp [evalTri_dual, hA, TriVal.dual] at hAd
    · exact Or.inl ⟨X, by simp [hX], hT⟩
    · rcases ih₂ with hAd | ⟨Y, hY, hT⟩ | ⟨_, hall₂⟩
      · simp [evalTri_dual, hA, TriVal.dual] at hAd
      · exact Or.inl ⟨Y, by simp [hY], hT⟩
      · refine Or.inr fun Z hZ ↦ ?_
        simp only [List.map_append, List.mem_append] at hZ
        exact hZ.elim (hall₁ Z) (hall₂ Z)
  | @tensor _ _ A B Γ Δ _ _ _ _ ih₁ ih₂ =>
    rw [List.map_cons, validTri_cons_iff] at ih₁ ih₂
    rw [List.map_cons, validTri_cons_iff]
    rcases ih₁ with hA | ⟨X, hX, hT⟩ | ⟨hA, hall₁⟩
    · rcases ih₂ with hB | ⟨Y, hY, hT⟩ | ⟨hB, _⟩
      · exact Or.inl (by simp [evalTri, hA, hB, TriVal.tensor])
      · exact Or.inr (Or.inl ⟨Y, by simp [hY], hT⟩)
      · exact Or.inl (by simp [evalTri, hA, hB, TriVal.tensor])
    · exact Or.inr (Or.inl ⟨X, by simp [hX], hT⟩)
    · rcases ih₂ with hB | ⟨Y, hY, hT⟩ | ⟨hB, hall₂⟩
      · exact Or.inl (by simp [evalTri, hA, hB, TriVal.tensor])
      · exact Or.inr (Or.inl ⟨Y, by simp [hY], hT⟩)
      · refine Or.inr (Or.inr ⟨by simp [evalTri, hA, hB, TriVal.tensor], fun Z hZ ↦ ?_⟩)
        simp only [List.map_append, List.mem_append] at hZ
        exact hZ.elim (hall₁ Z) (hall₂ Z)
  | @parr _ _ A B Γ _ _ ih =>
    rw [List.map_cons, List.map_cons, validTri_cons_iff] at ih
    rw [List.map_cons, validTri_cons_iff]
    rcases ih with hA | ⟨X, hX, hT⟩ | ⟨hA, hall⟩
    · left
      simp only [evalTri, hA, TriVal.parr, TriVal.dual]
      cases evalTri d B <;> rfl
    · rcases List.mem_cons.mp hX with rfl | hX
      · left
        simp only [evalTri, hT, TriVal.parr, TriVal.dual]
        cases evalTri d A <;> rfl
      · exact Or.inr (Or.inl ⟨X, hX, hT⟩)
    · have hB := hall B List.mem_cons_self
      exact Or.inr (Or.inr ⟨by simp [evalTri, hA, hB, TriVal.parr, TriVal.dual, TriVal.tensor],
        fun Z hZ ↦ hall Z (List.mem_cons_of_mem _ hZ)⟩)
  | @«with» xs _ _ A B esL esR _ _ Gs _ _ hlenL hlenR hlenx ihL ihR =>
    have hL' : (esL.zip Gs).map Prod.snd = Gs := List.map_snd_zip (Nat.le_of_eq hlenL.symm)
    have hR' : (esR.zip Gs).map Prod.snd = Gs := List.map_snd_zip (Nat.le_of_eq hlenR.symm)
    have hx' : ((xs.map (Expr.addr (Coin := Coin))).zip Gs).map Prod.snd = Gs :=
      List.map_snd_zip (by simpa using Nat.le_of_eq hlenx.symm)
    rw [List.map_cons, hL', validTri_cons_iff] at ihL
    rw [List.map_cons, hR', validTri_cons_iff] at ihR
    rw [List.map_cons, hx', validTri_cons_iff]
    rcases ihL with hA | ⟨X, hX, hT⟩ | ⟨hA, hallL⟩
    · rcases ihR with hB | ⟨Y, hY, hT⟩ | ⟨hB, hallR⟩
      · exact Or.inl (by simp [evalTri, hA, hB, TriVal.with])
      · exact Or.inr (Or.inl ⟨Y, hY, hT⟩)
      · exact Or.inr (Or.inr ⟨by simp [evalTri, hA, hB, TriVal.with], hallR⟩)
    · exact Or.inr (Or.inl ⟨X, hX, hT⟩)
    · rcases ihR with hB | ⟨Y, hY, hT⟩ | ⟨hB, _⟩
      · exact Or.inr (Or.inr ⟨by simp [evalTri, hA, hB, TriVal.with], hallL⟩)
      · exact Or.inr (Or.inl ⟨Y, hY, hT⟩)
      · exact Or.inr (Or.inr ⟨by simp [evalTri, hA, hB, TriVal.with], hallL⟩)
  | @inl _ A B Γ _ _ ih =>
    rw [List.map_cons, validTri_cons_iff] at ih ⊢
    rcases ih with hA | ⟨X, hX, hT⟩ | ⟨hA, hall⟩
    · exact Or.inl (by simp [evalTri, hA, TriVal.oplus])
    · exact Or.inr (Or.inl ⟨X, hX, hT⟩)
    · cases hB : evalTri d B
      · exact Or.inr (Or.inr ⟨by simp [evalTri, hA, hB, TriVal.oplus], hall⟩)
      · exact Or.inr (Or.inr ⟨by simp [evalTri, hA, hB, TriVal.oplus], hall⟩)
      · exact Or.inl (by simp [evalTri, hA, hB, TriVal.oplus])
  | @inr _ A B Γ _ _ ih =>
    rw [List.map_cons, validTri_cons_iff] at ih ⊢
    rcases ih with hB | ⟨X, hX, hT⟩ | ⟨hB, hall⟩
    · left
      simp only [evalTri, hB]
      cases evalTri d A <;> rfl
    · exact Or.inr (Or.inl ⟨X, hX, hT⟩)
    · cases hA : evalTri d A
      · exact Or.inr (Or.inr ⟨by simp [evalTri, hA, hB, TriVal.oplus], hall⟩)
      · exact Or.inr (Or.inr ⟨by simp [evalTri, hA, hB, TriVal.oplus], hall⟩)
      · exact Or.inl (by simp [evalTri, hA, hB, TriVal.oplus])
  | @storage _ A Γ _ _ ih =>
    rw [List.map_cons, validTri_cons_iff] at ih ⊢
    simpa [evalTri] using ih
  | @literalDisposal _ A Γ _ _ ih =>
    rw [List.map_cons, validTri_cons_iff] at ih ⊢
    simpa [evalTri] using ih
  | @contraction _ _ A Γ _ _ ih =>
    rw [List.map_cons, List.map_cons, validTri_cons_iff] at ih
    rw [List.map_cons, validTri_cons_iff]
    rcases ih with hA | ⟨X, hX, hT⟩ | ⟨hA, hall⟩
    · exact Or.inl hA
    · rcases List.mem_cons.mp hX with rfl | hX
      · exact Or.inl hT
      · exact Or.inr (Or.inl ⟨X, hX, hT⟩)
    · exact Or.inr (Or.inr ⟨hA, fun Z hZ ↦ hall Z (List.mem_cons_of_mem _ hZ)⟩)
  | @replication xs _ A es _ Gs _ hlene hlenx ih =>
    have he' : (es.zip (Gs.map Proposition.quest)).map Prod.snd = Gs.map Proposition.quest :=
      List.map_snd_zip (by simpa using Nat.le_of_eq hlene.symm)
    have hx' : ((xs.map (Expr.addr (Coin := Coin))).zip (Gs.map Proposition.quest)).map Prod.snd =
        Gs.map Proposition.quest :=
      List.map_snd_zip (by simpa using Nat.le_of_eq hlenx.symm)
    rw [List.map_cons, he', validTri_cons_iff] at ih
    rw [List.map_cons, hx', validTri_cons_iff]
    simpa [evalTri] using ih

/-- **Discrepancy witness (`main.tex:1104`, `[Disposal]`)**: with the verbatim premise
`(t : A, Γ)` instead of `(Γ)`, the CLL weakening theorem
`⊢ ?(atom d), atom c, (atom c)⫠` (`c ≠ d`) is provable in `Cslib.Logic.CLL.Proof` yet
uninhabited under `TypedLiteralDisposal`. -/
theorem literal_disposal_breaks_weakening {α Coin : Type*}
    (c d : Coin) (hne : c ≠ d) :
    Nonempty (⇓({ʔProposition.atom d, Proposition.atom c, (Proposition.atom c)⫠} :
      Sequent Coin)) ∧
      ∀ (Γ : List (Expr α Coin × Proposition Coin)) (S : Multiset (Txn α Coin)),
        Γ.map Prod.snd = [ʔProposition.atom d, Proposition.atom c, (Proposition.atom c)⫠] →
        ¬ TypedLiteralDisposal Γ S := by
  classical
  refine ⟨⟨Proof.weaken (a := Proposition.atom d) (Proof.ax (a := Proposition.atom c))⟩, ?_⟩
  intro Γ S hmap ht
  have hv := typedLiteralDisposal_validTri d ht
  rw [hmap] at hv
  rcases hv with ⟨X, hX, hT⟩ | hall
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hX
    rcases hX with rfl | rfl | rfl
    · simp [evalTri] at hT
    · simp [evalTri, hne] at hT
    · simp [evalTri, cll_dual_atom, hne] at hT
  · have hF := hall (ʔProposition.atom d) List.mem_cons_self
    simp [evalTri] at hF

end RelevantModel

section ReadWitness

/-- **Discrepancy witness (`main.tex:964`, `[Read]`)**: inside a well-typed replicated box
holding a genesis coin (`!(){(x){txn(x, coin)}}`), Abramsky's `[Read]` retains the internal
transaction `txn(x, coin)` and delivers `coin` to address `z`, whereas the literal RHS of
`main.tex:964` (`txn(e, e'); txn(\vec{x}, \vec{e})`, omitting `; \vec{t}`) drops
`txn(x, coin)` and reaches an inert normal form with no `currency coin` remaining. -/
theorem literal_read_drops_internal_txns {α Coin : Type*} [DecidableEq α]
    (x z : Addr α) (hxb : x.base ≠ z.base) (hxpath : x.path = []) (coin : Coin) :
    let box : Expr α Coin := .bang [] (.addr x) [] [(.addr x, .currency coin)]
    let init : Multiset (Txn α Coin) := {Txn.mk box (.storage (.addr z))}
    let literalRHS : Multiset (Txn α Coin) := {Txn.mk (.addr x) (.addr z)}
    Typed true [(.addr z, Proposition.atom coin)] init ∧
      StepStar init {Txn.mk (.addr z) (.currency coin)} ∧
      literalRHS ≠ {Txn.mk (.addr x) (.addr z), Txn.mk (.addr x) (.currency coin)} ∧
      (∀ t ∈ literalRHS, t ≠ Txn.mk (.addr x) (.currency coin)) := by
  intro box init literalRHS
  have hbody : Typed true [(.addr x, .atom coin)]
      (Multiset.ofList ([(.addr x, .currency coin)].map Txn.ofPair)) := by
    simpa [Txn.ofPair_mk] using typed_single_genesis_addr coin x
  have hpf : PrefixFree box.allAddrs := by
    apply PrefixFree.of_path_nil
    intro y hy
    have hyx : y = x := by
      simpa [box, Expr.allAddrs_bang] using hy
    subst hyx
    exact hxpath
  have hbox : Typed true [(box, !Proposition.atom coin)] 0 := by
    simpa [box] using Typed.replication (xs := []) (es := []) (Gs := []) hbody rfl rfl
      List.nodup_nil hpf (Finset.disjoint_empty_left _)
  have hstor : Typed true [(.storage (.addr z), (!Proposition.atom coin)⫠),
      (.addr z, Proposition.atom coin)] 0 := by
    simpa [cll_dual_bang] using Typed.storage (Typed.ax (allowGenesis := true) z (.atom coin))
  have hsafe : BoxSafe
      (judgAllAddrs [(box, !Proposition.atom coin)] 0)
      (judgBoxAddrs [(box, !Proposition.atom coin)] 0)
      (judgAllAddrs [(.storage (.addr z), (!Proposition.atom coin)⫠),
        (.addr z, Proposition.atom coin)] 0)
      (judgBoxAddrs [(.storage (.addr z), (!Proposition.atom coin)⫠),
        (.addr z, Proposition.atom coin)] 0) := by
    refine BoxSafe.of_disjoint_bases
      (judgBoxAddrs_subset_allAddrs _ _) (judgBoxAddrs_subset_allAddrs _ _) ?_
    rw [Finset.disjoint_left]
    intro b hb₁ hb₂
    rcases Finset.mem_image.mp hb₁ with ⟨u, hu, rfl⟩
    rcases Finset.mem_image.mp hb₂ with ⟨v, hv, hvu⟩
    have hux : u = x := by
      simpa [box, Expr.allAddrs_bang] using hu
    have hvz : v = z := by
      simpa using hv
    subst hux; subst hvz
    exact hxb hvu.symm
  have htyped : Typed true [(.addr z, Proposition.atom coin)] init := by
    simpa [init] using Typed.cut hbox hstor hsafe
  have hstep1 : Step init {Txn.mk (.addr x) (.addr z), Txn.mk (.addr x) (.currency coin)} := by
    have hr := Step.read (R := (0 : Multiset (Txn α Coin)))
      (t := Txn.mk box (.storage (.addr z)))
      (xs := []) (e := .addr x) (e' := .addr z) (es := []) (ts := [(.addr x, .currency coin)])
      (Txn.isPair_mk _ _) rfl
    simpa [init, zipTxns_nil_left, Txn.ofPair_mk] using hr
  have hstep2 : Step {Txn.mk (.addr x) (.addr z), Txn.mk (.addr x) (.currency coin)}
      {Txn.mk (.addr z) (.currency coin)} := by
    have ht := Step.transaction (R := (0 : Multiset (Txn α Coin)))
      (t₁ := Txn.mk (.addr x) (.addr z)) (t₂ := Txn.mk (.addr x) (.currency coin))
      (e₁ := .addr z) (e₂ := .currency coin) (x := x)
      (Txn.isPair_mk_symm _ _) (Txn.isPair_mk _ _)
    simpa using ht
  refine ⟨htyped, Relation.ReflTransGen.head hstep1 (Relation.ReflTransGen.single hstep2), ?_, ?_⟩
  · intro heq
    have hcard := congrArg Multiset.card heq
    simp [literalRHS] at hcard
  · intro t ht heq
    simp only [literalRHS, Multiset.mem_singleton] at ht
    rw [ht] at heq
    have hpair : (Txn.mk (.addr x) (.addr z)).IsPair (.addr x) (.currency coin) := by
      rw [heq]; exact Txn.isPair_mk _ _
    rcases Txn.isPair_iff.mp hpair with ⟨_, h⟩ | ⟨h, _⟩ <;> cases h

end ReadWitness

end Papers.arxiv_1506_01001
