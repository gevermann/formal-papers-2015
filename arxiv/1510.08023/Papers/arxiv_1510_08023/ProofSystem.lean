module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Decio Krause, Jonas R. B. Arenhart, "A
   logical account of quantum superpositions", arXiv:1510.08023 (v1),
   https://arxiv.org/abs/1510.08023, DOI: https://doi.org/10.1142/9789813146280_0002. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1510_08023.Syntax

/-!
# Hilbert Proof System, Superposition Postulates, and Syntactic Non-Contradiction Theorems

Formalizes the normal modal Hilbert calculus (`T`, `S4`, and `S5`) enriched with the four quantum
superposition and measurement postulates from `arXiv:1510.08023v1`, together with Kalmár
propositional tautology lifting, local consequence (`Γ ⊢ φ`) and its Deduction Theorem, and all
syntactic theorems and corollaries on Schrödinger's cat and choice negation under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_1510_08023.ModalSystem`: underlying modal logic parameter (`T`, `S4`, or `S5`)
  ordered by deductive strength `T ≤ S4 ≤ S5`.
- `Papers.arxiv_1510_08023.Thesis`: Hilbert-style theoremhood `⊢ φ` combining classical
  propositional schemata over `Formula.sasakiImp`, normal modal schemata (`K`, `T`, `4`, `5`, and
  double-negation congruence under `◇`), the four superposition and measurement postulates, Modus
  Ponens, and Necessitation.
- `Papers.arxiv_1510_08023.Formula.evalProp` and `Papers.arxiv_1510_08023.Thesis.of_tautology`:
  Boolean truth-functional evaluation treating `basic`, `meas`, and `dia` subformulas as
  propositional atoms, and Kalmár completeness lifting every Boolean tautology to a `Thesis`.
- `Papers.arxiv_1510_08023.Derives` and `Papers.arxiv_1510_08023.derives_insert_iff`: local
  consequence `Γ ⊢ φ` from hypotheses `Γ` closed under theses and Modus Ponens, together with the
  Deduction Theorem.
- `Papers.arxiv_1510_08023.thm_sup_imp_neg_conj_neg`,
  `Papers.arxiv_1510_08023.thm_sup_imp_neg_conj`,
  `Papers.arxiv_1510_08023.cor_sup_orth_imp_neg_conj`,
  `Papers.arxiv_1510_08023.thm_meas_sup_imp_neg_conj`,
  `Papers.arxiv_1510_08023.thm_state_derives_neg_sup`, and
  `Papers.arxiv_1510_08023.thm_conj_derives_neg_sup`: syntactic theorems establishing that neither
  a quantum superposition nor a measurement on it yields a conjunction of component or orthogonal
  pure states, and conversely that component states exclude the superposition.

## Source correspondence

- `main.tex` (lines 78, 171, 236, 239, 306, 348, choice of modal base `T`, `S4`, or `S5`):
  `ModalSystem`, `Thesis.modalK`, `Thesis.diaDoubleNeg`, `Thesis.modalT`, `Thesis.modal4`,
  `Thesis.modal5`, `Thesis.of_le`, `Derives.of_le`.
- `main.tex` (lines 171–178, §2.3 Postulates 1–4):
  `Thesis.postulate1`, `Thesis.postulate2`, `Thesis.postulate3`, `Thesis.postulate4`.
- `main.tex` (lines 217–219, §3 Theorem 3.1): `thm_sup_imp_neg_conj_neg`.
- `main.tex` (lines 223–224, §3 Theorem 3.2): `thm_sup_imp_neg_conj`.
- `main.tex` (lines 226–228, §3 Corollary 3.1): `cor_sup_orth_imp_neg_conj`.
- `main.tex` (lines 230–237, §3 Theorem 3.3): `thm_meas_sup_imp_neg_conj`.
- `main.tex` (lines 254–258, §3 Theorems 3.4–3.5): `Derives`, `derives_insert_iff`,
  `thm_state_derives_neg_sup`, `thm_state_right_derives_neg_sup`, `thm_conj_derives_neg_sup`.
- `main.tex` (lines 311–312, §4 modal steps for `◇` and `¬₃`):
  `Thesis.imp_dia`, `Thesis.dia_neg_imp_paraconsistentNeg`.
-/

public section

namespace Papers.arxiv_1510_08023

universe u

/-! ### Underlying modal system parameter (`T`, `S4`, `S5`) -/

/-- Parameter selecting the underlying normal modal logic (`T`, `S4`, or `S5`) for the logic of
quantum superpositions and measurements. -/
inductive ModalSystem : Type
  /-- Reflexive normal modal system `T`. -/
  | T : ModalSystem
  /-- Reflexive and transitive normal modal system `S4`. -/
  | S4 : ModalSystem
  /-- Reflexive, transitive, and Euclidean normal modal system `S5`. -/
  | S5 : ModalSystem
  deriving DecidableEq

namespace ModalSystem

/-- Numerical rank encoding the deductive hierarchy `T ≤ S4 ≤ S5`. -/
def rank : ModalSystem → Nat
  | T => 0
  | S4 => 1
  | S5 => 2

@[simp] theorem rank_T : T.rank = 0 := by rfl
@[simp] theorem rank_S4 : S4.rank = 1 := by rfl
@[simp] theorem rank_S5 : S5.rank = 2 := by rfl

/-- Deductive strength partial order `T ≤ S4 ≤ S5` on modal systems. -/
instance instPartialOrder : PartialOrder ModalSystem where
  le s₁ s₂ := s₁.rank ≤ s₂.rank
  le_refl s := Nat.le_refl s.rank
  le_trans _ _ _ h₁ h₂ := Nat.le_trans h₁ h₂
  le_antisymm s₁ s₂ h₁ h₂ := by
    have heq : s₁.rank = s₂.rank := Nat.le_antisymm h₁ h₂
    cases s₁ <;> cases s₂ <;> simp at heq <;> rfl

theorem le_iff_rank_le {s₁ s₂ : ModalSystem} : s₁ ≤ s₂ ↔ s₁.rank ≤ s₂.rank := by rfl

@[simp] theorem T_le (sys : ModalSystem) : T ≤ sys := by
  rw [le_iff_rank_le]
  exact Nat.zero_le sys.rank

@[simp] theorem le_S5 (sys : ModalSystem) : sys ≤ S5 := by
  rw [le_iff_rank_le]
  cases sys <;> decide

theorem S4_le_S5 : S4 ≤ S5 :=
  le_S5 S4

end ModalSystem

/-! ### Hilbert-style modal superposition calculus (`⊢ φ`) -/

/-- Hilbert-style theoremhood `Thesis sys φ` (`⊢ φ`) over state variables `V` and modal base `sys`,
combining classical propositional schemata for `Formula.sasakiImp`, normal modal schemata over
`Formula.box` and `Formula.dia`, the four quantum superposition and measurement schemata, Modus
Ponens, and Necessitation. -/
inductive Thesis {V : Type u} (sys : ModalSystem) : Formula V → Prop
  /-- Propositional weakening schema $\varphi \to (\psi \to \varphi)$. -/
  | propK (φ ψ : Formula V) :
      Thesis sys (φ.sasakiImp (ψ.sasakiImp φ))
  /-- Propositional distribution schema
  $(\varphi \to (\psi \to \chi)) \to ((\varphi \to \psi) \to (\varphi \to \chi))$. -/
  | propS (φ ψ χ : Formula V) :
      Thesis sys ((φ.sasakiImp (ψ.sasakiImp χ)).sasakiImp
        ((φ.sasakiImp ψ).sasakiImp (φ.sasakiImp χ)))
  /-- Classical contraposition schema $(\neg\psi \to \neg\varphi) \to (\varphi \to \psi)$. -/
  | propContra (φ ψ : Formula V) :
      Thesis sys ((ψ.neg.sasakiImp φ.neg).sasakiImp (φ.sasakiImp ψ))
  /-- Conjunction introduction schema $\varphi \to (\psi \to (\varphi \wedge \psi))$. -/
  | conjIntro (φ ψ : Formula V) :
      Thesis sys (φ.sasakiImp (ψ.sasakiImp (φ.conj ψ)))
  /-- Left conjunction elimination schema $(\varphi \wedge \psi) \to \varphi$. -/
  | conjElimLeft (φ ψ : Formula V) :
      Thesis sys ((φ.conj ψ).sasakiImp φ)
  /-- Right conjunction elimination schema $(\varphi \wedge \psi) \to \psi$. -/
  | conjElimRight (φ ψ : Formula V) :
      Thesis sys ((φ.conj ψ).sasakiImp ψ)
  /-- Left disjunction introduction schema $\varphi \to (\varphi \vee \psi)$. -/
  | disjIntroLeft (φ ψ : Formula V) :
      Thesis sys (φ.sasakiImp (φ.disj ψ))
  /-- Right disjunction introduction schema $\psi \to (\varphi \vee \psi)$. -/
  | disjIntroRight (φ ψ : Formula V) :
      Thesis sys (ψ.sasakiImp (φ.disj ψ))
  /-- Disjunction elimination schema
  $(\varphi \to \chi) \to ((\psi \to \chi) \to ((\varphi \vee \psi) \to \chi))$. -/
  | disjElim (φ ψ χ : Formula V) :
      Thesis sys ((φ.sasakiImp χ).sasakiImp
        ((ψ.sasakiImp χ).sasakiImp ((φ.disj ψ).sasakiImp χ)))
  /-- Normal modal distribution schema $\square(\varphi \to \psi) \to (\square\varphi \to
  \square\psi)$. -/
  | modalK (φ ψ : Formula V) :
      Thesis sys ((φ.sasakiImp ψ).box.sasakiImp (φ.box.sasakiImp ψ.box))
  /-- Modal double-negation equivalence $\Diamond\varphi \leftrightarrow \Diamond\neg\neg\varphi$
  connecting primitive $\Diamond$ with defined $\square\varphi := \neg\Diamond\neg\varphi$. -/
  | diaDoubleNeg (φ : Formula V) :
      Thesis sys (φ.dia.bicond φ.neg.neg.dia)
  /-- Reflexivity modal schema $\square\varphi \to \varphi$. -/
  | modalT (φ : Formula V) :
      Thesis sys (φ.box.sasakiImp φ)
  /-- Positive introspection schema $\square\varphi \to \square\square\varphi$ in `S4` and `S5`. -/
  | modal4 (h : sys = .S4 ∨ sys = .S5) (φ : Formula V) :
      Thesis sys (φ.box.sasakiImp φ.box.box)
  /-- Euclidean negative-introspection schema $\Diamond\varphi \to \square\Diamond\varphi$ in
  `S5`. -/
  | modal5 (h : sys = .S5) (φ : Formula V) :
      Thesis sys (φ.dia.sasakiImp φ.dia.box)
  /-- Superposition state-exclusion schema
  $(|\psi_1\rangle \star |\psi_2\rangle) \to \neg(|\psi_1\rangle \vee |\psi_2\rangle)$ for distinct
  component states $\psi_1 \neq \psi_2$. -/
  | postulate1 {ψ₁ ψ₂ : V} (h : ψ₁ ≠ ψ₂) :
      Thesis sys ((Formula.stateSup h).sasakiImp
        (((Formula.state ψ₁).disj (Formula.state ψ₂)).neg))
  /-- Non-superposed pure-state measurement preservation schema $M|\psi\rangle \to |\psi\rangle$. -/
  | postulate2 (ψ : V) :
      Thesis sys ((Formula.meas (BasicFormula.atom ψ)).sasakiImp (Formula.state ψ))
  /-- Superposition measurement evolution schema
  $(M(|\psi_1\rangle \star |\psi_2\rangle) \wedge (|\psi_1\rangle \star |\psi_2\rangle)) \to
  (\Diamond|\psi_1\rangle \vee \Diamond|\psi_2\rangle)$. -/
  | postulate3 {ψ₁ ψ₂ : V} (h : ψ₁ ≠ ψ₂) :
      Thesis sys (((Formula.meas (BasicFormula.atomSup h)).conj (Formula.stateSup h)).sasakiImp
        (((Formula.state ψ₁).dia).disj ((Formula.state ψ₂).dia)))
  /-- Superposition measurement joint-outcome exclusion schema
  $M(|\psi_1\rangle \star |\psi_2\rangle) \to \neg\Diamond(|\psi_1\rangle \wedge |\psi_2\rangle)$.
  -/
  | postulate4 {ψ₁ ψ₂ : V} (h : ψ₁ ≠ ψ₂) :
      Thesis sys ((Formula.meas (BasicFormula.atomSup h)).sasakiImp
        (((Formula.state ψ₁).conj (Formula.state ψ₂)).dia.neg))
  /-- Modus Ponens inference rule from $\vdash \varphi \to \psi$ and $\vdash \varphi$ to
  $\vdash \psi$. -/
  | mp {φ ψ : Formula V} :
      Thesis sys (φ.sasakiImp ψ) → Thesis sys φ → Thesis sys ψ
  /-- Modal Necessitation rule from $\vdash \varphi$ to $\vdash \square\varphi$. -/
  | nec {φ : Formula V} :
      Thesis sys φ → Thesis sys φ.box

/-! ### Local consequence (`Γ ⊢ φ`) and the Deduction Theorem -/

/-- Local syntactic consequence `Derives sys Γ φ` (`Γ ⊢ φ`): `φ` is deducible from hypotheses `Γ`
using theses of `Thesis sys` and Modus Ponens (without applying Necessitation to hypotheses). -/
inductive Derives {V : Type u} (sys : ModalSystem) (Γ : Set (Formula V)) : Formula V → Prop
  /-- Hypothesis rule: every formula in `Γ` is locally derivable from `Γ`. -/
  | hyp {φ : Formula V} (h : φ ∈ Γ) : Derives sys Γ φ
  /-- Thesis inclusion rule: every logical thesis is locally derivable from `Γ`. -/
  | thesis {φ : Formula V} (h : Thesis sys φ) : Derives sys Γ φ
  /-- Local Modus Ponens rule. -/
  | mp {φ ψ : Formula V} :
      Derives sys Γ (φ.sasakiImp ψ) → Derives sys Γ φ → Derives sys Γ ψ

namespace Thesis

variable {V : Type u} {sys : ModalSystem}

/-- Reflexivity of Sasaki implication $\vdash \varphi \to \varphi$. -/
theorem imp_refl (φ : Formula V) : Thesis sys (φ.sasakiImp φ) :=
  ((propS φ (φ.sasakiImp φ) φ).mp (propK φ (φ.sasakiImp φ))).mp (propK φ φ)

/-- Transitivity of Sasaki implication from $\vdash \varphi \to \psi$ and $\vdash \psi \to \chi$ to
$\vdash \varphi \to \chi$. -/
theorem imp_trans {φ ψ χ : Formula V} (h₁ : Thesis sys (φ.sasakiImp ψ))
    (h₂ : Thesis sys (ψ.sasakiImp χ)) : Thesis sys (φ.sasakiImp χ) :=
  ((propS φ ψ χ).mp ((propK (ψ.sasakiImp χ) φ).mp h₂)).mp h₁

/-- Explosion schema $\vdash \neg\varphi \to (\varphi \to \psi)$. -/
theorem ex_falso (φ ψ : Formula V) : Thesis sys (φ.neg.sasakiImp (φ.sasakiImp ψ)) :=
  imp_trans (propK φ.neg ψ.neg) (propContra φ ψ)

/-- Monotonicity of theoremhood along `ModalSystem` strength `T ≤ S4 ≤ S5`. -/
theorem of_le {sys₁ sys₂ : ModalSystem} (hle : sys₁ ≤ sys₂) {φ : Formula V}
    (h : Thesis sys₁ φ) : Thesis sys₂ φ := by
  induction h with
  | propK α β => exact propK α β
  | propS α β γ => exact propS α β γ
  | propContra α β => exact propContra α β
  | conjIntro α β => exact conjIntro α β
  | conjElimLeft α β => exact conjElimLeft α β
  | conjElimRight α β => exact conjElimRight α β
  | disjIntroLeft α β => exact disjIntroLeft α β
  | disjIntroRight α β => exact disjIntroRight α β
  | disjElim α β γ => exact disjElim α β γ
  | modalK α β => exact modalK α β
  | diaDoubleNeg α => exact diaDoubleNeg α
  | modalT α => exact modalT α
  | modal4 hs α =>
    apply modal4 _ α
    rw [ModalSystem.le_iff_rank_le] at hle
    rcases hs with rfl | rfl <;> cases sys₂ <;> simp at hle ⊢
  | modal5 hs α =>
    apply modal5 _ α
    rw [ModalSystem.le_iff_rank_le] at hle
    subst hs
    cases sys₂ <;> simp at hle ⊢
  | postulate1 hne => exact postulate1 hne
  | postulate2 ψ => exact postulate2 ψ
  | postulate3 hne => exact postulate3 hne
  | postulate4 hne => exact postulate4 hne
  | mp _ _ ih₁ ih₂ => exact ih₁.mp ih₂
  | nec _ ih => exact ih.nec

/-- Every `T`-thesis is an `S4`-thesis. -/
theorem to_s4 {φ : Formula V} (h : Thesis .T φ) : Thesis .S4 φ :=
  h.of_le (ModalSystem.T_le .S4)

/-- Every `T`-thesis is an `S5`-thesis. -/
theorem to_s5 {φ : Formula V} (h : Thesis .T φ) : Thesis .S5 φ :=
  h.of_le (ModalSystem.T_le .S5)

/-- Every `S4`-thesis is an `S5`-thesis. -/
theorem s4_to_s5 {φ : Formula V} (h : Thesis .S4 φ) : Thesis .S5 φ :=
  h.of_le ModalSystem.S4_le_S5

end Thesis

/-- Derivation from the empty set of hypotheses coincides with theoremhood `Thesis`. -/
@[simp] theorem derives_empty_iff_thesis {V : Type u} {sys : ModalSystem} {φ : Formula V} :
    Derives sys ∅ φ ↔ Thesis sys φ := by
  constructor
  · intro h
    induction h with
    | hyp hmem => cases hmem
    | thesis ht => exact ht
    | mp _ _ ih₁ ih₂ => exact ih₁.mp ih₂
  · exact Derives.thesis

namespace Derives

variable {V : Type u} {sys : ModalSystem}

/-- Monotonicity of local derivability in the hypothesis set. -/
theorem mono {Γ Δ : Set (Formula V)} (h : Γ ⊆ Δ) {φ : Formula V}
    (hd : Derives sys Γ φ) : Derives sys Δ φ := by
  induction hd with
  | hyp hmem => exact hyp (h hmem)
  | thesis ht => exact thesis ht
  | mp _ _ ih₁ ih₂ => exact ih₁.mp ih₂

/-- Monotonicity of local derivability along `ModalSystem` strength `T ≤ S4 ≤ S5`. -/
theorem of_le {sys₁ sys₂ : ModalSystem} (hle : sys₁ ≤ sys₂) {Γ : Set (Formula V)} {φ : Formula V}
    (hd : Derives sys₁ Γ φ) : Derives sys₂ Γ φ := by
  induction hd with
  | hyp hmem => exact hyp hmem
  | thesis ht => exact thesis (ht.of_le hle)
  | mp _ _ ih₁ ih₂ => exact ih₁.mp ih₂

/-- Every local `T`-derivation is a local `S4`-derivation. -/
theorem to_s4 {Γ : Set (Formula V)} {φ : Formula V} (hd : Derives .T Γ φ) : Derives .S4 Γ φ :=
  hd.of_le (ModalSystem.T_le .S4)

/-- Every local `T`-derivation is a local `S5`-derivation. -/
theorem to_s5 {Γ : Set (Formula V)} {φ : Formula V} (hd : Derives .T Γ φ) : Derives .S5 Γ φ :=
  hd.of_le (ModalSystem.T_le .S5)

/-- Every local `S4`-derivation is a local `S5`-derivation. -/
theorem s4_to_s5 {Γ : Set (Formula V)} {φ : Formula V} (hd : Derives .S4 Γ φ) :
    Derives .S5 Γ φ :=
  hd.of_le ModalSystem.S4_le_S5

/-- Principle of explosion for local derivability: from `Γ ⊢ φ` and `Γ ⊢ ¬φ`, every formula `ψ`
is locally derivable from `Γ`. -/
theorem ex_falso {Γ : Set (Formula V)} {φ : Formula V}
    (h₁ : Derives sys Γ φ) (h₂ : Derives sys Γ φ.neg) (ψ : Formula V) : Derives sys Γ ψ :=
  ((thesis (Thesis.ex_falso φ ψ)).mp h₂).mp h₁

end Derives

/-- The Deduction Theorem for local consequence: `insert φ Γ ⊢ ψ` holds if and only if
`Γ ⊢ φ → ψ` (where `→` is `Formula.sasakiImp`). -/
theorem derives_insert_iff {V : Type u} {sys : ModalSystem} {Γ : Set (Formula V)}
    {φ ψ : Formula V} :
    Derives sys (insert φ Γ) ψ ↔ Derives sys Γ (φ.sasakiImp ψ) := by
  constructor
  · intro h
    induction h with
    | hyp hmem =>
      rcases Set.mem_insert_iff.mp hmem with rfl | hΓ
      · exact Derives.thesis (Thesis.imp_refl _)
      · exact (Derives.thesis (Thesis.propK _ φ)).mp (Derives.hyp hΓ)
    | thesis ht =>
      exact (Derives.thesis (Thesis.propK _ φ)).mp (Derives.thesis ht)
    | mp _ _ ih₁ ih₂ =>
      exact ((Derives.thesis (Thesis.propS φ _ _)).mp ih₁).mp ih₂
  · intro h
    have hwk : Derives sys (insert φ Γ) (φ.sasakiImp ψ) :=
      h.mono (Set.subset_insert φ Γ)
    exact hwk.mp (Derives.hyp (Set.mem_insert φ Γ))

/-- Singleton specialization of the Deduction Theorem: `{φ} ⊢ ψ` holds if and only if
`⊢ φ → ψ`. -/
theorem derives_singleton_iff {V : Type u} {sys : ModalSystem} {φ ψ : Formula V} :
    Derives sys {φ} ψ ↔ Thesis sys (φ.sasakiImp ψ) := by
  have heq : ({φ} : Set (Formula V)) = insert φ ∅ := by ext; simp
  rw [heq, derives_insert_iff, derives_empty_iff_thesis]

/-! ### Boolean propositional evaluation and Kalmár completeness lifting -/

namespace Formula

variable {V : Type u}

/-- Propositional truth-functional evaluation of `Formula V` into `Bool`, interpreting `neg`,
`conj`, and `disj` truth-functionally while treating `basic`, `meas`, and `dia` subformulas as
propositional atoms via `v`. -/
def evalProp (v : Formula V → Bool) : Formula V → Bool
  | basic b => v (basic b)
  | meas b => v (meas b)
  | neg φ => !(φ.evalProp v)
  | conj φ ψ => φ.evalProp v && ψ.evalProp v
  | disj φ ψ => φ.evalProp v || ψ.evalProp v
  | dia φ => v (dia φ)

@[simp] theorem evalProp_basic (v : Formula V → Bool) (b : BasicFormula V) :
    (basic b).evalProp v = v (basic b) := by rfl

@[simp] theorem evalProp_meas (v : Formula V → Bool) (b : BasicFormula V) :
    (meas b).evalProp v = v (meas b) := by rfl

@[simp] theorem evalProp_neg (v : Formula V → Bool) (φ : Formula V) :
    (neg φ).evalProp v = !(φ.evalProp v) := by rfl

@[simp] theorem evalProp_conj (v : Formula V → Bool) (φ ψ : Formula V) :
    (conj φ ψ).evalProp v = (φ.evalProp v && ψ.evalProp v) := by rfl

@[simp] theorem evalProp_disj (v : Formula V → Bool) (φ ψ : Formula V) :
    (disj φ ψ).evalProp v = (φ.evalProp v || ψ.evalProp v) := by rfl

@[simp] theorem evalProp_dia (v : Formula V → Bool) (φ : Formula V) :
    (dia φ).evalProp v = v (dia φ) := by rfl

/-- Under Boolean propositional evaluation, Sasaki implication `φ → ψ` evaluates as classical
material implication `(!φ.evalProp v || ψ.evalProp v)`. -/
@[simp] theorem evalProp_sasakiImp (v : Formula V → Bool) (φ ψ : Formula V) :
    (φ.sasakiImp ψ).evalProp v = (!φ.evalProp v || ψ.evalProp v) := by
  rw [sasakiImp_def]
  simp only [evalProp_disj, evalProp_neg, evalProp_conj]
  cases φ.evalProp v <;> cases ψ.evalProp v <;> rfl

/-- Under Boolean propositional evaluation, `Formula.bicond` evaluates as Boolean equality `==`. -/
@[simp] theorem evalProp_bicond (v : Formula V → Bool) (φ ψ : Formula V) :
    (φ.bicond ψ).evalProp v = (φ.evalProp v == ψ.evalProp v) := by
  rw [bicond_def]
  simp only [evalProp_conj, evalProp_sasakiImp]
  cases φ.evalProp v <;> cases ψ.evalProp v <;> rfl

/-- Under Boolean propositional evaluation, `Formula.box φ` evaluates as `!v φ.neg.dia`. -/
@[simp] theorem evalProp_box (v : Formula V → Bool) (φ : Formula V) :
    φ.box.evalProp v = !v φ.neg.dia := by
  rw [box_def]
  rfl

/-- Under Boolean propositional evaluation, `Formula.paraconsistentNeg φ` evaluates as
`v φ.neg.dia`. -/
@[simp] theorem evalProp_paraconsistentNeg (v : Formula V → Bool) (φ : Formula V) :
    φ.paraconsistentNeg.evalProp v = v φ.neg.dia := by
  rw [paraconsistentNeg_def, box_def]
  simp

end Formula

namespace Thesis

variable {V : Type u} {sys : ModalSystem}

/-- Double-negation elimination $\vdash \neg\neg\varphi \to \varphi$. -/
theorem dne (φ : Formula V) : Thesis sys (φ.neg.neg.sasakiImp φ) := by
  rw [← derives_singleton_iff]
  have h₁ : Derives sys {φ.neg.neg} (φ.neg.sasakiImp φ.neg.neg.neg) :=
    (Derives.thesis (ex_falso φ.neg φ.neg.neg.neg)).mp (Derives.hyp (Set.mem_singleton _))
  have h₂ : Derives sys {φ.neg.neg} (φ.neg.neg.sasakiImp φ) :=
    (Derives.thesis (propContra φ.neg.neg φ)).mp h₁
  exact h₂.mp (Derives.hyp (Set.mem_singleton _))

/-- Double-negation introduction $\vdash \varphi \to \neg\neg\varphi$. -/
theorem dni (φ : Formula V) : Thesis sys (φ.sasakiImp φ.neg.neg) :=
  (propContra φ φ.neg.neg).mp (dne φ.neg)

/-- Forward contraposition $\vdash (\varphi \to \psi) \to (\neg\psi \to \neg\varphi)$. -/
theorem imp_contrapos (φ ψ : Formula V) :
    Thesis sys ((φ.sasakiImp ψ).sasakiImp (ψ.neg.sasakiImp φ.neg)) := by
  rw [← derives_singleton_iff]
  have hnn : Derives sys {φ.sasakiImp ψ, φ.neg.neg} ψ.neg.neg := by
    have hφ : Derives sys {φ.sasakiImp ψ, φ.neg.neg} φ :=
      (Derives.thesis (dne φ)).mp (Derives.hyp (by simp))
    have hψ : Derives sys {φ.sasakiImp ψ, φ.neg.neg} ψ :=
      (Derives.hyp (by simp)).mp hφ
    exact (Derives.thesis (dni ψ)).mp hψ
  have himp : Derives sys {φ.sasakiImp ψ} (φ.neg.neg.sasakiImp ψ.neg.neg) := by
    rw [← derives_insert_iff]
    exact hnn.mono (by intro x hx; simp at hx ⊢; tauto)
  exact (Derives.thesis (propContra ψ.neg φ.neg)).mp himp

private lemma derives_by_cases {Γ : Set (Formula V)} {α χ : Formula V}
    (hpos : Derives sys (insert α Γ) χ) (hneg : Derives sys (insert α.neg Γ) χ) :
    Derives sys Γ χ := by
  let top : Formula V := χ.sasakiImp χ
  have h₁ : Derives sys Γ (χ.neg.sasakiImp α.neg) :=
    (Derives.thesis (imp_contrapos α χ)).mp (derives_insert_iff.mp hpos)
  have h₂ : Derives sys Γ (χ.neg.sasakiImp α.neg.neg) :=
    (Derives.thesis (imp_contrapos α.neg χ)).mp (derives_insert_iff.mp hneg)
  have hbot : Derives sys (insert χ.neg Γ) top.neg := by
    have hna : Derives sys (insert χ.neg Γ) α.neg :=
      (h₁.mono (Set.subset_insert _ _)).mp (Derives.hyp (Set.mem_insert _ _))
    have hnna : Derives sys (insert χ.neg Γ) α.neg.neg :=
      (h₂.mono (Set.subset_insert _ _)).mp (Derives.hyp (Set.mem_insert _ _))
    exact Derives.ex_falso hna hnna top.neg
  have htop_imp : Derives sys Γ (top.sasakiImp χ) :=
    (Derives.thesis (propContra top χ)).mp (derives_insert_iff.mp hbot)
  exact htop_imp.mp (Derives.thesis (imp_refl χ))

private def propAtoms : Formula V → List (Formula V)
  | .basic b => [.basic b]
  | .meas b => [.meas b]
  | .neg φ => propAtoms φ
  | .conj φ ψ => propAtoms φ ++ propAtoms ψ
  | .disj φ ψ => propAtoms φ ++ propAtoms ψ
  | .dia φ => [.dia φ]

private lemma evalProp_derives (v : Formula V → Bool) (φ : Formula V) {Γ : Set (Formula V)}
    (hv : ∀ a ∈ propAtoms φ, (if v a then a else a.neg) ∈ Γ) :
    Derives sys Γ (if φ.evalProp v then φ else φ.neg) := by
  induction φ with
  | basic b =>
    exact Derives.hyp (hv (.basic b) (List.mem_singleton.mpr rfl))
  | meas b =>
    exact Derives.hyp (hv (.meas b) (List.mem_singleton.mpr rfl))
  | dia ψ =>
    exact Derives.hyp (hv (.dia ψ) (List.mem_singleton.mpr rfl))
  | neg ψ ih =>
    have hψ := ih hv
    simp only [Formula.evalProp_neg]
    cases hval : ψ.evalProp v <;> simp only [hval] at hψ ⊢
    · exact hψ
    · exact (Derives.thesis (dni ψ)).mp hψ
  | conj ψ χ ih₁ ih₂ =>
    have h₁ := ih₁ (fun a ha ↦ hv a (List.mem_append_left _ ha))
    have h₂ := ih₂ (fun a ha ↦ hv a (List.mem_append_right _ ha))
    simp only [Formula.evalProp_conj]
    cases hv₁ : ψ.evalProp v <;> cases hv₂ : χ.evalProp v <;> simp only [hv₁, hv₂] at h₁ h₂ ⊢
    · exact (Derives.thesis ((imp_contrapos (ψ.conj χ) ψ).mp (conjElimLeft ψ χ))).mp h₁
    · exact (Derives.thesis ((imp_contrapos (ψ.conj χ) ψ).mp (conjElimLeft ψ χ))).mp h₁
    · exact (Derives.thesis ((imp_contrapos (ψ.conj χ) χ).mp (conjElimRight ψ χ))).mp h₂
    · exact ((Derives.thesis (conjIntro ψ χ)).mp h₁).mp h₂
  | disj ψ χ ih₁ ih₂ =>
    have h₁ := ih₁ (fun a ha ↦ hv a (List.mem_append_left _ ha))
    have h₂ := ih₂ (fun a ha ↦ hv a (List.mem_append_right _ ha))
    simp only [Formula.evalProp_disj]
    cases hv₁ : ψ.evalProp v <;> cases hv₂ : χ.evalProp v <;> simp only [hv₁, hv₂] at h₁ h₂ ⊢
    · let top : Formula V := ψ.sasakiImp ψ
      have hp₁ : Derives sys Γ (ψ.sasakiImp top.neg) :=
        (Derives.thesis (ex_falso ψ top.neg)).mp h₁
      have hp₂ : Derives sys Γ (χ.sasakiImp top.neg) :=
        (Derives.thesis (ex_falso χ top.neg)).mp h₂
      have hdisj : Derives sys Γ ((ψ.disj χ).sasakiImp top.neg) :=
        ((Derives.thesis (disjElim ψ χ top.neg)).mp hp₁).mp hp₂
      have hnntop : Derives sys Γ top.neg.neg :=
        Derives.thesis ((dni top).mp (imp_refl ψ))
      exact ((Derives.thesis (imp_contrapos (ψ.disj χ) top.neg)).mp hdisj).mp hnntop
    · exact (Derives.thesis (disjIntroRight ψ χ)).mp h₂
    · exact (Derives.thesis (disjIntroLeft ψ χ)).mp h₁
    · exact (Derives.thesis (disjIntroLeft ψ χ)).mp h₁

private lemma derives_of_all_valuations (L : List (Formula V)) {Γ : Set (Formula V)}
    {φ : Formula V}
    (h : ∀ (Δ : Set (Formula V)), Γ ⊆ Δ → ∀ (v : Formula V → Bool),
      (∀ b ∈ L, (if v b then b else b.neg) ∈ Δ) → Derives sys Δ φ) :
    Derives sys Γ φ := by
  classical
  induction L generalizing Γ with
  | nil =>
    exact h Γ Set.Subset.rfl (fun _ ↦ true) (by simp)
  | cons a L' ih =>
    apply derives_by_cases (α := a)
    · apply ih
      intro Δ hΔ v hv
      have ha : a ∈ Δ := hΔ (Set.mem_insert a Γ)
      have hΓΔ : Γ ⊆ Δ := (Set.subset_insert a Γ).trans hΔ
      by_cases hna : a.neg ∈ Δ
      · exact Derives.ex_falso (Derives.hyp ha) (Derives.hyp hna) φ
      · refine h Δ hΓΔ (Function.update v a true) ?_
        intro b hb
        rcases List.mem_cons.mp hb with rfl | hb'
        · simp [ha]
        · by_cases hba : b = a
          · subst hba
            simp [ha]
          · simpa [Function.update_of_ne hba] using hv b hb'
    · apply ih
      intro Δ hΔ v hv
      have hna : a.neg ∈ Δ := hΔ (Set.mem_insert a.neg Γ)
      have hΓΔ : Γ ⊆ Δ := (Set.subset_insert a.neg Γ).trans hΔ
      by_cases ha : a ∈ Δ
      · exact Derives.ex_falso (Derives.hyp ha) (Derives.hyp hna) φ
      · refine h Δ hΓΔ (Function.update v a false) ?_
        intro b hb
        rcases List.mem_cons.mp hb with rfl | hb'
        · simp [hna]
        · by_cases hba : b = a
          · subst hba
            simp [hna]
          · simpa [Function.update_of_ne hba] using hv b hb'

/-- Kalmár propositional completeness lifting: every formula `φ` that evaluates to `true` under
all Boolean valuations `Formula.evalProp v` is a Hilbert thesis `Thesis sys φ`. -/
theorem of_tautology {φ : Formula V} (h : ∀ v : Formula V → Bool, φ.evalProp v = true) :
    Thesis sys φ := by
  rw [← derives_empty_iff_thesis]
  refine derives_of_all_valuations (propAtoms φ) (fun Δ _ v hv ↦ ?_)
  have hd := evalProp_derives (sys := sys) v φ hv
  simpa [h v] using hd

/-- Excluded middle $\vdash \varphi \vee \neg\varphi$. -/
theorem lem (φ : Formula V) : Thesis sys (φ.disj φ.neg) :=
  of_tautology (fun v ↦ by simp)

/-! ### Derived modal duality and reflexivity rules -/

/-- Modal duality $\vdash \neg\Diamond\varphi \to \square\neg\varphi$ derived from
`Thesis.diaDoubleNeg`. -/
theorem neg_dia_imp_box_neg (φ : Formula V) :
    Thesis sys (φ.dia.neg.sasakiImp φ.neg.box) := by
  have htaut : Thesis sys
      ((φ.dia.bicond φ.neg.neg.dia).sasakiImp (φ.dia.neg.sasakiImp φ.neg.box)) :=
    of_tautology (fun v ↦ by simp; grind)
  exact htaut.mp (diaDoubleNeg φ)

/-- Converse modal duality $\vdash \square\neg\varphi \to \neg\Diamond\varphi$ derived from
`Thesis.diaDoubleNeg`. -/
theorem box_neg_imp_neg_dia (φ : Formula V) :
    Thesis sys (φ.neg.box.sasakiImp φ.dia.neg) := by
  have htaut : Thesis sys
      ((φ.dia.bicond φ.neg.neg.dia).sasakiImp (φ.neg.box.sasakiImp φ.dia.neg)) :=
    of_tautology (fun v ↦ by simp; grind)
  exact htaut.mp (diaDoubleNeg φ)

/-- Dual `T` principle $\vdash \varphi \to \Diamond\varphi$ derived from `Thesis.modalT` and
`Thesis.diaDoubleNeg`. -/
theorem imp_dia (φ : Formula V) : Thesis sys (φ.sasakiImp φ.dia) := by
  have htaut : Thesis sys
      ((φ.neg.box.sasakiImp φ.neg).sasakiImp
        ((φ.dia.bicond φ.neg.neg.dia).sasakiImp (φ.sasakiImp φ.dia))) :=
    of_tautology (fun v ↦ by simp; grind)
  exact (htaut.mp (modalT φ.neg)).mp (diaDoubleNeg φ)

/-- Modal bridge $\vdash \Diamond\neg\varphi \to \neg_3\varphi$ (`Formula.paraconsistentNeg φ =
¬□φ = ¬¬◇¬φ`). -/
theorem dia_neg_imp_paraconsistentNeg (φ : Formula V) :
    Thesis sys (φ.neg.dia.sasakiImp φ.paraconsistentNeg) :=
  of_tautology (fun v ↦ by simp)

/-- Monotonicity of `Formula.box` over provable implications. -/
theorem box_mono {φ ψ : Formula V} (h : Thesis sys (φ.sasakiImp ψ)) :
    Thesis sys (φ.box.sasakiImp ψ.box) :=
  (modalK φ ψ).mp h.nec

/-- Monotonicity of `Formula.dia` over provable implications. -/
theorem dia_mono {φ ψ : Formula V} (h : Thesis sys (φ.sasakiImp ψ)) :
    Thesis sys (φ.dia.sasakiImp ψ.dia) := by
  have hcontra : Thesis sys (ψ.neg.sasakiImp φ.neg) := (imp_contrapos φ ψ).mp h
  have hbox : Thesis sys (ψ.neg.box.sasakiImp φ.neg.box) := box_mono hcontra
  have hdual : Thesis sys (ψ.dia.neg.sasakiImp φ.dia.neg) :=
    imp_trans (neg_dia_imp_box_neg ψ) (imp_trans hbox (box_neg_imp_neg_dia φ))
  exact (propContra φ.dia ψ.dia).mp hdual

end Thesis

/-! ### Syntactic non-contradiction theorems for superpositions and measurements -/

/-- A quantum superposition of two distinct states entails the conjunction of the negations of
each component state:
$\vdash (|\psi_1\rangle \star |\psi_2\rangle) \to (\neg|\psi_1\rangle \wedge \neg|\psi_2\rangle)$.
-/
theorem thm_sup_imp_neg_conj_neg {V : Type u} {sys : ModalSystem} {ψ₁ ψ₂ : V} (h : ψ₁ ≠ ψ₂) :
    Thesis sys ((Formula.stateSup h).sasakiImp
      ((Formula.state ψ₁).neg.conj (Formula.state ψ₂).neg)) := by
  let s₁ := Formula.state ψ₁
  let s₂ := Formula.state ψ₂
  let sup := Formula.stateSup h
  have htaut : Thesis sys
      ((sup.sasakiImp (s₁.disj s₂).neg).sasakiImp (sup.sasakiImp (s₁.neg.conj s₂.neg))) :=
    Thesis.of_tautology (fun v ↦ by simp; grind)
  exact htaut.mp (Thesis.postulate1 h)

/-- A quantum superposition of two distinct states entails the negation of the conjunction of the
component states:
$\vdash (|\psi_1\rangle \star |\psi_2\rangle) \to \neg(|\psi_1\rangle \wedge |\psi_2\rangle)$. -/
theorem thm_sup_imp_neg_conj {V : Type u} {sys : ModalSystem} {ψ₁ ψ₂ : V} (h : ψ₁ ≠ ψ₂) :
    Thesis sys ((Formula.stateSup h).sasakiImp
      (((Formula.state ψ₁).conj (Formula.state ψ₂)).neg)) := by
  let s₁ := Formula.state ψ₁
  let s₂ := Formula.state ψ₂
  have hstep : Thesis sys ((s₁.neg.conj s₂.neg).sasakiImp (s₁.conj s₂).neg) :=
    Thesis.of_tautology (fun v ↦ by simp; grind)
  exact Thesis.imp_trans (thm_sup_imp_neg_conj_neg h) hstep

/-- Orthogonal choice-negation instance: the superposition $|\psi\rangle \star |\psi\rangle^\perp$
entails $\neg(|\psi\rangle \wedge |\psi\rangle^\perp)$ without requiring any measurement. -/
theorem cor_sup_orth_imp_neg_conj {V : Type u} {sys : ModalSystem}
    (P : OrthogonalPairing V) (ψ : V) :
    Thesis sys ((P.orthSup ψ).sasakiImp
      (((Formula.state ψ).conj (Formula.state (P.perp ψ))).neg)) := by
  rw [P.orthSup_def ψ]
  exact thm_sup_imp_neg_conj (P.self_ne_perp ψ)

/-- Measuring a superposition of two distinct states never yields the conjunction of both
superposed states:
$\vdash M(|\psi_1\rangle \star |\psi_2\rangle) \to \neg(|\psi_1\rangle \wedge |\psi_2\rangle)$. -/
theorem thm_meas_sup_imp_neg_conj {V : Type u} {sys : ModalSystem} {ψ₁ ψ₂ : V} (h : ψ₁ ≠ ψ₂) :
    Thesis sys ((Formula.meas (BasicFormula.atomSup h)).sasakiImp
      (((Formula.state ψ₁).conj (Formula.state ψ₂)).neg)) := by
  let measSup : Formula V := Formula.meas (BasicFormula.atomSup h)
  let conjStates : Formula V := (Formula.state ψ₁).conj (Formula.state ψ₂)
  rw [← derives_singleton_iff]
  have h₁ : Derives sys {measSup} measSup :=
    Derives.hyp (Set.mem_singleton measSup)
  have h₂ : Thesis sys (measSup.sasakiImp conjStates.dia.neg) :=
    Thesis.postulate4 h
  have h₃ : Derives sys {measSup} conjStates.dia.neg :=
    (Derives.thesis h₂).mp h₁
  have h₄ : Derives sys {measSup} conjStates.neg.box :=
    (Derives.thesis (Thesis.neg_dia_imp_box_neg conjStates)).mp h₃
  have h₅ : Derives sys {measSup} conjStates.neg :=
    (Derives.thesis (Thesis.modalT conjStates.neg)).mp h₄
  exact h₅

/-- From the first component state $|\psi_1\rangle$, the negation of the superposition
$\neg(|\psi_1\rangle \star |\psi_2\rangle)$ is locally derivable:
$|\psi_1\rangle \vdash \neg(|\psi_1\rangle \star |\psi_2\rangle)$. -/
theorem thm_state_derives_neg_sup {V : Type u} {sys : ModalSystem} {ψ₁ ψ₂ : V} (h : ψ₁ ≠ ψ₂) :
    Derives sys {Formula.state ψ₁} (Formula.stateSup h).neg := by
  let s₁ := Formula.state ψ₁
  let s₂ := Formula.state ψ₂
  let sup := Formula.stateSup h
  rw [derives_singleton_iff]
  have htaut : Thesis sys
      ((sup.sasakiImp (s₁.disj s₂).neg).sasakiImp (s₁.sasakiImp sup.neg)) :=
    Thesis.of_tautology (fun v ↦ by simp; grind)
  exact htaut.mp (Thesis.postulate1 h)

/-- Companion symmetry theorem: from the second component state $|\psi_2\rangle$, the negation of
the superposition $\neg(|\psi_1\rangle \star |\psi_2\rangle)$ is locally derivable:
$|\psi_2\rangle \vdash \neg(|\psi_1\rangle \star |\psi_2\rangle)$. -/
theorem thm_state_right_derives_neg_sup {V : Type u} {sys : ModalSystem} {ψ₁ ψ₂ : V}
    (h : ψ₁ ≠ ψ₂) :
    Derives sys {Formula.state ψ₂} (Formula.stateSup h).neg := by
  let s₁ := Formula.state ψ₁
  let s₂ := Formula.state ψ₂
  let sup := Formula.stateSup h
  rw [derives_singleton_iff]
  have htaut : Thesis sys
      ((sup.sasakiImp (s₁.disj s₂).neg).sasakiImp (s₂.sasakiImp sup.neg)) :=
    Thesis.of_tautology (fun v ↦ by simp; grind)
  exact htaut.mp (Thesis.postulate1 h)

/-- From the conjunction $|\psi_1\rangle \wedge |\psi_2\rangle$, the negation of the superposition
$\neg(|\psi_1\rangle \star |\psi_2\rangle)$ is locally derivable:
$|\psi_1\rangle \wedge |\psi_2\rangle \vdash \neg(|\psi_1\rangle \star |\psi_2\rangle)$. -/
theorem thm_conj_derives_neg_sup {V : Type u} {sys : ModalSystem} {ψ₁ ψ₂ : V} (h : ψ₁ ≠ ψ₂) :
    Derives sys {(Formula.state ψ₁).conj (Formula.state ψ₂)} (Formula.stateSup h).neg := by
  let conjStates := (Formula.state ψ₁).conj (Formula.state ψ₂)
  let sup := Formula.stateSup h
  rw [derives_singleton_iff]
  have htaut : Thesis sys
      ((sup.sasakiImp conjStates.neg).sasakiImp (conjStates.sasakiImp sup.neg)) :=
    Thesis.of_tautology (fun v ↦ by simp; grind)
  exact htaut.mp (thm_sup_imp_neg_conj h)

end Papers.arxiv_1510_08023
