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

public import PaperLib.Logic.Modal.Correspondence
public import Papers.arxiv_1510_08023.Syntax

/-!
# Possible-World Semantics and Validity of Superposition and Measurement Principles

Formalizes the Kripke possible-world semantics for the modal logic of quantum superpositions and
measurements from `arXiv:1510.08023v1` (§2.2–§2.3) over canonical binary accessibility relations
`SetRel W W`, proved under standard Lean axioms:

- Two-valued basic valuations `BasicValuation V W` ($\mu : \mathcal{B} \times W \to \{0, 1\}$), the
  acceptability filter `BasicValuation.IsAcceptable`, its equivalence to vanishing on immediate
  components and proper subformulas, and state-anchored measurement
  `BasicValuation.IsStateAnchored`.
- Recursive measurement satisfaction `BasicFormula.SatisfiesMeas`, Tarskian formula satisfaction
  `Formula.Satisfies`, and Boolean truth-value extension `Formula.eval`.
- Model validity `Formula.ValidInModel` and acceptable-valuation frame validity
  `Formula.ValidOnAcceptable`, with semantic validity proofs for Postulates 1, 2, and 3.

## Main declarations

- `Papers.arxiv_1510_08023.BasicValuation`,
  `Papers.arxiv_1510_08023.BasicValuation.IsAcceptable`,
  `Papers.arxiv_1510_08023.BasicValuation.isAcceptable_iff_components_and_properSubformulas`,
  `Papers.arxiv_1510_08023.BasicValuation.IsStateAnchored`.
- `Papers.arxiv_1510_08023.BasicFormula.SatisfiesMeas`,
  `Papers.arxiv_1510_08023.Formula.Satisfies`, `Papers.arxiv_1510_08023.Formula.eval`,
  `Papers.arxiv_1510_08023.Formula.ValidInModel`,
  `Papers.arxiv_1510_08023.Formula.ValidOnAcceptable`.
- `Papers.arxiv_1510_08023.validOnAcceptable_sup_imp_neg_conj_neg`,
  `Papers.arxiv_1510_08023.validOnAcceptable_stateSup_imp_neg_conj_neg`,
  `Papers.arxiv_1510_08023.validOnAcceptable_postulate1`,
  `Papers.arxiv_1510_08023.validInModel_postulate2`,
  `Papers.arxiv_1510_08023.validInModel_postulate3`.

## Source correspondence

- `main.tex` (lines 129–144, Definition 2.2 and Acceptability):
  `BasicValuation`, `BasicValuation.IsAcceptable`,
  `BasicValuation.isAcceptable_iff_components_and_properSubformulas`,
  `BasicValuation.IsAcceptable.left_eq_false`, `BasicValuation.IsAcceptable.right_eq_false`,
  `BasicValuation.IsAcceptable.atomSup_eq_false`.
- `main.tex` (lines 145–156, Definition 2.3):
  `BasicFormula.SatisfiesMeas`, `Formula.Satisfies`, `Formula.eval`.
- `main.tex` (lines 157–178, validities and Postulates 1–3):
  `Formula.ValidInModel`, `Formula.ValidOnAcceptable`,
  `validOnAcceptable_sup_imp_neg_conj_neg`, `validOnAcceptable_stateSup_imp_neg_conj_neg`,
  `validOnAcceptable_postulate1`, `validInModel_postulate2`, `validInModel_postulate3`,
  `validInModel_stateSup_conj_meas_imp_dia_disj_dia`,
  `validInModel_sup_conj_meas_imp_dia_disj_dia`.
  (See `CatModel.lean` for the semantic analysis of Postulate 4 on reflexive S4 frames.)
-/

public section

namespace Papers.arxiv_1510_08023

universe u w

/-! ### Basic valuations and the acceptability constraint -/

/-- A valuation $\mu : \mathcal{B} \times W \to \{0, 1\}$ assigning a Boolean truth value to each
well-formed basic formula at each possible world. -/
abbrev BasicValuation (V : Type u) (W : Type w) : Type (max u w) :=
  BasicFormula V → W → Bool

private lemma mem_subformulas_iff_eq_or_mem_properSubformulas {V : Type u}
    {b γ : BasicFormula V} :
    γ ∈ b.subformulas ↔ γ = b ∨ γ ∈ b.properSubformulas := by
  simp [BasicFormula.subformulas_def, BasicFormula.properSubformulas_def,
    RawBasicFormula.subformulas_eq_insert_properSubformulas, BasicFormula.ext_iff]

namespace BasicValuation

variable {V : Type u} {W : Type w}

/-- Acceptability constraint on basic valuations: whenever a superposition $\alpha \star \beta$
obtains at world $w$, every reflexive subformula $\gamma$ of $\alpha$ or $\beta$ is false at $w$. -/
def IsAcceptable (μ : BasicValuation V W) : Prop :=
  ∀ (α β : BasicFormula V) (h : Disjoint α.atoms β.atoms) (w : W),
    μ (BasicFormula.sup α β h) w = true →
      ∀ γ ∈ α.subformulas ∪ β.subformulas, μ γ w = false

/-- Definitional expansion of `BasicValuation.IsAcceptable`. -/
lemma isAcceptable_def (μ : BasicValuation V W) :
    μ.IsAcceptable = ∀ (α β : BasicFormula V) (h : Disjoint α.atoms β.atoms) (w : W),
      μ (BasicFormula.sup α β h) w = true →
        ∀ γ ∈ α.subformulas ∪ β.subformulas, μ γ w = false := by rfl

/-- Unfolding characterization of `BasicValuation.IsAcceptable`. -/
@[simp] theorem isAcceptable_iff {μ : BasicValuation V W} :
    μ.IsAcceptable ↔ ∀ (α β : BasicFormula V) (h : Disjoint α.atoms β.atoms) (w : W),
      μ (BasicFormula.sup α β h) w = true →
        ∀ γ ∈ α.subformulas ∪ β.subformulas, μ γ w = false := by rfl

/-- Equivalence between vanishing on all reflexive subformulas of $\alpha$ and $\beta$ and
vanishing on $\alpha$, $\beta$, and all proper subformulas of $\alpha$ and $\beta$. -/
theorem isAcceptable_iff_components_and_properSubformulas {μ : BasicValuation V W} :
    μ.IsAcceptable ↔ ∀ (α β : BasicFormula V) (h : Disjoint α.atoms β.atoms) (w : W),
      μ (BasicFormula.sup α β h) w = true →
        μ α w = false ∧ μ β w = false ∧
          ∀ γ ∈ α.properSubformulas ∪ β.properSubformulas, μ γ w = false := by
  rw [isAcceptable_iff]
  refine ⟨fun hμ α β h w hsup ↦ ⟨?_, ?_, ?_⟩, fun hμ α β h w hsup γ hγ ↦ ?_⟩
  · exact hμ α β h w hsup α (Set.mem_union_left _ α.self_mem_subformulas)
  · exact hμ α β h w hsup β (Set.mem_union_right _ β.self_mem_subformulas)
  · rintro γ (hγα | hγβ)
    · exact hμ α β h w hsup γ
        (Set.mem_union_left _ (mem_subformulas_iff_eq_or_mem_properSubformulas.mpr (Or.inr hγα)))
    · exact hμ α β h w hsup γ
        (Set.mem_union_right _ (mem_subformulas_iff_eq_or_mem_properSubformulas.mpr (Or.inr hγβ)))
  · obtain ⟨hα, hβ, hprop⟩ := hμ α β h w hsup
    rcases hγ with hγα | hγβ
    · rcases mem_subformulas_iff_eq_or_mem_properSubformulas.mp hγα with rfl | hp
      · exact hα
      · exact hprop γ (Set.mem_union_left _ hp)
    · rcases mem_subformulas_iff_eq_or_mem_properSubformulas.mp hγβ with rfl | hp
      · exact hβ
      · exact hprop γ (Set.mem_union_right _ hp)

/-- Under an acceptable valuation, if $\alpha \star \beta$ holds at $w$, then $\alpha$ is false at
$w$. -/
theorem IsAcceptable.left_eq_false {μ : BasicValuation V W} (hμ : μ.IsAcceptable)
    {α β : BasicFormula V} {h : Disjoint α.atoms β.atoms} {w : W}
    (hsup : μ (BasicFormula.sup α β h) w = true) : μ α w = false :=
  hμ α β h w hsup α (Set.mem_union_left _ α.self_mem_subformulas)

/-- Under an acceptable valuation, if $\alpha \star \beta$ holds at $w$, then $\beta$ is false at
$w$. -/
theorem IsAcceptable.right_eq_false {μ : BasicValuation V W} (hμ : μ.IsAcceptable)
    {α β : BasicFormula V} {h : Disjoint α.atoms β.atoms} {w : W}
    (hsup : μ (BasicFormula.sup α β h) w = true) : μ β w = false :=
  hμ α β h w hsup β (Set.mem_union_right _ β.self_mem_subformulas)

/-- Under an acceptable valuation, if $|\psi_1\rangle \star |\psi_2\rangle$ holds at $w$, then both
$|\psi_1\rangle$ and $|\psi_2\rangle$ are false at $w$. -/
theorem IsAcceptable.atomSup_eq_false {μ : BasicValuation V W} (hμ : μ.IsAcceptable)
    {ψ₁ ψ₂ : V} {h : ψ₁ ≠ ψ₂} {w : W}
    (hsup : μ (BasicFormula.atomSup h) w = true) :
    μ (BasicFormula.atom ψ₁) w = false ∧ μ (BasicFormula.atom ψ₂) w = false := by
  rw [BasicFormula.atomSup_def] at hsup
  exact ⟨hμ.left_eq_false hsup, hμ.right_eq_false hsup⟩

end BasicValuation

/-! ### Measurement satisfaction, formula satisfaction, and Boolean evaluation -/

namespace BasicFormula

variable {V : Type u} {W : Type w}

/-- Semantic satisfaction of a measurement formula $M b$ at world $w$ in Kripke model $(R, \mu)$:
- For an atomic state $|\psi\rangle$, $|\psi\rangle$ holds at $w$ and at some accessible world
  $w' \neq w$.
- For a superposition $\alpha \star \beta$, there exists an accessible world $w' \neq w$ with
  $\mu(\alpha, w') \neq \mu(\beta, w')$, and every accessible world $w' \neq w$ satisfies
  $\mu(\alpha, w') \neq \mu(\beta, w')$. -/
def SatisfiesMeas (R : SetRel W W) (μ : BasicValuation V W) (w : W) (b : BasicFormula V) : Prop :=
  b.recOnWellFormed (motive := fun _ ↦ Prop)
    (fun ψ ↦ μ (BasicFormula.atom ψ) w = true ∧
      ∃ w' ≠ w, (w, w') ∈ R ∧ μ (BasicFormula.atom ψ) w' = true)
    (fun α β _ _ _ ↦
      (∃ w' ≠ w, (w, w') ∈ R ∧ μ α w' ≠ μ β w') ∧
        (∀ w' ≠ w, (w, w') ∈ R → μ α w' ≠ μ β w'))

/-- Satisfaction of an atomic measurement $M|\psi\rangle$ at world $w$. -/
@[simp] theorem satisfiesMeas_atom (R : SetRel W W) (μ : BasicValuation V W) (w : W) (ψ : V) :
    (BasicFormula.atom ψ).SatisfiesMeas R μ w ↔
      μ (BasicFormula.atom ψ) w = true ∧
        ∃ w' ≠ w, (w, w') ∈ R ∧ μ (BasicFormula.atom ψ) w' = true := by
  simp [SatisfiesMeas]

/-- Satisfaction of a superposition measurement $M(\alpha \star \beta)$ at world $w$. -/
@[simp] theorem satisfiesMeas_sup (R : SetRel W W) (μ : BasicValuation V W) (w : W)
    (α β : BasicFormula V) (h : Disjoint α.atoms β.atoms) :
    (BasicFormula.sup α β h).SatisfiesMeas R μ w ↔
      (∃ w' ≠ w, (w, w') ∈ R ∧ μ α w' ≠ μ β w') ∧
        (∀ w' ≠ w, (w, w') ∈ R → μ α w' ≠ μ β w') := by
  simp [SatisfiesMeas]

/-- Satisfaction of a binary atomic superposition measurement $M(|\psi_1\rangle \star
|\psi_2\rangle)$ at world $w$. -/
@[simp] theorem satisfiesMeas_atomSup (R : SetRel W W) (μ : BasicValuation V W) (w : W)
    {ψ₁ ψ₂ : V} (h : ψ₁ ≠ ψ₂) :
    (BasicFormula.atomSup h).SatisfiesMeas R μ w ↔
      (∃ w' ≠ w, (w, w') ∈ R ∧ μ (BasicFormula.atom ψ₁) w' ≠ μ (BasicFormula.atom ψ₂) w') ∧
        (∀ w' ≠ w, (w, w') ∈ R →
          μ (BasicFormula.atom ψ₁) w' ≠ μ (BasicFormula.atom ψ₂) w') := by
  rw [BasicFormula.atomSup_def, satisfiesMeas_sup]

end BasicFormula

namespace BasicValuation

variable {V : Type u} {W : Type w}

/-- A valuation $\mu$ is *state-anchored* on frame $R$ if making a measurement on a superposition
$\alpha \star \beta$ at world $w$ entails that the system is in the superposed state
$\alpha \star \beta$ at $w$, matching the atomic clause $M|\psi\rangle \Rightarrow |\psi\rangle$. -/
def IsStateAnchored (R : SetRel W W) (μ : BasicValuation V W) : Prop :=
  ∀ (α β : BasicFormula V) (h : Disjoint α.atoms β.atoms) (w : W),
    (BasicFormula.sup α β h).SatisfiesMeas R μ w → μ (BasicFormula.sup α β h) w = true

/-- Definitional expansion of `BasicValuation.IsStateAnchored`. -/
lemma isStateAnchored_def (R : SetRel W W) (μ : BasicValuation V W) :
    μ.IsStateAnchored R = ∀ (α β : BasicFormula V) (h : Disjoint α.atoms β.atoms) (w : W),
      (BasicFormula.sup α β h).SatisfiesMeas R μ w → μ (BasicFormula.sup α β h) w = true := by rfl

/-- Unfolding characterization of `BasicValuation.IsStateAnchored`. -/
@[simp] theorem isStateAnchored_iff {R : SetRel W W} {μ : BasicValuation V W} :
    μ.IsStateAnchored R ↔ ∀ (α β : BasicFormula V) (h : Disjoint α.atoms β.atoms) (w : W),
      (BasicFormula.sup α β h).SatisfiesMeas R μ w → μ (BasicFormula.sup α β h) w = true := by rfl

end BasicValuation

namespace Formula

variable {V : Type u} {W : Type w}

/-- Tarskian Kripke satisfaction $(R, \mu), w \models \varphi$ extending a basic valuation $\mu$ to
all modal superposition formulas. -/
def Satisfies (R : SetRel W W) (μ : BasicValuation V W) (w : W) : Formula V → Prop
  | basic b => μ b w = true
  | meas b => b.SatisfiesMeas R μ w
  | neg φ => ¬ Satisfies R μ w φ
  | conj φ ψ => Satisfies R μ w φ ∧ Satisfies R μ w ψ
  | disj φ ψ => Satisfies R μ w φ ∨ Satisfies R μ w ψ
  | dia φ => ∃ w', (w, w') ∈ R ∧ Satisfies R μ w' φ

/-- Satisfaction clause for basic formulas. -/
@[simp] theorem satisfies_basic {R : SetRel W W} {μ : BasicValuation V W} {w : W}
    {b : BasicFormula V} :
    (basic b).Satisfies R μ w ↔ μ b w = true := by rfl

/-- Satisfaction clause for atomic pure-state formulas $|\psi\rangle$. -/
@[simp] theorem satisfies_state {R : SetRel W W} {μ : BasicValuation V W} {w : W} {ψ : V} :
    (state ψ).Satisfies R μ w ↔ μ (BasicFormula.atom ψ) w = true := by
  rw [state_def, satisfies_basic]

/-- Satisfaction clause for binary atomic superposition formulas $|\psi_1\rangle \star
|\psi_2\rangle$. -/
@[simp] theorem satisfies_stateSup {R : SetRel W W} {μ : BasicValuation V W} {w : W}
    {ψ₁ ψ₂ : V} {h : ψ₁ ≠ ψ₂} :
    (stateSup h).Satisfies R μ w ↔ μ (BasicFormula.atomSup h) w = true := by
  rw [stateSup_def, satisfies_basic]

/-- Satisfaction clause for measurement formulas $M b$. -/
@[simp] theorem satisfies_meas {R : SetRel W W} {μ : BasicValuation V W} {w : W}
    {b : BasicFormula V} :
    (meas b).Satisfies R μ w ↔ b.SatisfiesMeas R μ w := by rfl

/-- Satisfaction clause for classical negation $\neg \varphi$. -/
@[simp] theorem satisfies_neg {R : SetRel W W} {μ : BasicValuation V W} {w : W} {φ : Formula V} :
    (neg φ).Satisfies R μ w ↔ ¬ φ.Satisfies R μ w := by rfl

/-- Satisfaction clause for conjunction $\varphi \wedge \psi$. -/
@[simp] theorem satisfies_conj {R : SetRel W W} {μ : BasicValuation V W} {w : W}
    {φ ψ : Formula V} :
    (conj φ ψ).Satisfies R μ w ↔ φ.Satisfies R μ w ∧ ψ.Satisfies R μ w := by rfl

/-- Satisfaction clause for disjunction $\varphi \vee \psi$. -/
@[simp] theorem satisfies_disj {R : SetRel W W} {μ : BasicValuation V W} {w : W}
    {φ ψ : Formula V} :
    (disj φ ψ).Satisfies R μ w ↔ φ.Satisfies R μ w ∨ ψ.Satisfies R μ w := by rfl

/-- Satisfaction clause for modal possibility $\Diamond \varphi$. -/
@[simp] theorem satisfies_dia {R : SetRel W W} {μ : BasicValuation V W} {w : W} {φ : Formula V} :
    (dia φ).Satisfies R μ w ↔ ∃ w', (w, w') ∈ R ∧ φ.Satisfies R μ w' := by rfl

/-- Under classical Kripke satisfaction, Sasaki implication $\varphi \to \psi := \neg \varphi \vee
(\varphi \wedge \psi)$ coincides with material implication. -/
@[simp] theorem satisfies_sasakiImp {R : SetRel W W} {μ : BasicValuation V W} {w : W}
    {φ ψ : Formula V} :
    (φ.sasakiImp ψ).Satisfies R μ w ↔ (φ.Satisfies R μ w → ψ.Satisfies R μ w) := by
  classical
  rw [sasakiImp_def, satisfies_disj, satisfies_neg, satisfies_conj]
  tauto

/-- Satisfaction clause for the defined biconditional $\varphi \leftrightarrow \psi$. -/
@[simp] theorem satisfies_bicond {R : SetRel W W} {μ : BasicValuation V W} {w : W}
    {φ ψ : Formula V} :
    (φ.bicond ψ).Satisfies R μ w ↔ (φ.Satisfies R μ w ↔ ψ.Satisfies R μ w) := by
  rw [bicond_def, satisfies_conj, satisfies_sasakiImp, satisfies_sasakiImp,
    ← iff_iff_implies_and_implies]

/-- Satisfaction clause for modal necessity $\square \varphi := \neg \Diamond \neg \varphi$. -/
@[simp] theorem satisfies_box {R : SetRel W W} {μ : BasicValuation V W} {w : W} {φ : Formula V} :
    φ.box.Satisfies R μ w ↔ ∀ w', (w, w') ∈ R → φ.Satisfies R μ w' := by
  classical
  rw [box_def, satisfies_neg, satisfies_dia]
  push Not
  simp

/-- Satisfaction clause for modal paraconsistent negation $\neg_3 \varphi := \neg \square \varphi$:
some accessible world refutes $\varphi$. -/
@[simp] theorem satisfies_paraconsistentNeg {R : SetRel W W} {μ : BasicValuation V W} {w : W}
    {φ : Formula V} :
    φ.paraconsistentNeg.Satisfies R μ w ↔ ∃ w', (w, w') ∈ R ∧ ¬ φ.Satisfies R μ w' := by
  rw [paraconsistentNeg_def, satisfies_neg, satisfies_box]
  push Not
  rfl

/-- Characterization of $\neg_3 \varphi$ as the negation of $\square \varphi$. -/
theorem satisfies_paraconsistentNeg_iff_not_box {R : SetRel W W} {μ : BasicValuation V W} {w : W}
    {φ : Formula V} :
    φ.paraconsistentNeg.Satisfies R μ w ↔ ¬ φ.box.Satisfies R μ w := by
  rw [paraconsistentNeg_def, satisfies_neg]

/-- Two-valued Boolean extension $\tilde{\mu} : \mathrm{Formula}(V) \times W \to \{0, 1\}$ of a
basic valuation $\mu$ on frame $R$. -/
noncomputable def eval (R : SetRel W W) (μ : BasicValuation V W) (φ : Formula V) (w : W) : Bool :=
  by classical exact decide (φ.Satisfies R μ w)

/-- `Formula.eval` evaluates to `true` iff `Formula.Satisfies` holds. -/
@[simp] theorem eval_eq_true_iff {R : SetRel W W} {μ : BasicValuation V W} {φ : Formula V}
    {w : W} :
    φ.eval R μ w = true ↔ φ.Satisfies R μ w := by
  classical simp [eval]

/-- `Formula.eval` evaluates to `false` iff `Formula.Satisfies` fails. -/
@[simp] theorem eval_eq_false_iff {R : SetRel W W} {μ : BasicValuation V W} {φ : Formula V}
    {w : W} :
    φ.eval R μ w = false ↔ ¬ φ.Satisfies R μ w := by
  classical simp [eval]

/-- On basic formulas, `Formula.eval` agrees identically with the underlying `BasicValuation`. -/
@[simp] theorem eval_basic (R : SetRel W W) (μ : BasicValuation V W) (b : BasicFormula V)
    (w : W) :
    (basic b).eval R μ w = μ b w := by
  cases h : (basic b).eval R μ w
  · rw [eval_eq_false_iff, satisfies_basic, Bool.not_eq_true] at h
    exact h.symm
  · rw [eval_eq_true_iff, satisfies_basic] at h
    exact h.symm

/-! ### Model validity and acceptable-valuation validity -/

/-- Model validity $(R, \mu) \models \varphi$: $\varphi$ holds at every world $w \in W$. -/
def ValidInModel (R : SetRel W W) (μ : BasicValuation V W) (φ : Formula V) : Prop :=
  ∀ w : W, φ.Satisfies R μ w

/-- Definitional expansion of `Formula.ValidInModel`. -/
lemma validInModel_def (R : SetRel W W) (μ : BasicValuation V W) (φ : Formula V) :
    φ.ValidInModel R μ = ∀ w : W, φ.Satisfies R μ w := by rfl

/-- Unfolding characterization of `Formula.ValidInModel`. -/
@[simp] theorem validInModel_iff {R : SetRel W W} {μ : BasicValuation V W} {φ : Formula V} :
    φ.ValidInModel R μ ↔ ∀ w : W, φ.Satisfies R μ w := by rfl

/-- Modus ponens for `Formula.ValidInModel` with respect to Sasaki implication. -/
theorem ValidInModel.mp {R : SetRel W W} {μ : BasicValuation V W} {φ ψ : Formula V}
    (himp : (φ.sasakiImp ψ).ValidInModel R μ) (hφ : φ.ValidInModel R μ) :
    ψ.ValidInModel R μ :=
  fun w ↦ satisfies_sasakiImp.mp (himp w) (hφ w)

/-- Modal necessitation for `Formula.ValidInModel`. -/
theorem ValidInModel.box {R : SetRel W W} {μ : BasicValuation V W} {φ : Formula V}
    (hφ : φ.ValidInModel R μ) : φ.box.ValidInModel R μ :=
  fun _ ↦ satisfies_box.mpr fun w' _ ↦ hφ w'

/-- Acceptable-valuation frame validity: $\varphi$ is valid in $(R, \mu)$ for every acceptable
valuation $\mu$ on $R$. -/
def ValidOnAcceptable (R : SetRel W W) (φ : Formula V) : Prop :=
  ∀ μ : BasicValuation V W, μ.IsAcceptable → φ.ValidInModel R μ

/-- Definitional expansion of `Formula.ValidOnAcceptable`. -/
lemma validOnAcceptable_def (R : SetRel W W) (φ : Formula V) :
    φ.ValidOnAcceptable R = ∀ μ : BasicValuation V W, μ.IsAcceptable → φ.ValidInModel R μ := by rfl

/-- Unfolding characterization of `Formula.ValidOnAcceptable`. -/
@[simp] theorem validOnAcceptable_iff {R : SetRel W W} {φ : Formula V} :
    φ.ValidOnAcceptable R ↔
      ∀ μ : BasicValuation V W, μ.IsAcceptable → ∀ w : W, φ.Satisfies R μ w := by rfl

/-- Modus ponens for `Formula.ValidOnAcceptable` with respect to Sasaki implication. -/
theorem ValidOnAcceptable.mp {R : SetRel W W} {φ ψ : Formula V}
    (himp : (φ.sasakiImp ψ).ValidOnAcceptable R) (hφ : φ.ValidOnAcceptable R) :
    ψ.ValidOnAcceptable R :=
  fun μ hμ ↦ (himp μ hμ).mp (hφ μ hμ)

/-- Modal necessitation for `Formula.ValidOnAcceptable`. -/
theorem ValidOnAcceptable.box {R : SetRel W W} {φ : Formula V}
    (hφ : φ.ValidOnAcceptable R) : φ.box.ValidOnAcceptable R :=
  fun μ hμ ↦ (hφ μ hμ).box

end Formula

/-! ### Semantic validity of superposition and measurement postulates -/

section PostulateValidity

variable {V : Type u} {W : Type w}

/-- Across all acceptable valuations on any frame $R$, $(\alpha \star \beta) \to (\neg \alpha \wedge
\neg \beta)$ is valid for any disjoint basic formulas $\alpha$ and $\beta$. -/
theorem validOnAcceptable_sup_imp_neg_conj_neg (R : SetRel W W)
    (α β : BasicFormula V) (h : Disjoint α.atoms β.atoms) :
    ((Formula.basic (BasicFormula.sup α β h)).sasakiImp
      ((Formula.basic α).neg.conj (Formula.basic β).neg)).ValidOnAcceptable R := by
  intro μ hμ w
  rw [Formula.satisfies_sasakiImp, Formula.satisfies_basic, Formula.satisfies_conj,
    Formula.satisfies_neg, Formula.satisfies_neg, Formula.satisfies_basic, Formula.satisfies_basic]
  intro hsup
  simp [hμ.left_eq_false hsup, hμ.right_eq_false hsup]

/-- Across all acceptable valuations on any frame $R$, $(|\psi_1\rangle \star |\psi_2\rangle) \to
(\neg |\psi_1\rangle \wedge \neg |\psi_2\rangle)$ is valid. -/
theorem validOnAcceptable_stateSup_imp_neg_conj_neg (R : SetRel W W)
    {ψ₁ ψ₂ : V} (h : ψ₁ ≠ ψ₂) :
    ((Formula.stateSup h).sasakiImp
      ((Formula.state ψ₁).neg.conj (Formula.state ψ₂).neg)).ValidOnAcceptable R := by
  rw [Formula.stateSup_def, BasicFormula.atomSup_def, Formula.state_def, Formula.state_def]
  exact validOnAcceptable_sup_imp_neg_conj_neg R _ _ _

/-- Semantic validity of $(|\psi_1\rangle \star |\psi_2\rangle) \to \neg(|\psi_1\rangle \vee
|\psi_2\rangle)$ across all acceptable valuations on any frame $R$. -/
theorem validOnAcceptable_postulate1 (R : SetRel W W) {ψ₁ ψ₂ : V} (h : ψ₁ ≠ ψ₂) :
    ((Formula.stateSup h).sasakiImp
      (((Formula.state ψ₁).disj (Formula.state ψ₂)).neg)).ValidOnAcceptable R := by
  intro μ hμ w
  have hconj := validOnAcceptable_stateSup_imp_neg_conj_neg R h μ hμ w
  simp only [Formula.satisfies_sasakiImp, Formula.satisfies_conj, Formula.satisfies_neg,
    Formula.satisfies_disj, not_or] at hconj ⊢
  exact hconj

/-- Semantic validity of $M|\psi\rangle \to |\psi\rangle$ in every model $(R, \mu)$. -/
theorem validInModel_postulate2 (R : SetRel W W) (μ : BasicValuation V W) (ψ : V) :
    ((Formula.meas (BasicFormula.atom ψ)).sasakiImp (Formula.state ψ)).ValidInModel R μ := by
  intro w
  simp only [Formula.satisfies_sasakiImp, Formula.satisfies_meas, BasicFormula.satisfiesMeas_atom,
    Formula.satisfies_state]
  exact And.left

/-- In every model $(R, \mu)$, measuring a superposition $M(\alpha \star \beta)$ implies
$\Diamond \alpha \vee \Diamond \beta$. -/
theorem validInModel_meas_sup_imp_dia_disj_dia (R : SetRel W W) (μ : BasicValuation V W)
    (α β : BasicFormula V) (h : Disjoint α.atoms β.atoms) :
    ((Formula.meas (BasicFormula.sup α β h)).sasakiImp
      (((Formula.basic α).dia).disj ((Formula.basic β).dia))).ValidInModel R μ := by
  intro w
  simp only [Formula.satisfies_sasakiImp, Formula.satisfies_meas, BasicFormula.satisfiesMeas_sup,
    Formula.satisfies_disj, Formula.satisfies_dia, Formula.satisfies_basic]
  rintro ⟨⟨w', _, hww', hne⟩, -⟩
  cases hα : μ α w' <;> cases hβ : μ β w'
  · exact False.elim (hne (hα.trans hβ.symm))
  · exact Or.inr ⟨w', hww', hβ⟩
  · exact Or.inl ⟨w', hww', hα⟩
  · exact False.elim (hne (hα.trans hβ.symm))

/-- Semantic validity of $((\alpha \star \beta) \wedge M(\alpha \star \beta)) \to
(\Diamond \alpha \vee \Diamond \beta)$ in every model $(R, \mu)$. -/
theorem validInModel_sup_conj_meas_imp_dia_disj_dia (R : SetRel W W) (μ : BasicValuation V W)
    (α β : BasicFormula V) (h : Disjoint α.atoms β.atoms) :
    (((Formula.basic (BasicFormula.sup α β h)).conj
        (Formula.meas (BasicFormula.sup α β h))).sasakiImp
      (((Formula.basic α).dia).disj ((Formula.basic β).dia))).ValidInModel R μ := by
  intro w
  have hm := validInModel_meas_sup_imp_dia_disj_dia R μ α β h w
  simp only [Formula.satisfies_sasakiImp, Formula.satisfies_conj] at hm ⊢
  exact fun ⟨_, hmeas⟩ ↦ hm hmeas

/-- Semantic validity of $((|\psi_1\rangle \star |\psi_2\rangle) \wedge M(|\psi_1\rangle \star
|\psi_2\rangle)) \to (\Diamond |\psi_1\rangle \vee \Diamond |\psi_2\rangle)$ in every model
$(R, \mu)$. -/
theorem validInModel_stateSup_conj_meas_imp_dia_disj_dia (R : SetRel W W) (μ : BasicValuation V W)
    {ψ₁ ψ₂ : V} (h : ψ₁ ≠ ψ₂) :
    (((Formula.stateSup h).conj (Formula.meas (BasicFormula.atomSup h))).sasakiImp
      (((Formula.state ψ₁).dia).disj ((Formula.state ψ₂).dia))).ValidInModel R μ := by
  rw [Formula.stateSup_def, BasicFormula.atomSup_def, Formula.state_def, Formula.state_def]
  exact validInModel_sup_conj_meas_imp_dia_disj_dia R μ _ _ _

/-- Semantic validity of $(M(|\psi_1\rangle \star |\psi_2\rangle) \wedge (|\psi_1\rangle \star
|\psi_2\rangle)) \to (\Diamond |\psi_1\rangle \vee \Diamond |\psi_2\rangle)$ in every model
$(R, \mu)$. -/
theorem validInModel_postulate3 (R : SetRel W W) (μ : BasicValuation V W)
    {ψ₁ ψ₂ : V} (h : ψ₁ ≠ ψ₂) :
    (((Formula.meas (BasicFormula.atomSup h)).conj (Formula.stateSup h)).sasakiImp
      (((Formula.state ψ₁).dia).disj ((Formula.state ψ₂).dia))).ValidInModel R μ := by
  intro w
  have hm := validInModel_stateSup_conj_meas_imp_dia_disj_dia R μ h w
  simp only [Formula.satisfies_sasakiImp, Formula.satisfies_conj] at hm ⊢
  exact fun ⟨hmeas, hsup⟩ ↦ hm ⟨hsup, hmeas⟩

end PostulateValidity

end Papers.arxiv_1510_08023
