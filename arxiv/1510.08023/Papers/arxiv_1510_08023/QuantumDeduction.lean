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

public import Papers.arxiv_1510_08023.CatModel
public import Papers.arxiv_1510_08023.ProofSystem

/-!
# Soundness, Quantum Deduction, Paraconsistent Negation, and the Square of Opposition

Formalizes §4 of `arXiv:1510.08023v1` under standard Lean axioms:

- Kripke soundness (`Thesis.sound`, `Derives.sound`) of the modal superposition Hilbert calculi
  (`T`, `S4`, and `S5` with Postulates 1–4) over acceptable, state-anchored Kripke models, together
  with universal four-world `S5` countermodels establishing consistency, non-triviality, and
  independence results across all three modal bases.
- Modal contrary negation $\neg_2 \varphi := \square\neg\varphi$ (`Formula.contraryNeg`) dual to
  modal paraconsistent (subcontrary) negation $\neg_3 \varphi := \neg\square\varphi$
  (`Formula.paraconsistentNeg`), with contrariety ($\vdash \neg_1(\varphi \wedge \neg_2\varphi)$)
  and subcontrariety ($\vdash \varphi \vee \neg_3\varphi$).
- Quantum deduction $\Gamma \Vvdash \alpha$ (`QuantumDerives`), classical $\vdash$-non-triviality
  (`IsNontrivial`), consistency (`IsConsistent`), and $\Vvdash$-non-triviality
  (`IsQuantumNontrivial`), proving equivalence of consistency and non-triviality, non-adjunctivity
  for standard negation $\neg_1$ and contrary negation $\neg_2$, and paraconsistent derivability of
  $|\psi\rangle \wedge \neg_3 |\psi\rangle$ without trivialization.
- Béziau's modal paraconsistency of $\neg_3$ in `S5` (and hence `S4` and `T`), the syntactic thesis
  $\vdash (|\psi\rangle \star |\psi\rangle^\perp) \to
  \neg_3(|\psi\rangle \wedge |\psi\rangle^\perp)$, and unprovability of classical, contrary, and
  paraconsistent contradictions from a superposition under both $\vdash$ and $\Vvdash$.
- The Square of Opposition interplay among $\neg_1$, $\neg_2$, and $\neg_3$ on the branching
  Schrödinger's cat model (`catModel_square_of_opposition`, `catModel_dead_iff_contraryNeg_alive`,
  `catModel_alive_iff_contraryNeg_dead`, `catModel_neg1_alive_iff_neg3_neg1_dead`).

## Main declarations

- `Papers.arxiv_1510_08023.Formula.contraryNeg`,
  `Papers.arxiv_1510_08023.Thesis.not_conj_contraryNeg`,
  `Papers.arxiv_1510_08023.Thesis.disj_paraconsistentNeg`.
- `Papers.arxiv_1510_08023.ModalSystem.SuitableRel`,
  `Papers.arxiv_1510_08023.Thesis.sound`, `Papers.arxiv_1510_08023.Derives.sound`.
- `Papers.arxiv_1510_08023.IsNontrivial`, `Papers.arxiv_1510_08023.IsConsistent`,
  `Papers.arxiv_1510_08023.isConsistent_iff_isNontrivial`,
  `Papers.arxiv_1510_08023.isConsistent_empty`, `Papers.arxiv_1510_08023.isNontrivial_empty`.
- `Papers.arxiv_1510_08023.QuantumDerives`, `Papers.arxiv_1510_08023.IsQuantumNontrivial`,
  `Papers.arxiv_1510_08023.quantumDerives_conj_paraconsistentNeg`,
  `Papers.arxiv_1510_08023.quantumDerives_conj_neg_iff_mem`,
  `Papers.arxiv_1510_08023.quantumDerives_conj_contraryNeg_iff_mem`,
  `Papers.arxiv_1510_08023.not_quantumDerives_conj_neg1_of_pair`,
  `Papers.arxiv_1510_08023.not_quantumDerives_conj_contraryNeg_of_pair`.
- `Papers.arxiv_1510_08023.paraconsistentNeg_non_explosive`,
  `Papers.arxiv_1510_08023.thm_paraconsistentNeg_step1`,
  `Papers.arxiv_1510_08023.thm_paraconsistentNeg_step2`,
  `Papers.arxiv_1510_08023.thm_sup_imp_paraconsistentNeg_conj`,
  `Papers.arxiv_1510_08023.sup_not_derives_contradictions`,
  `Papers.arxiv_1510_08023.sup_not_quantumDerives_contradictions`.
- `Papers.arxiv_1510_08023.catModel_square_of_opposition`,
  `Papers.arxiv_1510_08023.catModel_dead_iff_contraryNeg_alive`,
  `Papers.arxiv_1510_08023.catModel_alive_iff_contraryNeg_dead`,
  `Papers.arxiv_1510_08023.catModel_neg1_alive_iff_neg3_neg1_dead`.

## Source correspondence

- `main.tex` (lines 287–303, three negations, Definition 4.1 Quantum Deduction, non-triviality,
  consistency, paraconsistency, and non-adjunctivity): `Formula.contraryNeg`,
  `Thesis.not_conj_contraryNeg`, `Thesis.disj_paraconsistentNeg`, `QuantumDerives`, `IsNontrivial`,
  `IsConsistent`, `IsQuantumNontrivial`, `isConsistent_iff_isNontrivial`,
  `quantumDerives_conj_paraconsistentNeg`, `quantumDerives_conj_neg_iff_mem`,
  `quantumDerives_conj_contraryNeg_iff_mem`, `not_quantumDerives_conj_neg1_of_pair`,
  `not_quantumDerives_conj_contraryNeg_of_pair`.
- `main.tex` (lines 308–314, Theorem 4.1, non-derivability of contradictions from superpositions
  even under $\neg_3$): `thm_paraconsistentNeg_step1`, `thm_paraconsistentNeg_step2`,
  `paraconsistentNeg_non_explosive`, `thm_sup_imp_paraconsistentNeg_conj`,
  `sup_not_derives_contradictions`, `sup_not_quantumDerives_contradictions`.
- `main.tex` (lines 274–279 Figure 1 and lines 318–341 Figure 2, Square of Opposition interplay
  among $\neg_1$, $\neg_2$, and $\neg_3$): `catModel_square_of_opposition`,
  `catModel_dead_iff_contraryNeg_alive`, `catModel_alive_iff_contraryNeg_dead`,
  `catModel_neg1_alive_iff_neg3_neg1_dead`.

## Formalization notes

- `main.tex` (lines 291–302, Definition 4.1 and §4 non-adjunctivity remark): Because Clause (1) of
  Definition 4.1 includes $\Gamma$ directly ($\alpha \in \Gamma \implies \Gamma \Vvdash \alpha$),
  $\Gamma \Vvdash (\varphi \wedge \neg_1 \varphi)$ and
  $\Gamma \Vvdash (\varphi \wedge \neg_2 \varphi)$ fail precisely when the respective conjunction is
  not already an explicit element of $\Gamma$ (`quantumDerives_conj_neg_iff_mem`,
  `quantumDerives_conj_contraryNeg_iff_mem`), and fail unconditionally for split-world premise pairs
  (`not_quantumDerives_conj_neg1_of_pair`, `not_quantumDerives_conj_contraryNeg_of_pair`).
-/

public section

namespace Papers.arxiv_1510_08023

universe u w

/-! ### Modal contrary negation ($\neg_2$) and Square-of-Opposition theses -/

/-- Modal contrary (choice) negation $\neg_2 \varphi := \square\neg\varphi$, dual in the modal
Square of Opposition to $\neg_3 \varphi := \neg\square\varphi$. -/
def Formula.contraryNeg {V : Type u} (φ : Formula V) : Formula V :=
  φ.neg.box

lemma Formula.contraryNeg_def {V : Type u} (φ : Formula V) :
    φ.contraryNeg = φ.neg.box := by rfl

@[simp] theorem Formula.satisfies_contraryNeg {V : Type u} {W : Type w}
    (R : SetRel W W) (μ : BasicValuation V W) (w : W) (φ : Formula V) :
    φ.contraryNeg.Satisfies R μ w ↔ ∀ w', (w, w') ∈ R → ¬ φ.Satisfies R μ w' := by
  simp [Formula.contraryNeg_def]

/-- Contrariety of $\varphi$ and $\neg_2 \varphi$ in `T` (and hence `S4` and `S5`):
$\vdash \neg_1(\varphi \wedge \neg_2 \varphi)$. -/
theorem Thesis.not_conj_contraryNeg {V : Type u} {sys : ModalSystem} (φ : Formula V) :
    Thesis sys (φ.conj φ.contraryNeg).neg := by
  have ht : Thesis sys (φ.contraryNeg.sasakiImp φ.neg) := by
    rw [Formula.contraryNeg_def]
    exact Thesis.modalT φ.neg
  have htaut : Thesis sys
      ((φ.contraryNeg.sasakiImp φ.neg).sasakiImp (φ.conj φ.contraryNeg).neg) :=
    Thesis.of_tautology (fun v ↦ by simp; grind)
  exact htaut.mp ht

/-- Subcontrariety of $\varphi$ and $\neg_3 \varphi$ in `T` (and hence `S4` and `S5`):
$\vdash \varphi \vee \neg_3 \varphi$. -/
theorem Thesis.disj_paraconsistentNeg {V : Type u} {sys : ModalSystem} (φ : Formula V) :
    Thesis sys (φ.disj φ.paraconsistentNeg) := by
  have ht : Thesis sys (φ.box.sasakiImp φ) := Thesis.modalT φ
  have htaut : Thesis sys ((φ.box.sasakiImp φ).sasakiImp (φ.disj φ.paraconsistentNeg)) :=
    Thesis.of_tautology (fun v ↦ by simp; grind)
  exact htaut.mp ht

/-! ### Kripke soundness of the modal superposition Hilbert systems (`T`, `S4`, `S5`) -/

/-- Relational frame conditions corresponding to each `ModalSystem`:
- `T`: reflexive (`R.IsRefl`),
- `S4`: reflexive and transitive (`R.IsRefl ∧ R.IsTrans`),
- `S5`: reflexive, transitive, and Euclidean (`R.IsRefl ∧ R.IsTrans ∧ R.IsEuclidean`). -/
def ModalSystem.SuitableRel {W : Type w} (sys : ModalSystem) (R : SetRel W W) : Prop :=
  match sys with
  | .T => R.IsRefl
  | .S4 => R.IsRefl ∧ R.IsTrans
  | .S5 => R.IsRefl ∧ R.IsTrans ∧ R.IsEuclidean

@[simp] theorem ModalSystem.suitableRel_T {W : Type w} (R : SetRel W W) :
    ModalSystem.T.SuitableRel R ↔ R.IsRefl := by rfl

@[simp] theorem ModalSystem.suitableRel_S4 {W : Type w} (R : SetRel W W) :
    ModalSystem.S4.SuitableRel R ↔ R.IsRefl ∧ R.IsTrans := by rfl

@[simp] theorem ModalSystem.suitableRel_S5 {W : Type w} (R : SetRel W W) :
    ModalSystem.S5.SuitableRel R ↔ R.IsRefl ∧ R.IsTrans ∧ R.IsEuclidean := by rfl

private lemma ModalSystem.SuitableRel.isRefl {W : Type w} {sys : ModalSystem} {R : SetRel W W}
    (h : sys.SuitableRel R) : R.IsRefl := by
  cases sys with
  | T => exact h
  | S4 => exact h.1
  | S5 => exact h.1

private lemma ModalSystem.SuitableRel.isTrans {W : Type w} {sys : ModalSystem} {R : SetRel W W}
    (h : sys.SuitableRel R) (hsys : sys = .S4 ∨ sys = .S5) : R.IsTrans := by
  rcases hsys with rfl | rfl
  · exact h.2
  · exact h.2.1

private lemma ModalSystem.SuitableRel.isEuclidean {W : Type w} {sys : ModalSystem} {R : SetRel W W}
    (h : sys.SuitableRel R) (hsys : sys = .S5) : R.IsEuclidean := by
  subst hsys
  exact h.2.2

/-- Every Hilbert thesis of `sys` (`T`, `S4`, or `S5` with Postulates 1–4) is valid in every
acceptable, state-anchored Kripke model `(R, μ)` whose accessibility relation `R` satisfies
`sys.SuitableRel R`. -/
theorem Thesis.sound {V : Type u} {W : Type w} {sys : ModalSystem}
    {R : SetRel W W} {μ : BasicValuation V W}
    (hR : sys.SuitableRel R) (hμ : μ.IsAcceptable) (hanc : μ.IsStateAnchored R)
    {φ : Formula V} (hφ : Thesis sys φ) : φ.ValidInModel R μ := by
  induction hφ with
  | propK α β =>
    rw [Formula.validInModel_iff]; intro w; simp only [Formula.satisfies_sasakiImp]; tauto
  | propS α β γ =>
    rw [Formula.validInModel_iff]; intro w; simp only [Formula.satisfies_sasakiImp]; tauto
  | propContra α β =>
    rw [Formula.validInModel_iff]; intro w
    simp only [Formula.satisfies_sasakiImp, Formula.satisfies_neg]; tauto
  | conjIntro α β =>
    rw [Formula.validInModel_iff]; intro w
    simp only [Formula.satisfies_sasakiImp, Formula.satisfies_conj]; tauto
  | conjElimLeft α β =>
    rw [Formula.validInModel_iff]; intro w
    simp only [Formula.satisfies_sasakiImp, Formula.satisfies_conj]; tauto
  | conjElimRight α β =>
    rw [Formula.validInModel_iff]; intro w
    simp only [Formula.satisfies_sasakiImp, Formula.satisfies_conj]; tauto
  | disjIntroLeft α β =>
    rw [Formula.validInModel_iff]; intro w
    simp only [Formula.satisfies_sasakiImp, Formula.satisfies_disj]; tauto
  | disjIntroRight α β =>
    rw [Formula.validInModel_iff]; intro w
    simp only [Formula.satisfies_sasakiImp, Formula.satisfies_disj]; tauto
  | disjElim α β γ =>
    rw [Formula.validInModel_iff]; intro w
    simp only [Formula.satisfies_sasakiImp, Formula.satisfies_disj]; tauto
  | modalK α β =>
    rw [Formula.validInModel_iff]; intro w
    simp only [Formula.satisfies_sasakiImp, Formula.satisfies_box]
    intro h1 h2 u hwu
    exact h1 u hwu (h2 u hwu)
  | diaDoubleNeg α =>
    rw [Formula.validInModel_iff]; intro w; simp
  | modalT α =>
    rw [Formula.validInModel_iff]; intro w
    simp only [Formula.satisfies_sasakiImp, Formula.satisfies_box]
    have hrefl := hR.isRefl
    intro hbox
    exact hbox w (hrefl.refl w)
  | modal4 hsys α =>
    rw [Formula.validInModel_iff]; intro w
    simp only [Formula.satisfies_sasakiImp, Formula.satisfies_box]
    have htrans := hR.isTrans hsys
    intro hbox u hwu v huv
    exact hbox v (htrans.trans w u v hwu huv)
  | modal5 hsys α =>
    rw [Formula.validInModel_iff]; intro w
    simp only [Formula.satisfies_sasakiImp, Formula.satisfies_dia, Formula.satisfies_box]
    have heucl := hR.isEuclidean hsys
    rintro ⟨v, hwv, hv⟩ u hwu
    exact ⟨v, heucl hwu hwv, hv⟩
  | postulate1 hne =>
    rw [Formula.validInModel_iff]
    exact Formula.validOnAcceptable_iff.mp (validOnAcceptable_postulate1 R hne) μ hμ
  | postulate2 ψ =>
    exact validInModel_postulate2 R μ ψ
  | postulate3 hne =>
    exact validInModel_postulate3 R μ hne
  | postulate4 hne =>
    exact validInModel_postulate4_of_isStateAnchored hμ hanc hne
  | mp _ _ ihImp ihArg =>
    exact ihImp.mp ihArg
  | nec _ ih =>
    exact ih.box

/-- Local deduction `Derives sys Γ φ` preserves pointwise truth at every world `w` of any
acceptable, state-anchored Kripke model `(R, μ)` satisfying `sys.SuitableRel R`. -/
theorem Derives.sound {V : Type u} {W : Type w} {sys : ModalSystem}
    {R : SetRel W W} {μ : BasicValuation V W}
    (hR : sys.SuitableRel R) (hμ : μ.IsAcceptable) (hanc : μ.IsStateAnchored R)
    {Γ : Set (Formula V)} {φ : Formula V} (h : Derives sys Γ φ)
    (w : W) (hw : ∀ γ ∈ Γ, γ.Satisfies R μ w) : φ.Satisfies R μ w := by
  induction h with
  | hyp hmem => exact hw _ hmem
  | thesis hth => exact Formula.validInModel_iff.mp (hth.sound hR hμ hanc) w
  | mp _ _ ihImp ihArg =>
    exact (Formula.satisfies_sasakiImp.mp ihImp) ihArg

/-! ### Universal four-world `S5` countermodel family -/

/-- Universal accessibility relation on `Fin 4`, forming an `S5` Kripke frame. -/
private def univRel4 : SetRel (Fin 4) (Fin 4) := Set.univ

private theorem suitableRel_univRel4 (sys : ModalSystem) : sys.SuitableRel univRel4 := by
  have hrefl : univRel4.IsRefl := ⟨fun _ ↦ trivial⟩
  have htrans : univRel4.IsTrans := ⟨fun _ _ _ _ _ ↦ trivial⟩
  have heucl : univRel4.IsEuclidean := fun _ _ _ _ _ ↦ trivial
  cases sys with
  | T => exact hrefl
  | S4 => exact ⟨hrefl, htrans⟩
  | S5 => exact ⟨hrefl, htrans, heucl⟩

/-- Four-world `S5` basic valuation assigning `P₀` on atoms at world `0`, `P₁` on atoms at world
`1`, `false` at worlds `2` and `3`, and `false` on all superpositions. -/
private def s5AtomVal {V : Type u} (P₀ P₁ : V → Bool) : BasicValuation V (Fin 4) := fun b w ↦
  match b.raw with
  | .sup _ _ => false
  | .atom ψ =>
    if w = 0 then P₀ ψ
    else if w = 1 then P₁ ψ
    else false

private lemma s5AtomVal_isAcceptable {V : Type u} (P₀ P₁ : V → Bool) :
    (s5AtomVal P₀ P₁).IsAcceptable := by
  rw [BasicValuation.isAcceptable_iff]
  intro α β _ w hsup
  simp [s5AtomVal] at hsup

private lemma s5AtomVal_false_at_two {V : Type u} (P₀ P₁ : V → Bool) (b : BasicFormula V) :
    s5AtomVal P₀ P₁ b 2 = false := by
  cases hb : b.raw <;> simp [s5AtomVal, hb]

private lemma s5AtomVal_false_at_three {V : Type u} (P₀ P₁ : V → Bool) (b : BasicFormula V) :
    s5AtomVal P₀ P₁ b 3 = false := by
  cases hb : b.raw <;> simp [s5AtomVal, hb]

private lemma s5AtomVal_isStateAnchored {V : Type u} (P₀ P₁ : V → Bool) :
    (s5AtomVal P₀ P₁).IsStateAnchored univRel4 := by
  rw [BasicValuation.isStateAnchored_iff]
  intro α β h w hmeas
  rw [BasicFormula.satisfiesMeas_sup] at hmeas
  obtain ⟨_, hfor⟩ := hmeas
  by_cases hw2 : w = 2
  · subst hw2
    have h3 := hfor 3 (by decide) trivial
    rw [s5AtomVal_false_at_three, s5AtomVal_false_at_three] at h3
    exact False.elim (h3 rfl)
  · have h2 := hfor 2 (Ne.symm hw2) trivial
    rw [s5AtomVal_false_at_two, s5AtomVal_false_at_two] at h2
    exact False.elim (h2 rfl)

/-- Four-world `S5` basic valuation in which a chosen binary superposition $|\psi_1\rangle \star
|\psi_2\rangle$ holds at world `0` while all atomic states and all valuations at worlds `1, 2, 3`
are `false`. -/
private noncomputable def s5SupVal {V : Type u} {ψ₁ ψ₂ : V} (h : ψ₁ ≠ ψ₂) :
    BasicValuation V (Fin 4) := fun b w ↦ by
  classical
  exact if w = 0 ∧ b = BasicFormula.atomSup h then true else false

private lemma s5SupVal_isAcceptable {V : Type u} {ψ₁ ψ₂ : V} (h : ψ₁ ≠ ψ₂) :
    (s5SupVal h).IsAcceptable := by
  classical
  rw [BasicValuation.isAcceptable_iff]
  intro α β hdisj w hsup γ hγ
  by_cases hcond : w = 0 ∧ BasicFormula.sup α β hdisj = BasicFormula.atomSup h
  · rcases hcond with ⟨rfl, heq⟩
    have hraw := congrArg BasicFormula.raw heq
    simp only [BasicFormula.raw_sup, BasicFormula.atomSup_def] at hraw
    injection hraw with hαraw hβraw
    have hα : α = BasicFormula.atom ψ₁ := BasicFormula.ext hαraw
    have hβ : β = BasicFormula.atom ψ₂ := BasicFormula.ext hβraw
    subst hα; subst hβ
    simp only [Set.mem_union, BasicFormula.mem_subformulas_atom] at hγ
    rcases hγ with rfl | rfl <;>
      simp [s5SupVal, BasicFormula.atomSup_def]
  · simp [s5SupVal, hcond] at hsup

private lemma s5SupVal_isStateAnchored {V : Type u} {ψ₁ ψ₂ : V} (h : ψ₁ ≠ ψ₂) :
    (s5SupVal h).IsStateAnchored univRel4 := by
  classical
  rw [BasicValuation.isStateAnchored_iff]
  intro α β hdisj w hmeas
  rw [BasicFormula.satisfiesMeas_sup] at hmeas
  obtain ⟨_, hfor⟩ := hmeas
  by_cases hw2 : w = 2
  · subst hw2
    have h3 := hfor 3 (by decide) trivial
    simp [s5SupVal] at h3
  · have h2 := hfor 2 (Ne.symm hw2) trivial
    simp [s5SupVal] at h2

/-! ### Non-triviality, consistency, and Quantum Deduction ($\Gamma \Vvdash \alpha$) -/

/-- A set of formulas $\Delta$ is $\vdash$-*non-trivial* in `sys` if there exists at least one
formula not derivable from $\Delta$. -/
def IsNontrivial {V : Type u} (sys : ModalSystem) (Δ : Set (Formula V)) : Prop :=
  ∃ β : Formula V, ¬ Derives sys Δ β

lemma isNontrivial_def {V : Type u} (sys : ModalSystem) (Δ : Set (Formula V)) :
    IsNontrivial sys Δ = ∃ β : Formula V, ¬ Derives sys Δ β := by rfl

@[simp] theorem isNontrivial_iff {V : Type u} {sys : ModalSystem} {Δ : Set (Formula V)} :
    IsNontrivial sys Δ ↔ ∃ β : Formula V, ¬ Derives sys Δ β := by rfl

/-- A set of formulas $\Delta$ is *consistent* in `sys` if there is no formula $\beta$ such that
both $\Delta \vdash \beta$ and $\Delta \vdash \neg\beta$. -/
def IsConsistent {V : Type u} (sys : ModalSystem) (Δ : Set (Formula V)) : Prop :=
  ¬ ∃ β : Formula V, Derives sys Δ β ∧ Derives sys Δ β.neg

lemma isConsistent_def {V : Type u} (sys : ModalSystem) (Δ : Set (Formula V)) :
    IsConsistent sys Δ = ¬ ∃ β : Formula V, Derives sys Δ β ∧ Derives sys Δ β.neg := by rfl

@[simp] theorem isConsistent_iff {V : Type u} {sys : ModalSystem} {Δ : Set (Formula V)} :
    IsConsistent sys Δ ↔ ¬ ∃ β : Formula V, Derives sys Δ β ∧ Derives sys Δ β.neg := by rfl

/-- Every $\vdash$-non-trivial set of formulas is consistent. -/
theorem IsNontrivial.isConsistent {V : Type u} {sys : ModalSystem} {Δ : Set (Formula V)}
    (h : IsNontrivial sys Δ) : IsConsistent sys Δ := by
  rcases h with ⟨β, hβ⟩
  rintro ⟨γ, hγ, hγneg⟩
  exact hβ (Derives.ex_falso hγ hγneg β)

/-- Over any nonempty set of state variables `V`, every consistent set of formulas is
$\vdash$-non-trivial, and consistency coincides with $\vdash$-non-triviality. -/
theorem isConsistent_iff_isNontrivial {V : Type u} [Nonempty V] (sys : ModalSystem)
    (Δ : Set (Formula V)) : IsConsistent sys Δ ↔ IsNontrivial sys Δ := by
  refine ⟨fun hcons ↦ ?_, IsNontrivial.isConsistent⟩
  let ψ : V := Classical.arbitrary V
  by_contra htriv
  rw [isNontrivial_iff] at htriv
  push Not at htriv
  exact hcons ⟨Formula.state ψ, htriv (Formula.state ψ), htriv (Formula.state ψ).neg⟩

/-- The empty theory is consistent in every modal system `sys` (`T`, `S4`, and `S5`). -/
theorem isConsistent_empty {V : Type u} (sys : ModalSystem) :
    IsConsistent sys (∅ : Set (Formula V)) := by
  rintro ⟨β, hβ, hβneg⟩
  have hth₁ : Thesis sys β := derives_empty_iff_thesis.mp hβ
  have hth₂ : Thesis sys β.neg := derives_empty_iff_thesis.mp hβneg
  let Pf : V → Bool := fun _ ↦ false
  have hv₁ := Formula.validInModel_iff.mp
    (hth₁.sound (suitableRel_univRel4 sys)
      (s5AtomVal_isAcceptable Pf Pf) (s5AtomVal_isStateAnchored Pf Pf)) 0
  have hv₂ := Formula.validInModel_iff.mp
    (hth₂.sound (suitableRel_univRel4 sys)
      (s5AtomVal_isAcceptable Pf Pf) (s5AtomVal_isStateAnchored Pf Pf)) 0
  rw [Formula.satisfies_neg] at hv₂
  exact hv₂ hv₁

/-- Over any nonempty state-variable type `V`, the empty theory is $\vdash$-non-trivial in `sys`. -/
theorem isNontrivial_empty {V : Type u} [Nonempty V] (sys : ModalSystem) :
    IsNontrivial sys (∅ : Set (Formula V)) :=
  (isConsistent_iff_isNontrivial sys ∅).mp (isConsistent_empty sys)

/-- *Quantum deduction* $\Gamma \Vvdash \alpha$: $\alpha$ is quantum deduced from $\Gamma$ in `sys`
if either (1) $\alpha \in \Gamma$, (2) $\alpha$ is a thesis of `sys`, or (3) there exists a subset
$\Delta \subseteq \Gamma$ such that $\Delta \cup \{\alpha\}$ is $\vdash$-non-trivial and
$\Delta \vdash \alpha$. -/
def QuantumDerives {V : Type u} (sys : ModalSystem)
    (Γ : Set (Formula V)) (α : Formula V) : Prop :=
  α ∈ Γ ∨ Thesis sys α ∨ ∃ Δ ⊆ Γ, IsNontrivial sys (insert α Δ) ∧ Derives sys Δ α

lemma quantumDerives_def {V : Type u} (sys : ModalSystem)
    (Γ : Set (Formula V)) (α : Formula V) :
    QuantumDerives sys Γ α =
      (α ∈ Γ ∨ Thesis sys α ∨ ∃ Δ ⊆ Γ, IsNontrivial sys (insert α Δ) ∧ Derives sys Δ α) := by rfl

@[simp] theorem quantumDerives_iff {V : Type u} {sys : ModalSystem}
    {Γ : Set (Formula V)} {α : Formula V} :
    QuantumDerives sys Γ α ↔
      α ∈ Γ ∨ Thesis sys α ∨ ∃ Δ ⊆ Γ, IsNontrivial sys (insert α Δ) ∧ Derives sys Δ α := by rfl

/-- A set of formulas $\Gamma$ is $\Vvdash$-*non-trivial* in `sys` if there exists at least one
formula not quantum-deducible from $\Gamma$. -/
def IsQuantumNontrivial {V : Type u} (sys : ModalSystem) (Γ : Set (Formula V)) : Prop :=
  ∃ β : Formula V, ¬ QuantumDerives sys Γ β

lemma isQuantumNontrivial_def {V : Type u} (sys : ModalSystem) (Γ : Set (Formula V)) :
    IsQuantumNontrivial sys Γ = ∃ β : Formula V, ¬ QuantumDerives sys Γ β := by rfl

@[simp] theorem isQuantumNontrivial_iff {V : Type u} {sys : ModalSystem}
    {Γ : Set (Formula V)} :
    IsQuantumNontrivial sys Γ ↔ ∃ β : Formula V, ¬ QuantumDerives sys Γ β := by rfl

/-- If every formula in $\Gamma$ holds at world `w` of an acceptable, state-anchored `sys`-model
`(R, μ)`, then every formula quantum-deduced from $\Gamma$ also holds at `w`. -/
theorem QuantumDerives.sound_at_world {V : Type u} {W : Type w} {sys : ModalSystem}
    {R : SetRel W W} {μ : BasicValuation V W}
    (hR : sys.SuitableRel R) (hμ : μ.IsAcceptable) (hanc : μ.IsStateAnchored R)
    {Γ : Set (Formula V)} {α : Formula V} (h : QuantumDerives sys Γ α)
    (w : W) (hw : ∀ γ ∈ Γ, γ.Satisfies R μ w) : α.Satisfies R μ w := by
  rcases h with hmem | hth | ⟨Δ, hΔΓ, _, hder⟩
  · exact hw α hmem
  · exact Formula.validInModel_iff.mp (hth.sound hR hμ hanc) w
  · exact hder.sound hR hμ hanc w (fun γ hγ ↦ hw γ (hΔΓ hγ))

/-! ### Paraconsistency of $\neg_3$ and non-adjunctivity for $\neg_1$ and $\neg_2$ -/

/-- Béziau's modal paraconsistent negation $\neg_3 \varphi := \neg\square\varphi$ is non-explosive
in `S5` (and hence in `S4` and `T`): for any two distinct state variables $p \neq q$, neither
$|\psi_q\rangle$ nor $\neg_1 |\psi_q\rangle$ is derivable from
$\{|\psi_p\rangle, \neg_3 |\psi_p\rangle\}$. -/
theorem paraconsistentNeg_non_explosive {V : Type u} (sys : ModalSystem)
    {p q : V} (hpq : p ≠ q) :
    ¬ Derives sys {Formula.state p, (Formula.state p).paraconsistentNeg} (Formula.state q) ∧
      ¬ Derives sys {Formula.state p, (Formula.state p).paraconsistentNeg}
        (Formula.state q).neg := by
  classical
  refine ⟨?_, ?_⟩
  · intro hder
    let P₀ : V → Bool := fun x ↦ decide (x = p)
    let P₁ : V → Bool := fun _ ↦ false
    have hsat := hder.sound (suitableRel_univRel4 sys)
      (s5AtomVal_isAcceptable P₀ P₁) (s5AtomVal_isStateAnchored P₀ P₁) 0 ?_
    · simp [Formula.state_def, s5AtomVal, P₀, hpq.symm] at hsat
    · intro γ hγ
      rcases hγ with rfl | rfl
      · simp [Formula.state_def, s5AtomVal, P₀]
      · rw [Formula.satisfies_paraconsistentNeg]
        exact ⟨2, trivial, by simp [Formula.state_def, s5AtomVal]⟩
  · intro hder
    let P₀ : V → Bool := fun x ↦ decide (x = p ∨ x = q)
    let P₁ : V → Bool := fun _ ↦ false
    have hsat := hder.sound (suitableRel_univRel4 sys)
      (s5AtomVal_isAcceptable P₀ P₁) (s5AtomVal_isStateAnchored P₀ P₁) 0 ?_
    · simp [Formula.state_def, s5AtomVal, P₀] at hsat
    · intro γ hγ
      rcases hγ with rfl | rfl
      · simp [Formula.state_def, s5AtomVal, P₀]
      · rw [Formula.satisfies_paraconsistentNeg]
        exact ⟨2, trivial, by simp [Formula.state_def, s5AtomVal]⟩

/-- From $\Gamma = \{|\psi\rangle, \neg_3 |\psi\rangle\}$, the paraconsistent conjunction
$|\psi\rangle \wedge \neg_3 |\psi\rangle$ is quantum-deducible while $\Gamma$ remains both
$\vdash$-non-trivial and $\Vvdash$-non-trivial. -/
theorem quantumDerives_conj_paraconsistentNeg {V : Type u} (sys : ModalSystem) (ψ : V) :
    let Γ : Set (Formula V) := {Formula.state ψ, (Formula.state ψ).paraconsistentNeg}
    QuantumDerives sys Γ ((Formula.state ψ).conj (Formula.state ψ).paraconsistentNeg) ∧
      IsNontrivial sys Γ ∧ IsQuantumNontrivial sys Γ := by
  intro Γ
  let s := Formula.state ψ
  let P₀ : V → Bool := fun _ ↦ true
  let P₁ : V → Bool := fun _ ↦ false
  have hwΓ : ∀ γ ∈ Γ, γ.Satisfies univRel4 (s5AtomVal P₀ P₁) 0 := by
    intro γ hγ
    rcases hγ with rfl | rfl
    · simp [Formula.state_def, s5AtomVal, P₀]
    · rw [Formula.satisfies_paraconsistentNeg]
      exact ⟨2, trivial, by simp [Formula.state_def, s5AtomVal]⟩
  have hnontriv_ins : IsNontrivial sys (insert (s.conj s.paraconsistentNeg) Γ) := by
    refine ⟨s.neg, fun hder ↦ ?_⟩
    have hsat := hder.sound (suitableRel_univRel4 sys)
      (s5AtomVal_isAcceptable P₀ P₁) (s5AtomVal_isStateAnchored P₀ P₁) 0 ?_
    · simp [s, Formula.state_def, s5AtomVal, P₀] at hsat
    · intro γ hγ
      rcases Set.mem_insert_iff.mp hγ with rfl | hmem
      · rw [Formula.satisfies_conj]
        exact ⟨hwΓ s (Or.inl rfl), hwΓ s.paraconsistentNeg (Or.inr rfl)⟩
      · exact hwΓ γ hmem
  have hder_conj : Derives sys Γ (s.conj s.paraconsistentNeg) := by
    have h₁ : Derives sys Γ s := Derives.hyp (Or.inl rfl)
    have h₂ : Derives sys Γ s.paraconsistentNeg := Derives.hyp (Or.inr rfl)
    exact ((Derives.thesis (Thesis.conjIntro s s.paraconsistentNeg)).mp h₁).mp h₂
  refine ⟨Or.inr (Or.inr ⟨Γ, Set.Subset.rfl, hnontriv_ins, hder_conj⟩), ?_, ?_⟩
  · refine ⟨s.neg, fun hder ↦ ?_⟩
    have hsat := hder.sound (suitableRel_univRel4 sys)
      (s5AtomVal_isAcceptable P₀ P₁) (s5AtomVal_isStateAnchored P₀ P₁) 0 hwΓ
    simp [s, Formula.state_def, s5AtomVal, P₀] at hsat
  · refine ⟨s.neg, fun hqd ↦ ?_⟩
    have hsat := hqd.sound_at_world (suitableRel_univRel4 sys)
      (s5AtomVal_isAcceptable P₀ P₁) (s5AtomVal_isStateAnchored P₀ P₁) 0 hwΓ
    simp [s, Formula.state_def, s5AtomVal, P₀] at hsat

/-- A classical contradiction $\varphi \wedge \neg_1 \varphi$ is never derived via Clause 2 or
Clause 3 of `QuantumDerives`; hence $\Gamma \Vvdash (\varphi \wedge \neg_1 \varphi)$ holds if and
only if $(\varphi \wedge \neg_1 \varphi)$ already lies explicitly in $\Gamma$. -/
theorem quantumDerives_conj_neg_iff_mem {V : Type u} (sys : ModalSystem)
    (Γ : Set (Formula V)) (φ : Formula V) :
    QuantumDerives sys Γ (φ.conj φ.neg) ↔ φ.conj φ.neg ∈ Γ := by
  refine ⟨fun h ↦ ?_, fun h ↦ Or.inl h⟩
  rcases h with hmem | hth | ⟨Δ, _, hnontriv, _⟩
  · exact hmem
  · exfalso
    let Pf : V → Bool := fun _ ↦ false
    have hsat := Formula.validInModel_iff.mp
      (hth.sound (suitableRel_univRel4 sys)
        (s5AtomVal_isAcceptable Pf Pf) (s5AtomVal_isStateAnchored Pf Pf)) 0
    simp at hsat
  · exfalso
    have hcons : IsConsistent sys (insert (φ.conj φ.neg) Δ) := hnontriv.isConsistent
    have hhyp : Derives sys (insert (φ.conj φ.neg) Δ) (φ.conj φ.neg) :=
      Derives.hyp (Set.mem_insert _ _)
    have h₁ : Derives sys (insert (φ.conj φ.neg) Δ) φ :=
      (Derives.thesis (Thesis.conjElimLeft φ φ.neg)).mp hhyp
    have h₂ : Derives sys (insert (φ.conj φ.neg) Δ) φ.neg :=
      (Derives.thesis (Thesis.conjElimRight φ φ.neg)).mp hhyp
    exact hcons ⟨φ, h₁, h₂⟩

/-- A contrary conjunction $\varphi \wedge \neg_2 \varphi$ is never derived via Clause 2 or
Clause 3 of `QuantumDerives`; hence $\Gamma \Vvdash (\varphi \wedge \neg_2 \varphi)$ holds if and
only if $(\varphi \wedge \neg_2 \varphi)$ already lies explicitly in $\Gamma$. -/
theorem quantumDerives_conj_contraryNeg_iff_mem {V : Type u} (sys : ModalSystem)
    (Γ : Set (Formula V)) (φ : Formula V) :
    QuantumDerives sys Γ (φ.conj φ.contraryNeg) ↔ φ.conj φ.contraryNeg ∈ Γ := by
  refine ⟨fun h ↦ ?_, fun h ↦ Or.inl h⟩
  rcases h with hmem | hth | ⟨Δ, _, hnontriv, _⟩
  · exact hmem
  · exfalso
    let Pf : V → Bool := fun _ ↦ false
    have hsat := Formula.validInModel_iff.mp
      (hth.sound (suitableRel_univRel4 sys)
        (s5AtomVal_isAcceptable Pf Pf) (s5AtomVal_isStateAnchored Pf Pf)) 0
    rw [Formula.satisfies_conj, Formula.satisfies_contraryNeg] at hsat
    exact hsat.2 0 trivial hsat.1
  · exfalso
    have hcons : IsConsistent sys (insert (φ.conj φ.contraryNeg) Δ) := hnontriv.isConsistent
    have hhyp : Derives sys (insert (φ.conj φ.contraryNeg) Δ) (φ.conj φ.contraryNeg) :=
      Derives.hyp (Set.mem_insert _ _)
    have hneg : Derives sys (insert (φ.conj φ.contraryNeg) Δ) (φ.conj φ.contraryNeg).neg :=
      Derives.thesis (Thesis.not_conj_contraryNeg φ)
    exact hcons ⟨φ.conj φ.contraryNeg, hhyp, hneg⟩

/-- Non-adjunctivity of `QuantumDerives` for standard negation $\neg_1$: from the split-world pair
$\Gamma = \{|\psi\rangle, \neg_1 |\psi\rangle\}$, both $|\psi\rangle$ and $\neg_1 |\psi\rangle$ are
quantum-deducible, yet their conjunction $|\psi\rangle \wedge \neg_1 |\psi\rangle$ is not, so
$\Gamma$ remains $\Vvdash$-non-trivial. -/
theorem not_quantumDerives_conj_neg1_of_pair {V : Type u} (sys : ModalSystem) (ψ : V) :
    let Γ : Set (Formula V) := {Formula.state ψ, (Formula.state ψ).neg}
    QuantumDerives sys Γ (Formula.state ψ) ∧
      QuantumDerives sys Γ (Formula.state ψ).neg ∧
      ¬ QuantumDerives sys Γ ((Formula.state ψ).conj (Formula.state ψ).neg) ∧
      IsQuantumNontrivial sys Γ := by
  intro Γ
  have hnot : ¬ QuantumDerives sys Γ ((Formula.state ψ).conj (Formula.state ψ).neg) := by
    rw [quantumDerives_conj_neg_iff_mem]
    rintro (h | h) <;> simp [Formula.state_def] at h
  exact ⟨Or.inl (Or.inl rfl), Or.inl (Or.inr rfl), hnot,
    ⟨(Formula.state ψ).conj (Formula.state ψ).neg, hnot⟩⟩

/-- Non-adjunctivity of `QuantumDerives` for modal contrary negation $\neg_2$: from the split-world
pair $\Gamma = \{|\psi\rangle, \neg_2 |\psi\rangle\}$, both $|\psi\rangle$ and
$\neg_2 |\psi\rangle$ are quantum-deducible, yet their conjunction
$|\psi\rangle \wedge \neg_2 |\psi\rangle$ is not, so $\Gamma$ remains $\Vvdash$-non-trivial. -/
theorem not_quantumDerives_conj_contraryNeg_of_pair {V : Type u} (sys : ModalSystem) (ψ : V) :
    let Γ : Set (Formula V) := {Formula.state ψ, (Formula.state ψ).contraryNeg}
    QuantumDerives sys Γ (Formula.state ψ) ∧
      QuantumDerives sys Γ (Formula.state ψ).contraryNeg ∧
      ¬ QuantumDerives sys Γ ((Formula.state ψ).conj (Formula.state ψ).contraryNeg) ∧
      IsQuantumNontrivial sys Γ := by
  intro Γ
  have hnot : ¬ QuantumDerives sys Γ ((Formula.state ψ).conj (Formula.state ψ).contraryNeg) := by
    rw [quantumDerives_conj_contraryNeg_iff_mem]
    rintro (h | h) <;> simp [Formula.state_def, Formula.contraryNeg_def, Formula.box_def] at h
  exact ⟨Or.inl (Or.inl rfl), Or.inl (Or.inr rfl), hnot,
    ⟨(Formula.state ψ).conj (Formula.state ψ).contraryNeg, hnot⟩⟩

/-! ### Superpositions and paraconsistent negation ($\neg_3$) -/

/-- Step 1 of the paraconsistent non-contradiction derivation (`T` modal system):
$\vdash \neg(|\psi\rangle \wedge |\psi\rangle^\perp) \to
\Diamond\neg(|\psi\rangle \wedge |\psi\rangle^\perp)$. -/
theorem thm_paraconsistentNeg_step1 {V : Type u} {sys : ModalSystem}
    (P : OrthogonalPairing V) (ψ : V) :
    Thesis sys ((((Formula.state ψ).conj (Formula.state (P.perp ψ))).neg).sasakiImp
      (((Formula.state ψ).conj (Formula.state (P.perp ψ))).neg.dia)) :=
  Thesis.imp_dia _

/-- Step 2 of the paraconsistent non-contradiction derivation:
$\vdash \Diamond\neg(|\psi\rangle \wedge |\psi\rangle^\perp) \to
\neg_3(|\psi\rangle \wedge |\psi\rangle^\perp)$. -/
theorem thm_paraconsistentNeg_step2 {V : Type u} {sys : ModalSystem}
    (P : OrthogonalPairing V) (ψ : V) :
    Thesis sys ((((Formula.state ψ).conj (Formula.state (P.perp ψ))).neg.dia).sasakiImp
      (((Formula.state ψ).conj (Formula.state (P.perp ψ))).paraconsistentNeg)) :=
  Thesis.dia_neg_imp_paraconsistentNeg _

/-- A superposition of orthogonal pure states entails the paraconsistent negation $\neg_3$ of their
conjunction:
$\vdash (|\psi\rangle \star |\psi\rangle^\perp) \to
\neg_3(|\psi\rangle \wedge |\psi\rangle^\perp)$. -/
theorem thm_sup_imp_paraconsistentNeg_conj {V : Type u} {sys : ModalSystem}
    (P : OrthogonalPairing V) (ψ : V) :
    Thesis sys ((P.orthSup ψ).sasakiImp
      (((Formula.state ψ).conj (Formula.state (P.perp ψ))).paraconsistentNeg)) :=
  Thesis.imp_trans (cor_sup_orth_imp_neg_conj P ψ)
    (Thesis.imp_trans (thm_paraconsistentNeg_step1 P ψ) (thm_paraconsistentNeg_step2 P ψ))

/-- From a superposition $|\psi\rangle \star |\psi\rangle^\perp$, no conjunction of $|\psi\rangle$
with its orthogonal partner $|\psi\rangle^\perp$, its standard negation $\neg_1 |\psi\rangle$, its
modal contrary negation $\neg_2 |\psi\rangle$, or its paraconsistent negation $\neg_3 |\psi\rangle$
is derivable via `Derives sys` across `T`, `S4`, and `S5`. -/
theorem sup_not_derives_contradictions {V : Type u} (sys : ModalSystem)
    (P : OrthogonalPairing V) (ψ : V) :
    ¬ Derives sys {P.orthSup ψ} ((Formula.state ψ).conj (Formula.state (P.perp ψ))) ∧
      ¬ Derives sys {P.orthSup ψ} ((Formula.state ψ).conj (Formula.state ψ).neg) ∧
      ¬ Derives sys {P.orthSup ψ} ((Formula.state ψ).conj (Formula.state ψ).contraryNeg) ∧
      ¬ Derives sys {P.orthSup ψ} ((Formula.state ψ).conj (Formula.state ψ).paraconsistentNeg) := by
  classical
  have hnot_conj : ∀ χ : Formula V,
      ¬ Derives sys {P.orthSup ψ} ((Formula.state ψ).conj χ) := by
    intro χ hder
    have hsat := hder.sound (suitableRel_univRel4 sys)
      (s5SupVal_isAcceptable (P.self_ne_perp ψ))
      (s5SupVal_isStateAnchored (P.self_ne_perp ψ)) 0 ?_
    · rw [Formula.satisfies_conj] at hsat
      have hleft := hsat.1
      simp [Formula.state_def, s5SupVal, BasicFormula.atomSup_def] at hleft
    · intro γ hγ
      rw [Set.mem_singleton_iff] at hγ
      subst hγ
      simp [OrthogonalPairing.orthSup_def, Formula.stateSup_def, s5SupVal]
  exact ⟨hnot_conj _, hnot_conj _, hnot_conj _, hnot_conj _⟩

/-- From a superposition $|\psi\rangle \star |\psi\rangle^\perp$, no conjunction of $|\psi\rangle$
with $|\psi\rangle^\perp$, $\neg_1 |\psi\rangle$, $\neg_2 |\psi\rangle$, or $\neg_3 |\psi\rangle$
is quantum-deducible via `QuantumDerives sys` ($\Vvdash$) across `T`, `S4`, and `S5`. -/
theorem sup_not_quantumDerives_contradictions {V : Type u} (sys : ModalSystem)
    (P : OrthogonalPairing V) (ψ : V) :
    ¬ QuantumDerives sys {P.orthSup ψ} ((Formula.state ψ).conj (Formula.state (P.perp ψ))) ∧
      ¬ QuantumDerives sys {P.orthSup ψ} ((Formula.state ψ).conj (Formula.state ψ).neg) ∧
      ¬ QuantumDerives sys {P.orthSup ψ}
        ((Formula.state ψ).conj (Formula.state ψ).contraryNeg) ∧
      ¬ QuantumDerives sys {P.orthSup ψ}
        ((Formula.state ψ).conj (Formula.state ψ).paraconsistentNeg) := by
  classical
  have hnot_conj : ∀ χ : Formula V,
      ¬ QuantumDerives sys {P.orthSup ψ} ((Formula.state ψ).conj χ) := by
    intro χ hqd
    have hsat := hqd.sound_at_world (suitableRel_univRel4 sys)
      (s5SupVal_isAcceptable (P.self_ne_perp ψ))
      (s5SupVal_isStateAnchored (P.self_ne_perp ψ)) 0 ?_
    · rw [Formula.satisfies_conj] at hsat
      have hleft := hsat.1
      simp [Formula.state_def, s5SupVal, BasicFormula.atomSup_def] at hleft
    · intro γ hγ
      rw [Set.mem_singleton_iff] at hγ
      subst hγ
      simp [OrthogonalPairing.orthSup_def, Formula.stateSup_def, s5SupVal]
  exact ⟨hnot_conj _, hnot_conj _, hnot_conj _, hnot_conj _⟩

/-! ### Square of Opposition interplay in the Schrödinger's cat branching model (Figures 1 & 2) -/

/-- In the branching Schrödinger's cat model `(catRel, catValuation)`, the four corners
$|\mathrm{alive}\rangle$, $|\mathrm{dead}\rangle = |\mathrm{alive}\rangle^\perp$,
$\neg_1 |\mathrm{dead}\rangle$, and $\neg_1 |\mathrm{alive}\rangle$ form a genuine Square of
Opposition:
1. Top corners (`alive`, `dead`) are contraries (never jointly true, and jointly false at `w0`);
2. Bottom corners (`¬dead`, `¬alive`) are subcontraries (never jointly false, and jointly true at
   `w0`);
3. Vertical sides satisfy subalternation (`alive → ¬dead` and `dead → ¬alive` at every world). -/
theorem catModel_square_of_opposition :
    let alive := Formula.state CatState.alive
    let dead := Formula.state CatState.dead
    (∀ w : CatWorld, ¬ (alive.conj dead).Satisfies catRel catValuation w) ∧
      (¬ alive.Satisfies catRel catValuation .w0 ∧ ¬ dead.Satisfies catRel catValuation .w0) ∧
      (∀ w : CatWorld, (dead.neg.disj alive.neg).Satisfies catRel catValuation w) ∧
      (dead.neg.Satisfies catRel catValuation .w0 ∧
        alive.neg.Satisfies catRel catValuation .w0) ∧
      (∀ w : CatWorld, (alive.sasakiImp dead.neg).Satisfies catRel catValuation w ∧
        (dead.sasakiImp alive.neg).Satisfies catRel catValuation w) := by
  refine ⟨?_, ⟨by simp, by simp⟩, ?_, ⟨by simp, by simp⟩, ?_⟩
  · intro w; cases w <;> simp
  · intro w; cases w <;> simp
  · intro w; cases w <;> simp

/-- Across every world of `(catRel, catValuation)`, the orthogonal state $|\mathrm{dead}\rangle$
coincides with the modal contrary negation $\neg_2 |\mathrm{alive}\rangle =
\square\neg |\mathrm{alive}\rangle$. -/
theorem catModel_dead_iff_contraryNeg_alive (w : CatWorld) :
    (Formula.state CatState.dead).Satisfies catRel catValuation w ↔
      (Formula.state CatState.alive).contraryNeg.Satisfies catRel catValuation w := by
  cases w
  · simp only [Formula.satisfies_state, catValuation_atom_w0, Bool.false_eq_true,
      Formula.satisfies_contraryNeg, false_iff, not_forall]
    exact ⟨.w1, mem_catRel_iff.mpr (Or.inr rfl), by simp⟩
  · have hne : BasicFormula.atom CatState.dead ≠ BasicFormula.atom CatState.alive := by simp
    simp only [Formula.satisfies_state, catValuation_w1, hne, decide_false, Bool.false_eq_true,
      Formula.satisfies_contraryNeg, false_iff, not_forall]
    exact ⟨.w1, mem_catRel_iff.mpr (Or.inl rfl), by simp⟩
  · simp only [Formula.satisfies_state, catValuation_w2, decide_true,
      Formula.satisfies_contraryNeg, true_iff]
    intro w' hw'
    rw [mem_catRel_iff] at hw'
    rcases hw' with h2 | h0
    · subst h2
      have hne : BasicFormula.atom CatState.alive ≠ BasicFormula.atom CatState.dead := by simp
      simp [hne]
    · cases h0

/-- Across every world of `(catRel, catValuation)`, $|\mathrm{alive}\rangle$ coincides with the
modal contrary negation $\neg_2 |\mathrm{dead}\rangle = \square\neg |\mathrm{dead}\rangle$. -/
theorem catModel_alive_iff_contraryNeg_dead (w : CatWorld) :
    (Formula.state CatState.alive).Satisfies catRel catValuation w ↔
      (Formula.state CatState.dead).contraryNeg.Satisfies catRel catValuation w := by
  cases w
  · simp only [Formula.satisfies_state, catValuation_atom_w0, Bool.false_eq_true,
      Formula.satisfies_contraryNeg, false_iff, not_forall]
    exact ⟨.w2, mem_catRel_iff.mpr (Or.inr rfl), by simp⟩
  · simp only [Formula.satisfies_state, catValuation_w1, decide_true,
      Formula.satisfies_contraryNeg, true_iff]
    intro w' hw'
    rw [mem_catRel_iff] at hw'
    rcases hw' with h1 | h0
    · subst h1
      have hne : BasicFormula.atom CatState.dead ≠ BasicFormula.atom CatState.alive := by simp
      simp [hne]
    · cases h0
  · have hne : BasicFormula.atom CatState.alive ≠ BasicFormula.atom CatState.dead := by simp
    simp only [Formula.satisfies_state, catValuation_w2, hne, decide_false, Bool.false_eq_true,
      Formula.satisfies_contraryNeg, false_iff, not_forall]
    exact ⟨.w2, mem_catRel_iff.mpr (Or.inl rfl), by simp⟩

/-- Across every world of `(catRel, catValuation)`, standard negation
$\neg_1 |\mathrm{alive}\rangle$ ("cat not alive") coincides with applying the modal paraconsistent
negation $\neg_3$ to $\neg_1 |\mathrm{dead}\rangle$ ("cat not dead"):
$\neg_1 |\psi\rangle \leftrightarrow \neg_3 \neg_1 |\psi\rangle^\perp$. -/
theorem catModel_neg1_alive_iff_neg3_neg1_dead (w : CatWorld) :
    (Formula.state CatState.alive).neg.Satisfies catRel catValuation w ↔
      (Formula.state CatState.dead).neg.paraconsistentNeg.Satisfies catRel catValuation w := by
  cases w
  · simp only [Formula.satisfies_neg, Formula.satisfies_state, catValuation_atom_w0,
      Bool.false_eq_true, not_false_eq_true, Formula.satisfies_paraconsistentNeg, true_iff]
    exact ⟨.w2, mem_catRel_iff.mpr (Or.inr rfl), by simp⟩
  · simp only [Formula.satisfies_neg, Formula.satisfies_state, catValuation_w1, decide_true,
      not_true_eq_false, Formula.satisfies_paraconsistentNeg, false_iff, not_exists, not_and]
    intro w' hw'
    rw [mem_catRel_iff] at hw'
    rcases hw' with h1 | h0
    · subst h1; simp
    · cases h0
  · simp only [Formula.satisfies_neg, Formula.satisfies_state, catValuation_w2,
      Formula.satisfies_paraconsistentNeg]
    have hne : BasicFormula.atom CatState.alive ≠ BasicFormula.atom CatState.dead := by simp
    simp only [hne, decide_false, Bool.false_eq_true, not_false_eq_true, true_iff]
    exact ⟨.w2, mem_catRel_iff.mpr (Or.inl rfl), by simp⟩

end Papers.arxiv_1510_08023
