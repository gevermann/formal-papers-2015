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

public import Papers.arxiv_1510_08023.Semantics

/-!
# Branching Schrödinger's Cat Model and Semantic Analysis of Postulate 4

Formalizes the three-world reflexive, transitive, non-Euclidean branching Kripke model for
Schrödinger's cat from `arXiv:1510.08023v1` (§3 line 260 and §4 Figure 1, lines 267–285), together
with the semantic counterexample and sharp repairs for Postulate 4 (§2.2 line 163, §2.3 line 177),
all under standard Lean axioms.

## Main declarations

- `Papers.arxiv_1510_08023.CatWorld`, `Papers.arxiv_1510_08023.catRel`,
  `Papers.arxiv_1510_08023.not_isEuclidean_catRel`: three-world reflexive, transitive (S4),
  non-Euclidean accessibility relation.
- `Papers.arxiv_1510_08023.exists_s4_nonEuclidean_counterexample_postulate4`: counterexample on
  `catRel` refuting unconditional acceptable-valuation validity of
  $M(|\psi_1\rangle \star |\psi_2\rangle) \to \neg\Diamond(|\psi_1\rangle \wedge |\psi_2\rangle)$.
- `Papers.arxiv_1510_08023.validOnAcceptable_sup_conj_meas_imp_neg_dia_conj`,
  `Papers.arxiv_1510_08023.validInModel_postulate4_of_irrefl`,
  `Papers.arxiv_1510_08023.validInModel_postulate4_of_isStateAnchored`: three sharp semantic
  repairs restoring validity of Postulate 4.
- `Papers.arxiv_1510_08023.catValuation`,
  `Papers.arxiv_1510_08023.catValuation_isAcceptable`,
  `Papers.arxiv_1510_08023.catValuation_isStateAnchored`,
  `Papers.arxiv_1510_08023.catModel_satisfies_w0`,
  `Papers.arxiv_1510_08023.catModel_satisfies_w1`,
  `Papers.arxiv_1510_08023.catModel_satisfies_w2`.

## Source correspondence

- `main.tex` (line 78 footnote 2, line 260, and lines 267–285, Figure 1 branching Schrödinger's
  cat model): `CatWorld`, `catRel`, `instIsReflCatRel`, `instIsTransCatRel`,
  `not_isEuclidean_catRel`, `catValuation`, `catValuation_isAcceptable`,
  `catValuation_isStateAnchored`, `catModel_satisfies_w0`, `catModel_satisfies_w1`,
  `catModel_satisfies_w2`.

## Formalization notes

- `main.tex` (line 163 and line 177, Postulate 4 semantic argument):
  Line 163 claims that $M(|\psi_1\rangle \star |\psi_2\rangle) \to \neg\Diamond(|\psi_1\rangle
  \wedge |\psi_2\rangle)$ is valid under Definition 2.3 and Acceptability, arguing that if $w'$ is
  accessible from $w$ then $\mu(M(|\psi_1\rangle \star |\psi_2\rangle), w) = 1$ forces
  $\mu(|\psi_1\rangle, w') \neq \mu(|\psi_2\rangle, w')$. However, Clause (iii) of Definition 2.3
  (line 151) quantifies $\mu(\alpha, w') \neq \mu(\beta, w')$ only over accessible worlds
  $w' \neq w$ and (unlike Clause (ii) for atomic measurement $M|\psi_1\rangle$) omits requiring
  $\mu(\alpha \star \beta, w) = 1$ at $w$. On any reflexive S4 frame (`R.IsRefl`, `R.IsTrans`),
  $w' = w$ is accessible from $w$, and an acceptable valuation with $\mu(\alpha \star \beta, w) = 0$
  may assign $\mu(|\psi_1\rangle, w) = \mu(|\psi_2\rangle, w) = 1$ while assigning opposite values
  at strict successors $w' \neq w$. This refutes unconditional validity on `catRel`
  (`exists_s4_nonEuclidean_counterexample_postulate4`). Validity is restored under any of three
  sharp conditions: conjoining $|\psi_1\rangle \star |\psi_2\rangle$ in the antecedent
  (`validOnAcceptable_sup_conj_meas_imp_neg_dia_conj`, matching Postulate 3 on line 165), assuming
  irreflexivity of $R$ (`validInModel_postulate4_of_irrefl`), or requiring state-anchored
  superposition measurement (`BasicValuation.IsStateAnchored`,
  `validInModel_postulate4_of_isStateAnchored`).
-/

public section

namespace Papers.arxiv_1510_08023

universe u w

/-! ### Branching Schrödinger's cat frame and Postulate 4 counterexample with sharp repairs -/

/-- Three possible worlds (`w0`, `w1`, `w2`) for the branching Schrödinger's cat Kripke frame:
initial world `w0` and post-measurement outcome branches `w1` and `w2`. -/
inductive CatWorld : Type
  /-- Pre-measurement world $\omega_0$. -/
  | w0 : CatWorld
  /-- Post-measurement branch $\omega_1$ in which the cat is alive. -/
  | w1 : CatWorld
  /-- Post-measurement branch $\omega_2$ in which the cat is dead. -/
  | w2 : CatWorld
  deriving DecidableEq

/-- `CatWorld` is inhabited by `CatWorld.w0`. -/
instance instNonemptyCatWorld : Nonempty CatWorld := ⟨CatWorld.w0⟩

/-- Reflexive transitive branching relation on `CatWorld` with root `w0` accessing `w0`, `w1`, `w2`
and leaf worlds `w1`, `w2` accessing only themselves. -/
def catRel : SetRel CatWorld CatWorld :=
  { p | p.1 = p.2 ∨ p.1 = CatWorld.w0 }

/-- Definitional expansion of `catRel`. -/
lemma catRel_def : catRel = { p : CatWorld × CatWorld | p.1 = p.2 ∨ p.1 = CatWorld.w0 } := by rfl

/-- Membership characterization for `catRel`. -/
@[simp] theorem mem_catRel_iff {u v : CatWorld} :
    (u, v) ∈ catRel ↔ u = v ∨ u = CatWorld.w0 := by rfl

/-- `catRel` is reflexive. -/
instance instIsReflCatRel : catRel.IsRefl :=
  ⟨fun _ ↦ Or.inl rfl⟩

/-- `catRel` is transitive. -/
instance instIsTransCatRel : catRel.IsTrans where
  trans w v u hwv hvu := by
    rw [mem_catRel_iff] at hwv hvu ⊢
    rcases hwv with rfl | rfl
    · exact hvu
    · exact Or.inr rfl

/-- `catRel` is not Euclidean: `w0` accesses both `w1` and `w2`, whereas `w1` does not access `w2`.
-/
theorem not_isEuclidean_catRel : ¬ catRel.IsEuclidean := by
  intro hE
  have h12 : (CatWorld.w1, CatWorld.w2) ∈ catRel :=
    hE (Or.inr rfl : (CatWorld.w0, CatWorld.w1) ∈ catRel)
      (Or.inr rfl : (CatWorld.w0, CatWorld.w2) ∈ catRel)
  rw [mem_catRel_iff] at h12
  rcases h12 with h | h <;> cases h

/-- Counterexample showing that on the reflexive, transitive, non-Euclidean frame `catRel`, there
exists an acceptable valuation $\mu$ refuting $M(|\mathrm{alive}\rangle \star |\mathrm{dead}\rangle)
\to \neg\Diamond(|\mathrm{alive}\rangle \wedge |\mathrm{dead}\rangle)$ at `CatWorld.w0`. -/
theorem exists_s4_nonEuclidean_counterexample_postulate4
    (h : CatState.alive ≠ CatState.dead := by decide) :
    ∃ (R : SetRel CatWorld CatWorld) (μ : BasicValuation CatState CatWorld),
      R.IsRefl ∧ R.IsTrans ∧ ¬ R.IsEuclidean ∧ μ.IsAcceptable ∧
        ¬ ((Formula.meas (BasicFormula.atomSup h)).sasakiImp
          (((Formula.state CatState.alive).conj
            (Formula.state CatState.dead)).dia.neg)).ValidInModel R μ := by
  let μ : BasicValuation CatState CatWorld := fun b w ↦
    match b.raw with
    | .sup _ _ => false
    | .atom s =>
      match w, s with
      | .w0, _ => true
      | .w1, .alive => true
      | .w1, .dead => false
      | .w2, .alive => false
      | .w2, .dead => true
  refine ⟨catRel, μ, inferInstance, inferInstance, not_isEuclidean_catRel, ?_, ?_⟩
  · rw [BasicValuation.isAcceptable_iff]
    intro α β hdisj w hsup
    simp [μ] at hsup
  · intro hvalid
    have hw0 := Formula.validInModel_iff.mp hvalid .w0
    rw [Formula.satisfies_sasakiImp] at hw0
    have hmeas : (Formula.meas (BasicFormula.atomSup h)).Satisfies catRel μ .w0 := by
      rw [Formula.satisfies_meas, BasicFormula.satisfiesMeas_atomSup]
      refine ⟨⟨.w1, by decide, Or.inr rfl, by simp [μ]⟩, ?_⟩
      rintro w' hw' _
      cases w'
      · exact False.elim (hw' rfl)
      · simp [μ]
      · simp [μ]
    have hnotdia := hw0 hmeas
    rw [Formula.satisfies_neg, Formula.satisfies_dia] at hnotdia
    exact hnotdia ⟨.w0, Or.inl rfl, by simp [μ]⟩

section Postulate4Repairs

variable {V : Type u} {W : Type w}

/-- Conjoining the superposition state $|\psi_1\rangle \star |\psi_2\rangle$ with
$M(|\psi_1\rangle \star |\psi_2\rangle)$ yields acceptable-valuation validity of
$\neg\Diamond(|\psi_1\rangle \wedge |\psi_2\rangle)$ on every frame $R$. -/
theorem validOnAcceptable_sup_conj_meas_imp_neg_dia_conj (R : SetRel W W)
    {ψ₁ ψ₂ : V} (h : ψ₁ ≠ ψ₂) :
    (((Formula.stateSup h).conj (Formula.meas (BasicFormula.atomSup h))).sasakiImp
      (((Formula.state ψ₁).conj (Formula.state ψ₂)).dia.neg)).ValidOnAcceptable R := by
  classical
  rw [Formula.validOnAcceptable_iff]
  intro μ hμ w
  simp only [Formula.satisfies_sasakiImp, Formula.satisfies_conj, Formula.satisfies_stateSup,
    Formula.satisfies_meas, BasicFormula.satisfiesMeas_atomSup, Formula.satisfies_neg,
    Formula.satisfies_dia, Formula.satisfies_state]
  rintro ⟨hsup, _, hdiff⟩ ⟨w', hww', h₁, h₂⟩
  by_cases hw' : w' = w
  · subst hw'
    have ⟨hf₁, _⟩ := hμ.atomSup_eq_false hsup
    exact Bool.false_ne_true (hf₁.symm.trans h₁)
  · exact hdiff w' hw' hww' (h₁.trans h₂.symm)

/-- On any irreflexive frame $R$, $M(|\psi_1\rangle \star |\psi_2\rangle) \to
\neg\Diamond(|\psi_1\rangle \wedge |\psi_2\rangle)$ is valid in every model $(R, \mu)$. -/
theorem validInModel_postulate4_of_irrefl {R : SetRel W W} (hirrefl : ∀ w : W, (w, w) ∉ R)
    (μ : BasicValuation V W) {ψ₁ ψ₂ : V} (h : ψ₁ ≠ ψ₂) :
    ((Formula.meas (BasicFormula.atomSup h)).sasakiImp
      (((Formula.state ψ₁).conj (Formula.state ψ₂)).dia.neg)).ValidInModel R μ := by
  rw [Formula.validInModel_iff]
  intro w
  simp only [Formula.satisfies_sasakiImp, Formula.satisfies_meas,
    BasicFormula.satisfiesMeas_atomSup, Formula.satisfies_neg, Formula.satisfies_dia,
    Formula.satisfies_conj, Formula.satisfies_state]
  rintro ⟨_, hdiff⟩ ⟨w', hww', h₁, h₂⟩
  have hw' : w' ≠ w := fun heq ↦ hirrefl w (heq ▸ hww')
  exact hdiff w' hw' hww' (h₁.trans h₂.symm)

/-- For any acceptable valuation $\mu$ that is state-anchored on $R$,
$M(|\psi_1\rangle \star |\psi_2\rangle) \to \neg\Diamond(|\psi_1\rangle \wedge |\psi_2\rangle)$ is
valid in $(R, \mu)$ on any frame $R$. -/
theorem validInModel_postulate4_of_isStateAnchored {R : SetRel W W} {μ : BasicValuation V W}
    (hμ : μ.IsAcceptable) (hanc : μ.IsStateAnchored R) {ψ₁ ψ₂ : V} (h : ψ₁ ≠ ψ₂) :
    ((Formula.meas (BasicFormula.atomSup h)).sasakiImp
      (((Formula.state ψ₁).conj (Formula.state ψ₂)).dia.neg)).ValidInModel R μ := by
  rw [Formula.validInModel_iff]
  intro w
  have hrep := Formula.validOnAcceptable_iff.mp
    (validOnAcceptable_sup_conj_meas_imp_neg_dia_conj R h) μ hμ w
  simp only [Formula.satisfies_sasakiImp, Formula.satisfies_conj, Formula.satisfies_stateSup,
    Formula.satisfies_meas] at hrep ⊢
  intro hmeas
  have hmeas' : (BasicFormula.sup (BasicFormula.atom ψ₁) (BasicFormula.atom ψ₂)
      (by simpa [BasicFormula.atoms_atom] using h)).SatisfiesMeas R μ w := by
    rwa [← BasicFormula.atomSup_def]
  have hsup : μ (BasicFormula.atomSup h) w = true := by
    rw [BasicFormula.atomSup_def]
    exact BasicValuation.isStateAnchored_iff.mp hanc _ _ _ w hmeas'
  exact hrep ⟨hsup, hmeas⟩

end Postulate4Repairs

/-! ### Concrete valuation for the branching Schrödinger's cat model -/

private lemma catState_not_sup_of_not_mem_atoms {b : BasicFormula CatState} {z : CatState}
    (hz : z ∉ b.atoms) : ∃ s : CatState, b = BasicFormula.atom s := by
  revert hz
  refine b.recOnWellFormed
    (motive := fun x ↦ z ∉ x.atoms → ∃ s : CatState, x = BasicFormula.atom s)
    (fun s _ ↦ ⟨s, rfl⟩) (fun γ₁ γ₂ hγ _ _ hz ↦ False.elim ?_)
  obtain ⟨x, hx⟩ := γ₁.raw.atoms_nonempty
  obtain ⟨y, hy⟩ := γ₂.raw.atoms_nonempty
  have hx' : x ∈ γ₁.atoms := γ₁.atoms_def.symm ▸ hx
  have hy' : y ∈ γ₂.atoms := γ₂.atoms_def.symm ▸ hy
  have hxy : x ≠ y := fun heq ↦ Set.disjoint_left.mp hγ hx' (heq ▸ hy')
  rw [BasicFormula.atoms_sup] at hz
  have hzx : z ≠ x := fun heq ↦ hz (Set.mem_union_left _ (heq ▸ hx'))
  have hzy : z ≠ y := fun heq ↦ hz (Set.mem_union_right _ (heq ▸ hy'))
  cases x <;> cases y <;> cases z <;> contradiction

private lemma catState_sup_eq_atoms {α β : BasicFormula CatState}
    (h : Disjoint α.atoms β.atoms) :
    (α = BasicFormula.atom .alive ∧ β = BasicFormula.atom .dead) ∨
      (α = BasicFormula.atom .dead ∧ β = BasicFormula.atom .alive) := by
  obtain ⟨y, hy⟩ := β.raw.atoms_nonempty
  have hy_not : y ∉ α.atoms := Set.disjoint_right.mp h (β.atoms_def.symm ▸ hy)
  obtain ⟨s₁, rfl⟩ := catState_not_sup_of_not_mem_atoms hy_not
  have hx_not : s₁ ∉ β.atoms := Set.disjoint_left.mp h (by simp)
  obtain ⟨s₂, rfl⟩ := catState_not_sup_of_not_mem_atoms hx_not
  have hs : s₁ ≠ s₂ := fun heq ↦ hx_not (by simp [heq])
  cases s₁ <;> cases s₂
  · exact False.elim (hs rfl)
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩
  · exact False.elim (hs rfl)

/-- Basic valuation for the three-world Schrödinger's cat model:
- At `w0`, superpositions obtain while atomic states `alive` and `dead` are both false.
- At `w1`, `alive` obtains and all other basic formulas are false.
- At `w2`, `dead` obtains and all other basic formulas are false. -/
def catValuation : BasicValuation CatState CatWorld := fun b w ↦
  match w with
  | .w0 => match b.raw with
    | .atom _ => false
    | .sup _ _ => true
  | .w1 => decide (b = BasicFormula.atom .alive)
  | .w2 => decide (b = BasicFormula.atom .dead)

/-- At `w0`, atomic states evaluate to `false` under `catValuation`. -/
@[simp] theorem catValuation_atom_w0 (s : CatState) :
    catValuation (BasicFormula.atom s) .w0 = false := by
  simp [catValuation]

/-- At `w0`, any well-formed superposition evaluates to `true` under `catValuation`. -/
@[simp] theorem catValuation_sup_w0 (α β : BasicFormula CatState)
    (h : Disjoint α.atoms β.atoms) :
    catValuation (BasicFormula.sup α β h) .w0 = true := by
  simp [catValuation]

/-- At `w0`, `BasicFormula.atomSup` evaluates to `true` under `catValuation`. -/
@[simp] theorem catValuation_atomSup_w0 {s₁ s₂ : CatState} (h : s₁ ≠ s₂) :
    catValuation (BasicFormula.atomSup h) .w0 = true := by
  rw [BasicFormula.atomSup_def, catValuation_sup_w0]

/-- At `w1`, `catValuation` is `true` iff `b = BasicFormula.atom CatState.alive`. -/
@[simp] theorem catValuation_w1 (b : BasicFormula CatState) :
    catValuation b .w1 = decide (b = BasicFormula.atom .alive) := by rfl

/-- At `w2`, `catValuation` is `true` iff `b = BasicFormula.atom CatState.dead`. -/
@[simp] theorem catValuation_w2 (b : BasicFormula CatState) :
    catValuation b .w2 = decide (b = BasicFormula.atom .dead) := by rfl

/-- `catValuation` satisfies the acceptability constraint. -/
theorem catValuation_isAcceptable : catValuation.IsAcceptable := by
  rw [BasicValuation.isAcceptable_iff]
  intro α β h w hsup γ hγ
  cases w
  · rcases catState_sup_eq_atoms h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    · simp only [Set.mem_union, BasicFormula.mem_subformulas_atom] at hγ
      rcases hγ with rfl | rfl <;> simp
  · simp at hsup
  · simp at hsup

/-- `catValuation` is state-anchored on `catRel`. -/
theorem catValuation_isStateAnchored : catValuation.IsStateAnchored catRel := by
  rw [BasicValuation.isStateAnchored_iff]
  intro α β h w hmeas
  cases w
  · simp
  · rw [BasicFormula.satisfiesMeas_sup] at hmeas
    obtain ⟨⟨w', hw', hrel, -⟩, -⟩ := hmeas
    rw [mem_catRel_iff] at hrel
    rcases hrel with h1 | h0
    · exact False.elim (hw' h1.symm)
    · cases h0
  · rw [BasicFormula.satisfiesMeas_sup] at hmeas
    obtain ⟨⟨w', hw', hrel, -⟩, -⟩ := hmeas
    rw [mem_catRel_iff] at hrel
    rcases hrel with h2 | h0
    · exact False.elim (hw' h2.symm)
    · cases h0

/-- At the pre-measurement world `CatWorld.w0` of `(catRel, catValuation)`, the superposition
$|\mathrm{alive}\rangle \star |\mathrm{dead}\rangle$ and its measurement $M(|\mathrm{alive}\rangle
\star |\mathrm{dead}\rangle)$ both hold, while $\neg |\mathrm{alive}\rangle$,
$\neg |\mathrm{dead}\rangle$, and $\neg \Diamond(|\mathrm{alive}\rangle \wedge
|\mathrm{dead}\rangle)$ also hold. -/
theorem catModel_satisfies_w0 (h : CatState.alive ≠ CatState.dead := by decide) :
    (Formula.stateSup h).Satisfies catRel catValuation .w0 ∧
      (Formula.meas (BasicFormula.atomSup h)).Satisfies catRel catValuation .w0 ∧
      (Formula.state CatState.alive).neg.Satisfies catRel catValuation .w0 ∧
      (Formula.state CatState.dead).neg.Satisfies catRel catValuation .w0 ∧
      (((Formula.state CatState.alive).conj
        (Formula.state CatState.dead)).dia.neg).Satisfies catRel catValuation .w0 := by
  have hmeas : (Formula.meas (BasicFormula.atomSup h)).Satisfies catRel catValuation .w0 := by
    rw [Formula.satisfies_meas, BasicFormula.satisfiesMeas_atomSup]
    refine ⟨⟨.w1, by decide, Or.inr rfl, by simp⟩, ?_⟩
    rintro w' hw' _
    cases w'
    · exact False.elim (hw' rfl)
    · simp
    · simp
  have hp4 := Formula.validInModel_iff.mp
    (validInModel_postulate4_of_isStateAnchored
      catValuation_isAcceptable catValuation_isStateAnchored h) CatWorld.w0
  rw [Formula.satisfies_sasakiImp] at hp4
  exact ⟨by simp, hmeas, by simp, by simp, hp4 hmeas⟩

/-- At post-measurement branch `CatWorld.w1` of `(catRel, catValuation)`, $|\mathrm{alive}\rangle$
and $\neg |\mathrm{dead}\rangle$ hold. -/
theorem catModel_satisfies_w1 :
    (Formula.state CatState.alive).Satisfies catRel catValuation .w1 ∧
      (Formula.state CatState.dead).neg.Satisfies catRel catValuation .w1 := by
  simp

/-- At post-measurement branch `CatWorld.w2` of `(catRel, catValuation)`, $|\mathrm{dead}\rangle$
and $\neg |\mathrm{alive}\rangle$ hold. -/
theorem catModel_satisfies_w2 :
    (Formula.state CatState.dead).Satisfies catRel catValuation .w2 ∧
      (Formula.state CatState.alive).neg.Satisfies catRel catValuation .w2 := by
  simp

end Papers.arxiv_1510_08023
