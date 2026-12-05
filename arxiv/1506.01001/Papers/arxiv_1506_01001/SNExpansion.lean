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

public import Papers.arxiv_1506_01001.Semantics

/-! # Strong-Normalization Closure and Anti-Reduction Expansion Lemmas

Core operational `Relation.SN Step` closure and anti-reduction expansion lemmas for Meredith's
linear-logic blockchain scripting language (`arXiv:1506.01001`, Appendix Section 4.2; Abramsky
1993, §7):

1. Submultiset monotonicity (`sn_of_le`), empty multiset normalization (`sn_zero`), head-endpoint
   symmetry (`sn_swap_head`), and disjoint-footprint parallel composition (`sn_add_of_boxSafe`).
2. Inert-endpoint preservation (`sn_add_currency`, `sn_add_fresh_self_loop`, `sn_add_fresh_var`)
   and fresh-variable splitting (`sn_split_var`).
3. Master redex expansion (`sn_redex_expansion`) specializing to all six structural rules
   (`sn_pair_expansion`, `sn_left_expansion`, `sn_right_expansion`, `sn_read_expansion`,
   `sn_dispose_expansion`, `sn_copy_expansion`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_1506_01001

section StepInversion

variable {α Coin : Type*}

private theorem multiset_cons_cases {β : Type*} {a b : β} {S₁ S₂ : Multiset β}
    (h : a ::ₘ S₁ = b ::ₘ S₂) :
    (a = b ∧ S₁ = S₂) ∨ ∃ R, S₁ = b ::ₘ R ∧ S₂ = a ::ₘ R := by
  by_cases hab : a = b
  · subst hab
    exact Or.inl ⟨rfl, (Multiset.cons_inj_right _).mp h⟩
  · have hb : b ∈ S₁ := by
      have hmem : b ∈ a ::ₘ S₁ := by rw [h]; exact Multiset.mem_cons_self _ _
      rcases Multiset.mem_cons.mp hmem with rfl | hb
      · exact (hab rfl).elim
      · exact hb
    obtain ⟨R, rfl⟩ := Multiset.exists_cons_of_mem hb
    have h2 : b ::ₘ (a ::ₘ R) = b ::ₘ S₂ := by
      rw [Multiset.cons_swap]
      exact h
    exact Or.inr ⟨R, rfl, ((Multiset.cons_inj_right _).mp h2).symm⟩

private theorem multiset_cons_eq_add_cases {β : Type*} {t : β} {R S₁ S₂ : Multiset β}
    (h : t ::ₘ R = S₁ + S₂) :
    (∃ S₁', S₁ = t ::ₘ S₁' ∧ R = S₁' + S₂) ∨
    (∃ S₂', S₂ = t ::ₘ S₂' ∧ R = S₁ + S₂') := by
  have ht : t ∈ S₁ + S₂ := by rw [← h]; exact Multiset.mem_cons_self _ _
  rcases Multiset.mem_add.mp ht with h₁ | h₂
  · obtain ⟨S₁', rfl⟩ := Multiset.exists_cons_of_mem h₁
    rw [Multiset.cons_add] at h
    exact Or.inl ⟨S₁', rfl, (Multiset.cons_inj_right _).mp h⟩
  · obtain ⟨S₂', rfl⟩ := Multiset.exists_cons_of_mem h₂
    rw [Multiset.add_cons] at h
    exact Or.inr ⟨S₂', rfl, (Multiset.cons_inj_right _).mp h⟩

/-- The empty transaction multiset `0` is strongly normalizing. -/
theorem sn_zero : Relation.SN (Step (α := α) (Coin := Coin)) 0 := by
  refine Acc.intro _ fun T' hstep ↦ ?_
  generalize h0 : (0 : Multiset (Txn α Coin)) = S₀ at hstep
  cases hstep with
  | transaction _ _ => exact (Multiset.cons_ne_zero h0.symm).elim
  | pair _ => exact (Multiset.cons_ne_zero h0.symm).elim
  | left _ _ => exact (Multiset.cons_ne_zero h0.symm).elim
  | right _ _ => exact (Multiset.cons_ne_zero h0.symm).elim
  | read _ _ => exact (Multiset.cons_ne_zero h0.symm).elim
  | dispose _ => exact (Multiset.cons_ne_zero h0.symm).elim
  | copy _ => exact (Multiset.cons_ne_zero h0.symm).elim

/-- Submultiset monotonicity of strong normalization. -/
theorem sn_of_le {S₁ S₂ : Multiset (Txn α Coin)} (hle : S₁ ≤ S₂) (hsn : Relation.SN Step S₂) :
    Relation.SN Step S₁ := by
  obtain ⟨D, rfl⟩ := Multiset.le_iff_exists_add.mp hle
  suffices ∀ M, Relation.SN Step M → ∀ A B, M = A + B → Relation.SN Step A from
    this (S₁ + D) hsn S₁ D rfl
  intro M hM
  induction hM with
  | intro M _ ih =>
    intro A B rfl
    refine Acc.intro _ fun A' hstep ↦ ?_
    exact ih (A' + B) (hstep.add_right B) A' B rfl

private theorem isPair_swap_iff {a b u v : Expr α Coin} :
    (Txn.mk a b).IsPair u v ↔ (Txn.mk b a).IsPair u v := by
  simp only [Txn.isPair_iff]
  tauto

/-- Swapping the endpoints of a transaction in head position preserves strong normalization. -/
theorem sn_swap_head {a b : Expr α Coin} {R : Multiset (Txn α Coin)}
    (hsn : Relation.SN Step (Txn.mk a b ::ₘ R)) :
    Relation.SN Step (Txn.mk b a ::ₘ R) := by
  suffices ∀ M, Relation.SN Step M → ∀ R', M = Txn.mk a b ::ₘ R' →
      Relation.SN Step (Txn.mk b a ::ₘ R') from
    this (Txn.mk a b ::ₘ R) hsn R rfl
  intro M hM
  induction hM with
  | intro M hacc ih =>
    intro R' rfl
    refine Acc.intro _ fun T' hstep ↦ ?_
    generalize hS : Txn.mk b a ::ₘ R' = S at hstep
    cases hstep with
    | @transaction R₀ t₁ t₂ e₁ e₂ x hp₁ hp₂ =>
      rcases multiset_cons_cases hS with ⟨rfl, hR⟩ | ⟨R₁, rfl, hR₀⟩
      · have hp₁' : (Txn.mk a b).IsPair e₁ (.addr x) := isPair_swap_iff.mpr hp₁
        have hstep' : Step (Txn.mk a b ::ₘ R') (Txn.mk e₁ e₂ ::ₘ R₀) := by
          rw [hR]; exact Step.transaction hp₁' hp₂
        exact hacc _ hstep'
      · rcases multiset_cons_cases hR₀.symm with ⟨rfl, rfl⟩ | ⟨R₂, rfl, rfl⟩
        · have hp₂' : (Txn.mk a b).IsPair (.addr x) e₂ := isPair_swap_iff.mpr hp₂
          have hstep' : Step (Txn.mk a b ::ₘ t₁ ::ₘ R₁) (Txn.mk e₁ e₂ ::ₘ R₁) := by
            rw [Multiset.cons_swap]
            exact Step.transaction hp₁ hp₂'
          exact hacc _ hstep'
        · have hRstep : Step (t₁ ::ₘ t₂ ::ₘ R₂) (Txn.mk e₁ e₂ ::ₘ R₂) :=
            Step.transaction hp₁ hp₂
          have hstep' : Step (Txn.mk a b ::ₘ (t₁ ::ₘ t₂ ::ₘ R₂))
              (Txn.mk a b ::ₘ (Txn.mk e₁ e₂ ::ₘ R₂)) := Step.cons _ hRstep
          have hres := ih _ hstep' (Txn.mk e₁ e₂ ::ₘ R₂) rfl
          simpa [Multiset.cons_swap] using hres
    | @pair R₀ t e₁ e₁' e₂ e₂' hp =>
      rcases multiset_cons_cases hS with ⟨rfl, rfl⟩ | ⟨R₁, rfl, rfl⟩
      · exact hacc _ (Step.pair (isPair_swap_iff.mpr hp))
      · have hRstep : Step (t ::ₘ R₁) (Txn.mk e₁ e₂ ::ₘ Txn.mk e₁' e₂' ::ₘ R₁) := Step.pair hp
        have hres := ih _ (Step.cons _ hRstep) _ rfl
        simpa [Multiset.cons_swap] using hres
    | @left R₀ t xs eL eR e' esL esR tsL tsR hp hlen =>
      rcases multiset_cons_cases hS with ⟨rfl, rfl⟩ | ⟨R₁, rfl, rfl⟩
      · exact hacc _ (Step.left (isPair_swap_iff.mpr hp) hlen)
      · have hRstep := Step.left (R := R₁) hp hlen
        have hres := ih _ (Step.cons _ hRstep) _ rfl
        simpa [Multiset.add_cons, Multiset.cons_swap] using hres
    | @right R₀ t xs eL eR e' esL esR tsL tsR hp hlen =>
      rcases multiset_cons_cases hS with ⟨rfl, rfl⟩ | ⟨R₁, rfl, rfl⟩
      · exact hacc _ (Step.right (isPair_swap_iff.mpr hp) hlen)
      · have hRstep := Step.right (R := R₁) hp hlen
        have hres := ih _ (Step.cons _ hRstep) _ rfl
        simpa [Multiset.add_cons, Multiset.cons_swap] using hres
    | @read R₀ t xs e e' es ts hp hlen =>
      rcases multiset_cons_cases hS with ⟨rfl, rfl⟩ | ⟨R₁, rfl, rfl⟩
      · exact hacc _ (Step.read (isPair_swap_iff.mpr hp) hlen)
      · have hRstep := Step.read (R := R₁) hp hlen
        have hres := ih _ (Step.cons _ hRstep) _ rfl
        simpa [Multiset.add_cons, Multiset.cons_swap] using hres
    | @dispose R₀ t xs e es ts hp =>
      rcases multiset_cons_cases hS with ⟨rfl, rfl⟩ | ⟨R₁, rfl, rfl⟩
      · exact hacc _ (Step.dispose (isPair_swap_iff.mpr hp))
      · have hRstep := Step.dispose (R := R₁) hp
        have hres := ih _ (Step.cons _ hRstep) _ rfl
        simpa [Multiset.add_cons] using hres
    | @copy R₀ t xs e e₁ e₂ es ts hp =>
      rcases multiset_cons_cases hS with ⟨rfl, rfl⟩ | ⟨R₁, rfl, rfl⟩
      · exact hacc _ (Step.copy (isPair_swap_iff.mpr hp))
      · have hRstep := Step.copy (R := R₁) hp
        have hres := ih _ (Step.cons _ hRstep) _ rfl
        simpa [Multiset.add_cons, Multiset.cons_swap] using hres

private theorem mem_allAddrs_of_isPair_addr [DecidableEq α] {t : Txn α Coin} {e : Expr α Coin}
    {x : Addr α} (h : t.IsPair e (.addr x)) : x ∈ t.allAddrs := by
  rcases Txn.isPair_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩
  · cases t; simp only at h2; subst h2; simp [Txn.allAddrs_mk]
  · cases t; simp only at h1; subst h1; simp [Txn.allAddrs_mk]

private theorem ms_add_left_comm {β : Type*} (a b c : Multiset β) :
    a + (b + c) = b + (a + c) := by
  rw [← Multiset.add_assoc, Multiset.add_comm a b, Multiset.add_assoc]

/-- Disjoint-footprint decomposition of a single reduction step on a multiset sum. -/
theorem step_add_of_disjoint [DecidableEq α] {S₁ S₂ T' : Multiset (Txn α Coin)}
    (hdisj : Disjoint (multisetAllAddrs S₁) (multisetAllAddrs S₂))
    (hstep : Step (S₁ + S₂) T') :
    (∃ S₁', Step S₁ S₁' ∧ T' = S₁' + S₂) ∨ (∃ S₂', Step S₂ S₂' ∧ T' = S₁ + S₂') := by
  generalize hS : S₁ + S₂ = S at hstep
  cases hstep with
  | @transaction R₀ t₁ t₂ e₁ e₂ x hp₁ hp₂ =>
    rcases multiset_cons_eq_add_cases hS.symm with ⟨S₁', rfl, hR⟩ | ⟨S₂', rfl, hR⟩
    · rcases multiset_cons_eq_add_cases hR with ⟨S₁'', rfl, rfl⟩ | ⟨S₂', rfl, rfl⟩
      · exact Or.inl ⟨Txn.mk e₁ e₂ ::ₘ S₁'', Step.transaction hp₁ hp₂, by simp⟩
      · exfalso
        have hx₁ : x ∈ multisetAllAddrs (t₁ ::ₘ S₁') := by
          rw [multisetAllAddrs_cons]
          exact Finset.mem_union_left _ (mem_allAddrs_of_isPair_addr hp₁)
        have hx₂ : x ∈ multisetAllAddrs (t₂ ::ₘ S₂') := by
          rw [multisetAllAddrs_cons]
          exact Finset.mem_union_left _ (mem_allAddrs_of_isPair_addr hp₂.symm)
        exact Finset.disjoint_left.mp hdisj hx₁ hx₂
    · rcases multiset_cons_eq_add_cases hR with ⟨S₁', rfl, rfl⟩ | ⟨S₂'', rfl, rfl⟩
      · exfalso
        have hx₁ : x ∈ multisetAllAddrs (t₂ ::ₘ S₁') := by
          rw [multisetAllAddrs_cons]
          exact Finset.mem_union_left _ (mem_allAddrs_of_isPair_addr hp₂.symm)
        have hx₂ : x ∈ multisetAllAddrs (t₁ ::ₘ S₂') := by
          rw [multisetAllAddrs_cons]
          exact Finset.mem_union_left _ (mem_allAddrs_of_isPair_addr hp₁)
        exact Finset.disjoint_left.mp hdisj hx₁ hx₂
      · exact Or.inr ⟨Txn.mk e₁ e₂ ::ₘ S₂'', Step.transaction hp₁ hp₂, by simp⟩
  | @pair R₀ t e₁ e₁' e₂ e₂' hp =>
    rcases multiset_cons_eq_add_cases hS.symm with ⟨S₁', rfl, rfl⟩ | ⟨S₂', rfl, rfl⟩
    · exact Or.inl ⟨Txn.mk e₁ e₂ ::ₘ Txn.mk e₁' e₂' ::ₘ S₁', Step.pair hp, by simp⟩
    · exact Or.inr ⟨Txn.mk e₁ e₂ ::ₘ Txn.mk e₁' e₂' ::ₘ S₂', Step.pair hp, by simp⟩
  | @left R₀ t xs eL eR e' esL esR tsL tsR hp hlen =>
    rcases multiset_cons_eq_add_cases hS.symm with ⟨S₁', rfl, rfl⟩ | ⟨S₂', rfl, rfl⟩
    · exact Or.inl ⟨_, Step.left hp hlen, by rw [Multiset.cons_add, ← Multiset.add_assoc]⟩
    · exact Or.inr ⟨_, Step.left hp hlen, by
        rw [Multiset.add_cons]; congr 1; exact ms_add_left_comm _ _ _⟩
  | @right R₀ t xs eL eR e' esL esR tsL tsR hp hlen =>
    rcases multiset_cons_eq_add_cases hS.symm with ⟨S₁', rfl, rfl⟩ | ⟨S₂', rfl, rfl⟩
    · exact Or.inl ⟨_, Step.right hp hlen, by rw [Multiset.cons_add, ← Multiset.add_assoc]⟩
    · exact Or.inr ⟨_, Step.right hp hlen, by
        rw [Multiset.add_cons]; congr 1; exact ms_add_left_comm _ _ _⟩
  | @read R₀ t xs e e' es ts hp hlen =>
    rcases multiset_cons_eq_add_cases hS.symm with ⟨S₁', rfl, rfl⟩ | ⟨S₂', rfl, rfl⟩
    · exact Or.inl ⟨_, Step.read hp hlen, by rw [Multiset.cons_add, ← Multiset.add_assoc]⟩
    · exact Or.inr ⟨_, Step.read hp hlen, by
        rw [Multiset.add_cons]; congr 1; exact ms_add_left_comm _ _ _⟩
  | @dispose R₀ t xs e es ts hp =>
    rcases multiset_cons_eq_add_cases hS.symm with ⟨S₁', rfl, rfl⟩ | ⟨S₂', rfl, rfl⟩
    · exact Or.inl ⟨_, Step.dispose hp, by rw [← Multiset.add_assoc]⟩
    · exact Or.inr ⟨_, Step.dispose hp, ms_add_left_comm _ _ _⟩
  | @copy R₀ t xs e e₁ e₂ es ts hp =>
    rcases multiset_cons_eq_add_cases hS.symm with ⟨S₁', rfl, rfl⟩ | ⟨S₂', rfl, rfl⟩
    · exact Or.inl ⟨_, Step.copy hp,
        by rw [Multiset.cons_add, Multiset.cons_add, ← Multiset.add_assoc]⟩
    · exact Or.inr ⟨_, Step.copy hp, by
        rw [Multiset.add_cons, Multiset.add_cons]; congr 2; exact ms_add_left_comm _ _ _⟩

/-- `BoxSafe`-separated strongly normalizing multisets compose to a strongly normalizing union. -/
theorem sn_add_of_boxSafe [DecidableEq α] {S₁ S₂ : Multiset (Txn α Coin)}
    (h₁ : Relation.SN Step S₁) (h₂ : Relation.SN Step S₂)
    (hsafe : BoxSafe (multisetAllAddrs S₁) (multisetBoxAddrs S₁)
      (multisetAllAddrs S₂) (multisetBoxAddrs S₂)) :
    Relation.SN Step (S₁ + S₂) := by
  induction h₁ generalizing S₂ with
  | intro S₁ _ ih₁ =>
    induction h₂ with
    | intro S₂ _ ih₂ =>
      refine Acc.intro _ fun T' hstep ↦ ?_
      rcases step_add_of_disjoint hsafe.disjoint hstep with
        ⟨S₁', hstep₁, rfl⟩ | ⟨S₂', hstep₂, rfl⟩
      · exact ih₁ S₁' hstep₁ (Acc.intro _ ‹_›)
          (Step.boxSafe_left hstep₁ (multisetBoxAddrs_subset_allAddrs S₂) hsafe)
      · exact ih₂ S₂' hstep₂
          ((Step.boxSafe_left hstep₂ (multisetBoxAddrs_subset_allAddrs S₁) hsafe.symm).symm)

/-! ## Inert-Endpoint and Fresh-Variable Expansion Lemmas -/

private theorem not_isPair_of_inert_lhs {a e u v : Expr α Coin}
    (hnu : a ≠ u) (hnv : a ≠ v) (h : (Txn.mk a e).IsPair u v) : False := by
  rcases Txn.isPair_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
  · exact hnu h1
  · exact hnv h1

/-- Adjoining a transaction with an inert `currency c` endpoint preserves strong normalization. -/
theorem sn_add_currency {S : Multiset (Txn α Coin)} (hsn : Relation.SN Step S)
    (c : Coin) (e : Expr α Coin) :
    Relation.SN Step (Txn.mk (.currency c) e ::ₘ S) := by
  suffices ∀ M, Relation.SN Step M →
      ∀ (n : ℕ) (S₀ : Multiset (Txn α Coin)), S₀.card = n → S₀ ≤ M →
      ∀ e : Expr α Coin, Relation.SN Step (Txn.mk (.currency c) e ::ₘ S₀) from
    this S hsn S.card S rfl le_rfl e
  intro M hM
  induction hM with
  | intro M _ ihM =>
    intro n
    induction n using Nat.strongRecOn with
    | ind n ihn =>
      intro S₀ hcard hle e
      obtain ⟨D, rfl⟩ := Multiset.le_iff_exists_add.mp hle
      refine Acc.intro _ fun T' hstep ↦ ?_
      generalize hT : Txn.mk (.currency c) e ::ₘ S₀ = T at hstep
      cases hstep with
      | @transaction R₀ t₁ t₂ e₁ e₂ x hp₁ hp₂ =>
        rcases multiset_cons_cases hT with ⟨rfl, hR⟩ | ⟨R₁, rfl, hR₀⟩
        · rcases Txn.isPair_iff.mp hp₁ with ⟨rfl, rfl⟩ | ⟨habs, _⟩
          · have hlt : R₀.card < (t₂ ::ₘ R₀).card := by simp
            rw [← hR] at hlt
            have hle' : R₀ ≤ S₀ + D := by
              rw [hR]; exact le_trans (Multiset.le_cons_self _ _) (Multiset.le_add_right _ _)
            exact ihn R₀.card (hcard ▸ hlt) R₀ rfl hle' e₂
          · cases habs
        · rcases multiset_cons_cases hR₀.symm with ⟨rfl, rfl⟩ | ⟨R₂, rfl, rfl⟩
          · rcases Txn.isPair_iff.mp hp₂ with ⟨habs, _⟩ | ⟨rfl, rfl⟩
            · cases habs
            · have hlt : R₁.card < (t₁ ::ₘ R₁).card := by simp
              have hle' : R₁ ≤ (t₁ ::ₘ R₁) + D :=
                le_trans (Multiset.le_cons_self _ _) (Multiset.le_add_right _ _)
              exact sn_swap_head (ihn R₁.card (hcard ▸ hlt) R₁ rfl hle' e₁)
          · have hRstep : Step (t₁ ::ₘ t₂ ::ₘ R₂) (Txn.mk e₁ e₂ ::ₘ R₂) :=
              Step.transaction hp₁ hp₂
            have hres := ihM ((Txn.mk e₁ e₂ ::ₘ R₂) + D) (hRstep.add_right D)
              (Txn.mk e₁ e₂ ::ₘ R₂).card (Txn.mk e₁ e₂ ::ₘ R₂) rfl (Multiset.le_add_right _ _) e
            simpa [Multiset.cons_swap] using hres
      | @pair R₀ t e₁ e₁' e₂ e₂' hp =>
        rcases multiset_cons_cases hT with ⟨rfl, rfl⟩ | ⟨R₁, rfl, rfl⟩
        · exact (not_isPair_of_inert_lhs (by intro h; cases h) (by intro h; cases h) hp).elim
        · have hRstep : Step (t ::ₘ R₁) (Txn.mk e₁ e₂ ::ₘ Txn.mk e₁' e₂' ::ₘ R₁) := Step.pair hp
          have hres := ihM _ (hRstep.add_right D) _ _ rfl (Multiset.le_add_right _ _) e
          simpa [Multiset.cons_swap] using hres
      | @left R₀ t xs eL eR e' esL esR tsL tsR hp hlen =>
        rcases multiset_cons_cases hT with ⟨rfl, rfl⟩ | ⟨R₁, rfl, rfl⟩
        · exact (not_isPair_of_inert_lhs (by intro h; cases h) (by intro h; cases h) hp).elim
        · have hRstep := Step.left (R := R₁) hp hlen
          have hres := ihM _ (hRstep.add_right D) _ _ rfl (Multiset.le_add_right _ _) e
          simpa [Multiset.add_cons, Multiset.cons_swap] using hres
      | @right R₀ t xs eL eR e' esL esR tsL tsR hp hlen =>
        rcases multiset_cons_cases hT with ⟨rfl, rfl⟩ | ⟨R₁, rfl, rfl⟩
        · exact (not_isPair_of_inert_lhs (by intro h; cases h) (by intro h; cases h) hp).elim
        · have hRstep := Step.right (R := R₁) hp hlen
          have hres := ihM _ (hRstep.add_right D) _ _ rfl (Multiset.le_add_right _ _) e
          simpa [Multiset.add_cons, Multiset.cons_swap] using hres
      | @read R₀ t xs eb e' es ts hp hlen =>
        rcases multiset_cons_cases hT with ⟨rfl, rfl⟩ | ⟨R₁, rfl, rfl⟩
        · exact (not_isPair_of_inert_lhs (by intro h; cases h) (by intro h; cases h) hp).elim
        · have hRstep := Step.read (R := R₁) hp hlen
          have hres := ihM _ (hRstep.add_right D) _ _ rfl (Multiset.le_add_right _ _) e
          simpa [Multiset.add_cons, Multiset.cons_swap] using hres
      | @dispose R₀ t xs eb es ts hp =>
        rcases multiset_cons_cases hT with ⟨rfl, rfl⟩ | ⟨R₁, rfl, rfl⟩
        · exact (not_isPair_of_inert_lhs (by intro h; cases h) (by intro h; cases h) hp).elim
        · have hRstep := Step.dispose (R := R₁) hp
          have hres := ihM _ (hRstep.add_right D) _ _ rfl (Multiset.le_add_right _ _) e
          simpa [Multiset.add_cons] using hres
      | @copy R₀ t xs eb e₁ e₂ es ts hp =>
        rcases multiset_cons_cases hT with ⟨rfl, rfl⟩ | ⟨R₁, rfl, rfl⟩
        · exact (not_isPair_of_inert_lhs (by intro h; cases h) (by intro h; cases h) hp).elim
        · have hRstep := Step.copy (R := R₁) hp
          have hres := ihM _ (hRstep.add_right D) _ _ rfl (Multiset.le_add_right _ _) e
          simpa [Multiset.add_cons, Multiset.cons_swap] using hres

/-- Adjoining a fresh self-link `txn(x, x)` to a strongly normalizing multiset preserves strong
normalization. -/
theorem sn_add_fresh_self_loop [DecidableEq α] {S : Multiset (Txn α Coin)}
    (hsn : Relation.SN Step S) (x : Addr α)
    (hsafe : BoxSafe {x} ∅ (multisetAllAddrs S) (multisetBoxAddrs S)) :
    Relation.SN Step (Txn.mk (.addr x) (.addr x) ::ₘ S) := by
  induction hsn with
  | intro S _ ih =>
    refine Acc.intro _ fun T' hstep ↦ ?_
    generalize hT : Txn.mk (.addr x) (.addr x) ::ₘ S = T at hstep
    have hxnot : x ∉ multisetAllAddrs S :=
      Finset.disjoint_left.mp hsafe.disjoint (Finset.mem_singleton_self x)
    cases hstep with
    | @transaction R₀ t₁ t₂ e₁ e₂ y hp₁ hp₂ =>
      rcases multiset_cons_cases hT with ⟨rfl, hR⟩ | ⟨R₁, rfl, hR₀⟩
      · exfalso
        have hxy : y = x := by
          rcases Txn.isPair_iff.mp hp₁ with ⟨_, h⟩ | ⟨h, _⟩ <;> (cases h; rfl)
        subst hxy
        have hy : y ∈ multisetAllAddrs S := by
          rw [hR, multisetAllAddrs_cons]
          exact Finset.mem_union_left _ (mem_allAddrs_of_isPair_addr hp₂.symm)
        exact hxnot hy
      · rcases multiset_cons_cases hR₀.symm with ⟨rfl, rfl⟩ | ⟨R₂, rfl, rfl⟩
        · exfalso
          have hxy : y = x := by
            rcases Txn.isPair_iff.mp hp₂ with ⟨h, _⟩ | ⟨_, h⟩ <;> (cases h; rfl)
          subst hxy
          have hy : y ∈ multisetAllAddrs (t₁ ::ₘ R₁) := by
            rw [multisetAllAddrs_cons]
            exact Finset.mem_union_left _ (mem_allAddrs_of_isPair_addr hp₁)
          exact hxnot hy
        · have hRstep : Step (t₁ ::ₘ t₂ ::ₘ R₂) (Txn.mk e₁ e₂ ::ₘ R₂) :=
            Step.transaction hp₁ hp₂
          have hsafe' := (Step.boxSafe_left hRstep (Finset.empty_subset _) hsafe.symm).symm
          have hres := ih _ hRstep hsafe'
          simpa [Multiset.cons_swap] using hres
    | @pair R₀ t e₁ e₁' e₂ e₂' hp =>
      rcases multiset_cons_cases hT with ⟨rfl, rfl⟩ | ⟨R₁, rfl, rfl⟩
      · exact (not_isPair_of_inert_lhs (by intro h; cases h) (by intro h; cases h) hp).elim
      · have hRstep : Step (t ::ₘ R₁) (Txn.mk e₁ e₂ ::ₘ Txn.mk e₁' e₂' ::ₘ R₁) := Step.pair hp
        have hsafe' := (Step.boxSafe_left hRstep (Finset.empty_subset _) hsafe.symm).symm
        have hres := ih _ hRstep hsafe'
        simpa [Multiset.cons_swap] using hres
    | @left R₀ t xs eL eR e' esL esR tsL tsR hp hlen =>
      rcases multiset_cons_cases hT with ⟨rfl, rfl⟩ | ⟨R₁, rfl, rfl⟩
      · exact (not_isPair_of_inert_lhs (by intro h; cases h) (by intro h; cases h) hp).elim
      · have hRstep := Step.left (R := R₁) hp hlen
        have hsafe' := (Step.boxSafe_left hRstep (Finset.empty_subset _) hsafe.symm).symm
        have hres := ih _ hRstep hsafe'
        simpa [Multiset.add_cons, Multiset.cons_swap] using hres
    | @right R₀ t xs eL eR e' esL esR tsL tsR hp hlen =>
      rcases multiset_cons_cases hT with ⟨rfl, rfl⟩ | ⟨R₁, rfl, rfl⟩
      · exact (not_isPair_of_inert_lhs (by intro h; cases h) (by intro h; cases h) hp).elim
      · have hRstep := Step.right (R := R₁) hp hlen
        have hsafe' := (Step.boxSafe_left hRstep (Finset.empty_subset _) hsafe.symm).symm
        have hres := ih _ hRstep hsafe'
        simpa [Multiset.add_cons, Multiset.cons_swap] using hres
    | @read R₀ t xs e e' es ts hp hlen =>
      rcases multiset_cons_cases hT with ⟨rfl, rfl⟩ | ⟨R₁, rfl, rfl⟩
      · exact (not_isPair_of_inert_lhs (by intro h; cases h) (by intro h; cases h) hp).elim
      · have hRstep := Step.read (R := R₁) hp hlen
        have hsafe' := (Step.boxSafe_left hRstep (Finset.empty_subset _) hsafe.symm).symm
        have hres := ih _ hRstep hsafe'
        simpa [Multiset.add_cons, Multiset.cons_swap] using hres
    | @dispose R₀ t xs e es ts hp =>
      rcases multiset_cons_cases hT with ⟨rfl, rfl⟩ | ⟨R₁, rfl, rfl⟩
      · exact (not_isPair_of_inert_lhs (by intro h; cases h) (by intro h; cases h) hp).elim
      · have hRstep := Step.dispose (R := R₁) hp
        have hsafe' := (Step.boxSafe_left hRstep (Finset.empty_subset _) hsafe.symm).symm
        have hres := ih _ hRstep hsafe'
        simpa [Multiset.add_cons] using hres
    | @copy R₀ t xs e e₁ e₂ es ts hp =>
      rcases multiset_cons_cases hT with ⟨rfl, rfl⟩ | ⟨R₁, rfl, rfl⟩
      · exact (not_isPair_of_inert_lhs (by intro h; cases h) (by intro h; cases h) hp).elim
      · have hRstep := Step.copy (R := R₁) hp
        have hsafe' := (Step.boxSafe_left hRstep (Finset.empty_subset _) hsafe.symm).symm
        have hres := ih _ hRstep hsafe'
        simpa [Multiset.add_cons, Multiset.cons_swap] using hres

private theorem expr_allAddrs_sub_of_isPair [DecidableEq α] {t : Txn α Coin} {u v : Expr α Coin}
    (h : t.IsPair u v) : u.allAddrs ⊆ t.allAddrs ∧ v.allAddrs ⊆ t.allAddrs := by
  rcases Txn.isPair_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · cases t; simp only at h1 h2; subst h1; subst h2
    simp [Txn.allAddrs_mk]
  · cases t; simp only at h1 h2; subst h1; subst h2
    simp [Txn.allAddrs_mk]

private theorem expr_boxAddrs_sub_of_isPair [DecidableEq α] {t : Txn α Coin} {u v : Expr α Coin}
    (h : t.IsPair u v) : u.boxAddrs ⊆ t.boxAddrs ∧ v.boxAddrs ⊆ t.boxAddrs := by
  rcases Txn.isPair_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · cases t; simp only at h1 h2; subst h1; subst h2
    simp [Txn.boxAddrs_mk]
  · cases t; simp only at h1 h2; subst h1; subst h2
    simp [Txn.boxAddrs_mk]

/-- Adjoining a transaction `txn(x, e)` with a fresh address `x` (`BoxSafe` with `(S, e)`)
preserves strong normalization. -/
theorem sn_add_fresh_var [DecidableEq α] {S : Multiset (Txn α Coin)}
    (hsn : Relation.SN Step S) (x : Addr α) (e : Expr α Coin)
    (hsafe : BoxSafe {x} ∅ (multisetAllAddrs S ∪ e.allAddrs)
      (multisetBoxAddrs S ∪ e.boxAddrs)) :
    Relation.SN Step (Txn.mk (.addr x) e ::ₘ S) := by
  suffices ∀ M, Relation.SN Step M →
      ∀ (n : ℕ) (S₀ : Multiset (Txn α Coin)), S₀.card = n → S₀ ≤ M →
      ∀ e : Expr α Coin,
        BoxSafe {x} ∅ (multisetAllAddrs S₀ ∪ e.allAddrs) (multisetBoxAddrs S₀ ∪ e.boxAddrs) →
        Relation.SN Step (Txn.mk (.addr x) e ::ₘ S₀) from
    this S hsn S.card S rfl le_rfl e hsafe
  intro M hM
  induction hM with
  | intro M _ ihM =>
    intro n
    induction n using Nat.strongRecOn with
    | ind n ihn =>
      intro S₀ hcard hle e hsafe₀
      obtain ⟨D, rfl⟩ := Multiset.le_iff_exists_add.mp hle
      have hsafeS : BoxSafe {x} ∅ (multisetAllAddrs S₀) (multisetBoxAddrs S₀) :=
        hsafe₀.mono (Finset.Subset.refl _) (Finset.Subset.refl _)
          Finset.subset_union_left Finset.subset_union_left
      have hsafeE : BoxSafe {x} ∅ e.allAddrs e.boxAddrs :=
        hsafe₀.mono (Finset.Subset.refl _) (Finset.Subset.refl _)
          Finset.subset_union_right Finset.subset_union_right
      have hxnotS : x ∉ multisetAllAddrs S₀ :=
        Finset.disjoint_left.mp hsafeS.disjoint (Finset.mem_singleton_self x)
      refine Acc.intro _ fun T' hstep ↦ ?_
      generalize hT : Txn.mk (.addr x) e ::ₘ S₀ = T at hstep
      cases hstep with
      | @transaction R₀ t₁ t₂ e₁ e₂ y hp₁ hp₂ =>
        rcases multiset_cons_cases hT with ⟨rfl, hR⟩ | ⟨R₁, rfl, hR₀⟩
        · rcases Txn.isPair_iff.mp hp₁ with ⟨rfl, rfl⟩ | ⟨hxy, _⟩
          · have hlt : R₀.card < (t₂ ::ₘ R₀).card := by simp
            rw [← hR] at hlt
            have hle' : R₀ ≤ S₀ + D := by
              rw [hR]; exact le_trans (Multiset.le_cons_self _ _) (Multiset.le_add_right _ _)
            have hsafe' : BoxSafe {x} ∅ (multisetAllAddrs R₀ ∪ e₂.allAddrs)
                (multisetBoxAddrs R₀ ∪ e₂.boxAddrs) := by
              refine hsafeS.mono (Finset.Subset.refl _) (Finset.Subset.refl _) ?_ ?_
              · rw [hR, multisetAllAddrs_cons]
                exact Finset.union_subset Finset.subset_union_right
                  ((expr_allAddrs_sub_of_isPair hp₂).2.trans Finset.subset_union_left)
              · rw [hR, multisetBoxAddrs_cons]
                exact Finset.union_subset Finset.subset_union_right
                  ((expr_boxAddrs_sub_of_isPair hp₂).2.trans Finset.subset_union_left)
            exact ihn R₀.card (hcard ▸ hlt) R₀ rfl hle' e₂ hsafe'
          · exfalso
            cases hxy
            have hy : x ∈ multisetAllAddrs S₀ := by
              rw [hR, multisetAllAddrs_cons]
              exact Finset.mem_union_left _ (mem_allAddrs_of_isPair_addr hp₂.symm)
            exact hxnotS hy
        · rcases multiset_cons_cases hR₀.symm with ⟨rfl, rfl⟩ | ⟨R₂, rfl, rfl⟩
          · rcases Txn.isPair_iff.mp hp₂ with ⟨hxy, _⟩ | ⟨rfl, rfl⟩
            · exfalso
              cases hxy
              have hy : x ∈ multisetAllAddrs (t₁ ::ₘ R₁) := by
                rw [multisetAllAddrs_cons]
                exact Finset.mem_union_left _ (mem_allAddrs_of_isPair_addr hp₁)
              exact hxnotS hy
            · have hlt : R₁.card < (t₁ ::ₘ R₁).card := by simp
              have hle' : R₁ ≤ (t₁ ::ₘ R₁) + D :=
                le_trans (Multiset.le_cons_self _ _) (Multiset.le_add_right _ _)
              have hsafe' : BoxSafe {x} ∅ (multisetAllAddrs R₁ ∪ e₁.allAddrs)
                  (multisetBoxAddrs R₁ ∪ e₁.boxAddrs) := by
                refine hsafeS.mono (Finset.Subset.refl _) (Finset.Subset.refl _) ?_ ?_
                · rw [multisetAllAddrs_cons]
                  exact Finset.union_subset Finset.subset_union_right
                    ((expr_allAddrs_sub_of_isPair hp₁).1.trans Finset.subset_union_left)
                · rw [multisetBoxAddrs_cons]
                  exact Finset.union_subset Finset.subset_union_right
                    ((expr_boxAddrs_sub_of_isPair hp₁).1.trans Finset.subset_union_left)
              exact sn_swap_head (ihn R₁.card (hcard ▸ hlt) R₁ rfl hle' e₁ hsafe')
          · have hRstep : Step (t₁ ::ₘ t₂ ::ₘ R₂) (Txn.mk e₁ e₂ ::ₘ R₂) :=
              Step.transaction hp₁ hp₂
            have hsafeS' := (Step.boxSafe_left hRstep (Finset.empty_subset _) hsafeS.symm).symm
            have hres := ihM ((Txn.mk e₁ e₂ ::ₘ R₂) + D) (hRstep.add_right D)
              (Txn.mk e₁ e₂ ::ₘ R₂).card (Txn.mk e₁ e₂ ::ₘ R₂) rfl (Multiset.le_add_right _ _) e
              (hsafeS'.union_right hsafeE)
            simpa [Multiset.cons_swap] using hres
      | @pair R₀ t e₁ e₁' e₂ e₂' hp =>
        rcases multiset_cons_cases hT with ⟨rfl, rfl⟩ | ⟨R₁, rfl, rfl⟩
        · exact (not_isPair_of_inert_lhs (by intro h; cases h) (by intro h; cases h) hp).elim
        · have hRstep : Step (t ::ₘ R₁) (Txn.mk e₁ e₂ ::ₘ Txn.mk e₁' e₂' ::ₘ R₁) := Step.pair hp
          have hsafeS' := (Step.boxSafe_left hRstep (Finset.empty_subset _) hsafeS.symm).symm
          have hres := ihM _ (hRstep.add_right D) _ _ rfl (Multiset.le_add_right _ _) e
            (hsafeS'.union_right hsafeE)
          simpa [Multiset.cons_swap] using hres
      | @left R₀ t xs eL eR e' esL esR tsL tsR hp hlen =>
        rcases multiset_cons_cases hT with ⟨rfl, rfl⟩ | ⟨R₁, rfl, rfl⟩
        · exact (not_isPair_of_inert_lhs (by intro h; cases h) (by intro h; cases h) hp).elim
        · have hRstep := Step.left (R := R₁) hp hlen
          have hsafeS' := (Step.boxSafe_left hRstep (Finset.empty_subset _) hsafeS.symm).symm
          have hres := ihM _ (hRstep.add_right D) _ _ rfl (Multiset.le_add_right _ _) e
            (hsafeS'.union_right hsafeE)
          simpa [Multiset.add_cons, Multiset.cons_swap] using hres
      | @right R₀ t xs eL eR e' esL esR tsL tsR hp hlen =>
        rcases multiset_cons_cases hT with ⟨rfl, rfl⟩ | ⟨R₁, rfl, rfl⟩
        · exact (not_isPair_of_inert_lhs (by intro h; cases h) (by intro h; cases h) hp).elim
        · have hRstep := Step.right (R := R₁) hp hlen
          have hsafeS' := (Step.boxSafe_left hRstep (Finset.empty_subset _) hsafeS.symm).symm
          have hres := ihM _ (hRstep.add_right D) _ _ rfl (Multiset.le_add_right _ _) e
            (hsafeS'.union_right hsafeE)
          simpa [Multiset.add_cons, Multiset.cons_swap] using hres
      | @read R₀ t xs eb e' es ts hp hlen =>
        rcases multiset_cons_cases hT with ⟨rfl, rfl⟩ | ⟨R₁, rfl, rfl⟩
        · exact (not_isPair_of_inert_lhs (by intro h; cases h) (by intro h; cases h) hp).elim
        · have hRstep := Step.read (R := R₁) hp hlen
          have hsafeS' := (Step.boxSafe_left hRstep (Finset.empty_subset _) hsafeS.symm).symm
          have hres := ihM _ (hRstep.add_right D) _ _ rfl (Multiset.le_add_right _ _) e
            (hsafeS'.union_right hsafeE)
          simpa [Multiset.add_cons, Multiset.cons_swap] using hres
      | @dispose R₀ t xs eb es ts hp =>
        rcases multiset_cons_cases hT with ⟨rfl, rfl⟩ | ⟨R₁, rfl, rfl⟩
        · exact (not_isPair_of_inert_lhs (by intro h; cases h) (by intro h; cases h) hp).elim
        · have hRstep := Step.dispose (R := R₁) hp
          have hsafeS' := (Step.boxSafe_left hRstep (Finset.empty_subset _) hsafeS.symm).symm
          have hres := ihM _ (hRstep.add_right D) _ _ rfl (Multiset.le_add_right _ _) e
            (hsafeS'.union_right hsafeE)
          simpa [Multiset.add_cons] using hres
      | @copy R₀ t xs eb e₁ e₂ es ts hp =>
        rcases multiset_cons_cases hT with ⟨rfl, rfl⟩ | ⟨R₁, rfl, rfl⟩
        · exact (not_isPair_of_inert_lhs (by intro h; cases h) (by intro h; cases h) hp).elim
        · have hRstep := Step.copy (R := R₁) hp
          have hsafeS' := (Step.boxSafe_left hRstep (Finset.empty_subset _) hsafeS.symm).symm
          have hres := ihM _ (hRstep.add_right D) _ _ rfl (Multiset.le_add_right _ _) e
            (hsafeS'.union_right hsafeE)
          simpa [Multiset.add_cons, Multiset.cons_swap] using hres

/-- Fresh-variable splitting (`[Transaction]` anti-reduction): if `txn(e₁, e₂); R` is strongly
normalizing and `x` is `BoxSafe` with `(R, e₁, e₂)`, then `txn(x, e₁); txn(x, e₂); R` is
strongly normalizing. -/
theorem sn_split_var [DecidableEq α] {e₁ e₂ : Expr α Coin} {R : Multiset (Txn α Coin)}
    (x : Addr α)
    (hsafe : BoxSafe {x} ∅ (multisetAllAddrs R ∪ e₁.allAddrs ∪ e₂.allAddrs)
      (multisetBoxAddrs R ∪ e₁.boxAddrs ∪ e₂.boxAddrs))
    (hsn : Relation.SN Step (Txn.mk e₁ e₂ ::ₘ R)) :
    Relation.SN Step (Txn.mk (.addr x) e₁ ::ₘ Txn.mk (.addr x) e₂ ::ₘ R) := by
  suffices ∀ M, Relation.SN Step M →
      ∀ (a b : Expr α Coin) (R₀ : Multiset (Txn α Coin)),
        M = Txn.mk a b ::ₘ R₀ →
        BoxSafe {x} ∅ (multisetAllAddrs R₀ ∪ a.allAddrs ∪ b.allAddrs)
          (multisetBoxAddrs R₀ ∪ a.boxAddrs ∪ b.boxAddrs) →
        Relation.SN Step (Txn.mk (.addr x) a ::ₘ Txn.mk (.addr x) b ::ₘ R₀) from
    this (Txn.mk e₁ e₂ ::ₘ R) hsn e₁ e₂ R rfl hsafe
  intro M hM
  induction hM with
  | intro M hacc ih =>
    intro a b R₀ rfl hsafe₀
    have hsafeR : BoxSafe {x} ∅ (multisetAllAddrs R₀) (multisetBoxAddrs R₀) :=
      hsafe₀.mono (Finset.Subset.refl _) (Finset.Subset.refl _)
        (Finset.subset_union_left.trans Finset.subset_union_left)
        (Finset.subset_union_left.trans Finset.subset_union_left)
    have hsafeA : BoxSafe {x} ∅ a.allAddrs a.boxAddrs :=
      hsafe₀.mono (Finset.Subset.refl _) (Finset.Subset.refl _)
        (Finset.subset_union_right.trans Finset.subset_union_left)
        (Finset.subset_union_right.trans Finset.subset_union_left)
    have hsafeB : BoxSafe {x} ∅ b.allAddrs b.boxAddrs :=
      hsafe₀.mono (Finset.Subset.refl _) (Finset.Subset.refl _)
        Finset.subset_union_right Finset.subset_union_right
    have hxnotR : x ∉ multisetAllAddrs R₀ :=
      Finset.disjoint_left.mp hsafeR.disjoint (Finset.mem_singleton_self x)
    have hxnotA : x ∉ a.allAddrs :=
      Finset.disjoint_left.mp hsafeA.disjoint (Finset.mem_singleton_self x)
    have hxnotB : x ∉ b.allAddrs :=
      Finset.disjoint_left.mp hsafeB.disjoint (Finset.mem_singleton_self x)
    have hMsn : Relation.SN Step (Txn.mk a b ::ₘ R₀) := Acc.intro _ hacc
    refine Acc.intro _ fun T' hstep ↦ ?_
    generalize hT : Txn.mk (.addr x) a ::ₘ Txn.mk (.addr x) b ::ₘ R₀ = T at hstep
    have hstep_inner : ∀ {R' : Multiset (Txn α Coin)}, Step R₀ R' →
        Relation.SN Step (Txn.mk (.addr x) a ::ₘ Txn.mk (.addr x) b ::ₘ R') := by
      intro R' hRstep
      have hsafeR' := (Step.boxSafe_left hRstep (Finset.empty_subset _) hsafeR.symm).symm
      exact ih (Txn.mk a b ::ₘ R') (Step.cons _ hRstep) a b R' rfl
        ((hsafeR'.union_right hsafeA).union_right hsafeB)
    cases hstep with
    | @transaction S₀ t₁ t₂ u v y hp₁ hp₂ =>
      rcases multiset_cons_cases hT with ⟨rfl, h1⟩ | ⟨R₁, hR₁, hS₀⟩
      · rcases multiset_cons_cases h1 with ⟨rfl, rfl⟩ | ⟨R₁, rfl, rfl⟩
        · rcases Txn.isPair_iff.mp hp₁ with ⟨hu, ha⟩ | ⟨hxy, hu⟩
          · dsimp only at hu ha
            rcases Txn.isPair_iff.mp hp₂ with ⟨hxy, hv⟩ | ⟨hv, hb⟩
            · dsimp only at hxy hv
              cases hxy
              exfalso; exact hxnotA (by rw [ha]; simp)
            · dsimp only at hv hb
              rw [← hu, ← hv]
              exact sn_add_fresh_self_loop (sn_of_le (Multiset.le_cons_self _ _) hMsn) x hsafeR
          · dsimp only at hxy hu
            cases hxy
            rcases Txn.isPair_iff.mp hp₂ with ⟨_, hv⟩ | ⟨_, hb⟩
            · dsimp only at hv
              rw [← hu, ← hv]
              exact hMsn
            · dsimp only at hb
              exfalso; exact hxnotB (by rw [hb]; simp)
        · rcases Txn.isPair_iff.mp hp₁ with ⟨rfl, rfl⟩ | ⟨hxy, _⟩
          · have hstep' : Step (Txn.mk (.addr y) b ::ₘ t₂ ::ₘ R₁) (Txn.mk v b ::ₘ R₁) := by
              rw [Multiset.cons_swap]
              exact Step.transaction hp₂.symm (Txn.isPair_mk _ _)
            have hsafe' : BoxSafe {x} ∅ (multisetAllAddrs R₁ ∪ v.allAddrs ∪ b.allAddrs)
                (multisetBoxAddrs R₁ ∪ v.boxAddrs ∪ b.boxAddrs) := by
              refine (hsafeR.mono (Finset.Subset.refl _) (Finset.Subset.refl _) ?_ ?_).union_right
                hsafeB
              · rw [multisetAllAddrs_cons]
                exact Finset.union_subset Finset.subset_union_right
                  ((expr_allAddrs_sub_of_isPair hp₂).2.trans Finset.subset_union_left)
              · rw [multisetBoxAddrs_cons]
                exact Finset.union_subset Finset.subset_union_right
                  ((expr_boxAddrs_sub_of_isPair hp₂).2.trans Finset.subset_union_left)
            have hres := ih (Txn.mk v b ::ₘ R₁) hstep' v b R₁ rfl hsafe'
            simpa [Multiset.cons_swap] using hres
          · exfalso
            cases hxy
            have hx : x ∈ multisetAllAddrs (t₂ ::ₘ R₁) := by
              rw [multisetAllAddrs_cons]
              exact Finset.mem_union_left _ (mem_allAddrs_of_isPair_addr hp₂.symm)
            exact hxnotR hx
      · rcases multiset_cons_cases hR₁ with ⟨rfl, rfl⟩ | ⟨R₂, rfl, rfl⟩
        · rcases multiset_cons_cases hS₀.symm with ⟨rfl, rfl⟩ | ⟨R₂, rfl, rfl⟩
          · rcases Txn.isPair_iff.mp hp₁ with ⟨hu, hb⟩ | ⟨hxy, hu⟩
            · dsimp only at hu hb
              rcases Txn.isPair_iff.mp hp₂ with ⟨hxy, hv⟩ | ⟨hv, ha⟩
              · dsimp only at hxy hv
                cases hxy
                exfalso; exact hxnotB (by rw [hb]; simp)
              · dsimp only at hv ha
                rw [← hu, ← hv]
                exact sn_add_fresh_self_loop (sn_of_le (Multiset.le_cons_self _ _) hMsn) x hsafeR
            · dsimp only at hxy hu
              cases hxy
              rcases Txn.isPair_iff.mp hp₂ with ⟨_, hv⟩ | ⟨_, ha⟩
              · dsimp only at hv
                rw [← hu, ← hv]
                exact sn_swap_head hMsn
              · dsimp only at ha
                exfalso; exact hxnotA (by rw [ha]; simp)
          · rcases Txn.isPair_iff.mp hp₁ with ⟨rfl, rfl⟩ | ⟨hxy, _⟩
            · have hstep' : Step (Txn.mk a (.addr y) ::ₘ t₂ ::ₘ R₂) (Txn.mk a v ::ₘ R₂) :=
                Step.transaction (Txn.isPair_mk _ _) hp₂
              have hsafe' : BoxSafe {x} ∅ (multisetAllAddrs R₂ ∪ a.allAddrs ∪ v.allAddrs)
                  (multisetBoxAddrs R₂ ∪ a.boxAddrs ∪ v.boxAddrs) := by
                refine ((hsafeR.mono (Finset.Subset.refl _) (Finset.Subset.refl _)
                  ?_ ?_).union_right hsafeA).union_right
                  (hsafeR.mono (Finset.Subset.refl _) (Finset.Subset.refl _) ?_ ?_)
                · rw [multisetAllAddrs_cons]; exact Finset.subset_union_right
                · rw [multisetBoxAddrs_cons]; exact Finset.subset_union_right
                · rw [multisetAllAddrs_cons]
                  exact (expr_allAddrs_sub_of_isPair hp₂).2.trans Finset.subset_union_left
                · rw [multisetBoxAddrs_cons]
                  exact (expr_boxAddrs_sub_of_isPair hp₂).2.trans Finset.subset_union_left
              have hres := ih (Txn.mk a v ::ₘ R₂) hstep' a v R₂ rfl hsafe'
              simpa [Multiset.cons_swap] using hres
            · exfalso
              cases hxy
              have hx : x ∈ multisetAllAddrs (t₂ ::ₘ R₂) := by
                rw [multisetAllAddrs_cons]
                exact Finset.mem_union_left _ (mem_allAddrs_of_isPair_addr hp₂.symm)
              exact hxnotR hx
        · rcases multiset_cons_cases hS₀.symm with ⟨rfl, h2⟩ | ⟨R₃, hR₃, h2⟩
          · rcases Txn.isPair_iff.mp hp₂ with ⟨hxy, _⟩ | ⟨rfl, rfl⟩
            · exfalso
              cases hxy
              have hx : x ∈ multisetAllAddrs (t₁ ::ₘ R₂) := by
                rw [multisetAllAddrs_cons]
                exact Finset.mem_union_left _ (mem_allAddrs_of_isPair_addr hp₁)
              exact hxnotR hx
            · have hstep' : Step (Txn.mk (.addr y) b ::ₘ t₁ ::ₘ R₂) (Txn.mk u b ::ₘ R₂) := by
                rw [Multiset.cons_swap]
                exact Step.transaction hp₁ (Txn.isPair_mk _ _)
              have hsafe' : BoxSafe {x} ∅ (multisetAllAddrs R₂ ∪ u.allAddrs ∪ b.allAddrs)
                  (multisetBoxAddrs R₂ ∪ u.boxAddrs ∪ b.boxAddrs) := by
                refine (hsafeR.mono (Finset.Subset.refl _) (Finset.Subset.refl _) ?_ ?_).union_right
                  hsafeB
                · rw [multisetAllAddrs_cons]
                  exact Finset.union_subset Finset.subset_union_right
                    ((expr_allAddrs_sub_of_isPair hp₁).1.trans Finset.subset_union_left)
                · rw [multisetBoxAddrs_cons]
                  exact Finset.union_subset Finset.subset_union_right
                    ((expr_boxAddrs_sub_of_isPair hp₁).1.trans Finset.subset_union_left)
              have hres := ih (Txn.mk u b ::ₘ R₂) hstep' u b R₂ rfl hsafe'
              rw [← h2]
              exact sn_swap_head hres
          · rcases multiset_cons_cases hR₃ with ⟨rfl, rfl⟩ | ⟨R₄, rfl, rfl⟩
            · rcases Txn.isPair_iff.mp hp₂ with ⟨hxy, _⟩ | ⟨rfl, rfl⟩
              · exfalso
                cases hxy
                have hx : x ∈ multisetAllAddrs (t₁ ::ₘ R₂) := by
                  rw [multisetAllAddrs_cons]
                  exact Finset.mem_union_left _ (mem_allAddrs_of_isPair_addr hp₁)
                exact hxnotR hx
              · have hstep' : Step (Txn.mk a (.addr y) ::ₘ t₁ ::ₘ R₂) (Txn.mk a u ::ₘ R₂) :=
                  Step.transaction (Txn.isPair_mk _ _) hp₁.symm
                have hsafe' : BoxSafe {x} ∅ (multisetAllAddrs R₂ ∪ a.allAddrs ∪ u.allAddrs)
                    (multisetBoxAddrs R₂ ∪ a.boxAddrs ∪ u.boxAddrs) := by
                  refine ((hsafeR.mono (Finset.Subset.refl _) (Finset.Subset.refl _)
                    ?_ ?_).union_right hsafeA).union_right
                    (hsafeR.mono (Finset.Subset.refl _) (Finset.Subset.refl _) ?_ ?_)
                  · rw [multisetAllAddrs_cons]; exact Finset.subset_union_right
                  · rw [multisetBoxAddrs_cons]; exact Finset.subset_union_right
                  · rw [multisetAllAddrs_cons]
                    exact (expr_allAddrs_sub_of_isPair hp₁).1.trans Finset.subset_union_left
                  · rw [multisetBoxAddrs_cons]
                    exact (expr_boxAddrs_sub_of_isPair hp₁).1.trans Finset.subset_union_left
                have hres := ih (Txn.mk a u ::ₘ R₂) hstep' a u R₂ rfl hsafe'
                rw [h2]
                exact sn_swap_head (by simpa [Multiset.cons_swap] using hres)
            · have hres := hstep_inner (Step.transaction hp₁ hp₂)
              rw [h2]
              have heq : Txn.mk u v ::ₘ Txn.mk (.addr x) a ::ₘ Txn.mk (.addr x) b ::ₘ R₄ =
                  Txn.mk (.addr x) a ::ₘ Txn.mk (.addr x) b ::ₘ Txn.mk u v ::ₘ R₄ := by
                rw [Multiset.cons_swap, Multiset.cons_swap (Txn.mk u v)]
              rwa [heq]
    | @pair S₀ t u₁ u₁' u₂ u₂' hp =>
      rcases multiset_cons_cases hT with ⟨rfl, _⟩ | ⟨R₁, hR₁, rfl⟩
      · exact (not_isPair_of_inert_lhs (by intro h; cases h) (by intro h; cases h) hp).elim
      · rcases multiset_cons_cases hR₁ with ⟨rfl, _⟩ | ⟨R₂, rfl, rfl⟩
        · exact (not_isPair_of_inert_lhs (by intro h; cases h) (by intro h; cases h) hp).elim
        · have hres := hstep_inner (Step.pair hp)
          simpa [Multiset.cons_swap] using hres
    | @left S₀ t xs eL eR e' esL esR tsL tsR hp hlen =>
      rcases multiset_cons_cases hT with ⟨rfl, _⟩ | ⟨R₁, hR₁, rfl⟩
      · exact (not_isPair_of_inert_lhs (by intro h; cases h) (by intro h; cases h) hp).elim
      · rcases multiset_cons_cases hR₁ with ⟨rfl, _⟩ | ⟨R₂, rfl, rfl⟩
        · exact (not_isPair_of_inert_lhs (by intro h; cases h) (by intro h; cases h) hp).elim
        · have hres := hstep_inner (Step.left hp hlen)
          simpa [Multiset.add_cons, Multiset.cons_swap] using hres
    | @right S₀ t xs eL eR e' esL esR tsL tsR hp hlen =>
      rcases multiset_cons_cases hT with ⟨rfl, _⟩ | ⟨R₁, hR₁, rfl⟩
      · exact (not_isPair_of_inert_lhs (by intro h; cases h) (by intro h; cases h) hp).elim
      · rcases multiset_cons_cases hR₁ with ⟨rfl, _⟩ | ⟨R₂, rfl, rfl⟩
        · exact (not_isPair_of_inert_lhs (by intro h; cases h) (by intro h; cases h) hp).elim
        · have hres := hstep_inner (Step.right hp hlen)
          simpa [Multiset.add_cons, Multiset.cons_swap] using hres
    | @read S₀ t xs e e' es ts hp hlen =>
      rcases multiset_cons_cases hT with ⟨rfl, _⟩ | ⟨R₁, hR₁, rfl⟩
      · exact (not_isPair_of_inert_lhs (by intro h; cases h) (by intro h; cases h) hp).elim
      · rcases multiset_cons_cases hR₁ with ⟨rfl, _⟩ | ⟨R₂, rfl, rfl⟩
        · exact (not_isPair_of_inert_lhs (by intro h; cases h) (by intro h; cases h) hp).elim
        · have hres := hstep_inner (Step.read hp hlen)
          simpa [Multiset.add_cons, Multiset.cons_swap] using hres
    | @dispose S₀ t xs e es ts hp =>
      rcases multiset_cons_cases hT with ⟨rfl, _⟩ | ⟨R₁, hR₁, rfl⟩
      · exact (not_isPair_of_inert_lhs (by intro h; cases h) (by intro h; cases h) hp).elim
      · rcases multiset_cons_cases hR₁ with ⟨rfl, _⟩ | ⟨R₂, rfl, rfl⟩
        · exact (not_isPair_of_inert_lhs (by intro h; cases h) (by intro h; cases h) hp).elim
        · have hres := hstep_inner (Step.dispose hp)
          simpa [Multiset.add_cons] using hres
    | @copy S₀ t xs e u₁ u₂ es ts hp =>
      rcases multiset_cons_cases hT with ⟨rfl, _⟩ | ⟨R₁, hR₁, rfl⟩
      · exact (not_isPair_of_inert_lhs (by intro h; cases h) (by intro h; cases h) hp).elim
      · rcases multiset_cons_cases hR₁ with ⟨rfl, _⟩ | ⟨R₂, rfl, rfl⟩
        · exact (not_isPair_of_inert_lhs (by intro h; cases h) (by intro h; cases h) hp).elim
        · have hres := hstep_inner (Step.copy hp)
          simpa [Multiset.add_cons, Multiset.cons_swap] using hres

/-! ## Master Redex Expansion and All Six Structural Rules -/

/-- Master anti-reduction schema for non-address redex transactions `t`. -/
theorem sn_redex_expansion {t : Txn α Coin} {post : Multiset (Txn α Coin)}
    (hfire : ∀ {R T' : Multiset (Txn α Coin)}, Step (t ::ₘ R) T' →
      T' = post + R ∨ ∃ R', Step R R' ∧ T' = t ::ₘ R')
    {R : Multiset (Txn α Coin)} (hsn : Relation.SN Step (post + R)) :
    Relation.SN Step (t ::ₘ R) := by
  suffices ∀ M, Relation.SN Step M → ∀ R₀, M = post + R₀ → Relation.SN Step (t ::ₘ R₀) from
    this (post + R) hsn R rfl
  intro M hM
  induction hM with
  | intro M hacc ih =>
    intro R₀ rfl
    refine Acc.intro _ fun T' hstep ↦ ?_
    rcases hfire hstep with rfl | ⟨R', hR, rfl⟩
    · exact Acc.intro _ hacc
    · exact ih (post + R') (Step.add_left post hR) R' rfl

private theorem step_nonaddr_cases {t : Txn α Coin}
    (hno_addr : ∀ x : Addr α, t.lhs ≠ .addr x ∧ t.rhs ≠ .addr x)
    {R T' : Multiset (Txn α Coin)} (hstep : Step (t ::ₘ R) T') :
    (∃ U,
      ((∃ e₁ e₁' e₂ e₂', t.IsPair (.tensor e₁ e₁') (.parr e₂ e₂') ∧
          U = Txn.mk e₁ e₂ ::ₘ Txn.mk e₁' e₂' ::ₘ 0) ∨
        (∃ xs eL eR e' esL esR tsL tsR, t.IsPair (.choose xs eL esL tsL eR esR tsR) (.inl e') ∧
          xs.length = esL.length ∧
          U = Txn.mk eL e' ::ₘ (Multiset.ofList (tsL.map Txn.ofPair) +
            zipTxns (xs.map Expr.addr) esL)) ∨
        (∃ xs eL eR e' esL esR tsL tsR, t.IsPair (.choose xs eL esL tsL eR esR tsR) (.inr e') ∧
          xs.length = esR.length ∧
          U = Txn.mk eR e' ::ₘ (Multiset.ofList (tsR.map Txn.ofPair) +
            zipTxns (xs.map Expr.addr) esR)) ∨
        (∃ xs e e' es ts, t.IsPair (.bang xs e es ts) (.storage e') ∧
          xs.length = es.length ∧
          U = Txn.mk e e' ::ₘ (Multiset.ofList (ts.map Txn.ofPair) +
            zipTxns (xs.map Expr.addr) es)) ∨
        (∃ xs e es ts, t.IsPair (.bang xs e es ts) .disposal ∧
          U = Multiset.ofList (xs.map fun x ↦ Txn.mk (.addr x) .disposal)) ∨
        (∃ xs e e₁ e₂ es ts, t.IsPair (.bang xs e es ts) (.contract e₁ e₂) ∧
          U = Txn.mk ((Expr.bang xs e es ts).renameLeft) e₁ ::ₘ
            Txn.mk ((Expr.bang xs e es ts).renameRight) e₂ ::ₘ
            Multiset.ofList (xs.map fun x ↦
              Txn.mk (.addr x) (.contract (.addr x.left) (.addr x.right))))) ∧
      T' = U + R) ∨
    (∃ R', Step R R' ∧ T' = t ::ₘ R') := by
  generalize hS : t ::ₘ R = S at hstep
  cases hstep with
  | @transaction R₀ t₁ t₂ e₁ e₂ x hp₁ hp₂ =>
    rcases multiset_cons_cases hS with ⟨rfl, _⟩ | ⟨R₁, rfl, hR₀⟩
    · exfalso
      rcases Txn.isPair_iff.mp hp₁ with ⟨_, h⟩ | ⟨h, _⟩
      · exact (hno_addr x).2 h
      · exact (hno_addr x).1 h
    · rcases multiset_cons_cases hR₀.symm with ⟨rfl, rfl⟩ | ⟨R₂, rfl, rfl⟩
      · exfalso
        rcases Txn.isPair_iff.mp hp₂ with ⟨h, _⟩ | ⟨_, h⟩
        · exact (hno_addr x).1 h
        · exact (hno_addr x).2 h
      · exact Or.inr ⟨Txn.mk e₁ e₂ ::ₘ R₂, Step.transaction hp₁ hp₂, by simp [Multiset.cons_swap]⟩
  | @pair R₀ t₁ e₁ e₁' e₂ e₂' hp =>
    rcases multiset_cons_cases hS with ⟨rfl, rfl⟩ | ⟨R₁, rfl, rfl⟩
    · exact Or.inl ⟨_, Or.inl ⟨e₁, e₁', e₂, e₂', hp, rfl⟩, by simp⟩
    · exact Or.inr ⟨Txn.mk e₁ e₂ ::ₘ Txn.mk e₁' e₂' ::ₘ R₁, Step.pair hp,
        by simp [Multiset.cons_swap]⟩
  | @left R₀ t₁ xs eL eR e' esL esR tsL tsR hp hlen =>
    rcases multiset_cons_cases hS with ⟨rfl, rfl⟩ | ⟨R₁, rfl, rfl⟩
    · exact Or.inl ⟨_, Or.inr (Or.inl ⟨xs, eL, eR, e', esL, esR, tsL, tsR, hp, hlen, rfl⟩),
        by rw [Multiset.cons_add]⟩
    · exact Or.inr ⟨_, Step.left hp hlen, by simp [Multiset.add_cons, Multiset.cons_swap]⟩
  | @right R₀ t₁ xs eL eR e' esL esR tsL tsR hp hlen =>
    rcases multiset_cons_cases hS with ⟨rfl, rfl⟩ | ⟨R₁, rfl, rfl⟩
    · exact Or.inl ⟨_, Or.inr (Or.inr (Or.inl ⟨xs, eL, eR, e', esL, esR, tsL, tsR, hp, hlen, rfl⟩)),
        by rw [Multiset.cons_add]⟩
    · exact Or.inr ⟨_, Step.right hp hlen, by simp [Multiset.add_cons, Multiset.cons_swap]⟩
  | @read R₀ t₁ xs e e' es ts hp hlen =>
    rcases multiset_cons_cases hS with ⟨rfl, rfl⟩ | ⟨R₁, rfl, rfl⟩
    · exact Or.inl ⟨_, Or.inr (Or.inr (Or.inr (Or.inl ⟨xs, e, e', es, ts, hp, hlen, rfl⟩))),
        by rw [Multiset.cons_add]⟩
    · exact Or.inr ⟨_, Step.read hp hlen, by simp [Multiset.add_cons, Multiset.cons_swap]⟩
  | @dispose R₀ t₁ xs e es ts hp =>
    rcases multiset_cons_cases hS with ⟨rfl, rfl⟩ | ⟨R₁, rfl, rfl⟩
    · exact Or.inl ⟨_, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨xs, e, es, ts, hp, rfl⟩)))), rfl⟩
    · exact Or.inr ⟨_, Step.dispose hp, by simp [Multiset.add_cons]⟩
  | @copy R₀ t₁ xs e e₁ e₂ es ts hp =>
    rcases multiset_cons_cases hS with ⟨rfl, rfl⟩ | ⟨R₁, rfl, rfl⟩
    · exact Or.inl ⟨_, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨xs, e, e₁, e₂, es, ts, hp, rfl⟩)))),
        by rw [Multiset.cons_add, Multiset.cons_add]⟩
    · exact Or.inr ⟨_, Step.copy hp, by simp [Multiset.add_cons, Multiset.cons_swap]⟩

/-- `[Pair]` anti-reduction expansion. -/
theorem sn_pair_expansion {e₁ e₁' e₂ e₂' : Expr α Coin} {R : Multiset (Txn α Coin)}
    (hsn : Relation.SN Step (Txn.mk e₁ e₂ ::ₘ Txn.mk e₁' e₂' ::ₘ R)) :
    Relation.SN Step (Txn.mk (.tensor e₁ e₁') (.parr e₂ e₂') ::ₘ R) := by
  refine sn_redex_expansion (post := Txn.mk e₁ e₂ ::ₘ Txn.mk e₁' e₂' ::ₘ 0) ?_ (by simpa using hsn)
  intro R₀ T' hstep
  rcases step_nonaddr_cases (fun _ ↦ ⟨(by intro h; cases h), (by intro h; cases h)⟩) hstep with
    ⟨U, hU, rfl⟩ | hR
  · left
    rcases hU with ⟨a₁, a₁', a₂, a₂', hp, rfl⟩ | ⟨_, _, _, _, _, _, _, _, hp, _, _⟩ |
      ⟨_, _, _, _, _, _, _, _, hp, _, _⟩ | ⟨_, _, _, _, _, hp, _, _⟩ |
      ⟨_, _, _, _, hp, _⟩ | ⟨_, _, _, _, _, _, hp, _⟩
    · rcases Txn.isPair_iff.mp hp with ⟨h1, h2⟩ | ⟨h1, _⟩
      · cases h1; cases h2; rfl
      · cases h1
    · rcases Txn.isPair_iff.mp hp with ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
    · rcases Txn.isPair_iff.mp hp with ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
    · rcases Txn.isPair_iff.mp hp with ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
    · rcases Txn.isPair_iff.mp hp with ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
    · rcases Txn.isPair_iff.mp hp with ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
  · exact Or.inr hR

/-- `[Left]` anti-reduction expansion. -/
theorem sn_left_expansion {xs : List (Addr α)} {eL eR e' : Expr α Coin}
    {esL esR : List (Expr α Coin)} {tsL tsR : List (Expr α Coin × Expr α Coin)}
    {R : Multiset (Txn α Coin)}
    (hsn : Relation.SN Step (Txn.mk eL e' ::ₘ
      (Multiset.ofList (tsL.map Txn.ofPair) + zipTxns (xs.map Expr.addr) esL + R))) :
    Relation.SN Step (Txn.mk (.choose xs eL esL tsL eR esR tsR) (.inl e') ::ₘ R) := by
  refine sn_redex_expansion
    (post := Txn.mk eL e' ::ₘ (Multiset.ofList (tsL.map Txn.ofPair) +
      zipTxns (xs.map Expr.addr) esL)) ?_ (by rw [Multiset.cons_add]; exact hsn)
  intro R₀ T' hstep
  rcases step_nonaddr_cases (fun _ ↦ ⟨(by intro h; cases h), (by intro h; cases h)⟩) hstep with
    ⟨U, hU, rfl⟩ | hR
  · left
    rcases hU with ⟨_, _, _, _, hp, _⟩ | ⟨_, _, _, _, _, _, _, _, hp, _, rfl⟩ |
      ⟨_, _, _, _, _, _, _, _, hp, _, _⟩ | ⟨_, _, _, _, _, hp, _, _⟩ |
      ⟨_, _, _, _, hp, _⟩ | ⟨_, _, _, _, _, _, hp, _⟩
    · rcases Txn.isPair_iff.mp hp with ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
    · rcases Txn.isPair_iff.mp hp with ⟨h1, h2⟩ | ⟨h1, _⟩
      · cases h1; cases h2; rfl
      · cases h1
    · rcases Txn.isPair_iff.mp hp with ⟨_, h⟩ | ⟨h, _⟩ <;> cases h
    · rcases Txn.isPair_iff.mp hp with ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
    · rcases Txn.isPair_iff.mp hp with ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
    · rcases Txn.isPair_iff.mp hp with ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
  · exact Or.inr hR

/-- `[Right]` anti-reduction expansion. -/
theorem sn_right_expansion {xs : List (Addr α)} {eL eR e' : Expr α Coin}
    {esL esR : List (Expr α Coin)} {tsL tsR : List (Expr α Coin × Expr α Coin)}
    {R : Multiset (Txn α Coin)}
    (hsn : Relation.SN Step (Txn.mk eR e' ::ₘ
      (Multiset.ofList (tsR.map Txn.ofPair) + zipTxns (xs.map Expr.addr) esR + R))) :
    Relation.SN Step (Txn.mk (.choose xs eL esL tsL eR esR tsR) (.inr e') ::ₘ R) := by
  refine sn_redex_expansion
    (post := Txn.mk eR e' ::ₘ (Multiset.ofList (tsR.map Txn.ofPair) +
      zipTxns (xs.map Expr.addr) esR)) ?_ (by rw [Multiset.cons_add]; exact hsn)
  intro R₀ T' hstep
  rcases step_nonaddr_cases (fun _ ↦ ⟨(by intro h; cases h), (by intro h; cases h)⟩) hstep with
    ⟨U, hU, rfl⟩ | hR
  · left
    rcases hU with ⟨_, _, _, _, hp, _⟩ | ⟨_, _, _, _, _, _, _, _, hp, _, _⟩ |
      ⟨_, _, _, _, _, _, _, _, hp, _, rfl⟩ | ⟨_, _, _, _, _, hp, _, _⟩ |
      ⟨_, _, _, _, hp, _⟩ | ⟨_, _, _, _, _, _, hp, _⟩
    · rcases Txn.isPair_iff.mp hp with ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
    · rcases Txn.isPair_iff.mp hp with ⟨_, h⟩ | ⟨h, _⟩ <;> cases h
    · rcases Txn.isPair_iff.mp hp with ⟨h1, h2⟩ | ⟨h1, _⟩
      · cases h1; cases h2; rfl
      · cases h1
    · rcases Txn.isPair_iff.mp hp with ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
    · rcases Txn.isPair_iff.mp hp with ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
    · rcases Txn.isPair_iff.mp hp with ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
  · exact Or.inr hR

/-- `[Read]` anti-reduction expansion. -/
theorem sn_read_expansion {xs : List (Addr α)} {e e' : Expr α Coin}
    {es : List (Expr α Coin)} {ts : List (Expr α Coin × Expr α Coin)}
    {R : Multiset (Txn α Coin)}
    (hsn : Relation.SN Step (Txn.mk e e' ::ₘ
      (Multiset.ofList (ts.map Txn.ofPair) + zipTxns (xs.map Expr.addr) es + R))) :
    Relation.SN Step (Txn.mk (.bang xs e es ts) (.storage e') ::ₘ R) := by
  refine sn_redex_expansion
    (post := Txn.mk e e' ::ₘ (Multiset.ofList (ts.map Txn.ofPair) +
      zipTxns (xs.map Expr.addr) es)) ?_ (by rw [Multiset.cons_add]; exact hsn)
  intro R₀ T' hstep
  rcases step_nonaddr_cases (fun _ ↦ ⟨(by intro h; cases h), (by intro h; cases h)⟩) hstep with
    ⟨U, hU, rfl⟩ | hR
  · left
    rcases hU with ⟨_, _, _, _, hp, _⟩ | ⟨_, _, _, _, _, _, _, _, hp, _, _⟩ |
      ⟨_, _, _, _, _, _, _, _, hp, _, _⟩ | ⟨_, _, _, _, _, hp, _, rfl⟩ |
      ⟨_, _, _, _, hp, _⟩ | ⟨_, _, _, _, _, _, hp, _⟩
    · rcases Txn.isPair_iff.mp hp with ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
    · rcases Txn.isPair_iff.mp hp with ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
    · rcases Txn.isPair_iff.mp hp with ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
    · rcases Txn.isPair_iff.mp hp with ⟨h1, h2⟩ | ⟨h1, _⟩
      · cases h1; cases h2; rfl
      · cases h1
    · rcases Txn.isPair_iff.mp hp with ⟨_, h⟩ | ⟨h, _⟩ <;> cases h
    · rcases Txn.isPair_iff.mp hp with ⟨_, h⟩ | ⟨h, _⟩ <;> cases h
  · exact Or.inr hR

/-- `[Dispose]` anti-reduction expansion. -/
theorem sn_dispose_expansion {xs : List (Addr α)} {e : Expr α Coin}
    {es : List (Expr α Coin)} {ts : List (Expr α Coin × Expr α Coin)}
    {R : Multiset (Txn α Coin)}
    (hsn : Relation.SN Step (Multiset.ofList (xs.map fun x ↦ Txn.mk (.addr x) .disposal) + R)) :
    Relation.SN Step (Txn.mk (.bang xs e es ts) .disposal ::ₘ R) := by
  refine sn_redex_expansion
    (post := Multiset.ofList (xs.map fun x ↦ Txn.mk (.addr x) .disposal)) ?_ hsn
  intro R₀ T' hstep
  rcases step_nonaddr_cases (fun _ ↦ ⟨(by intro h; cases h), (by intro h; cases h)⟩) hstep with
    ⟨U, hU, rfl⟩ | hR
  · left
    rcases hU with ⟨_, _, _, _, hp, _⟩ | ⟨_, _, _, _, _, _, _, _, hp, _, _⟩ |
      ⟨_, _, _, _, _, _, _, _, hp, _, _⟩ | ⟨_, _, _, _, _, hp, _, _⟩ |
      ⟨_, _, _, _, hp, rfl⟩ | ⟨_, _, _, _, _, _, hp, _⟩
    · rcases Txn.isPair_iff.mp hp with ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
    · rcases Txn.isPair_iff.mp hp with ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
    · rcases Txn.isPair_iff.mp hp with ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
    · rcases Txn.isPair_iff.mp hp with ⟨_, h⟩ | ⟨h, _⟩ <;> cases h
    · rcases Txn.isPair_iff.mp hp with ⟨h1, _⟩ | ⟨h1, _⟩
      · cases h1; rfl
      · cases h1
    · rcases Txn.isPair_iff.mp hp with ⟨_, h⟩ | ⟨h, _⟩ <;> cases h
  · exact Or.inr hR

/-- `[Copy]` anti-reduction expansion. -/
theorem sn_copy_expansion {xs : List (Addr α)} {e e₁ e₂ : Expr α Coin}
    {es : List (Expr α Coin)} {ts : List (Expr α Coin × Expr α Coin)}
    {R : Multiset (Txn α Coin)}
    (hsn : Relation.SN Step (Txn.mk ((Expr.bang xs e es ts).renameLeft) e₁ ::ₘ
      Txn.mk ((Expr.bang xs e es ts).renameRight) e₂ ::ₘ
      (Multiset.ofList (xs.map fun x ↦
        Txn.mk (.addr x) (.contract (.addr x.left) (.addr x.right))) + R))) :
    Relation.SN Step (Txn.mk (.bang xs e es ts) (.contract e₁ e₂) ::ₘ R) := by
  refine sn_redex_expansion
    (post := Txn.mk ((Expr.bang xs e es ts).renameLeft) e₁ ::ₘ
      Txn.mk ((Expr.bang xs e es ts).renameRight) e₂ ::ₘ
      Multiset.ofList (xs.map fun x ↦
        Txn.mk (.addr x) (.contract (.addr x.left) (.addr x.right))))
    ?_ (by rw [Multiset.cons_add, Multiset.cons_add]; exact hsn)
  intro R₀ T' hstep
  rcases step_nonaddr_cases (fun _ ↦ ⟨(by intro h; cases h), (by intro h; cases h)⟩) hstep with
    ⟨U, hU, rfl⟩ | hR
  · left
    rcases hU with ⟨_, _, _, _, hp, _⟩ | ⟨_, _, _, _, _, _, _, _, hp, _, _⟩ |
      ⟨_, _, _, _, _, _, _, _, hp, _, _⟩ | ⟨_, _, _, _, _, hp, _, _⟩ |
      ⟨_, _, _, _, hp, _⟩ | ⟨_, _, _, _, _, _, hp, rfl⟩
    · rcases Txn.isPair_iff.mp hp with ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
    · rcases Txn.isPair_iff.mp hp with ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
    · rcases Txn.isPair_iff.mp hp with ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
    · rcases Txn.isPair_iff.mp hp with ⟨_, h⟩ | ⟨h, _⟩ <;> cases h
    · rcases Txn.isPair_iff.mp hp with ⟨_, h⟩ | ⟨h, _⟩ <;> cases h
    · rcases Txn.isPair_iff.mp hp with ⟨h1, h2⟩ | ⟨h1, _⟩
      · cases h1; cases h2; rfl
      · cases h1
  · exact Or.inr hR

end StepInversion

end Papers.arxiv_1506_01001
