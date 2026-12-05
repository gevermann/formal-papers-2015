module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cheng Wang, Carole Delporte-Gallet, Hugues
   Fauconnier, Rachid Guerraoui, Anne-Marie Kermarrec, "Beyond One Third Byzantine Failures",
   arXiv:1511.08232, https://arxiv.org/abs/1511.08232. Original paper copyright (c) 2015 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1511_08232.Defs
import Mathlib.Tactic.Linarith

/-!
# Byzantine Agreement with Signed Messages (Section 4 & Appendix B)

Formalizes the signed-message model, Algorithm `SBA++` (Algorithms 4 and 6, `algo-sba1` /
`algo-sba`), the sufficiency lemma (Appendix B, `main.tex:1141-1175`), and the tight
resilience characterization Theorem 3 / Appendix B Theorem (`thm-sba` / `thm-app-sba`,
`main.tex:819-822, 1115-1207`) of Wang, Delporte-Gallet, Fauconnier, Guerraoui, and Kermarrec,
*"Beyond One Third Byzantine Failures"* (`arXiv:1511.08232`), under standard Lean axioms.

## Main definitions

* `Papers.arxiv_1511_08232.SignedScenario`, `Papers.arxiv_1511_08232.SignedView`,
  `Papers.arxiv_1511_08232.SignedAlgorithm`: `Option V`-valued full-information signed-message
  scenarios (`some v` for authentic signed values, `none` for forged/corrupted `⊥` messages).
* `Papers.arxiv_1511_08232.IsSignedScenarioWith`: admissibility predicate encoding the
  `(n, m, d, b)` fault bounds together with unforgeability of non-Byzantine signatures
  (`main.tex:750-753, 1104-1112`).
* `Papers.arxiv_1511_08232.SolvesSignedBA`, `Papers.arxiv_1511_08232.SolvableSignedBA`:
  signed-message Byzantine agreement specification.
* `Papers.arxiv_1511_08232.sbaCollected`, `Papers.arxiv_1511_08232.sbaPlusPlus`:
  Algorithm `SBA++` (`b + 2` rounds).

## Main results

* `Papers.arxiv_1511_08232.solvesSignedBA_sbaPlusPlus`: `SBA++` solves signed Byzantine
  agreement in `b + 2` rounds whenever `m + d + b < n` (including the all-Byzantine-prefix
  relay case of length `b + 1`).
* `Papers.arxiv_1511_08232.not_solvesSignedBA_of_le`: impossibility whenever `m, d ≥ 1`,
  `n ≥ 2`, and `n ≤ m + d + b`.
* `Papers.arxiv_1511_08232.solvableSignedBA_iff`: **Theorem 3 (`thm-sba` / `thm-app-sba`)** —
  for `m, d ≥ 1`, `n ≥ 2`, and `[Nontrivial V]`, signed Byzantine agreement is solvable in an
  `(n, m, d, b)`-system if and only if `m + d + b < n`.
-/

public section

namespace Papers.arxiv_1511_08232

open Finset

/-! ### Signed-message scenarios and Byzantine agreement specification -/

/-- A signed-message scenario assigns `some v` (authentic signed value `v`) or `none` (forged or
corrupted signature `⊥`) to every path suffix `u : List P` (representing `p₀ :: u`). -/
abbrev SignedScenario (P V : Type*) := Scenario P (Option V)

/-- A `k`-round signed-message view of a process. -/
abbrev SignedView (P V : Type*) (k : ℕ) := View P (Option V) k

/-- A `k`-round signed-message Byzantine agreement algorithm. -/
abbrev SignedAlgorithm (P V : Type*) (k : ℕ) := P → SignedView P V k → V

/-- Admissibility of a `k`-round signed-message scenario for an `(n, m, d, b)`-system
(`sec-signed`, `main.tex:750-753`; `app-sba`, `main.tex:1104-1112`). -/
structure IsSignedScenarioWith {P V : Type*} (p₀ : P) (m d b k : ℕ) (B D : Finset P)
    (σ : SignedScenario P V) : Prop where
  /-- Standard `(n, m, d, b)` relay admissibility on `Option V`. -/
  base : IsScenarioWith p₀ m d b k B D σ
  /-- A non-Byzantine transmitter starts with an authentic value `some v₀`. -/
  root_authentic : p₀ ∉ B → (σ []).isSome
  /-- Unforgeability (`main.tex:1105-1112`): if `p_j = lastProc p₀ u₁` along `u = u₁ ++ u₂` is
  non-Byzantine, then `σ(p₀…p_i q)` either equals `σ(p₀…p_j)` or is detected as forged (`none`). -/
  unforgeable : ∀ (u₁ u₂ : List P) (q : P), (u₁ ++ u₂).length < k →
    lastProc p₀ u₁ ∉ B → σ ((u₁ ++ u₂) ++ [q]) = σ u₁ ∨ σ ((u₁ ++ u₂) ++ [q]) = none

/-- A `k`-round signed-message algorithm `F` solves Byzantine agreement for `(n, m, d, b)` if
Validity and Agreement hold on all admissible `k`-round signed-message scenarios. -/
structure SolvesSignedBA {P V : Type*} (p₀ : P) (m d b k : ℕ) (F : SignedAlgorithm P V k) : Prop
    where
  /-- Validity: if `p₀ ∉ B` and `σ [] = some v₀`, every non-Byzantine `p ∉ B` outputs `v₀`. -/
  validity : ∀ (σ : SignedScenario P V) (B D : Finset P) (v₀ : V),
    IsSignedScenarioWith p₀ m d b k B D σ → p₀ ∉ B → σ [] = some v₀ →
    ∀ p ∉ B, F p (viewOf σ k p) = v₀
  /-- Agreement: any two non-Byzantine processes `p, q ∉ B` produce the same output. -/
  agreement : ∀ (σ : SignedScenario P V) (B D : Finset P),
    IsSignedScenarioWith p₀ m d b k B D σ → ∀ p ∉ B, ∀ q ∉ B,
      F p (viewOf σ k p) = F q (viewOf σ k q)

/-- Signed-message Byzantine agreement is solvable in an `(n, m, d, b)`-system if some
finite-round signed algorithm solves it. -/
@[expose] def SolvableSignedBA (P V : Type*) (p₀ : P) (m d b : ℕ) : Prop :=
  ∃ (k : ℕ) (F : SignedAlgorithm P V k), SolvesSignedBA p₀ m d b k F

/-! ### Algorithm `SBA++` (Algorithms 4 and 6, `algo-sba1` / `algo-sba`) -/

section SBAPlusPlus

variable {P V : Type*}

/-- The set `S_p` of authentic values collected by process `p` in Line 2 of `SBA++` across all
duplicate-free strings `p₀ :: u` of length `≤ b + 2` (i.e. `u.length < b + 2`). -/
def sbaCollected (p₀ : P) (b : ℕ) (v : SignedView P V (b + 2)) : Set V :=
  { x : V | ∃ (u : List P) (hu : u.length < b + 2), (p₀ :: u).Nodup ∧ v u hu = some x }

/-- Deterministic decision function on a set of collected authentic values: outputs `v₀` whenever
`S = {v₀}` and `bot` otherwise (matching Line 3 of `SBA++`: majority of a singleton is its sole
element, and equal sets yield equal outputs). -/
noncomputable def sbaDecide (bot : V) (S : Set V) : V := by
  classical
  exact if h : ∃ v₀ : V, S = {v₀} then h.choose else bot

/-- **Algorithm `SBA++`** (`algo-sba1`, `main.tex:758-777`; `algo-sba`, `main.tex:1120-1139`):
collects authentic values over duplicate-free paths `p₀ :: u` of length `≤ b + 2` (`b + 2` rounds)
and applies `sbaDecide`. -/
noncomputable def sbaPlusPlus (bot : V) (p₀ : P) (b : ℕ) : SignedAlgorithm P V (b + 2) :=
  fun _ v ↦ sbaDecide bot (sbaCollected p₀ b v)

private lemma sbaDecide_singleton {bot : V} (v₀ : V) : sbaDecide bot {v₀} = v₀ := by
  unfold sbaDecide
  split_ifs with hex
  · exact (Set.singleton_eq_singleton_iff.mp hex.choose_spec).symm
  · exact absurd ⟨v₀, rfl⟩ hex

private lemma exists_correct_outside [Fintype P] {m d b : ℕ} {B D T : Finset P}
    (hB : B.card ≤ b) (hD : D.card ≤ m) (hT : T.card ≤ d)
    (hn : m + d + b < Fintype.card P) :
    ∃ q : P, q ∉ B ∧ q ∉ D ∧ q ∉ T := by
  classical
  have hcard : (B ∪ D ∪ T).card < (Finset.univ : Finset P).card := by
    have h1 := Finset.card_union_le (B ∪ D) T
    have h2 := Finset.card_union_le B D
    rw [Finset.card_univ]
    omega
  obtain ⟨q, -, hq⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  simp only [Finset.mem_union, not_or] at hq
  exact ⟨q, hq.1.1, hq.1.2, hq.2⟩

private lemma exists_first_nonByz {p₀ : P} {B : Finset P} (hp₀ : p₀ ∈ B) :
    ∀ (u : List P), (∃ z ∈ u, z ∉ B) →
      ∃ u₁ u₂ : List P, u = u₁ ++ u₂ ∧ lastProc p₀ u₁ ∉ B ∧
        ∀ z ∈ u₁.dropLast, z ∈ B := by
  intro u
  induction u with
  | nil => rintro ⟨_, h, _⟩; simp at h
  | cons a tl ih =>
    intro hex
    by_cases ha : a ∈ B
    · have htl : ∃ z ∈ tl, z ∉ B := by
        obtain ⟨z, hz, hzB⟩ := hex
        rcases List.mem_cons.mp hz with rfl | hztl
        · exact absurd ha hzB
        · exact ⟨z, hztl, hzB⟩
      obtain ⟨u₁, u₂, hEq, hlast, hall⟩ := ih htl
      have hu₁ne : u₁ ≠ [] := by
        intro hnil
        subst hnil
        exact hlast (by simpa using hp₀)
      refine ⟨a :: u₁, u₂, by simp [hEq], ?_, ?_⟩
      · cases u₁ with
        | nil => exact absurd rfl hu₁ne
        | cons b bs => simpa using hlast
      · intro z hz
        rw [List.dropLast_cons_of_ne_nil hu₁ne] at hz
        rcases List.mem_cons.mp hz with rfl | hzt
        · exact ha
        · exact hall z hzt
    · exact ⟨[a], tl, rfl, by simpa using ha, fun _ h ↦ by simp at h⟩

private lemma sbaCollected_subset [Fintype P] {p₀ : P} {m d b : ℕ} {B D : Finset P}
    {σ : SignedScenario P V} (hσ : IsSignedScenarioWith p₀ m d b (b + 2) B D σ)
    (hn : m + d + b < Fintype.card P) (hp₀B : p₀ ∈ B)
    {p p' : P} (hpB : p ∉ B) :
    sbaCollected p₀ b (viewOf σ (b + 2) p) ⊆ sbaCollected p₀ b (viewOf σ (b + 2) p') := by
  classical
  intro x ⟨u, hu, hnodup, hval⟩
  change σ (u ++ [p]) = some x at hval
  by_cases hex : ∃ z ∈ u, z ∉ B
  · obtain ⟨u₁, u₂, rfl, hlast, hall⟩ := exists_first_nonByz hp₀B u hex
    have hu₁ne : u₁ ≠ [] := by
      intro hnil
      subst hnil
      exact hlast (by simpa using hp₀B)
    have hnodup₁ : (p₀ :: u₁).Nodup := by
      have : p₀ :: (u₁ ++ u₂) = (p₀ :: u₁) ++ u₂ := rfl
      rw [this] at hnodup
      exact (List.nodup_append.mp hnodup).1
    have hpref_sub : (p₀ :: u₁.dropLast).toFinset ⊆ B := by
      intro z hz
      simp only [List.mem_toFinset, List.mem_cons] at hz
      rcases hz with rfl | hz'
      · exact hp₀B
      · exact hall z hz'
    have hpref_nodup : (p₀ :: u₁.dropLast).Nodup := by
      obtain ⟨w, a, hw⟩ := List.eq_nil_or_concat u₁ |>.resolve_left hu₁ne
      rw [List.concat_eq_append] at hw
      rw [hw] at hnodup₁ ⊢
      simp only [List.dropLast_append_of_ne_nil (List.cons_ne_nil a []),
        List.dropLast_singleton, List.append_nil]
      have : p₀ :: (w ++ [a]) = (p₀ :: w) ++ [a] := rfl
      rw [this] at hnodup₁
      exact (List.nodup_append.mp hnodup₁).1
    have hu₁_len : u₁.length ≤ b := by
      have hcard1 : (p₀ :: u₁.dropLast).toFinset.card = (p₀ :: u₁.dropLast).length :=
        List.toFinset_card_of_nodup hpref_nodup
      have hcard2 := Finset.card_le_card hpref_sub
      have hB := hσ.base.card_B
      have hdrop : u₁.dropLast.length = u₁.length - 1 := List.length_dropLast
      have hpos : 1 ≤ u₁.length := List.length_pos_of_ne_nil hu₁ne
      simp only [List.length_cons] at hcard1
      omega
    have hσu₁ : σ u₁ = some x := by
      rcases hσ.unforgeable u₁ u₂ p hu hlast with heq | hnone
      · exact heq.symm.trans hval
      · rw [hval] at hnone
        cases hnone
    by_cases hlD : lastProc p₀ u₁ ∈ D
    · obtain ⟨T, hT, hrel⟩ := hσ.base.partial_honest (lastProc p₀ u₁) hlD u₁.length (by omega)
      obtain ⟨q, hqB, hqD, hqT⟩ := exists_correct_outside hσ.base.card_B hσ.base.card_D hT hn
      have hq_not_u₁ : q ∉ p₀ :: u₁ := by
        obtain ⟨w, a, hw⟩ := List.eq_nil_or_concat u₁ |>.resolve_left hu₁ne
        rw [List.concat_eq_append] at hw
        have ha : a = lastProc p₀ u₁ := by simp [hw]
        rw [hw]
        intro hmem
        simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | hzw | rfl
        · exact hqB hp₀B
        · have hzw' : q ∈ u₁.dropLast := by
            rw [hw]
            simpa [List.dropLast_append_of_ne_nil (List.cons_ne_nil a [])] using hzw
          exact hqB (hall q hzw')
        · exact hqD (ha ▸ hlD)
      have hnodup_q : (p₀ :: (u₁ ++ [q])).Nodup := by
        have : p₀ :: (u₁ ++ [q]) = (p₀ :: u₁) ++ [q] := rfl
        rw [this, List.nodup_append]
        refine ⟨hnodup₁, List.nodup_singleton q, fun a ha b hb ↦ ?_⟩
        rw [List.mem_singleton.mp hb]
        exact fun hEq ↦ hq_not_u₁ (hEq ▸ ha)
      have hstep1 : σ (u₁ ++ [q]) = some x := (hrel u₁ rfl rfl q hqT).trans hσu₁
      have hstep2 : σ ((u₁ ++ [q]) ++ [p']) = some x :=
        (hσ.base.correct_honest (u₁ ++ [q]) (by simp; omega)
          (by simpa using hqB) (by simpa using hqD) p').trans hstep1
      exact ⟨u₁ ++ [q], by simp; omega, hnodup_q, hstep2⟩
    · have hstep : σ (u₁ ++ [p']) = some x :=
        (hσ.base.correct_honest u₁ (by omega) hlast hlD p').trans hσu₁
      exact ⟨u₁, by omega, hnodup₁, hstep⟩
  · push Not at hex
    have hallB : (p₀ :: u).toFinset ⊆ B := by
      intro z hz
      simp only [List.mem_toFinset, List.mem_cons] at hz
      rcases hz with rfl | hzu
      · exact hp₀B
      · exact hex z hzu
    have hu_len : u.length + 1 ≤ b := by
      have h1 : (p₀ :: u).toFinset.card = (p₀ :: u).length := List.toFinset_card_of_nodup hnodup
      have h2 := Finset.card_le_card hallB
      have hB := hσ.base.card_B
      simp only [List.length_cons] at h1
      omega
    have hp_not_u : p ∉ p₀ :: u := fun hmem ↦ hpB (hallB (List.mem_toFinset.mpr hmem))
    have hnodup_p : (p₀ :: (u ++ [p])).Nodup := by
      have : p₀ :: (u ++ [p]) = (p₀ :: u) ++ [p] := rfl
      rw [this, List.nodup_append]
      refine ⟨hnodup, List.nodup_singleton p, fun a ha b hb ↦ ?_⟩
      rw [List.mem_singleton.mp hb]
      exact fun hEq ↦ hp_not_u (hEq ▸ ha)
    by_cases hpD : p ∈ D
    · obtain ⟨T, hT, hrel⟩ := hσ.base.partial_honest p hpD (u ++ [p]).length (by simp; omega)
      obtain ⟨q, hqB, hqD, hqT⟩ := exists_correct_outside hσ.base.card_B hσ.base.card_D hT hn
      have hq_not_up : q ∉ p₀ :: (u ++ [p]) := by
        intro hmem
        simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | hzu | rfl
        · exact hqB hp₀B
        · exact hqB (hex q hzu)
        · exact hqD hpD
      have hnodup_pq : (p₀ :: (u ++ [p] ++ [q])).Nodup := by
        have : p₀ :: (u ++ [p] ++ [q]) = (p₀ :: (u ++ [p])) ++ [q] := rfl
        rw [this, List.nodup_append]
        refine ⟨hnodup_p, List.nodup_singleton q, fun a ha b hb ↦ ?_⟩
        rw [List.mem_singleton.mp hb]
        exact fun hEq ↦ hq_not_up (hEq ▸ ha)
      have hstep1 : σ ((u ++ [p]) ++ [q]) = some x :=
        (hrel (u ++ [p]) rfl (by simp) q hqT).trans hval
      have hstep2 : σ ((u ++ [p] ++ [q]) ++ [p']) = some x :=
        (hσ.base.correct_honest (u ++ [p] ++ [q]) (by simp; omega)
          (by simpa using hqB) (by simpa using hqD) p').trans hstep1
      exact ⟨u ++ [p] ++ [q], by simp; omega, hnodup_pq, hstep2⟩
    · have hstep : σ ((u ++ [p]) ++ [p']) = some x :=
        (hσ.base.correct_honest (u ++ [p]) (by simp; omega)
          (by simpa using hpB) (by simpa using hpD) p').trans hval
      exact ⟨u ++ [p], by simp; omega, hnodup_p, hstep⟩

/-- **Appendix B Lemma (`main.tex:1141-1175`)**: Algorithm `SBA++` solves signed-message
Byzantine agreement in `b + 2` rounds whenever `m + d + b < n`. -/
theorem solvesSignedBA_sbaPlusPlus [Fintype P] {bot : V} {p₀ : P} {m d b : ℕ}
    (hn : m + d + b < Fintype.card P) :
    SolvesSignedBA p₀ m d b (b + 2) (sbaPlusPlus bot p₀ b) := by
  classical
  have hvalid : ∀ (σ : SignedScenario P V) (B D : Finset P) (v₀ : V),
      IsSignedScenarioWith p₀ m d b (b + 2) B D σ → p₀ ∉ B → σ [] = some v₀ →
      ∀ p : P, sbaCollected p₀ b (viewOf σ (b + 2) p) = {v₀} := by
    intro σ B D v₀ hσ hp₀ hroot p
    ext x
    simp only [Set.mem_singleton_iff]
    constructor
    · rintro ⟨u, hu, -, hval⟩
      change σ (u ++ [p]) = some x at hval
      rcases hσ.unforgeable [] u p (by simpa using hu) (by simpa using hp₀) with
        heq | hnone
      · rw [List.nil_append] at heq
        exact Option.some.inj (hval.symm.trans (heq.trans hroot))
      · rw [List.nil_append] at hnone
        rw [hval] at hnone
        cases hnone
    · intro hx
      subst hx
      by_cases hp₀D : p₀ ∈ D
      · obtain ⟨T, hT, hrel⟩ := hσ.base.partial_honest p₀ hp₀D 0 (by omega)
        obtain ⟨q, hqB, hqD, hqT⟩ := exists_correct_outside hσ.base.card_B hσ.base.card_D hT hn
        have hqp₀ : q ≠ p₀ := fun hEq ↦ hqD (hEq ▸ hp₀D)
        have hstep1 : σ [q] = some x := by
          simpa using (hrel [] rfl rfl q hqT).trans hroot
        have hstep2 : σ ([q] ++ [p]) = some x :=
          (hσ.base.correct_honest [q] (by simp) (by simpa using hqB)
            (by simpa using hqD) p).trans hstep1
        exact ⟨[q], by simp, by simp [hqp₀.symm], hstep2⟩
      · have hstep : σ ([] ++ [p]) = some x :=
          (hσ.base.correct_honest [] (by simp) (by simpa using hp₀)
            (by simpa using hp₀D) p).trans hroot
        exact ⟨[], by simp, List.nodup_singleton p₀, hstep⟩
  refine ⟨?_, ?_⟩
  · intro σ B D v₀ hσ hp₀ hroot p _
    simp only [sbaPlusPlus, hvalid σ B D v₀ hσ hp₀ hroot p, sbaDecide_singleton]
  · intro σ B D hσ p hpB q hqB
    by_cases hp₀B : p₀ ∈ B
    · have hEq : sbaCollected p₀ b (viewOf σ (b + 2) p) =
          sbaCollected p₀ b (viewOf σ (b + 2) q) :=
        Set.Subset.antisymm (sbaCollected_subset hσ hn hp₀B hpB)
          (sbaCollected_subset hσ hn hp₀B hqB)
      simp only [sbaPlusPlus, hEq]
    · obtain ⟨v₀, hv₀⟩ := Option.isSome_iff_exists.mp (hσ.root_authentic hp₀B)
      simp only [sbaPlusPlus, hvalid σ B D v₀ hσ hp₀B hv₀ p, hvalid σ B D v₀ hσ hp₀B hv₀ q]

end SBAPlusPlus

/-! ### Signed-message impossibility (`n ≤ m + d + b`) and Theorem 3 (`thm-sba`) -/

section SignedLowerBound

private def foldOpt {P V : Type*} (step : P → P → Option V → Option V) :
    P → Option V → List P → Option V
  | _, val, [] => val
  | x, val, q :: rest => foldOpt step q (step x q val) rest

private lemma foldOpt_append_singleton {P V : Type*} (step : P → P → Option V → Option V) :
    ∀ (u : List P) (x : P) (val : Option V) (q : P),
      foldOpt step x val (u ++ [q]) = step (lastProc x u) q (foldOpt step x val u)
  | [], _, _, _ => rfl
  | a :: rest, x, val, q => by
    simp only [List.cons_append, foldOpt]
    rw [foldOpt_append_singleton step rest a (step x a val) q]
    simp

private lemma foldOpt_eq_some_or_none {P V : Type*} (G I : Finset P) [DecidablePred (· ∈ G)]
    [DecidablePred (· ∈ I)] (v : V) :
    ∀ (u : List P) (x : P) (val : Option V),
      (val = some v ∨ val = none) →
      foldOpt (fun a b cur ↦ if a ∈ G then if b ∈ I then none else cur else none) x val u =
        some v ∨
      foldOpt (fun a b cur ↦ if a ∈ G then if b ∈ I then none else cur else none) x val u =
        none
  | [], _, _, h => h
  | a :: rest, x, val, h => by
    refine foldOpt_eq_some_or_none G I v rest a _ ?_
    dsimp only
    split_ifs <;> simp [h]

private lemma foldOpt_none_preserved {P V : Type*} (G I : Finset P) [DecidablePred (· ∈ G)]
    [DecidablePred (· ∈ I)] :
    ∀ (u : List P) (x : P),
      foldOpt (fun a b (cur : Option V) ↦ if a ∈ G then if b ∈ I then none else cur else none)
        x none u = none
  | [], _ => rfl
  | a :: rest, x => by
    simp only [foldOpt]
    split_ifs <;> exact foldOpt_none_preserved G I rest a

private lemma foldOpt_append_eq {P V : Type*} (step : P → P → Option V → Option V) :
    ∀ (u₁ u₂ : List P) (x : P) (val : Option V),
      foldOpt step x val (u₁ ++ u₂) = foldOpt step (lastProc x u₁) (foldOpt step x val u₁) u₂
  | [], _, _, _ => rfl
  | a :: rest, u₂, x, val => by
    simp only [List.cons_append, foldOpt]
    rw [foldOpt_append_eq step rest u₂ a (step x a val)]
    simp

/-- **Signed-message lower bound (`main.tex:1177-1207`)**: if `m, d ≥ 1`, `n ≥ 2`,
`n ≤ m + d + b`, and `|V| ≥ 2`, then no finite-round signed-message algorithm solves Byzantine
agreement in an `(n, m, d, b)`-system. -/
theorem not_solvesSignedBA_of_le {P V : Type*} [Fintype P] [Nontrivial V]
    {p₀ : P} {m d b k : ℕ} (hm : 1 ≤ m) (hd : 1 ≤ d) (hn2 : 2 ≤ Fintype.card P)
    (hle : Fintype.card P ≤ m + d + b) (F : SignedAlgorithm P V k) :
    ¬ SolvesSignedBA p₀ m d b k F := by
  classical
  intro hsol
  obtain ⟨v₀, v₁, hne⟩ := exists_pair_ne V
  -- Partition P into G (|G| ≤ m, p₀ ∈ G), H (|H| ≤ b), I (|I| ≤ d, i₀ ∈ I).
  let L : List P := (Finset.univ.erase p₀).toList
  have hLnodup : L.Nodup := Finset.nodup_toList _
  have hLlen : L.length = Fintype.card P - 1 := by
    rw [Finset.length_toList, Finset.card_erase_of_mem (Finset.mem_univ p₀), Finset.card_univ]
  have hLmem : ∀ x : P, x ∈ L ↔ x ≠ p₀ := fun x ↦ by simp [L]
  cases hL : L with
  | nil => rw [hL] at hLlen; simp at hLlen; omega
  | cons i₀ rest =>
    rw [hL] at hLnodup hLlen hLmem
    have hi₀ne : i₀ ≠ p₀ := (hLmem i₀).mp (by simp)
    have hrest_nodup : rest.Nodup := (List.nodup_cons.mp hLnodup).2
    have hi₀_not_rest : i₀ ∉ rest := (List.nodup_cons.mp hLnodup).1
    have hp₀_not_rest : p₀ ∉ rest := fun hp ↦ (hLmem p₀).mp (by simp [hp]) rfl
    let s₁ := rest.take (m - 1)
    let r₁ := rest.drop (m - 1)
    let s₂ := r₁.take b
    let s₃ := r₁.drop b
    have hcat : rest = s₁ ++ (s₂ ++ s₃) := by simp only [s₁, r₁, s₂, s₃, List.take_append_drop]
    have hnd1 : (s₁ ++ (s₂ ++ s₃)).Nodup := by rwa [← hcat]
    have hnd2 : (s₂ ++ s₃).Nodup := (List.nodup_append.mp hnd1).2.1
    have hs12 : ∀ x, x ∈ s₁ → x ∉ s₂ := fun x hx1 hx2 ↦
      (List.nodup_append.mp hnd1).2.2 x hx1 x (by simp [hx2]) rfl
    have hs13 : ∀ x, x ∈ s₁ → x ∉ s₃ := fun x hx1 hx3 ↦
      (List.nodup_append.mp hnd1).2.2 x hx1 x (by simp [hx3]) rfl
    have hs23 : ∀ x, x ∈ s₂ → x ∉ s₃ := fun x hx2 hx3 ↦
      (List.nodup_append.mp hnd2).2.2 x hx2 x hx3 rfl
    have hp_not : p₀ ∉ s₁ ∧ p₀ ∉ s₂ ∧ p₀ ∉ s₃ := by
      have : p₀ ∉ s₁ ++ (s₂ ++ s₃) := by rwa [← hcat]
      simpa [not_or] using this
    have hi_not : i₀ ∉ s₁ ∧ i₀ ∉ s₂ ∧ i₀ ∉ s₃ := by
      have : i₀ ∉ s₁ ++ (s₂ ++ s₃) := by rwa [← hcat]
      simpa [not_or] using this
    let G : Finset P := insert p₀ s₁.toFinset
    let H : Finset P := s₂.toFinset
    let I : Finset P := insert i₀ s₃.toFinset
    have hp₀G : p₀ ∈ G := Finset.mem_insert_self _ _
    have hi₀I : i₀ ∈ I := Finset.mem_insert_self _ _
    have hcardG : G.card ≤ m := by
      dsimp only [G]
      have h1 := Finset.card_insert_le p₀ s₁.toFinset
      have h2 := List.toFinset_card_le s₁
      have h3 : s₁.length ≤ m - 1 := List.length_take_le _ _
      omega
    have hcardH : H.card ≤ b := (List.toFinset_card_le s₂).trans (List.length_take_le _ _)
    have hcardI : I.card ≤ d := by
      dsimp only [I]
      have h1 := Finset.card_insert_le i₀ s₃.toFinset
      have h2 := List.toFinset_card_le s₃
      have h3 : s₃.length = rest.length - ((m - 1) + b) := by simp [s₃, r₁]
      simp only [List.length_cons] at hLlen
      omega
    have hdisjGH : Disjoint G H := Finset.disjoint_left.mpr fun x hxG hxH ↦ by
      simp only [G, H, Finset.mem_insert, List.mem_toFinset] at hxG hxH
      rcases hxG with rfl | h1
      · exact hp_not.2.1 hxH
      · exact hs12 x h1 hxH
    have hdisjGI : Disjoint G I := Finset.disjoint_left.mpr fun x hxG hxI ↦ by
      simp only [G, I, Finset.mem_insert, List.mem_toFinset] at hxG hxI
      rcases hxG with rfl | h1 <;> rcases hxI with rfl | h3
      · exact hi₀ne rfl
      · exact hp_not.2.2 h3
      · exact hi_not.1 h1
      · exact hs13 x h1 h3
    have hdisjHI : Disjoint H I := Finset.disjoint_left.mpr fun x hxH hxI ↦ by
      simp only [H, I, Finset.mem_insert, List.mem_toFinset] at hxH hxI
      rcases hxI with rfl | h3
      · exact hi_not.2.1 hxH
      · exact hs23 x hxH h3
    have hcover : ∀ x : P, x ∈ G ∨ x ∈ H ∨ x ∈ I := fun x ↦ by
      by_cases hxp : x = p₀
      · exact Or.inl (by simp [G, hxp])
      · have hxL : x ∈ i₀ :: rest := (hLmem x).mpr hxp
        rcases List.mem_cons.mp hxL with rfl | hxr
        · exact Or.inr (Or.inr hi₀I)
        · rw [hcat] at hxr
          simp only [List.mem_append] at hxr
          rcases hxr with h1 | h2 | h3
          · exact Or.inl (Finset.mem_insert_of_mem (List.mem_toFinset.mpr h1))
          · exact Or.inr (Or.inl (List.mem_toFinset.mpr h2))
          · exact Or.inr (Or.inr (Finset.mem_insert_of_mem (List.mem_toFinset.mpr h3)))
    let step : P → P → Option V → Option V :=
      fun x q val ↦ if x ∈ G then if q ∈ I then none else val else none
    let mkScen (v : V) : SignedScenario P V := fun u ↦ foldOpt step p₀ (some v) u
    have hmk_admiss : ∀ v : V, IsSignedScenarioWith p₀ m d b k H G (mkScen v) := by
      intro v
      refine ⟨⟨hdisjGH.symm, hcardH, hcardG, ?_, ?_⟩, fun _ ↦ by simp [mkScen, foldOpt], ?_⟩
      · intro u _ hxH hxG q
        have hxI : lastProc p₀ u ∈ I := by
          rcases hcover (lastProc p₀ u) with hG | hH | hI
          · exact absurd hG hxG
          · exact absurd hH hxH
          · exact hI
        have hune : u ≠ [] := by
          intro hnil
          subst hnil
          exact hxG hp₀G
        obtain ⟨u', x, hu'⟩ := List.eq_nil_or_concat u |>.resolve_left hune
        rw [List.concat_eq_append] at hu'
        subst hu'
        have hxI' : x ∈ I := by simpa using hxI
        have hu_none : mkScen v (u' ++ [x]) = none := by
          dsimp only [mkScen]
          rw [foldOpt_append_singleton]
          dsimp only [step]
          split_ifs
          · rfl
          · rfl
        dsimp only [mkScen]
        rw [foldOpt_append_singleton, lastProc_append_singleton]
        have hxG' : x ∉ G := Finset.disjoint_right.mp hdisjGI hxI'
        simp only [step, hxG', ↓reduceIte]
        exact hu_none.symm
      · intro p hpG l _
        refine ⟨I, hcardI, fun u _ hlast q hqI ↦ ?_⟩
        dsimp only [mkScen]
        rw [foldOpt_append_singleton, hlast]
        simp [step, hpG, hqI]
      · intro u₁ u₂ q _ _
        dsimp only [mkScen]
        rw [foldOpt_append_singleton, foldOpt_append_eq]
        rcases foldOpt_eq_some_or_none G I v u₁ p₀ (some v) (Or.inl rfl) with hs | hn
        · rw [hs]
          rcases foldOpt_eq_some_or_none G I v u₂ (lastProc p₀ u₁) (some v) (Or.inl rfl) with
            hs2 | hn2
          · rw [hs2]
            dsimp only [step]
            split_ifs <;> simp
          · rw [hn2]
            dsimp only [step]
            split_ifs <;> simp
        · rw [hn, foldOpt_none_preserved]
          dsimp only [step]
          split_ifs <;> simp
    have hp₀H : p₀ ∉ H := Finset.disjoint_left.mp hdisjGH hp₀G
    have hi₀H : i₀ ∉ H := Finset.disjoint_right.mp hdisjHI hi₀I
    have hv₀ : F i₀ (viewOf (mkScen v₀) k i₀) = v₀ :=
      hsol.validity (mkScen v₀) H G v₀ (hmk_admiss v₀) hp₀H rfl i₀ hi₀H
    have hv₁ : F i₀ (viewOf (mkScen v₁) k i₀) = v₁ :=
      hsol.validity (mkScen v₁) H G v₁ (hmk_admiss v₁) hp₀H rfl i₀ hi₀H
    have hview : viewOf (mkScen v₀) k i₀ = viewOf (mkScen v₁) k i₀ := by
      funext u _
      rw [viewOf_apply, viewOf_apply]
      dsimp only [mkScen]
      rw [foldOpt_append_singleton, foldOpt_append_singleton]
      simp [step, hi₀I]
    rw [hview, hv₁] at hv₀
    exact hne hv₀.symm

/-- **Theorem 3 (`thm-sba`, `main.tex:819-822`; `thm-app-sba`, `main.tex:1115-1118`)**:
for `m, d ≥ 1` (Section 4's standing partial-fault assumption), `n ≥ 2`, and nontrivial value
domain `V`, signed-message Byzantine agreement is solvable in an `(n, m, d, b)`-system if and only
if `m + d + b < n`. -/
theorem solvableSignedBA_iff {P V : Type*} [Fintype P] [Nontrivial V] {p₀ : P} {m d b : ℕ}
    (hm : 1 ≤ m) (hd : 1 ≤ d) (hn2 : 2 ≤ Fintype.card P) :
    SolvableSignedBA P V p₀ m d b ↔ m + d + b < Fintype.card P := by
  classical
  constructor
  · rintro ⟨k, F, hF⟩
    by_contra hnot
    exact not_solvesSignedBA_of_le hm hd hn2 (not_lt.mp hnot) F hF
  · intro hn
    obtain ⟨bot⟩ := ‹Nontrivial V›.to_nonempty
    exact ⟨b + 2, sbaPlusPlus bot p₀ b, solvesSignedBA_sbaPlusPlus hn⟩

end SignedLowerBound

end Papers.arxiv_1511_08232
