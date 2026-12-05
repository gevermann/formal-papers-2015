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

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Partial Byzantine Failure Model and Full-Information Scenarios

Core mathematical definitions from Section 2 (`sec-model`) of Wang, Delporte-Gallet, Fauconnier,
Guerraoui, and Kermarrec, *"Beyond One Third Byzantine Failures"* (`arXiv:1511.08232`), formalized
under standard Lean axioms.

## Main definitions

* `Papers.arxiv_1511_08232.resilienceBound`: the tight resilience threshold
  `max {2m + d, 2d + m, b} + 2b`.
* `Papers.arxiv_1511_08232.fastRoundBound`: the fast-round threshold
  `max {2m + 2d, b + 1} + 2b`.
* `Papers.arxiv_1511_08232.strictMajorityOn`, `Papers.arxiv_1511_08232.uniqueAtLeastOn`,
  `Papers.arxiv_1511_08232.strictMajorityOptionOn`: deterministic strict-majority and
  unique-threshold voting over finite sets.
* `Papers.arxiv_1511_08232.Scenario`, `Papers.arxiv_1511_08232.View`,
  `Papers.arxiv_1511_08232.Algorithm`: full-information `k`-round scenarios, views, and
  algorithms for a designated transmitter `p₀`.
* `Papers.arxiv_1511_08232.IsScenarioWith`, `Papers.arxiv_1511_08232.IsStaticScenarioWith`:
  admissibility predicates for dynamic and static `(n, m, d, b)`-systems.
* `Papers.arxiv_1511_08232.SolvesBA`, `Papers.arxiv_1511_08232.SolvableBA`:
  Byzantine agreement specification (Termination, Validity, Agreement).
-/

public section

namespace Papers.arxiv_1511_08232

open Finset

/-! ### Resilience thresholds -/

/-- The tight resilience threshold `max {2m + d, 2d + m, b} + 2b` of Theorems 1 and 2
(`thm-upper-bound`, `thm-bound`). -/
@[expose] def resilienceBound (m d b : ℕ) : ℕ :=
  max (max (2 * m + d) (2 * d + m)) b + 2 * b

/-- The fast-round threshold `max {2m + 2d, b + 1} + 2b` of Section 5 (`sec-time`). -/
@[expose] def fastRoundBound (m d b : ℕ) : ℕ :=
  max (2 * m + 2 * d) (b + 1) + 2 * b

/-- Unfolding the three inequalities implied by `resilienceBound m d b < n`. -/
theorem resilienceBound_lt_iff {n m d b : ℕ} :
    resilienceBound m d b < n ↔ 2 * m + d + 2 * b < n ∧ 2 * d + m + 2 * b < n ∧ 3 * b < n := by
  unfold resilienceBound
  omega

/-- Unfolding the two inequalities implied by `fastRoundBound m d b ≤ n`. -/
theorem fastRoundBound_le_iff {n m d b : ℕ} :
    fastRoundBound m d b ≤ n ↔ 2 * m + 2 * d + 2 * b ≤ n ∧ 3 * b + 1 ≤ n := by
  unfold fastRoundBound
  omega

/-! ### Voting helpers over finite sets -/

/-- Unique value occurring at least `thresh` times in `f '' s` (counted with multiplicity on `s`),
returning `none` when no value meets the threshold or when two distinct values both meet it. -/
noncomputable def uniqueAtLeastOn {α V : Type*} [DecidableEq V] (s : Finset α) (f : α → V)
    (thresh : ℕ) : Option V := by
  classical
  exact if h : ∃! v : V, thresh ≤ (s.filter fun x ↦ f x = v).card then
    some h.choose
  else
    none

/-- Strict majority value on `s` (occurring strictly more than `s.card / 2` times), or `bot` if
no value achieves a strict majority. -/
noncomputable def strictMajorityOn {α V : Type*} [DecidableEq V] (bot : V) (s : Finset α)
    (f : α → V) : V := by
  classical
  exact if h : ∃ v : V, s.card < 2 * (s.filter fun x ↦ f x = v).card then
    h.choose
  else
    bot

/-- At most one value can occur strictly more than `s.card / 2` times on `s`. -/
theorem strictMajority_unique {α V : Type*} [DecidableEq V] {s : Finset α} {f : α → V}
    {v₁ v₂ : V} (h₁ : s.card < 2 * (s.filter fun x ↦ f x = v₁).card)
    (h₂ : s.card < 2 * (s.filter fun x ↦ f x = v₂).card) : v₁ = v₂ := by
  classical
  by_contra hne
  have hdisj : Disjoint (s.filter fun x ↦ f x = v₁) (s.filter fun x ↦ f x = v₂) := by
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    exact hne ((Finset.mem_filter.mp hx₁).2.symm.trans (Finset.mem_filter.mp hx₂).2)
  have hsub : (s.filter fun x ↦ f x = v₁) ∪ (s.filter fun x ↦ f x = v₂) ⊆ s :=
    Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj] at hcard
  omega

/-- If `v` has strictly more than half the votes in `s`, then `strictMajorityOn bot s f = v`. -/
theorem strictMajorityOn_eq_of_lt {α V : Type*} [DecidableEq V] {bot : V} {s : Finset α}
    {f : α → V} {v : V} (hv : s.card < 2 * (s.filter fun x ↦ f x = v).card) :
    strictMajorityOn bot s f = v := by
  unfold strictMajorityOn
  split_ifs with hex
  · exact strictMajority_unique hex.choose_spec hv
  · exact absurd ⟨v, hv⟩ hex

/-- If no value has strictly more than half the votes in `s`, then `strictMajorityOn bot s f = bot`.
-/
theorem strictMajorityOn_eq_bot {α V : Type*} [DecidableEq V] {bot : V} {s : Finset α}
    {f : α → V} (h : ∀ v : V, 2 * (s.filter fun x ↦ f x = v).card ≤ s.card) :
    strictMajorityOn bot s f = bot := by
  unfold strictMajorityOn
  split_ifs with hex
  · obtain ⟨w, hw⟩ := hex
    exact absurd hw (not_lt.mpr (h w))
  · rfl

/-- Extensionality for `strictMajorityOn`. -/
theorem strictMajorityOn_congr {α V : Type*} [DecidableEq V] {bot : V} {s : Finset α}
    {f g : α → V} (h : ∀ x ∈ s, f x = g x) :
    strictMajorityOn bot s f = strictMajorityOn bot s g := by
  have hfilt : ∀ v : V, s.filter (fun x ↦ f x = v) = s.filter (fun x ↦ g x = v) := fun v ↦
    Finset.filter_congr fun x hx ↦ by rw [h x hx]
  by_cases hex : ∃ v : V, s.card < 2 * (s.filter fun x ↦ f x = v).card
  · obtain ⟨v, hv⟩ := hex
    rw [strictMajorityOn_eq_of_lt hv, strictMajorityOn_eq_of_lt (by rwa [← hfilt v])]
  · push Not at hex
    rw [strictMajorityOn_eq_bot hex,
      strictMajorityOn_eq_bot fun v ↦ by simpa [hfilt v] using hex v]

/-- If all elements of `s \ bad` vote `v` and `2 * (s ∩ bad).card < s.card`, then
`strictMajorityOn bot s f = v`. -/
theorem strictMajorityOn_eq_of_bad {α V : Type*} [DecidableEq α] [DecidableEq V] {bot : V}
    {s bad : Finset α} {f : α → V} {v : V}
    (hgood : ∀ x ∈ s, x ∉ bad → f x = v)
    (hcard : 2 * (s ∩ bad).card < s.card) :
    strictMajorityOn bot s f = v := by
  refine strictMajorityOn_eq_of_lt ?_
  have hsub : s \ bad ⊆ s.filter fun x ↦ f x = v := by
    intro x hx
    rw [Finset.mem_sdiff] at hx
    exact Finset.mem_filter.mpr ⟨hx.1, hgood x hx.1 hx.2⟩
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_sdiff_add_card_inter s bad
  omega

/-- If `v` meets `thresh` on `s` and no other value meets `thresh`, then
`uniqueAtLeastOn s f thresh = some v`. -/
theorem uniqueAtLeastOn_eq_some {α V : Type*} [DecidableEq V] {s : Finset α} {f : α → V}
    {thresh : ℕ} {v : V} (hv : thresh ≤ (s.filter fun x ↦ f x = v).card)
    (huniq : ∀ w : V, thresh ≤ (s.filter fun x ↦ f x = w).card → w = v) :
    uniqueAtLeastOn s f thresh = some v := by
  unfold uniqueAtLeastOn
  split_ifs with hex
  · exact congrArg some (huniq hex.choose hex.choose_spec.1)
  · exact absurd ⟨v, hv, huniq⟩ hex

/-- If `2 * thresh > s.card` and `v` meets `thresh` on `s`, then `uniqueAtLeastOn` returns `some v`.
-/
theorem uniqueAtLeastOn_eq_some_of_gt_half {α V : Type*} [DecidableEq V] {s : Finset α}
    {f : α → V} {thresh : ℕ} {v : V} (ht : s.card < 2 * thresh)
    (hv : thresh ≤ (s.filter fun x ↦ f x = v).card) :
    uniqueAtLeastOn s f thresh = some v :=
  uniqueAtLeastOn_eq_some hv fun w hw ↦
    strictMajority_unique (s := s) (f := f) (by omega) (by omega)

/-- If no value meets `thresh` uniquely on `s`, then `uniqueAtLeastOn s f thresh = none`. -/
theorem uniqueAtLeastOn_eq_none {α V : Type*} [DecidableEq V] {s : Finset α} {f : α → V}
    {thresh : ℕ} (h : ¬ ∃! v : V, thresh ≤ (s.filter fun x ↦ f x = v).card) :
    uniqueAtLeastOn s f thresh = none := by
  unfold uniqueAtLeastOn
  split_ifs
  rfl

/-- If `uniqueAtLeastOn s f thresh = some v`, then `v` appears at least `thresh` times on `s`. -/
theorem le_card_of_uniqueAtLeastOn_eq_some {α V : Type*} [DecidableEq V] {s : Finset α}
    {f : α → V} {thresh : ℕ} {v : V} (h : uniqueAtLeastOn s f thresh = some v) :
    thresh ≤ (s.filter fun x ↦ f x = v).card := by
  unfold uniqueAtLeastOn at h
  split_ifs at h with hex
  have hEq : hex.choose = v := Option.some.inj h
  simpa [hEq] using hex.choose_spec.1

/-- Extensionality for `uniqueAtLeastOn`. -/
theorem uniqueAtLeastOn_congr {α V : Type*} [DecidableEq V] {s : Finset α} {f g : α → V}
    {thresh : ℕ} (h : ∀ x ∈ s, f x = g x) :
    uniqueAtLeastOn s f thresh = uniqueAtLeastOn s g thresh := by
  have hfilt : ∀ v : V, s.filter (fun x ↦ f x = v) = s.filter (fun x ↦ g x = v) := fun v ↦
    Finset.filter_congr fun x hx ↦ by rw [h x hx]
  by_cases h₁ : ∃! v : V, thresh ≤ (s.filter fun x ↦ f x = v).card
  · have h₂ : ∃! v : V, thresh ≤ (s.filter fun x ↦ g x = v).card := by
      simpa [hfilt] using h₁
    rw [uniqueAtLeastOn_eq_some h₁.choose_spec.1 h₁.choose_spec.2,
      uniqueAtLeastOn_eq_some (by simpa [hfilt] using h₁.choose_spec.1)
        (fun w hw ↦ h₁.choose_spec.2 w (by simpa [hfilt] using hw))]
  · have h₂ : ¬ ∃! v : V, thresh ≤ (s.filter fun x ↦ g x = v).card := by
      simpa [hfilt] using h₁
    rw [uniqueAtLeastOn_eq_none h₁, uniqueAtLeastOn_eq_none h₂]

/-- Strict majority over the values present (`some v`) in a partial vote map `g : α → Option V` on
`s` (representing the multiset `S` of values added across `x ∈ s`). -/
noncomputable def strictMajorityOptionOn {α V : Type*} [DecidableEq V] (bot : V) (s : Finset α)
    (g : α → Option V) : V := by
  classical
  exact if h : ∃ v : V,
      (s.filter fun x ↦ (g x).isSome).card <
        2 * ((s.filter fun x ↦ (g x).isSome).filter fun x ↦ g x = some v).card then
    h.choose
  else
    bot

/-- Uniqueness for `strictMajorityOptionOn`. -/
theorem strictMajorityOptionOn_eq_of_lt {α V : Type*} [DecidableEq V] {bot : V} {s : Finset α}
    {g : α → Option V} {v : V}
    (hv : (s.filter fun x ↦ (g x).isSome).card <
      2 * ((s.filter fun x ↦ (g x).isSome).filter fun x ↦ g x = some v).card) :
    strictMajorityOptionOn bot s g = v := by
  unfold strictMajorityOptionOn
  split_ifs with hex
  · exact Option.some.inj (strictMajority_unique hex.choose_spec hv)
  · exact absurd ⟨v, hv⟩ hex

/-- If strictly more elements of `s` produce `some v` than produce `some w` with `w ≠ v`, then
`strictMajorityOptionOn bot s g = v`. -/
theorem strictMajorityOptionOn_eq_of_good_gt_bad {α V : Type*} [DecidableEq V] {bot : V}
    {s : Finset α} {g : α → Option V} {v : V}
    (hgt : (s.filter fun x ↦ (g x).isSome ∧ g x ≠ some v).card <
      (s.filter fun x ↦ g x = some v).card) :
    strictMajorityOptionOn bot s g = v := by
  classical
  refine strictMajorityOptionOn_eq_of_lt ?_
  have heq1 : (s.filter fun x ↦ (g x).isSome).filter (fun x ↦ g x = some v) =
      s.filter (fun x ↦ g x = some v) := by
    ext x
    simp only [Finset.mem_filter, and_assoc]
    constructor
    · rintro ⟨hx, -, hv⟩; exact ⟨hx, hv⟩
    · rintro ⟨hx, hv⟩; exact ⟨hx, by simp [hv], hv⟩
  have hpart : (s.filter fun x ↦ (g x).isSome).card =
      (s.filter fun x ↦ g x = some v).card +
        (s.filter fun x ↦ (g x).isSome ∧ g x ≠ some v).card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext x
      simp only [Finset.mem_filter, Finset.mem_union]
      constructor
      · rintro ⟨hx, hsome⟩
        by_cases hv : g x = some v
        · exact Or.inl ⟨hx, hv⟩
        · exact Or.inr ⟨hx, hsome, hv⟩
      · rintro (⟨hx, hv⟩ | ⟨hx, hsome, -⟩)
        · exact ⟨hx, by simp [hv]⟩
        · exact ⟨hx, hsome⟩
    · rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      exact (Finset.mem_filter.mp hx₂).2.2 (Finset.mem_filter.mp hx₁).2
  rw [heq1, hpart]
  omega

/-- If no value achieves a strict majority among active entries, `strictMajorityOptionOn` returns
`bot`. -/
theorem strictMajorityOptionOn_eq_bot {α V : Type*} [DecidableEq V] {bot : V} {s : Finset α}
    {g : α → Option V}
    (h : ∀ v : V, 2 * ((s.filter fun x ↦ (g x).isSome).filter fun x ↦ g x = some v).card ≤
      (s.filter fun x ↦ (g x).isSome).card) :
    strictMajorityOptionOn bot s g = bot := by
  unfold strictMajorityOptionOn
  split_ifs with hex
  · obtain ⟨w, hw⟩ := hex
    exact absurd hw (not_lt.mpr (h w))
  · rfl

/-- Extensionality for `strictMajorityOptionOn`. -/
theorem strictMajorityOptionOn_congr {α V : Type*} [DecidableEq V] {bot : V} {s : Finset α}
    {g₁ g₂ : α → Option V} (h : ∀ x ∈ s, g₁ x = g₂ x) :
    strictMajorityOptionOn bot s g₁ = strictMajorityOptionOn bot s g₂ := by
  have hact : (s.filter fun x ↦ (g₁ x).isSome) = (s.filter fun x ↦ (g₂ x).isSome) :=
    Finset.filter_congr fun x hx ↦ by rw [h x hx]
  have hfv : ∀ v : V,
      ((s.filter fun x ↦ (g₁ x).isSome).filter fun x ↦ g₁ x = some v) =
      ((s.filter fun x ↦ (g₂ x).isSome).filter fun x ↦ g₂ x = some v) := fun v ↦ by
    rw [hact]
    refine Finset.filter_congr fun x hx ↦ ?_
    rw [h x (Finset.mem_filter.mp hx).1]
  by_cases hex : ∃ v : V, (s.filter fun x ↦ (g₁ x).isSome).card <
      2 * ((s.filter fun x ↦ (g₁ x).isSome).filter fun x ↦ g₁ x = some v).card
  · obtain ⟨v, hv⟩ := hex
    rw [strictMajorityOptionOn_eq_of_lt hv,
      strictMajorityOptionOn_eq_of_lt (by rwa [← hfv v, ← hact])]
  · push Not at hex
    rw [strictMajorityOptionOn_eq_bot hex,
      strictMajorityOptionOn_eq_bot fun v ↦ by rw [← hfv v, ← hact]; exact hex v]

/-! ### Full-information scenarios, views, and Byzantine agreement -/

/-- The last process of the non-empty string `p₀ :: u`. -/
@[expose] def lastProc {P : Type*} (p₀ : P) (u : List P) : P :=
  u.getLastD p₀

@[simp] theorem lastProc_nil {P : Type*} (p₀ : P) : lastProc p₀ [] = p₀ := rfl

@[simp] theorem lastProc_cons {P : Type*} (p₀ a : P) (u : List P) :
    lastProc p₀ (a :: u) = lastProc a u := by
  cases u with
  | nil => rfl
  | cons b bs =>
    simp [lastProc, List.getLast?_eq_some_getLast (List.cons_ne_nil b bs)]

theorem lastProc_append_singleton {P : Type*} (p₀ : P) (u : List P) (q : P) :
    lastProc p₀ (u ++ [q]) = q := by
  simp [lastProc]

@[simp] theorem lastProc_append_cons {P : Type*} (p₀ : P) (u : List P) (a : P) (v : List P) :
    lastProc p₀ (u ++ a :: v) = lastProc a v := by
  induction u generalizing p₀ with
  | nil => simp
  | cons x xs ih => simp [ih]

theorem lastProc_eq_getLast {P : Type*} (p₀ : P) {u : List P} (hu : u ≠ []) :
    lastProc p₀ u = u.getLast hu := by
  simp [lastProc, List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hu]

/-- A scenario with designated transmitter `p₀` maps every suffix `u : List P` (representing the
string `p₀ :: u ∈ p₀ P^{0 : k}`) to a value in `V`. In particular `σ []` is `σ(p₀)`, the initial
value of transmitter `p₀`. -/
abbrev Scenario (P V : Type*) := List P → V

/-- A `k`-round view of a process maps every suffix `u : List P` with `u.length < k` (representing
`p₀ :: u ∈ p₀ P^{0 : k - 1}`) to a value in `V`. -/
abbrev View (P V : Type*) (k : ℕ) := (u : List P) → u.length < k → V

/-- The `k`-round view `σ_p` of process `p` in scenario `σ`: `σ_p(p₀ u) = σ(p₀ u p)`. -/
@[expose] def viewOf {P V : Type*} (σ : Scenario P V) (k : ℕ) (p : P) : View P V k :=
  fun u _ ↦ σ (u ++ [p])

theorem viewOf_apply {P V : Type*} (σ : Scenario P V) (k : ℕ) (p : P) (u : List P)
    (hu : u.length < k) : viewOf σ k p u hu = σ (u ++ [p]) := rfl

/-- Restrict a view of `k₂` rounds to `k₁ ≤ k₂` rounds. -/
@[expose] def restrictView {P V : Type*} {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (v : View P V k₂) :
    View P V k₁ :=
  fun u hu ↦ v u (Nat.lt_of_lt_of_le hu hk)

theorem restrictView_apply {P V : Type*} {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (v : View P V k₂)
    (u : List P) (hu : u.length < k₁) :
    restrictView hk v u hu = v u (Nat.lt_of_lt_of_le hu hk) := rfl

/-- A `k`-round full-information algorithm for transmitter `p₀`: each process `p` deterministically
computes an output value in `V` from its `k`-round view `σ_p`. -/
abbrev Algorithm (P V : Type*) (k : ℕ) := P → View P V k → V

/-- Admissibility of a `k`-round scenario `σ` for a dynamic `(n, m, d, b)`-system with transmitter
`p₀`, Byzantine process set `B`, and `d`-faulty process set `D` (`sec-model`, Section 2.3).
Requiring `Disjoint B D` is equivalent to allowing overlap since Byzantine processes are
unconstrained. -/
structure IsScenarioWith {P V : Type*} (p₀ : P) (m d b k : ℕ) (B D : Finset P)
    (σ : Scenario P V) : Prop where
  /-- Byzantine and `d`-faulty sets are disjoint. -/
  disjoint : Disjoint B D
  /-- At most `b` Byzantine processes. -/
  card_B : B.card ≤ b
  /-- At most `m` partially (`d`-)faulty processes. -/
  card_D : D.card ≤ m
  /-- Correct processes (`∉ B ∪ D`) relay faithfully to every process in every round `≤ k`. -/
  correct_honest : ∀ (u : List P), u.length < k →
    lastProc p₀ u ∉ B → lastProc p₀ u ∉ D → ∀ q : P, σ (u ++ [q]) = σ u
  /-- In each round `l + 1 ≤ k`, each `d`-faulty process `p ∈ D` has a dynamic set `T` of at most
  `d` recipients outside which it relays faithfully. -/
  partial_honest : ∀ p ∈ D, ∀ l < k, ∃ T : Finset P, T.card ≤ d ∧
    ∀ (u : List P), u.length = l → lastProc p₀ u = p → ∀ q ∉ T, σ (u ++ [q]) = σ u

/-- Static admissibility: each `d`-faulty process `p ∈ D` has a single fixed set `T p` of at most
`d` faulty outgoing links across all rounds (`sec-esyn`, Appendix D). -/
structure IsStaticScenarioWith {P V : Type*} (p₀ : P) (m d b k : ℕ) (B D : Finset P)
    (T : P → Finset P) (σ : Scenario P V) : Prop where
  /-- Byzantine and `d`-faulty sets are disjoint. -/
  disjoint : Disjoint B D
  /-- At most `b` Byzantine processes. -/
  card_B : B.card ≤ b
  /-- At most `m` partially faulty processes. -/
  card_D : D.card ≤ m
  /-- Each `d`-faulty process has at most `d` faulty outgoing links. -/
  card_T : ∀ p ∈ D, (T p).card ≤ d
  /-- Correct processes relay faithfully to all recipients. -/
  correct_honest : ∀ (u : List P), u.length < k →
    lastProc p₀ u ∉ B → lastProc p₀ u ∉ D → ∀ q : P, σ (u ++ [q]) = σ u
  /-- Each `d`-faulty process relays faithfully outside its fixed faulty-link set `T p`. -/
  partial_honest : ∀ (u : List P), u.length < k →
    lastProc p₀ u ∈ D → ∀ q ∉ T (lastProc p₀ u), σ (u ++ [q]) = σ u

/-- Every static scenario is in particular a dynamic scenario. -/
theorem IsStaticScenarioWith.toDynamic {P V : Type*} {p₀ : P} {m d b k : ℕ} {B D : Finset P}
    {T : P → Finset P} {σ : Scenario P V}
    (h : IsStaticScenarioWith p₀ m d b k B D T σ) :
    IsScenarioWith p₀ m d b k B D σ where
  disjoint := h.disjoint
  card_B := h.card_B
  card_D := h.card_D
  correct_honest := h.correct_honest
  partial_honest p hp l hl :=
    ⟨T p, h.card_T p hp, fun u hu hlast q hq ↦ by
      have hlen : u.length < k := by omega
      exact h.partial_honest u hlen (hlast ▸ hp) q (hlast ▸ hq)⟩

/-- Monotonicity of scenario admissibility under relaxing `(m, d, b)` upward. -/
theorem IsScenarioWith.mono {P V : Type*} {p₀ : P} {m m' d d' b b' k : ℕ} {B D : Finset P}
    {σ : Scenario P V} (h : IsScenarioWith p₀ m d b k B D σ)
    (hm : m ≤ m') (hd : d ≤ d') (hb : b ≤ b') :
    IsScenarioWith p₀ m' d' b' k B D σ where
  disjoint := h.disjoint
  card_B := h.card_B.trans hb
  card_D := h.card_D.trans hm
  correct_honest := h.correct_honest
  partial_honest p hp l hl := by
    obtain ⟨T, hT, hrel⟩ := h.partial_honest p hp l hl
    exact ⟨T, hT.trans hd, hrel⟩

/-- Restriction of a `k`-round scenario to `k' ≤ k` rounds preserves admissibility. -/
theorem IsScenarioWith.of_le_rounds {P V : Type*} {p₀ : P} {m d b k k' : ℕ} {B D : Finset P}
    {σ : Scenario P V} (h : IsScenarioWith p₀ m d b k B D σ) (hk : k' ≤ k) :
    IsScenarioWith p₀ m d b k' B D σ where
  disjoint := h.disjoint
  card_B := h.card_B
  card_D := h.card_D
  correct_honest u hu := h.correct_honest u (Nat.lt_of_lt_of_le hu hk)
  partial_honest p hp l hl := h.partial_honest p hp l (Nat.lt_of_lt_of_le hl hk)

/-- An `(n, 0, 0, b)`-scenario has empty `D` and every non-Byzantine process relays faithfully. -/
theorem IsScenarioWith.nonByz_honest_of_zero {P V : Type*} {p₀ : P} {b k : ℕ} {B D : Finset P}
    {σ : Scenario P V} (h : IsScenarioWith p₀ 0 0 b k B D σ)
    {u : List P} (hu : u.length < k) (hp : lastProc p₀ u ∉ B) (q : P) :
    σ (u ++ [q]) = σ u := by
  have hD : D = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero h.card_D)
  exact h.correct_honest u hu hp (by simp [hD]) q

/-- Constant scenarios are admissible with `B = D = ∅`. -/
theorem isScenarioWith_const {P V : Type*} (p₀ : P) (m d b k : ℕ) (v : V) :
    IsScenarioWith p₀ m d b k (∅ : Finset P) (∅ : Finset P) (fun _ ↦ v) where
  disjoint := Finset.disjoint_empty_left _
  card_B := by simp
  card_D := by simp
  correct_honest _ _ _ _ _ := rfl
  partial_honest _ hp := by simp at hp

/-- Every `k`-round algorithm `F` solves Byzantine agreement for an `(n, m, d, b)`-system with
transmitter `p₀` if Validity and Agreement hold on all admissible `k`-round scenarios
(Termination is implicit in the total function `F : P → View P V k → V`; `model-BA`, §2.4). -/
structure SolvesBA {P V : Type*} (p₀ : P) (m d b k : ℕ) (F : Algorithm P V k) : Prop where
  /-- Validity: if `p₀ ∉ B`, every non-Byzantine process `p ∉ B` outputs `σ(p₀)`. -/
  validity : ∀ (σ : Scenario P V) (B D : Finset P),
    IsScenarioWith p₀ m d b k B D σ → p₀ ∉ B → ∀ p ∉ B, F p (viewOf σ k p) = σ []
  /-- Agreement: any two non-Byzantine processes `p, q ∉ B` produce the same output. -/
  agreement : ∀ (σ : Scenario P V) (B D : Finset P),
    IsScenarioWith p₀ m d b k B D σ → ∀ p ∉ B, ∀ q ∉ B,
      F p (viewOf σ k p) = F q (viewOf σ k q)

/-- Byzantine agreement is solvable in an `(n, m, d, b)`-system with transmitter `p₀` over value
domain `V` if some finite-round algorithm `F` solves it. -/
@[expose] def SolvableBA (P V : Type*) (p₀ : P) (m d b : ℕ) : Prop :=
  ∃ (k : ℕ) (F : Algorithm P V k), SolvesBA p₀ m d b k F

/-- If `F` solves BA for `(m', d', b')`, then it also solves BA for any weaker fault parameters
`m ≤ m'`, `d ≤ d'`, `b ≤ b'`. -/
theorem SolvesBA.mono {P V : Type*} {p₀ : P} {m m' d d' b b' k : ℕ} {F : Algorithm P V k}
    (h : SolvesBA p₀ m' d' b' k F) (hm : m ≤ m') (hd : d ≤ d') (hb : b ≤ b') :
    SolvesBA p₀ m d b k F where
  validity σ B D hσ := h.validity σ B D (hσ.mono hm hd hb)
  agreement σ B D hσ := h.agreement σ B D (hσ.mono hm hd hb)

/-- Padding a `k`-round BA algorithm to any `k' ≥ k` rounds preserves `SolvesBA`. -/
theorem SolvesBA.pad {P V : Type*} {p₀ : P} {m d b k k' : ℕ} {F : Algorithm P V k}
    (h : SolvesBA p₀ m d b k F) (hk : k ≤ k') :
    SolvesBA p₀ m d b k' (fun p v ↦ F p (restrictView hk v)) where
  validity σ B D hσ := h.validity σ B D (hσ.of_le_rounds hk)
  agreement σ B D hσ := h.agreement σ B D (hσ.of_le_rounds hk)

/-- Non-vacuity witness: on `Fin 6` with `(m, d, b) = (1, 1, 1)`, the resilience bound holds
(`resilienceBound 1 1 1 = 5 < 6`), `d < n - 1`, and a non-constant admissible `4`-round scenario
with non-empty `B`, `D`, and correct processes exists. -/
theorem standing_hypotheses_inhabited :
    ∃ (p₀ : Fin 6) (B D : Finset (Fin 6)) (σ : Scenario (Fin 6) Bool),
      resilienceBound 1 1 1 < Fintype.card (Fin 6) ∧
      1 < Fintype.card (Fin 6) - 1 ∧
      B.Nonempty ∧ D.Nonempty ∧
      IsScenarioWith p₀ 1 1 1 4 B D σ ∧
      σ [] = false ∧ σ [1] = true := by
  refine ⟨0, {0}, {2}, fun u ↦ match u with | [] => false | _ => true, ?_, ?_, ?_, ?_, ?_,
    rfl, rfl⟩
  · simp [resilienceBound]
  · simp
  · exact ⟨0, by simp⟩
  · exact ⟨2, by simp⟩
  · refine ⟨by decide, by decide, by decide, ?_, ?_⟩
    · intro u _ hB _ q
      cases u with
      | nil => exact absurd (by simp : (0 : Fin 6) ∈ ({0} : Finset (Fin 6))) hB
      | cons a tl => rfl
    · intro p hp l _
      refine ⟨∅, by simp, fun u _ hlast _ _ ↦ ?_⟩
      cases u with
      | nil =>
        have : p = 0 := hlast.symm
        subst this
        simp at hp
      | cons a tl => rfl

end Papers.arxiv_1511_08232
