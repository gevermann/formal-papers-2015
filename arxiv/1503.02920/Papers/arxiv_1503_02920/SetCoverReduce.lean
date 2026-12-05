module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianer Chen, Chao Xu, "Dealing With
   4-Variables by Resolution: An Improved MaxSAT Algorithm", arXiv:1503.02920,
   https://arxiv.org/abs/1503.02920. Original paper copyright (c) 2015 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1503_02920.SetCoverMeasure
import Mathlib.Tactic.Linarith

/-!
# Set Cover Reductions (SC-R1 through SC-R5)

This module implements the five exact executable reduction rules (empty/subset-dominated sets,
frequency-0/1 elements, element dominance, frequency-2 size-2 merging, and bounded connected
components of at most 5 sets) for bounded-4 minimum Set Cover, supporting our self-contained proof
of Theorem `rooij` (van Rooij–Bodlaender 2011) in `arXiv:1503.02920`.

## Main definitions

* `Papers.arxiv_1503_02920.optionMin`, `optionAdd`: option-valued minimum and addition for
  optional optimal cover sizes.
* `Papers.arxiv_1503_02920.scRule1Step`, `scRule2Step`, `scRule3Step`, `scRule4Step`,
  `scRule5Step`, `scReduceStep`, `scReduceAll`: executable reductions SC-R1 through SC-R5.
* `Papers.arxiv_1503_02920.IsSCReduced`: structural characterization of fully reduced bounded-4
  set systems.

## Main results

* `Papers.arxiv_1503_02920.scReduceAll_spec`: `scReduceAll` preserves exact optimality,
  produces an `IsSCReduced` instance (or certifies uncoverability), never increases `scMeasure`,
  `|ground|`, `|sets|`, or `scMaxElem + |ground|`.
-/

public section

namespace Papers.arxiv_1503_02920

open Cslib.Complexity

/-! ### Option arithmetic for optional minimum cover sizes -/

/-- Minimum of two optional cover sizes (`none` represents `+∞`). -/
@[expose] def optionMin : Option ℕ → Option ℕ → Option ℕ
  | none, y => y
  | x, none => x
  | some a, some b => some (min a b)

/-- Addition of two optional cover sizes (`none` absorbs). -/
@[expose] def optionAdd : Option ℕ → Option ℕ → Option ℕ
  | some a, some b => some (a + b)
  | _, _ => none

theorem optionMin_eq_iff (x y z : Option ℕ) :
    optionMin x y = z ↔
      ∀ k : ℕ, ((∃ a, x = some a ∧ a ≤ k) ∨ (∃ b, y = some b ∧ b ≤ k)) ↔
        ∃ c, z = some c ∧ c ≤ k := by
  cases x <;> cases y <;> cases z <;> simp only [optionMin, Option.some.injEq, reduceCtorEq,
    false_and, exists_false, exists_eq_left', or_false, false_or, false_iff, iff_false, not_forall]
  · simp
  · exact ⟨_, fun h => h le_rfl⟩
  · exact ⟨_, fun h => h le_rfl⟩
  · exact ⟨by rintro rfl _; exact Iff.rfl,
      fun h => le_antisymm ((h _).mpr le_rfl) ((h _).mp le_rfl)⟩
  · exact ⟨_, fun h => h le_rfl⟩
  · exact ⟨by rintro rfl _; exact Iff.rfl,
      fun h => le_antisymm ((h _).mpr le_rfl) ((h _).mp le_rfl)⟩
  · exact ⟨_, fun h => h (Or.inl le_rfl)⟩
  · exact ⟨by rintro rfl _; simp [min_le_iff], fun h => by
      have h1 := (h _).mpr le_rfl
      have h2 := (h _).mp (Or.inl le_rfl)
      have h3 := (h _).mp (Or.inr le_rfl)
      omega⟩

theorem scOpt_le_iff (S : SetSystem) (k : ℕ) :
    (∃ c, scOpt S = some c ∧ c ≤ k) ↔
      ∃ sub : List (List ℕ), IsSetCover S sub ∧ sub.length ≤ k := by
  rw [← optCoverSize_le_iff_exists_list]
  constructor
  · rintro ⟨c, hc, hle⟩
    obtain ⟨hcov, rfl⟩ := scOpt_eq_some_iff.mp hc
    exact ⟨hcov, hle⟩
  · rintro ⟨hcov, hle⟩
    exact ⟨S.optCoverSize, scOpt_eq_some_iff.mpr ⟨hcov, rfl⟩, hle⟩

theorem scOpt_eq_optionMin {S T₁ T₂ : SetSystem} {c₁ c₂ : ℕ}
    (hfwd : ∀ sub, IsSetCover S sub →
      (∃ sub₁, IsSetCover T₁ sub₁ ∧ sub₁.length + c₁ ≤ sub.length) ∨
      (∃ sub₂, IsSetCover T₂ sub₂ ∧ sub₂.length + c₂ ≤ sub.length))
    (hbwd1 : ∀ sub₁, IsSetCover T₁ sub₁ →
      ∃ sub, IsSetCover S sub ∧ sub.length ≤ sub₁.length + c₁)
    (hbwd2 : ∀ sub₂, IsSetCover T₂ sub₂ →
      ∃ sub, IsSetCover S sub ∧ sub.length ≤ sub₂.length + c₂) :
    scOpt S = optionMin ((scOpt T₁).map (· + c₁)) ((scOpt T₂).map (· + c₂)) := by
  symm
  rw [optionMin_eq_iff]
  intro k
  rw [scOpt_le_iff]
  constructor
  · rintro (⟨a, ha, hak⟩ | ⟨b, hb, hbk⟩)
    · cases h1 : scOpt T₁ with
      | none => simp [h1] at ha
      | some a₀ =>
        simp only [h1, Option.map_some, Option.some.injEq] at ha
        obtain ⟨sub₁, hcov₁, hlen₁⟩ := (scOpt_le_iff T₁ a₀).mp ⟨a₀, h1, le_rfl⟩
        obtain ⟨sub, hcov, hlen⟩ := hbwd1 sub₁ hcov₁
        exact ⟨sub, hcov, by omega⟩
    · cases h2 : scOpt T₂ with
      | none => simp [h2] at hb
      | some b₀ =>
        simp only [h2, Option.map_some, Option.some.injEq] at hb
        obtain ⟨sub₂, hcov₂, hlen₂⟩ := (scOpt_le_iff T₂ b₀).mp ⟨b₀, h2, le_rfl⟩
        obtain ⟨sub, hcov, hlen⟩ := hbwd2 sub₂ hcov₂
        exact ⟨sub, hcov, by omega⟩
  · rintro ⟨sub, hcov, hlen⟩
    rcases hfwd sub hcov with ⟨sub₁, hcov₁, hle₁⟩ | ⟨sub₂, hcov₂, hle₂⟩
    · obtain ⟨a₀, ha₀, hale⟩ := (scOpt_le_iff T₁ sub₁.length).mpr ⟨sub₁, hcov₁, le_rfl⟩
      exact Or.inl ⟨a₀ + c₁, by rw [ha₀]; rfl, by omega⟩
    · obtain ⟨b₀, hb₀, hble⟩ := (scOpt_le_iff T₂ sub₂.length).mpr ⟨sub₂, hcov₂, le_rfl⟩
      exact Or.inr ⟨b₀ + c₂, by rw [hb₀]; rfl, by omega⟩

/-! ### Optimality lemmas for primitive Set Cover operations -/

theorem scOpt_none_of_zero_freq {S : SetSystem} {e : ℕ} (he : e ∈ S.ground)
    (h0 : ∀ A ∈ S.sets, e ∉ A) : scOpt S = none := by
  rw [scOpt_eq_none_iff]
  intro h
  obtain ⟨sub, hsub, hcov⟩ := (coverable_iff_exists_list S).mp h
  obtain ⟨A, hAsub, heA⟩ := hcov e he
  exact h0 A (hsub A hAsub) heA

theorem scDropSet_opt_of_empty {S : SetSystem} {A : List ℕ} (hA : A = []) :
    scOpt S = scOpt (scDropSet S A) := by
  subst hA
  have h1 : scOpt S = (scOpt (scDropSet S [])).map (· + 0) := by
    apply scOpt_eq_map_add
    · intro sub ⟨hsub, hcov⟩
      refine ⟨sub.filter (· ≠ []), ⟨fun B hB => ?_, fun u hu => ?_⟩,
        by simpa using List.length_filter_le (· ≠ []) sub⟩
      · have hf := List.mem_filter.mp hB
        exact (List.mem_erase_of_ne (by simpa using hf.2)).mpr (hsub B hf.1)
      · obtain ⟨B, hBsub, huB⟩ := hcov u hu
        have hne : B ≠ [] := fun h => by simp [h] at huB
        exact ⟨B, List.mem_filter.mpr ⟨hBsub, decide_eq_true hne⟩, huB⟩
    · intro sub' ⟨hsub', hcov'⟩
      exact ⟨sub', ⟨fun B hB => List.mem_of_mem_erase (hsub' B hB), hcov'⟩, by omega⟩
  simpa using h1

theorem scDropSet_opt_of_sub {S : SetSystem} {A B : List ℕ}
    (hB : B ∈ S.sets.erase A) (hsubAB : ∀ e ∈ A, e ∈ B) :
    scOpt S = scOpt (scDropSet S A) := by
  have h1 : scOpt S = (scOpt (scDropSet S A)).map (· + 0) := by
    apply scOpt_eq_map_add
    · intro sub ⟨hsub, hcov⟩
      refine ⟨sub.map (fun X => if X = A then B else X), ⟨fun X hX => ?_, fun u hu => ?_⟩,
        by simp⟩
      · obtain ⟨Y, hY, rfl⟩ := List.mem_map.mp hX
        split_ifs with hYA
        · exact hB
        · exact (List.mem_erase_of_ne hYA).mpr (hsub Y hY)
      · obtain ⟨Y, hY, huY⟩ := hcov u hu
        refine ⟨if Y = A then B else Y, List.mem_map.mpr ⟨Y, hY, rfl⟩, ?_⟩
        split_ifs with hYA
        · exact hsubAB u (hYA ▸ huY)
        · exact huY
    · intro sub' ⟨hsub', hcov'⟩
      exact ⟨sub', ⟨fun X hX => List.mem_of_mem_erase (hsub' X hX), hcov'⟩, by omega⟩
  simpa using h1

theorem scTakeSet_opt_of_unique {S : SetSystem} {e : ℕ} {A : List ℕ}
    (he : e ∈ S.ground) (hA : A ∈ S.sets) (heA : e ∈ A)
    (huniq : ∀ B ∈ S.sets.erase A, e ∉ B) :
    scOpt S = (scOpt (scTakeSet S A)).map (· + 1) := by
  apply scOpt_eq_map_add
  · intro sub ⟨hsub, hcov⟩
    have hA_in : A ∈ sub := by
      obtain ⟨B, hBsub, heB⟩ := hcov e he
      by_cases hBA : B = A
      · exact hBA ▸ hBsub
      · exact absurd heB (huniq B ((List.mem_erase_of_ne hBA).mpr (hsub B hBsub)))
    let rest := sub.filter (· ≠ A)
    have hlen : rest.length + 1 ≤ sub.length := by
      have hp := List.perm_cons_erase hA_in
      have hfl := (hp.filter (· ≠ A)).length_eq
      rw [List.filter_cons] at hfl
      have hf : decide (A ≠ A) = false := by simp
      rw [hf] at hfl; simp only [Bool.false_eq_true, ↓reduceIte] at hfl
      have hle := List.length_filter_le (· ≠ A) (sub.erase A)
      have hpl := hp.length_eq; simp only [List.length_cons] at hpl
      change rest.length = _ at hfl; omega
    refine ⟨rest.map (fun B => B.filter (fun x => decide (x ∉ A))),
      ⟨fun X hX => ?_, fun u hu => ?_⟩, by simp only [List.length_map]; omega⟩
    · obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hX
      have hf := List.mem_filter.mp hB
      have hne : B ≠ A := by simpa using hf.2
      exact List.mem_map.mpr ⟨B, (List.mem_erase_of_ne hne).mpr (hsub B hf.1), rfl⟩
    · have hf := List.mem_filter.mp hu
      have huA : u ∉ A := decide_eq_true_eq.mp hf.2
      obtain ⟨B, hBsub, huB⟩ := hcov u hf.1
      have hBA : B ≠ A := fun h => huA (h ▸ huB)
      have hBr : B ∈ rest := List.mem_filter.mpr ⟨hBsub, decide_eq_true hBA⟩
      exact ⟨B.filter (fun x => decide (x ∉ A)), List.mem_map.mpr ⟨B, hBr, rfl⟩,
        List.mem_filter.mpr ⟨huB, decide_eq_true huA⟩⟩
  · intro sub' ⟨hsub', hcov'⟩
    classical
    let lift : List ℕ → List ℕ := fun X =>
      if h : ∃ B ∈ S.sets.erase A, B.filter (fun x => decide (x ∉ A)) = X then h.choose else []
    have hspec : ∀ X ∈ sub', lift X ∈ S.sets.erase A ∧
        (lift X).filter (fun x => decide (x ∉ A)) = X := fun X hX => by
      have hex : ∃ B ∈ S.sets.erase A, B.filter (fun x => decide (x ∉ A)) = X :=
        List.mem_map.mp (hsub' X hX)
      simp only [lift, hex, ↓reduceDIte]
      exact hex.choose_spec
    refine ⟨A :: sub'.map lift, ⟨fun B hB => ?_, fun u hu => ?_⟩,
      by simp only [List.length_cons, List.length_map]; omega⟩
    · rcases List.mem_cons.mp hB with rfl | hr
      · exact hA
      · obtain ⟨X, hX, rfl⟩ := List.mem_map.mp hr
        exact List.mem_of_mem_erase (hspec X hX).1
    · by_cases huA : u ∈ A
      · exact ⟨A, List.mem_cons_self, huA⟩
      · have huT : u ∈ (scTakeSet S A).ground := List.mem_filter.mpr ⟨hu, decide_eq_true huA⟩
        obtain ⟨X, hX, huX⟩ := hcov' u huT
        have hlift := (hspec X hX).2
        rw [← hlift] at huX
        exact ⟨lift X, List.mem_cons_of_mem _ (List.mem_map.mpr ⟨X, hX, rfl⟩),
          List.mem_of_mem_filter huX⟩

theorem scDropElem_opt_of_dom {S : SetSystem} {e₁ e₂ : ℕ}
    (he₁ : e₁ ∈ S.ground) (hne : e₁ ≠ e₂)
    (hdom : ∀ A ∈ S.sets, e₁ ∈ A → e₂ ∈ A) :
    scOpt S = scOpt (scDropElem S e₂) := by
  have h1 : scOpt S = (scOpt (scDropElem S e₂)).map (· + 0) := by
    apply scOpt_eq_map_add
    · intro sub ⟨hsub, hcov⟩
      refine ⟨sub.map (fun B => B.filter (· ≠ e₂)), ⟨fun X hX => ?_, fun u hu => ?_⟩, by simp⟩
      · obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hX
        exact List.mem_map.mpr ⟨B, hsub B hB, rfl⟩
      · have hf := List.mem_filter.mp hu
        obtain ⟨B, hB, huB⟩ := hcov u hf.1
        exact ⟨B.filter (· ≠ e₂), List.mem_map.mpr ⟨B, hB, rfl⟩,
          List.mem_filter.mpr ⟨huB, hf.2⟩⟩
    · intro sub' ⟨hsub', hcov'⟩
      classical
      let lift : List ℕ → List ℕ := fun X =>
        if h : ∃ B ∈ S.sets, B.filter (· ≠ e₂) = X then h.choose else []
      have hspec : ∀ X ∈ sub', lift X ∈ S.sets ∧ (lift X).filter (· ≠ e₂) = X := fun X hX => by
        have hex : ∃ B ∈ S.sets, B.filter (· ≠ e₂) = X := List.mem_map.mp (hsub' X hX)
        simp only [lift, hex, ↓reduceDIte]
        exact hex.choose_spec
      refine ⟨sub'.map lift, ⟨fun B hB => ?_, fun u hu => ?_⟩, by simp⟩
      · obtain ⟨X, hX, rfl⟩ := List.mem_map.mp hB
        exact (hspec X hX).1
      · by_cases hue : u = e₂
        · subst hue
          have he1T : e₁ ∈ (scDropElem S u).ground :=
            List.mem_filter.mpr ⟨he₁, decide_eq_true hne⟩
          obtain ⟨X, hX, he1X⟩ := hcov' e₁ he1T
          have ⟨hBS, hfilt⟩ := hspec X hX
          rw [← hfilt] at he1X
          exact ⟨lift X, List.mem_map.mpr ⟨X, hX, rfl⟩,
            hdom (lift X) hBS (List.mem_of_mem_filter he1X)⟩
        · have huT : u ∈ (scDropElem S e₂).ground :=
            List.mem_filter.mpr ⟨hu, decide_eq_true hue⟩
          obtain ⟨X, hX, huX⟩ := hcov' u huT
          rw [← (hspec X hX).2] at huX
          exact ⟨lift X, List.mem_map.mpr ⟨X, hX, rfl⟩, List.mem_of_mem_filter huX⟩
  simpa using h1

theorem scBranch_opt_general {S : SetSystem} {A : List ℕ} (hA : A ∈ S.sets) :
    scOpt S = optionMin ((scOpt (scTakeSet S A)).map (· + 1))
                        ((scOpt (scDropSet S A)).map (· + 0)) := by
  apply scOpt_eq_optionMin
  · intro sub ⟨hsub, hcov⟩
    by_cases hA_in : A ∈ sub
    · left
      let rest := sub.filter (· ≠ A)
      have hlen : rest.length + 1 ≤ sub.length := by
        have hp := List.perm_cons_erase hA_in
        have hfl := (hp.filter (· ≠ A)).length_eq
        rw [List.filter_cons] at hfl
        have hf : decide (A ≠ A) = false := by simp
        rw [hf] at hfl; simp only [Bool.false_eq_true, ↓reduceIte] at hfl
        have hle := List.length_filter_le (· ≠ A) (sub.erase A)
        have hpl := hp.length_eq; simp only [List.length_cons] at hpl
        change rest.length = _ at hfl; omega
      refine ⟨rest.map (fun B => B.filter (fun x => decide (x ∉ A))),
        ⟨fun X hX => ?_, fun u hu => ?_⟩, by simp only [List.length_map]; omega⟩
      · obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hX
        have hf := List.mem_filter.mp hB
        exact List.mem_map.mpr
          ⟨B, (List.mem_erase_of_ne (by simpa using hf.2)).mpr (hsub B hf.1), rfl⟩
      · have hf := List.mem_filter.mp hu
        have huA : u ∉ A := decide_eq_true_eq.mp hf.2
        obtain ⟨B, hBsub, huB⟩ := hcov u hf.1
        have hBA : B ≠ A := fun h => huA (h ▸ huB)
        exact ⟨B.filter (fun x => decide (x ∉ A)),
          List.mem_map.mpr ⟨B, List.mem_filter.mpr ⟨hBsub, decide_eq_true hBA⟩, rfl⟩,
          List.mem_filter.mpr ⟨huB, decide_eq_true huA⟩⟩
    · right
      refine ⟨sub, ⟨fun B hB => ?_, hcov⟩, by omega⟩
      have hBA : B ≠ A := fun h => hA_in (h ▸ hB)
      exact (List.mem_erase_of_ne hBA).mpr (hsub B hB)
  · intro sub₁ ⟨hsub₁, hcov₁⟩
    classical
    let lift : List ℕ → List ℕ := fun X =>
      if h : ∃ B ∈ S.sets.erase A, B.filter (fun x => decide (x ∉ A)) = X then h.choose else []
    have hspec : ∀ X ∈ sub₁, lift X ∈ S.sets.erase A ∧
        (lift X).filter (fun x => decide (x ∉ A)) = X := fun X hX => by
      have hex : ∃ B ∈ S.sets.erase A, B.filter (fun x => decide (x ∉ A)) = X :=
        List.mem_map.mp (hsub₁ X hX)
      simp only [lift, hex, ↓reduceDIte]
      exact hex.choose_spec
    refine ⟨A :: sub₁.map lift, ⟨fun B hB => ?_, fun u hu => ?_⟩,
      by simp only [List.length_cons, List.length_map]; omega⟩
    · rcases List.mem_cons.mp hB with rfl | hr
      · exact hA
      · obtain ⟨X, hX, rfl⟩ := List.mem_map.mp hr
        exact List.mem_of_mem_erase (hspec X hX).1
    · by_cases huA : u ∈ A
      · exact ⟨A, List.mem_cons_self, huA⟩
      · have huT : u ∈ (scTakeSet S A).ground := List.mem_filter.mpr ⟨hu, decide_eq_true huA⟩
        obtain ⟨X, hX, huX⟩ := hcov₁ u huT
        rw [← (hspec X hX).2] at huX
        exact ⟨lift X, List.mem_cons_of_mem _ (List.mem_map.mpr ⟨X, hX, rfl⟩),
          List.mem_of_mem_filter huX⟩
  · intro sub₂ ⟨hsub₂, hcov₂⟩
    exact ⟨sub₂, ⟨fun B hB => List.mem_of_mem_erase (hsub₂ B hB), hcov₂⟩, by omega⟩

/-! ### Bounded connected components (SC-R5) -/

/-- Whether two sets share at least one element. -/
@[expose] def setsShareElem (A B : List ℕ) : Bool :=
  A.any (fun e => decide (e ∈ B))

theorem setsShareElem_eq_true_iff (A B : List ℕ) :
    setsShareElem A B = true ↔ ∃ e, e ∈ A ∧ e ∈ B := by
  simp [setsShareElem]

/-- One BFS expansion step over `S.sets` from a subset `curr`. -/
@[expose] def expandCompStep (S : SetSystem) (curr : List (List ℕ)) : List (List ℕ) :=
  S.sets.filter (fun B => curr.any (fun A => setsShareElem A B))

/-- Six-round BFS closure starting from `[A]`, capturing any component of size `≤ 5`. -/
@[expose] def smallCompFrom (S : SetSystem) (A : List ℕ) : List (List ℕ) :=
  let c1 := expandCompStep S [A]
  let c2 := expandCompStep S c1
  let c3 := expandCompStep S c2
  let c4 := expandCompStep S c3
  let c5 := expandCompStep S c4
  expandCompStep S c5

/-- Boolean test that `comp` is closed under element-sharing adjacency inside `S.sets`. -/
@[expose] def isClosedComp (S : SetSystem) (comp : List (List ℕ)) : Bool :=
  S.sets.all (fun B => !(comp.any (fun X => setsShareElem X B)) || decide (B ∈ comp))

/-- Exact brute-force minimum set cover for a set list of length at most `d`. -/
@[expose] def minCoverSmall (U : List ℕ) : ℕ → List (List ℕ) → Option ℕ
  | _, [] => if U.isEmpty then some 0 else none
  | 0, _ => none
  | d + 1, A :: rest =>
    optionMin ((minCoverSmall (U.filter (fun e => decide (e ∉ A))) d rest).map (· + 1))
              (minCoverSmall U d rest)

theorem minCoverSmall_eq_scOpt (U : List ℕ) (d : ℕ) (C : List (List ℕ)) (hle : C.length ≤ d) :
    minCoverSmall U d C = scOpt ⟨U, C⟩ := by
  induction C generalizing U d with
  | nil =>
    unfold minCoverSmall
    cases hU : U with
    | nil =>
      simp only [List.isEmpty_nil, ↓reduceIte]
      have hcov : SetSystem.Coverable ⟨[], []⟩ := ⟨∅, fun u hu => by simp at hu⟩
      have h0 : scOpt ⟨[], []⟩ = some 0 := by
        have hiff := (scOpt_le_iff ⟨[], []⟩ 0).mpr ⟨[], ⟨fun _ h => by simp at h,
          fun _ h => by simp at h⟩, le_rfl⟩
        obtain ⟨c, hc, hle0⟩ := hiff
        rw [hc]; congr; omega
      exact h0.symm
    | cons u ur =>
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
      exact (scOpt_none_of_zero_freq (S := ⟨u :: ur, []⟩) (e := u) List.mem_cons_self
        fun A hA => by simp at hA).symm
  | cons A rest ih =>
    cases d with
    | zero => simp at hle
    | succ d' =>
      simp only [List.length_cons] at hle
      simp only [minCoverSmall, ih _ d' (by omega)]
      have htake : scTakeSet ⟨U, A :: rest⟩ A =
          ⟨U.filter (fun e => decide (e ∉ A)),
           rest.map (fun B => B.filter (fun e => decide (e ∉ A)))⟩ :=
        congrArg₂ SetSystem.mk (scTakeSet_ground ⟨U, A :: rest⟩ A)
          (by simp [List.erase_cons_head])
      have hdrop : scDropSet ⟨U, A :: rest⟩ A = ⟨U, rest⟩ :=
        congrArg₂ SetSystem.mk (scDropSet_ground ⟨U, A :: rest⟩ A)
          (by simp [List.erase_cons_head])
      have htake_opt : scOpt ⟨U.filter (fun e => decide (e ∉ A)), rest⟩ =
          scOpt (scTakeSet ⟨U, A :: rest⟩ A) := by
        rw [htake]
        have h0 : scOpt ⟨U.filter (fun e => decide (e ∉ A)), rest⟩ =
            (scOpt ⟨U.filter (fun e => decide (e ∉ A)),
              rest.map (fun B => B.filter (fun e => decide (e ∉ A)))⟩).map (· + 0) := by
          apply scOpt_eq_map_add
          · intro sub ⟨hsub, hcov⟩
            refine ⟨sub.map (fun B => B.filter (fun e => decide (e ∉ A))),
              ⟨fun X hX => ?_, fun u hu => ?_⟩, by simp⟩
            · obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hX
              exact List.mem_map.mpr ⟨B, hsub B hB, rfl⟩
            · obtain ⟨B, hB, huB⟩ := hcov u hu
              exact ⟨B.filter (fun e => decide (e ∉ A)), List.mem_map.mpr ⟨B, hB, rfl⟩,
                List.mem_filter.mpr ⟨huB, (List.mem_filter.mp hu).2⟩⟩
          · intro sub' ⟨hsub', hcov'⟩
            classical
            let lift : List ℕ → List ℕ := fun X =>
              if h : ∃ B ∈ rest, B.filter (fun e => decide (e ∉ A)) = X then h.choose else []
            have hspec : ∀ X ∈ sub', lift X ∈ rest ∧
                (lift X).filter (fun e => decide (e ∉ A)) = X := fun X hX => by
              have hex := List.mem_map.mp (hsub' X hX)
              simp only [lift, hex, ↓reduceDIte]; exact hex.choose_spec
            refine ⟨sub'.map lift, ⟨fun B hB => ?_, fun u hu => ?_⟩, by simp⟩
            · obtain ⟨X, hX, rfl⟩ := List.mem_map.mp hB; exact (hspec X hX).1
            · obtain ⟨X, hX, huX⟩ := hcov' u hu
              rw [← (hspec X hX).2] at huX
              exact ⟨lift X, List.mem_map.mpr ⟨X, hX, rfl⟩, List.mem_of_mem_filter huX⟩
        simpa using h0
      have hgen := scBranch_opt_general (S := ⟨U, A :: rest⟩) (A := A) List.mem_cons_self
      rw [hdrop] at hgen
      rw [htake_opt, hgen]
      simp

private theorem list_length_filter_add_not {α : Type*} (l : List α) (p : α → Bool) :
    (l.filter p).length + (l.filter (fun x => !p x)).length = l.length := by
  induction l with
  | nil => simp
  | cons a r ih =>
    simp only [List.filter_cons, List.length_cons]
    cases p a <;> simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
      List.length_cons] <;> omega

theorem scCompSplit_opt {S : SetSystem} {comp : List (List ℕ)}
    (hsub : ∀ A ∈ comp, A ∈ S.sets)
    (hclosed : isClosedComp S comp = true) :
    let U₁ := S.ground.filter (fun e => comp.any (fun A => decide (e ∈ A)))
    let U₂ := S.ground.filter (fun e => !comp.any (fun A => decide (e ∈ A)))
    let C₂ := S.sets.filter (fun B => decide (B ∉ comp))
    scOpt S = optionAdd (scOpt ⟨U₁, comp⟩) (scOpt ⟨U₂, C₂⟩) := by
  intro U₁ U₂ C₂
  have hdisj : ∀ B ∈ C₂, ∀ e ∈ U₁, e ∉ B := fun B hB e he heB => by
    have hBf := List.mem_filter.mp hB
    have hBnot : B ∉ comp := decide_eq_true_eq.mp hBf.2
    have hef := List.mem_filter.mp he
    obtain ⟨A, hAcomp, heA⟩ := List.any_eq_true.mp hef.2
    have heA' : e ∈ A := decide_eq_true_eq.mp heA
    have hall := List.all_eq_true.mp hclosed B hBf.1
    simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hall
    rcases hall with hno | hbin
    · have : comp.any (fun X => setsShareElem X B) = true :=
        List.any_eq_true.mpr ⟨A, hAcomp, (setsShareElem_eq_true_iff A B).mpr ⟨e, heA', heB⟩⟩
      rw [this] at hno; contradiction
    · exact hBnot hbin
  have hdisj2 : ∀ A ∈ comp, ∀ e ∈ U₂, e ∉ A := fun A hA e he heA => by
    have hef := List.mem_filter.mp he
    have hno : comp.any (fun X => decide (e ∈ X)) = false := by simpa using hef.2
    have : comp.any (fun X => decide (e ∈ X)) = true :=
      List.any_eq_true.mpr ⟨A, hA, decide_eq_true heA⟩
    rw [this] at hno; contradiction
  have hopt_iff : ∀ k : ℕ, (∃ c, scOpt S = some c ∧ c ≤ k) ↔
      ∃ c, optionAdd (scOpt ⟨U₁, comp⟩) (scOpt ⟨U₂, C₂⟩) = some c ∧ c ≤ k := fun k => by
    rw [scOpt_le_iff]
    constructor
    · rintro ⟨sub, ⟨hsubS, hcov⟩, hlen⟩
      let sub₁ := sub.filter (fun B => decide (B ∈ comp))
      let sub₂ := sub.filter (fun B => decide (B ∉ comp))
      have hlen12 : sub₁.length + sub₂.length = sub.length := by
        have h := list_length_filter_add_not sub (fun B => decide (B ∈ comp))
        have h2 : sub.filter (fun B => !decide (B ∈ comp)) = sub₂ := by
          apply List.filter_congr; intro B _; by_cases hB : B ∈ comp <;> simp [hB]
        simpa only [h2] using h
      have hcov1 : IsSetCover ⟨U₁, comp⟩ sub₁ := by
        refine ⟨fun A hA => decide_eq_true_eq.mp (List.mem_filter.mp hA).2, fun u hu => ?_⟩
        obtain ⟨B, hBsub, huB⟩ := hcov u (List.mem_of_mem_filter hu)
        by_cases hBc : B ∈ comp
        · exact ⟨B, List.mem_filter.mpr ⟨hBsub, decide_eq_true hBc⟩, huB⟩
        · exact absurd huB (hdisj B (List.mem_filter.mpr ⟨hsubS B hBsub, decide_eq_true hBc⟩) u hu)
      have hcov2 : IsSetCover ⟨U₂, C₂⟩ sub₂ := by
        refine ⟨fun B hB => ?_, fun u hu => ?_⟩
        · have hf := List.mem_filter.mp hB
          exact List.mem_filter.mpr ⟨hsubS B hf.1, hf.2⟩
        · obtain ⟨B, hBsub, huB⟩ := hcov u (List.mem_of_mem_filter hu)
          by_cases hBc : B ∈ comp
          · exact absurd huB (hdisj2 B hBc u hu)
          · exact ⟨B, List.mem_filter.mpr ⟨hBsub, decide_eq_true hBc⟩, huB⟩
      obtain ⟨c₁, hc₁, hle₁⟩ := (scOpt_le_iff ⟨U₁, comp⟩ sub₁.length).mpr ⟨sub₁, hcov1, le_rfl⟩
      obtain ⟨c₂, hc₂, hle₂⟩ := (scOpt_le_iff ⟨U₂, C₂⟩ sub₂.length).mpr ⟨sub₂, hcov2, le_rfl⟩
      exact ⟨c₁ + c₂, by rw [hc₁, hc₂]; rfl, by omega⟩
    · rintro ⟨c, hadd, hck⟩
      cases h1 : scOpt ⟨U₁, comp⟩ with
      | none => simp [h1, optionAdd] at hadd
      | some c₁ =>
        cases h2 : scOpt ⟨U₂, C₂⟩ with
        | none => simp [h1, h2, optionAdd] at hadd
        | some c₂ =>
          simp only [h1, h2, optionAdd, Option.some.injEq] at hadd
          obtain ⟨sub₁, ⟨hsub₁, hcov₁⟩, hlen₁⟩ := (scOpt_le_iff ⟨U₁, comp⟩ c₁).mp ⟨c₁, h1, le_rfl⟩
          obtain ⟨sub₂, ⟨hsub₂, hcov₂⟩, hlen₂⟩ := (scOpt_le_iff ⟨U₂, C₂⟩ c₂).mp ⟨c₂, h2, le_rfl⟩
          refine ⟨sub₁ ++ sub₂, ⟨fun B hB => ?_, fun u hu => ?_⟩,
            by simp only [List.length_append]; omega⟩
          · rcases List.mem_append.mp hB with hB1 | hB2
            · exact hsub B (hsub₁ B hB1)
            · exact List.mem_of_mem_filter (hsub₂ B hB2)
          · by_cases hu1 : comp.any (fun A => decide (u ∈ A)) = true
            · obtain ⟨A, hA, huA⟩ := hcov₁ u (List.mem_filter.mpr ⟨hu, hu1⟩)
              exact ⟨A, List.mem_append_left _ hA, huA⟩
            · have hu2 : !comp.any (fun A => decide (u ∈ A)) = true := by
                cases h : comp.any (fun A => decide (u ∈ A)) <;> simp_all
              obtain ⟨B, hB, huB⟩ := hcov₂ u (List.mem_filter.mpr ⟨hu, hu2⟩)
              exact ⟨B, List.mem_append_right _ hB, huB⟩
  cases hL : scOpt S with
  | none =>
    cases hR : optionAdd (scOpt ⟨U₁, comp⟩) (scOpt ⟨U₂, C₂⟩) with
    | none => rfl
    | some c =>
      have := (hopt_iff c).mpr ⟨c, hR, le_rfl⟩
      simp [hL] at this
  | some cL =>
    cases hR : optionAdd (scOpt ⟨U₁, comp⟩) (scOpt ⟨U₂, C₂⟩) with
    | none =>
      have := (hopt_iff cL).mp ⟨cL, hL, le_rfl⟩
      simp [hR] at this
    | some cR =>
      have h1 := (hopt_iff cL).mp ⟨cL, hL, le_rfl⟩
      have h2 := (hopt_iff cR).mpr ⟨cR, hR, le_rfl⟩
      simp only [hL, hR, Option.some.injEq, exists_eq_left'] at h1 h2
      congr; omega

/-! ### Executable Reduction Rules SC-R1 through SC-R5 -/

/-- SC-R1: drop an empty set or a set contained in another set in `S.sets`. -/
@[expose] def scRule1Step (S : SetSystem) : Option (SetSystem × ℕ) :=
  match S.sets.find? (fun A =>
      A.isEmpty || (S.sets.erase A).any (fun B => A.all (fun e => decide (e ∈ B)))) with
  | none => none
  | some A => some (scDropSet S A, 0)

/-- SC-R2: detect a frequency-0 element (uncoverable → `some none`) or force the unique set
containing a frequency-1 element (`some (some (scTakeSet S A, 1))`). -/
@[expose] def scRule2Step (S : SetSystem) : Option (Option (SetSystem × ℕ)) :=
  match S.ground.find? (fun e => decide (elemFreq S e == 0)) with
  | some _ => some none
  | none =>
    match S.ground.find? (fun e => decide (elemFreq S e == 1)) with
    | none => none
    | some e =>
      match S.sets.find? (fun A => decide (e ∈ A)) with
      | none => some none
      | some A => some (some (scTakeSet S A, 1))

/-- SC-R3: drop an element `e₂` dominated by another element `e₁ ≠ e₂` (every set containing `e₁`
also contains `e₂`). -/
@[expose] def scRule3Step (S : SetSystem) : Option (SetSystem × ℕ) :=
  match S.ground.find? (fun e₂ =>
      S.ground.any (fun e₁ => decide (e₁ ≠ e₂) &&
        S.sets.all (fun A => !(decide (e₁ ∈ A)) || decide (e₂ ∈ A)))) with
  | none => none
  | some e₂ => some (scDropElem S e₂, 0)

/-- SC-R4: merge a frequency-2 element `u` whose two containing sets `A₁, A₂` both have length 2. -/
@[expose] def scRule4Step (S : SetSystem) : Option (SetSystem × ℕ) :=
  match S.ground.find? (fun u =>
      decide (elemFreq S u == 2) &&
        (S.sets.filter (fun A => decide (u ∈ A))).all (fun A => decide (A.length == 2))) with
  | none => none
  | some u =>
    match S.sets.filter (fun A => decide (u ∈ A)) with
    | [A₁, A₂] =>
      let a := (A₁.filter (· ≠ u)).headD 0
      let b := (A₂.filter (· ≠ u)).headD 0
      some (scMergeFreq2 S u a b A₁ A₂, 1)
    | _ => none

/-- SC-R5: solve and delete a closed connected component of at most 5 sets. -/
@[expose] def scRule5Step (S : SetSystem) : Option (Option (SetSystem × ℕ)) :=
  match S.sets.find? (fun A =>
      let comp := smallCompFrom S A
      decide (1 ≤ comp.length ∧ comp.length ≤ 5) && isClosedComp S comp) with
  | none => none
  | some A =>
    let comp := smallCompFrom S A
    let U₁ := S.ground.filter (fun e => comp.any (fun X => decide (e ∈ X)))
    let U₂ := S.ground.filter (fun e => !comp.any (fun X => decide (e ∈ X)))
    let C₂ := S.sets.filter (fun B => decide (B ∉ comp))
    match minCoverSmall U₁ 5 comp with
    | none => some none
    | some c => some (some (⟨U₂, C₂⟩, c))

/-- Unified single reduction step trying SC-R1, SC-R2, SC-R3, SC-R4, SC-R5 in order. -/
@[expose] def scReduceStep (S : SetSystem) : Option (Option (SetSystem × ℕ)) :=
  match scRule1Step S with
  | some r => some (some r)
  | none =>
    match scRule2Step S with
    | some r => some r
    | none =>
      match scRule3Step S with
      | some r => some (some r)
      | none =>
        match scRule4Step S with
        | some r => some (some r)
        | none => scRule5Step S

/-- Iterated reduction loop with explicit fuel and accumulated cover cost. -/
@[expose] def scReduceLoop : ℕ → SetSystem → ℕ → Option (SetSystem × ℕ)
  | 0, S, acc => some (S, acc)
  | fuel + 1, S, acc =>
    match scReduceStep S with
    | none => some (S, acc)
    | some none => none
    | some (some (T, c)) => scReduceLoop fuel T (acc + c)

/-- Exhaustive Set Cover reduction starting from a normalized set system. -/
@[expose] def scReduceAll (S : SetSystem) : Option (SetSystem × ℕ) :=
  scReduceLoop (S.ground.length + S.sets.length + 1) S 0

/-! ### Structural characterization of reduced bounded-4 set systems -/

/-- A normalized bounded-4 set system is fully reduced when none of SC-R1 through SC-R5 apply. -/
@[expose] def IsSCReduced (S : SetSystem) : Prop :=
  NormalizedSC S ∧
  (∀ A ∈ S.sets, A ≠ []) ∧
  (∀ A ∈ S.sets, ∀ B ∈ S.sets.erase A, ¬ (∀ e ∈ A, e ∈ B)) ∧
  (∀ e ∈ S.ground, 2 ≤ elemFreq S e) ∧
  (∀ e₁ ∈ S.ground, ∀ e₂ ∈ S.ground, e₁ ≠ e₂ → ∃ A ∈ S.sets, e₁ ∈ A ∧ e₂ ∉ A) ∧
  (∀ u ∈ S.ground, elemFreq S u = 2 → ∃ A ∈ S.sets, u ∈ A ∧ 3 ≤ A.length) ∧
  (∀ A ∈ S.sets, ∀ comp : List (List ℕ), A ∈ comp → (∀ X ∈ comp, X ∈ S.sets) →
    isClosedComp S comp = true → 6 ≤ comp.length)

theorem isSCReduced_nodup_sets {S : SetSystem} (hR : IsSCReduced S) : S.sets.Nodup := by
  rw [List.nodup_iff_count_le_one]
  intro A
  by_contra hgt
  have hge2 : 2 ≤ S.sets.count A := by omega
  have hA : A ∈ S.sets := List.count_pos_iff.mp (by omega)
  have hAe : A ∈ S.sets.erase A := by
    rw [← List.count_pos_iff, List.count_erase_self]; omega
  exact hR.2.2.1 A hA A hAe fun _ h => h

theorem isSCReduced_set_length_ge_two {S : SetSystem} (hR : IsSCReduced S)
    {A : List ℕ} (hA : A ∈ S.sets) : 2 ≤ A.length := by
  have hne := hR.2.1 A hA
  cases hAl : A with
  | nil => exact absurd hAl hne
  | cons u ur =>
    cases ur with
    | nil =>
      exfalso
      have hu : u ∈ S.ground := (hR.1.2 A hA).2.2 u (by simp [hAl])
      have hge2 := hR.2.2.2.1 u hu
      have hp : S.sets.Perm (A :: S.sets.erase A) := List.perm_cons_erase hA
      have hcnt : elemFreq S u = 1 + (S.sets.erase A).countP (fun B => decide (u ∈ B)) := by
        rw [elemFreq_eq_countP]
        rw [hp.countP_eq, List.countP_cons, hAl]
        simp [Nat.add_comm]
      have hpos : 0 < (S.sets.erase A).countP (fun B => decide (u ∈ B)) := by omega
      obtain ⟨B, hB, huB⟩ := List.countP_pos_iff.mp hpos
      exact hR.2.2.1 A hA B hB fun e he => by
        rw [hAl, List.mem_singleton] at he; subst he; exact decide_eq_true_eq.mp huB
    | cons v vr => simp

/-! ### Helper lemmas for `scMaxElem` and step invariants -/

private theorem scMaxElem_filter_le (S : SetSystem) (p : ℕ → Bool) :
    scMaxElem ⟨S.ground.filter p, []⟩ ≤ scMaxElem S := by
  rw [scMaxElem_eq_foldl]
  dsimp only
  have haux : ∀ (l : List ℕ) (acc : ℕ), acc ≤ scMaxElem S →
      (∀ e ∈ l, e ≤ scMaxElem S) → l.foldl max acc ≤ scMaxElem S := fun l => by
    induction l with
    | nil => intro acc h _; exact h
    | cons x r ih =>
      intro acc h hall
      simp only [List.foldl_cons]
      exact ih (max acc x) (Nat.max_le.mpr ⟨h, hall x List.mem_cons_self⟩)
        fun e he => hall e (List.mem_cons_of_mem _ he)
  exact haux (S.ground.filter p) 0 (Nat.zero_le _) fun e he =>
    le_scMaxElem (List.mem_of_mem_filter he)

theorem scMaxElem_takeSet_le (S : SetSystem) (A : List ℕ) :
    scMaxElem (scTakeSet S A) ≤ scMaxElem S :=
  scMaxElem_filter_le S (fun e => decide (e ∉ A))

theorem scMaxElem_dropElem_le (S : SetSystem) (e : ℕ) :
    scMaxElem (scDropElem S e) ≤ scMaxElem S :=
  scMaxElem_filter_le S (· ≠ e)

theorem scMaxElem_mergeFreq2_le (S : SetSystem) (u a b : ℕ) (A₁ A₂ : List ℕ) :
    scMaxElem (scMergeFreq2 S u a b A₁ A₂) ≤ scMaxElem S + 1 := by
  rw [scMaxElem_eq_foldl, scMergeFreq2_ground]
  simp only [List.foldl_cons, Nat.zero_max]
  have haux : ∀ (l : List ℕ) (acc : ℕ), acc ≤ scMaxElem S + 1 →
      (∀ e ∈ l, e ≤ scMaxElem S + 1) → l.foldl max acc ≤ scMaxElem S + 1 := fun l => by
    induction l with
    | nil => intro acc h _; exact h
    | cons x r ih =>
      intro acc h hall
      simp only [List.foldl_cons]
      exact ih (max acc x) (Nat.max_le.mpr ⟨h, hall x List.mem_cons_self⟩)
        fun e he => hall e (List.mem_cons_of_mem _ he)
  exact haux _ _ le_rfl fun e he =>
    Nat.le_succ_of_le (le_scMaxElem (List.mem_of_mem_filter he))

private theorem list_filter_two_perm {l : List (List ℕ)} {p : List ℕ → Bool}
    {a b : List ℕ} (h : l.filter p = [a, b]) :
    a ∈ l ∧ b ∈ l.erase a ∧ ∀ x ∈ (l.erase a).erase b, p x = false := by
  have hmem : ∀ x ∈ l.filter p, x ∈ l := fun x hx => (List.mem_filter.mp hx).1
  have ha : a ∈ l := hmem a (by rw [h]; simp)
  have hp1 : l.Perm (a :: l.erase a) := List.perm_cons_erase ha
  have hpa : p a = true := (List.mem_filter.mp (by rw [h]; exact List.mem_cons_self)).2
  have hfilt1 : (l.erase a).filter p = [b] := by
    have hperm := hp1.filter p
    rw [h, List.filter_cons] at hperm
    simp only [hpa, ↓reduceIte] at hperm
    exact (List.Perm.singleton_eq hperm.cons_inv).symm
  have hb : b ∈ l.erase a := (List.mem_filter.mp (by rw [hfilt1]; exact List.mem_cons_self)).1
  have hp2 : (l.erase a).Perm (b :: (l.erase a).erase b) := List.perm_cons_erase hb
  have hpb : p b = true := (List.mem_filter.mp (by rw [hfilt1]; exact List.mem_cons_self)).2
  have hfilt2 : ((l.erase a).erase b).filter p = [] := by
    have hperm := hp2.filter p
    rw [hfilt1, List.filter_cons] at hperm
    simp only [hpb, ↓reduceIte] at hperm
    exact (List.Perm.nil_eq hperm.cons_inv).symm
  refine ⟨ha, hb, fun x hx => ?_⟩
  by_contra hne
  have hpx : p x = true := by cases hpx' : p x <;> simp_all
  have : x ∈ ((l.erase a).erase b).filter p := List.mem_filter.mpr ⟨hx, hpx⟩
  rw [hfilt2] at this; simp at this

private theorem list_len2_nodup_perm {A : List ℕ} {u : ℕ}
    (hnd : A.Nodup) (hlen : A.length = 2) (hu : u ∈ A) :
    let a := (A.filter (· ≠ u)).headD 0
    A.Perm [u, a] ∧ u ≠ a ∧ a ∈ A := by
  cases A with
  | nil => simp at hlen
  | cons x r =>
    cases r with
    | nil => simp at hlen
    | cons y r' =>
      cases r' with
      | cons z _ => simp at hlen
      | nil =>
        simp only [List.nodup_cons, List.mem_singleton, List.not_mem_nil, not_false_eq_true,
          List.nodup_nil, and_self, and_true] at hnd
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl
        · have hf : [u, y].filter (· ≠ u) = [y] := by
            simp [Ne.symm hnd]
          simp only [hf, List.headD_cons]
          exact ⟨List.Perm.refl _, hnd, List.mem_cons_of_mem _ List.mem_cons_self⟩
        · have hf : [x, u].filter (· ≠ u) = [x] := by
            simp [hnd]
          simp only [hf, List.headD_cons]
          exact ⟨List.Perm.swap u x [], Ne.symm hnd, List.mem_cons_self⟩

private theorem list_filter_map_sum_le {α : Type*} (l : List α) (p : α → Bool) (f : α → ℕ) :
    ((l.filter p).map f).sum ≤ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a r ih =>
    simp only [List.filter_cons, List.map_cons, List.sum_cons]
    cases p a <;> simp only [Bool.false_eq_true, ↓reduceIte, List.map_cons, List.sum_cons] <;> omega

/-! ### Correctness of `scReduceStep` and `scReduceAll` -/

/-- Soundness and progress invariants of one `scReduceStep`. -/
theorem scReduceStep_spec {S : SetSystem} (hS : NormalizedSC S) :
    match scReduceStep S with
    | none => IsSCReduced S
    | some none => scOpt S = none
    | some (some (T, c)) =>
        NormalizedSC T ∧
        scOpt S = (scOpt T).map (· + c) ∧
        scMeasure T ≤ scMeasure S ∧
        T.ground.length ≤ S.ground.length ∧
        T.sets.length ≤ S.sets.length ∧
        T.ground.length + T.sets.length < S.ground.length + S.sets.length ∧
        scMaxElem T + T.ground.length ≤ scMaxElem S + S.ground.length := by
  unfold scReduceStep
  cases h1 : scRule1Step S with
  | some r1 =>
    -- SC-R1 fired
    simp only
    unfold scRule1Step at h1
    cases hf1 : S.sets.find? (fun A =>
        A.isEmpty || (S.sets.erase A).any (fun B => A.all (fun e => decide (e ∈ B)))) with
    | none => rw [hf1] at h1; contradiction
    | some A =>
      rw [hf1] at h1
      simp only [Option.some.injEq] at h1
      subst h1
      have hA : A ∈ S.sets := List.mem_of_find?_eq_some hf1
      have hcond := List.find?_some hf1
      simp only [Bool.or_eq_true, List.isEmpty_iff, List.any_eq_true, List.all_eq_true,
        decide_eq_true_eq] at hcond
      have hopt : scOpt S = (scOpt (scDropSet S A)).map (· + 0) := by
        simp only [Nat.add_zero, Option.map_id']
        rcases hcond with rfl | ⟨B, hB, hsub⟩
        · exact scDropSet_opt_of_empty rfl
        · exact scDropSet_opt_of_sub hB hsub
      have hlen_lt : (S.sets.erase A).length < S.sets.length := by
        rw [List.length_erase_of_mem hA]; have := List.length_pos_of_mem hA; omega
      exact ⟨scDropSet_normalized hS A, hopt, scDropSet_measure_le S A, le_rfl,
        Nat.le_of_lt hlen_lt, by rw [scDropSet_ground, scDropSet_sets]; omega,
        by rw [scMaxElem_eq_foldl, scMaxElem_eq_foldl, scDropSet_ground]⟩
  | none =>
    have hno1 : (∀ A ∈ S.sets, A ≠ []) ∧
        (∀ A ∈ S.sets, ∀ B ∈ S.sets.erase A, ¬ (∀ e ∈ A, e ∈ B)) := by
      unfold scRule1Step at h1
      cases hf1 : S.sets.find? (fun A =>
          A.isEmpty || (S.sets.erase A).any (fun B => A.all (fun e => decide (e ∈ B)))) with
      | some A => rw [hf1] at h1; contradiction
      | none =>
        have hall := List.find?_eq_none.mp hf1
        refine ⟨fun A hA hnil => ?_, fun A hA B hB hsub => ?_⟩
        · have hb := hall A hA; subst hnil; simp at hb
        · have hb := hall A hA
          have htrue : (A.isEmpty || (S.sets.erase A).any
              (fun B => A.all (fun e => decide (e ∈ B)))) = true := by
            simp only [Bool.or_eq_true, List.any_eq_true, List.all_eq_true, decide_eq_true_eq]
            exact Or.inr ⟨B, hB, hsub⟩
          exact hb htrue
    cases h2 : scRule2Step S with
    | some r2 =>
      -- SC-R2 fired
      simp only
      unfold scRule2Step at h2
      cases hf0 : S.ground.find? (fun e => decide (elemFreq S e == 0)) with
      | some e =>
        rw [hf0] at h2; simp only [Option.some.injEq] at h2; subst h2
        have he := List.mem_of_find?_eq_some hf0
        have h0 : elemFreq S e = 0 := by simpa using List.find?_some hf0
        exact scOpt_none_of_zero_freq he fun A hA heA => by
          have : 0 < elemFreq S e := List.countP_pos_iff.mpr ⟨A, hA, decide_eq_true heA⟩
          omega
      | none =>
        rw [hf0] at h2
        cases hf1 : S.ground.find? (fun e => decide (elemFreq S e == 1)) with
        | none => rw [hf1] at h2; contradiction
        | some e =>
          simp only [hf1] at h2
          have he := List.mem_of_find?_eq_some hf1
          have hfreq1 : elemFreq S e = 1 := by simpa using List.find?_some hf1
          cases hfA : S.sets.find? (fun A => decide (e ∈ A)) with
          | none =>
            simp only [hfA, Option.some.injEq] at h2; subst h2
            exact scOpt_none_of_zero_freq he fun A hA heA =>
              List.find?_eq_none.mp hfA A hA (decide_eq_true heA)
          | some A =>
            simp only [hfA, Option.some.injEq] at h2; subst h2
            have hA := List.mem_of_find?_eq_some hfA
            have heA : e ∈ A := by simpa using List.find?_some hfA
            have huniq : ∀ B ∈ S.sets.erase A, e ∉ B := fun B hB heB => by
              have hp := List.perm_cons_erase hA
              have hc : elemFreq S e = 1 + (S.sets.erase A).countP (fun X => decide (e ∈ X)) := by
                rw [elemFreq_eq_countP]
                rw [hp.countP_eq, List.countP_cons, decide_eq_true heA]
                simp [Nat.add_comm]
              have hpos : 0 < (S.sets.erase A).countP (fun X => decide (e ∈ X)) :=
                List.countP_pos_iff.mpr ⟨B, hB, decide_eq_true heB⟩
              omega
            have hglen : (scTakeSet S A).ground.length ≤ S.ground.length :=
              List.length_filter_le _ _
            have hslen : (scTakeSet S A).sets.length < S.sets.length := by
              simp only [scTakeSet_sets, List.length_map, List.length_erase_of_mem hA]
              have := List.length_pos_of_mem hA; omega
            have hmax := scMaxElem_takeSet_le S A
            exact ⟨scTakeSet_normalized hS A, scTakeSet_opt_of_unique he hA heA huniq,
              scTakeSet_measure_le hA, hglen, Nat.le_of_lt hslen, by omega, by omega⟩
    | none =>
      have hno2 : ∀ e ∈ S.ground, 2 ≤ elemFreq S e := by
        unfold scRule2Step at h2
        cases hf0 : S.ground.find? (fun e => decide (elemFreq S e == 0)) with
        | some _ => simp only [hf0] at h2; contradiction
        | none =>
          simp only [hf0] at h2
          cases hf1 : S.ground.find? (fun e => decide (elemFreq S e == 1)) with
          | some e =>
            simp only [hf1] at h2
            cases hA : S.sets.find? (fun A => decide (e ∈ A)) <;> simp [hA] at h2
          | none =>
            intro e he
            have h0 := List.find?_eq_none.mp hf0 e he
            have h1' := List.find?_eq_none.mp hf1 e he
            simp only [beq_iff_eq, decide_eq_true_eq] at h0 h1'
            omega
      cases h3 : scRule3Step S with
      | some r3 =>
        -- SC-R3 fired
        simp only
        unfold scRule3Step at h3
        cases hf3 : S.ground.find? (fun e₂ =>
            S.ground.any (fun e₁ => decide (e₁ ≠ e₂) &&
              S.sets.all (fun A => !(decide (e₁ ∈ A)) || decide (e₂ ∈ A)))) with
        | none => rw [hf3] at h3; contradiction
        | some e₂ =>
          rw [hf3] at h3; simp only [Option.some.injEq] at h3; subst h3
          have he₂ := List.mem_of_find?_eq_some hf3
          have hcond := List.find?_some hf3
          simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
            Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hcond
          obtain ⟨e₁, he₁, hne, hdom⟩ := hcond
          have hdom' : ∀ A ∈ S.sets, e₁ ∈ A → e₂ ∈ A := fun A hA h1A =>
            (hdom A hA).resolve_left (not_not.mpr h1A)
          have hopt : scOpt S = (scOpt (scDropElem S e₂)).map (· + 0) := by
            simp only [Nat.add_zero, Option.map_id']
            exact scDropElem_opt_of_dom he₁ hne hdom'
          have hglen : (scDropElem S e₂).ground.length < S.ground.length :=
            List.length_filter_lt_length_iff_exists.mpr ⟨e₂, he₂, by simp⟩
          have hslen : (scDropElem S e₂).sets.length = S.sets.length := List.length_map _
          have hmeas : scMeasure (scDropElem S e₂) ≤ scMeasure S := by
            have := scDropElem_measure he₂; omega
          have hmax := scMaxElem_dropElem_le S e₂
          exact ⟨scDropElem_normalized hS e₂, hopt, hmeas, Nat.le_of_lt hglen,
            hslen.le, by dsimp only; omega, by dsimp only; omega⟩
      | none =>
        have hno3 : ∀ e₁ ∈ S.ground, ∀ e₂ ∈ S.ground, e₁ ≠ e₂ →
            ∃ A ∈ S.sets, e₁ ∈ A ∧ e₂ ∉ A := by
          unfold scRule3Step at h3
          cases hf3 : S.ground.find? (fun e₂ =>
              S.ground.any (fun e₁ => decide (e₁ ≠ e₂) &&
                S.sets.all (fun A => !(decide (e₁ ∈ A)) || decide (e₂ ∈ A)))) with
          | some _ => rw [hf3] at h3; contradiction
          | none =>
            intro e₁ he₁ e₂ he₂ hne
            by_contra hnot
            push Not at hnot
            have hfail := List.find?_eq_none.mp hf3 e₂ he₂
            have htrue : S.ground.any (fun e₁ => decide (e₁ ≠ e₂) &&
                S.sets.all (fun A => !(decide (e₁ ∈ A)) || decide (e₂ ∈ A))) = true := by
              rw [List.any_eq_true]
              refine ⟨e₁, he₁, Bool.and_eq_true_iff.mpr ⟨decide_eq_true hne, ?_⟩⟩
              rw [List.all_eq_true]
              intro A hA
              by_cases h1A : e₁ ∈ A
              · simp [h1A, hnot A hA h1A]
              · simp [h1A]
            exact hfail htrue
        cases h4 : scRule4Step S with
        | some r4 =>
          -- SC-R4 fired
          simp only
          unfold scRule4Step at h4
          cases hf4 : S.ground.find? (fun u =>
              decide (elemFreq S u == 2) &&
                (S.sets.filter (fun A => decide (u ∈ A))).all
                  (fun A => decide (A.length == 2))) with
          | none => simp only [hf4] at h4; contradiction
          | some u =>
            simp only [hf4] at h4
            have hu_g := List.mem_of_find?_eq_some hf4
            have hcond := List.find?_some hf4
            simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at hcond
            cases hfilt : S.sets.filter (fun A => decide (u ∈ A)) with
            | nil => simp only [hfilt] at h4; contradiction
            | cons A₁ r =>
              cases r with
              | nil => simp only [hfilt] at h4; contradiction
              | cons A₂ r' =>
                cases r' with
                | cons _ _ => simp only [hfilt] at h4; contradiction
                | nil =>
                  simp only [hfilt, Option.some.injEq] at h4
                  subst h4
                  obtain ⟨hA₁, hA₂, hu_only_b⟩ := list_filter_two_perm hfilt
                  have hu_only : ∀ B ∈ (S.sets.erase A₁).erase A₂, u ∉ B := fun B hB =>
                    decide_eq_false_iff_not.mp (hu_only_b B hB)
                  have hA₂S : A₂ ∈ S.sets := List.mem_of_mem_erase hA₂
                  have hA1m : A₁ ∈ S.sets.filter (fun A => decide (u ∈ A)) := by
                    rw [hfilt]; exact List.mem_cons_self
                  have hA2m : A₂ ∈ S.sets.filter (fun A => decide (u ∈ A)) := by
                    rw [hfilt]; exact List.mem_cons_of_mem _ List.mem_cons_self
                  have huA₁ : u ∈ A₁ := decide_eq_true_eq.mp (List.mem_filter.mp hA1m).2
                  have huA₂ : u ∈ A₂ := decide_eq_true_eq.mp (List.mem_filter.mp hA2m).2
                  have hlen1 : A₁.length = 2 := hcond.2 A₁ hA1m
                  have hlen2 : A₂.length = 2 := hcond.2 A₂ hA2m
                  obtain ⟨hA1p, hu_ne_a, ha_in⟩ :=
                    list_len2_nodup_perm (hS.2 A₁ hA₁).1 hlen1 huA₁
                  obtain ⟨hA2p, hu_ne_b, hb_in⟩ :=
                    list_len2_nodup_perm (hS.2 A₂ hA₂S).1 hlen2 huA₂
                  set a := (A₁.filter (· ≠ u)).headD 0
                  set b := (A₂.filter (· ≠ u)).headD 0
                  have ha_g : a ∈ S.ground := (hS.2 A₁ hA₁).2.2 a ha_in
                  have hb_g : b ∈ S.ground := (hS.2 A₂ hA₂S).2.2 b hb_in
                  have ha_ne_b : a ≠ b := fun hab => by
                    apply hno1.2 A₁ hA₁ A₂ hA₂
                    intro x hx
                    rw [hA1p.mem_iff] at hx
                    rw [hA2p.mem_iff]
                    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
                    rcases hx with rfl | rfl
                    · exact Or.inl rfl
                    · exact Or.inr hab
                  have hmeas : scMeasure (scMergeFreq2 S u a b A₁ A₂) ≤ scMeasure S := by
                    have := scMergeFreq2_measure_lt (u := u) (a := a) (b := b) hA₁ hA₂ hlen1 hlen2
                    omega
                  have hglen : (scMergeFreq2 S u a b A₁ A₂).ground.length + 2 =
                      S.ground.length := by
                    have hp1 := List.perm_cons_erase hu_g
                    have ha_e : a ∈ S.ground.erase u :=
                      (List.mem_erase_of_ne (Ne.symm hu_ne_a)).mpr ha_g
                    have hp2 := hp1.trans ((List.perm_cons_erase ha_e).cons u)
                    have hb_e : b ∈ (S.ground.erase u).erase a :=
                      (List.mem_erase_of_ne (Ne.symm ha_ne_b)).mpr
                        ((List.mem_erase_of_ne (Ne.symm hu_ne_b)).mpr hb_g)
                    have hp3 := hp2.trans (((List.perm_cons_erase hb_e).cons a).cons u)
                    have hnd3 : (u :: a :: b :: ((S.ground.erase u).erase a).erase b).Nodup :=
                      hp3.nodup_iff.mp hS.1
                    have hrest_no : ∀ x ∈ ((S.ground.erase u).erase a).erase b,
                        x ≠ u ∧ x ≠ a ∧ x ≠ b := fun x hx => by
                      simp only [List.nodup_cons, List.mem_cons] at hnd3
                      exact ⟨fun h => hnd3.1 (Or.inr (Or.inr (h ▸ hx))),
                        fun h => hnd3.2.1 (Or.inr (h ▸ hx)),
                        fun h => hnd3.2.2.1 (h ▸ hx)⟩
                    have hfl := (hp3.filter (fun e => decide (e ≠ u ∧ e ≠ a ∧ e ≠ b))).length_eq
                    rw [List.filter_cons, List.filter_cons, List.filter_cons] at hfl
                    have hf1 : decide (u ≠ u ∧ u ≠ a ∧ u ≠ b) = false := by simp
                    have hf2 : decide (a ≠ u ∧ a ≠ a ∧ a ≠ b) = false := by simp
                    have hf3' : decide (b ≠ u ∧ b ≠ a ∧ b ≠ b) = false := by simp
                    rw [hf1, hf2, hf3'] at hfl
                    simp only [Bool.false_eq_true, ↓reduceIte] at hfl
                    have hfilt_eq : (((S.ground.erase u).erase a).erase b).filter
                        (fun e => decide (e ≠ u ∧ e ≠ a ∧ e ≠ b)) =
                        ((S.ground.erase u).erase a).erase b :=
                      List.filter_eq_self.mpr fun x hx => decide_eq_true (hrest_no x hx)
                    rw [hfilt_eq] at hfl
                    have hpl := hp3.length_eq; simp only [List.length_cons] at hpl
                    simp only [scMergeFreq2_ground, List.length_cons]; omega
                  have hslen : (scMergeFreq2 S u a b A₁ A₂).sets.length + 1 = S.sets.length := by
                    have hp : S.sets.Perm (A₁ :: A₂ :: (S.sets.erase A₁).erase A₂) :=
                      (List.perm_cons_erase hA₁).trans ((List.perm_cons_erase hA₂).cons A₁)
                    have hpl := hp.length_eq; simp only [List.length_cons] at hpl
                    simp only [scMergeFreq2_sets, List.length_cons, List.length_map]; omega
                  have hmax := scMaxElem_mergeFreq2_le S u a b A₁ A₂
                  exact ⟨scMergeFreq2_normalized hS,
                    scMergeFreq2_opt hS hA₁ hA₂ hu_g ha_g hb_g hA1p hA2p hu_ne_a hu_ne_b
                      ha_ne_b hu_only,
                    hmeas, by dsimp only; omega, by dsimp only; omega,
                    by dsimp only; omega, by dsimp only; omega⟩
        | none =>
          have hno4 : ∀ u ∈ S.ground, elemFreq S u = 2 →
              ∃ A ∈ S.sets, u ∈ A ∧ 3 ≤ A.length := by
            unfold scRule4Step at h4
            cases hf4 : S.ground.find? (fun u =>
                decide (elemFreq S u == 2) &&
                  (S.sets.filter (fun A => decide (u ∈ A))).all
                    (fun A => decide (A.length == 2))) with
            | some u =>
              simp only [hf4] at h4
              have hcond := List.find?_some hf4
              simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
              have hlen2 : (S.sets.filter (fun A => decide (u ∈ A))).length = 2 := by
                rw [← List.countP_eq_length_filter]; exact hcond.1
              cases hflt : S.sets.filter (fun A => decide (u ∈ A)) with
              | nil => simp [hflt] at hlen2
              | cons A₁ r =>
                cases r with
                | nil => simp [hflt] at hlen2
                | cons A₂ r' =>
                  cases r' with
                  | nil => simp [hflt] at h4
                  | cons _ _ => simp [hflt] at hlen2
            | none =>
              intro u hu hfreq2
              have hfail := List.find?_eq_none.mp hf4 u hu
              by_contra hnot
              push Not at hnot
              have htrue : (decide (elemFreq S u == 2) &&
                  (S.sets.filter (fun A => decide (u ∈ A))).all
                    (fun A => decide (A.length == 2))) = true := by
                simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true]
                refine ⟨hfreq2, fun A hA => ?_⟩
                have hf := List.mem_filter.mp hA
                have hlt3 := hnot A hf.1 (decide_eq_true_eq.mp hf.2)
                have hge2 : 2 ≤ A.length := by
                  have hne := hno1.1 A hf.1
                  cases hAl : A with
                  | nil => exact absurd hAl hne
                  | cons x xr =>
                    cases xr with
                    | nil =>
                      exfalso
                      have hx : x ∈ S.ground := (hS.2 A hf.1).2.2 x (by simp [hAl])
                      have hge2x := hno2 x hx
                      have hp := List.perm_cons_erase hf.1
                      have hc : elemFreq S x = 1 +
                          (S.sets.erase A).countP (fun B => decide (x ∈ B)) := by
                        rw [elemFreq_eq_countP]
                        rw [hp.countP_eq, List.countP_cons, hAl]
                        simp [Nat.add_comm]
                      have hpos : 0 < (S.sets.erase A).countP (fun B => decide (x ∈ B)) := by omega
                      obtain ⟨B, hB, hxB⟩ := List.countP_pos_iff.mp hpos
                      exact hno1.2 A hf.1 B hB fun e he => by
                        rw [hAl, List.mem_singleton] at he; subst he; exact decide_eq_true_eq.mp hxB
                    | cons _ _ => simp
                omega
              exact hfail htrue
          -- Finally SC-R5
          cases h5 : scRule5Step S with
          | some r5 =>
            simp only
            unfold scRule5Step at h5
            cases hf5 : S.sets.find? (fun A =>
                let comp := smallCompFrom S A
                decide (1 ≤ comp.length ∧ comp.length ≤ 5) && isClosedComp S comp) with
            | none => simp only [hf5] at h5; contradiction
            | some A =>
              simp only [hf5] at h5
              set comp := smallCompFrom S A
              set U₁ := S.ground.filter (fun e => comp.any (fun X => decide (e ∈ X)))
              set U₂ := S.ground.filter (fun e => !comp.any (fun X => decide (e ∈ X)))
              set C₂ := S.sets.filter (fun B => decide (B ∉ comp))
              have hcond := List.find?_some hf5
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
              have hcomp_sub : ∀ X ∈ comp, X ∈ S.sets := fun X hX =>
                List.mem_of_mem_filter hX
              have hsplit := scCompSplit_opt hcomp_sub hcond.2
              have hmc := minCoverSmall_eq_scOpt U₁ 5 comp hcond.1.2
              cases hm : minCoverSmall U₁ 5 comp with
              | none =>
                simp only [hm, Option.some.injEq] at h5; subst h5
                rw [hm] at hmc
                rw [hsplit, ← hmc]; rfl
              | some c =>
                simp only [hm, Option.some.injEq] at h5; subst h5
                rw [hm] at hmc
                have hopt : scOpt S = (scOpt ⟨U₂, C₂⟩).map (· + c) := by
                  rw [hsplit, ← hmc]
                  cases scOpt ⟨U₂, C₂⟩ <;> simp [optionAdd, Nat.add_comm]
                have hnorm : NormalizedSC ⟨U₂, C₂⟩ := by
                  refine ⟨hS.1.filter _, fun B hB => ?_⟩
                  have hBf := List.mem_filter.mp hB
                  obtain ⟨hnd, hlen, hsub⟩ := hS.2 B hBf.1
                  refine ⟨hnd, hlen, fun e he => ?_⟩
                  refine List.mem_filter.mpr ⟨hsub e he, ?_⟩
                  have hall := List.all_eq_true.mp hcond.2 B hBf.1
                  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hall
                  have hBnot : B ∉ comp := decide_eq_true_eq.mp hBf.2
                  have hno := hall.resolve_right hBnot
                  have hne_any : comp.any (fun X => decide (e ∈ X)) = false := by
                    by_contra ht
                    have ht' : comp.any (fun X => decide (e ∈ X)) = true := by
                      cases h : comp.any (fun X => decide (e ∈ X)) <;> simp_all
                    obtain ⟨X, hXc, heX⟩ := List.any_eq_true.mp ht'
                    have hsh : comp.any (fun X => setsShareElem X B) = true :=
                      List.any_eq_true.mpr ⟨X, hXc,
                        (setsShareElem_eq_true_iff X B).mpr ⟨e, decide_eq_true_eq.mp heX, he⟩⟩
                    rw [hsh] at hno; contradiction
                  simp [hne_any]
                have hmeas : scMeasure ⟨U₂, C₂⟩ ≤ scMeasure S := by
                  have hfreq_le : ∀ e ∈ U₂, elemFreq ⟨U₂, C₂⟩ e ≤ elemFreq S e := fun e _ => by
                    rw [elemFreq_eq_countP]
                    exact List.Sublist.countP_le (List.filter_sublist)
                  have hU_le : (U₂.map (fun e => elemWeight (elemFreq ⟨U₂, C₂⟩ e))).sum ≤
                      (S.ground.map (fun e => elemWeight (elemFreq S e))).sum := by
                    have h1 : (U₂.map (fun e => elemWeight (elemFreq ⟨U₂, C₂⟩ e))).sum ≤
                        (U₂.map (fun e => elemWeight (elemFreq S e))).sum := by
                      clear hsplit hmc hm hopt hnorm hcond
                      have haux : ∀ l : List ℕ,
                          (∀ e ∈ l, elemWeight (elemFreq ⟨U₂, C₂⟩ e) ≤ elemWeight (elemFreq S e)) →
                          (l.map (fun e => elemWeight (elemFreq ⟨U₂, C₂⟩ e))).sum ≤
                            (l.map (fun e => elemWeight (elemFreq S e))).sum := fun l => by
                        induction l with
                        | nil => intro _; simp
                        | cons x r ih =>
                          intro h; simp only [List.map_cons, List.sum_cons]
                          have h1' := h x List.mem_cons_self
                          have h2' := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
                          omega
                      exact haux U₂ fun e he => elemWeight_mono (hfreq_le e he)
                    have h2' : (U₂.map (fun e => elemWeight (elemFreq S e))).sum ≤
                        (S.ground.map (fun e => elemWeight (elemFreq S e))).sum :=
                      list_filter_map_sum_le S.ground _ _
                    omega
                  have hC_le : (C₂.map (fun B => setWeight B.length)).sum ≤
                      (S.sets.map (fun B => setWeight B.length)).sum :=
                    list_filter_map_sum_le S.sets _ _
                  rw [scMeasure_eq_sum, scMeasure_eq_sum]; dsimp only; omega
                have hclen : C₂.length < S.sets.length := by
                  have hcomp_pos : 0 < comp.length := Nat.lt_of_lt_of_le Nat.zero_lt_one hcond.1.1
                  obtain ⟨X, hX⟩ : ∃ X, X ∈ comp :=
                    List.exists_mem_of_length_pos hcomp_pos
                  exact List.length_filter_lt_length_iff_exists.mpr
                    ⟨X, hcomp_sub X hX, by simp [hX]⟩
                have hglen : U₂.length ≤ S.ground.length := List.length_filter_le _ _
                have hmax : scMaxElem ⟨U₂, C₂⟩ ≤ scMaxElem S :=
                  scMaxElem_filter_le S _
                exact ⟨hnorm, hopt, hmeas, hglen, Nat.le_of_lt hclen,
                  by dsimp only; omega, by dsimp only; omega⟩
          | none =>
            -- None of SC-R1..SC-R5 fired → IsSCReduced S!
            refine ⟨hS, hno1.1, hno1.2, hno2, hno3, hno4, ?_⟩
            unfold scRule5Step at h5
            cases hf5 : S.sets.find? (fun A =>
                let comp := smallCompFrom S A
                decide (1 ≤ comp.length ∧ comp.length ≤ 5) && isClosedComp S comp) with
            | some A =>
              simp only [hf5] at h5
              cases hm : minCoverSmall
                  (S.ground.filter (fun e => (smallCompFrom S A).any (fun X => decide (e ∈ X))))
                  5 (smallCompFrom S A) <;> simp [hm] at h5
            | none =>
              intro A hA comp hAcomp _hcomp_sub hcomp_closed
              -- Pigeonhole over the 6 BFS rounds c1..c6
              by_contra hlt6
              have hle5 : comp.length ≤ 5 := by omega
              have hndS : S.sets.Nodup := by
                rw [List.nodup_iff_count_le_one]
                intro X; by_contra hg
                have hX : X ∈ S.sets := List.count_pos_iff.mp (by omega)
                have hXe : X ∈ S.sets.erase X := by
                  rw [← List.count_pos_iff, List.count_erase_self]; omega
                exact hno1.2 X hX X hXe fun _ h => h
              have hexp_mono : ∀ c : List (List ℕ), (∀ X ∈ c, X ∈ S.sets) →
                  ∀ X ∈ c, X ∈ expandCompStep S c := by
                intro c hc X hX
                unfold expandCompStep
                refine List.mem_filter.mpr ⟨hc X hX, List.any_eq_true.mpr ⟨X, hX, ?_⟩⟩
                cases hXl : X with
                | nil => exact absurd hXl (hno1.1 X (hc X hX))
                | cons e _ =>
                  exact (setsShareElem_eq_true_iff _ _).mpr
                    ⟨e, List.mem_cons_self, List.mem_cons_self⟩
              have hexp_sub : ∀ c : List (List ℕ), (∀ X ∈ c, X ∈ comp) →
                  ∀ B ∈ expandCompStep S c, B ∈ comp := fun c hc B hB => by
                have hf := List.mem_filter.mp hB
                obtain ⟨X, hXc, hsh⟩ := List.any_eq_true.mp hf.2
                have hall := List.all_eq_true.mp hcomp_closed B hf.1
                simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hall
                refine hall.resolve_left ?_
                have ht : comp.any (fun Y => setsShareElem Y B) = true :=
                  List.any_eq_true.mpr ⟨X, hc X hXc, hsh⟩
                simp [ht]
              let step := expandCompStep S
              let c : ℕ → List (List ℕ) := fun n => step^[n] [A]
              have hc_succ : ∀ n, c (n + 1) = expandCompStep S (c n) := fun n =>
                Function.iterate_succ_apply' step n [A]
              have hc_sub : ∀ n, ∀ X ∈ c n, X ∈ comp := fun n => by
                induction n with
                | zero => intro X hX; simp only [c, Function.iterate_zero, id_eq,
                    List.mem_singleton] at hX; rwa [hX]
                | succ k ih =>
                  rw [hc_succ k]
                  exact hexp_sub (c k) ih
              have hc_S : ∀ n, ∀ X ∈ c n, X ∈ S.sets := fun n => by
                cases n with
                | zero => intro X hX; simp only [c, Function.iterate_zero, id_eq,
                    List.mem_singleton] at hX; rwa [hX]
                | succ k => rw [hc_succ k]; intro X hX; exact List.mem_of_mem_filter hX
              have hc_nd : ∀ n, (c (n + 1)).Nodup := fun n => by
                rw [hc_succ n]; exact hndS.filter _
              have hc_mono : ∀ n, ∀ X ∈ c n, X ∈ c (n + 1) := fun n => by
                rw [hc_succ n]
                exact hexp_mono (c n) (hc_S n)
              have hlen_sub : ∀ (a b : List (List ℕ)), a.Nodup → (∀ X ∈ a, X ∈ b) →
                  a.length ≤ b.length := fun a b ha hab => by
                have := Finset.card_le_card (s := a.toFinset) (t := b.toFinset)
                  fun X hX => List.mem_toFinset.mpr (hab X (List.mem_toFinset.mp hX))
                rw [List.toFinset_card_of_nodup ha] at this
                exact this.trans (List.toFinset_card_le b)
              have hL1 : 1 ≤ (c 1).length :=
                List.length_pos_of_mem (hc_mono 0 A List.mem_cons_self)
              have hLstep : ∀ n, (c (n + 1)).length ≤ (c (n + 2)).length := fun n =>
                hlen_sub _ _ (hc_nd n) (hc_mono (n + 1))
              have hL6c : (c 6).length ≤ comp.length := hlen_sub _ _ (hc_nd 5) (hc_sub 6)
              have hex_eq : ∃ k, 1 ≤ k ∧ k ≤ 5 ∧ (c k).length = (c (k + 1)).length := by
                have h12 : (c 1).length ≤ (c 2).length := hLstep 0
                have h23 : (c 2).length ≤ (c 3).length := hLstep 1
                have h34 : (c 3).length ≤ (c 4).length := hLstep 2
                have h45 : (c 4).length ≤ (c 5).length := hLstep 3
                have h56 : (c 5).length ≤ (c 6).length := hLstep 4
                by_cases e1 : (c 1).length = (c 2).length
                · exact ⟨1, by omega, by omega, e1⟩
                · by_cases e2 : (c 2).length = (c 3).length
                  · exact ⟨2, by omega, by omega, e2⟩
                  · by_cases e3 : (c 3).length = (c 4).length
                    · exact ⟨3, by omega, by omega, e3⟩
                    · by_cases e4 : (c 4).length = (c 5).length
                      · exact ⟨4, by omega, by omega, e4⟩
                      · exact ⟨5, by omega, by omega, by change (c 5).length = (c 6).length; omega⟩
              obtain ⟨k, hk1, hk5, hkeq⟩ := hex_eq
              have hnd_k : (c k).Nodup := by
                obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk1; exact hc_nd m
              have hnd_k1 : (c (k + 1)).Nodup := hc_nd k
              have hfix : ∀ X, X ∈ c (k + 1) ↔ X ∈ c k := fun X => by
                have heq : (c k).toFinset = (c (k + 1)).toFinset :=
                  Finset.eq_of_subset_of_card_le
                    (fun Y hY => List.mem_toFinset.mpr (hc_mono k Y (List.mem_toFinset.mp hY)))
                    (by rw [List.toFinset_card_of_nodup hnd_k,
                        List.toFinset_card_of_nodup hnd_k1]; omega)
                rw [← List.mem_toFinset, ← heq, List.mem_toFinset]
              have hstep_congr : ∀ a b : List (List ℕ), (∀ X, X ∈ a ↔ X ∈ b) →
                  step a = step b := fun a b h => by
                unfold step expandCompStep
                congr 1; funext B
                exact Bool.eq_iff_iff.mpr (by
                  simp only [List.any_eq_true]
                  exact ⟨fun ⟨X, hX, hs⟩ => ⟨X, (h X).mp hX, hs⟩,
                    fun ⟨X, hX, hs⟩ => ⟨X, (h X).mpr hX, hs⟩⟩)
              have hck_all : ∀ j, ∀ X, X ∈ c (k + j) ↔ X ∈ c k := fun j => by
                induction j with
                | zero => intro X; rfl
                | succ j ih =>
                  intro X
                  have hstep_eq : c (k + (j + 1)) = step (c (k + j)) := by
                    simp only [c, ← Nat.add_assoc, Function.iterate_succ_apply']
                  rw [hstep_eq, hstep_congr _ _ ih]
                  change X ∈ expandCompStep S (c k) ↔ X ∈ c k
                  rw [← hc_succ k]
                  exact hfix X
              have hc6_iff : ∀ X, X ∈ c 6 ↔ X ∈ c k := fun X => by
                have h6eq : k + (6 - k) = 6 := by omega
                rw [← h6eq]; exact hck_all (6 - k) X
              have hc6_closed : isClosedComp S (c 6) = true := by
                unfold isClosedComp
                rw [List.all_eq_true]; intro B hBS
                simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq]
                by_cases hany : (c 6).any (fun X => setsShareElem X B) = true
                · right
                  obtain ⟨X, hX6, hs⟩ := List.any_eq_true.mp hany
                  have hBk1 : B ∈ c (k + 1) := by
                    rw [hc_succ k]
                    exact List.mem_filter.mpr ⟨hBS,
                      List.any_eq_true.mpr ⟨X, (hc6_iff X).mp hX6, hs⟩⟩
                  exact (hc6_iff B).mpr ((hfix B).mp hBk1)
                · left; exact Bool.eq_false_iff.mpr hany
              have hc6_eq : smallCompFrom S A = c 6 := rfl
              have hfail := List.find?_eq_none.mp hf5 A hA
              have htrue : (decide (1 ≤ (smallCompFrom S A).length ∧
                  (smallCompFrom S A).length ≤ 5) &&
                  isClosedComp S (smallCompFrom S A)) = true := by
                rw [hc6_eq]
                simp only [Bool.and_eq_true, decide_eq_true_eq]
                have h16 : (c 1).length ≤ (c 6).length :=
                  (hLstep 0).trans
                    ((hLstep 1).trans ((hLstep 2).trans ((hLstep 3).trans (hLstep 4))))
                exact ⟨⟨by omega, by omega⟩, hc6_closed⟩
              exact hfail htrue

theorem scReduceLoop_spec (fuel : ℕ) (S : SetSystem) (acc : ℕ) (hS : NormalizedSC S)
    (hfuel : S.ground.length + S.sets.length < fuel) :
    match scReduceLoop fuel S acc with
    | none => scOpt S = none
    | some (T, cost) =>
        IsSCReduced T ∧
        acc ≤ cost ∧
        scOpt S = (scOpt T).map (· + (cost - acc)) ∧
        scMeasure T ≤ scMeasure S ∧
        T.ground.length ≤ S.ground.length ∧
        T.sets.length ≤ S.sets.length ∧
        scMaxElem T + T.ground.length ≤ scMaxElem S + S.ground.length := by
  induction fuel generalizing S acc with
  | zero => omega
  | succ f ih =>
    unfold scReduceLoop
    have hstep := scReduceStep_spec hS
    cases hr : scReduceStep S with
    | none =>
      rw [hr] at hstep
      refine ⟨hstep, le_rfl, ?_, le_rfl, le_rfl, le_rfl, le_rfl⟩
      simp
    | some r =>
      rw [hr] at hstep
      cases r with
      | none => exact hstep
      | some p =>
        rcases p with ⟨T, c⟩
        obtain ⟨hT, hopt, hmeas, hglen, hslen, hlt, hmax⟩ := hstep
        have hih := ih T (acc + c) hT (by omega)
        cases hloop : scReduceLoop f T (acc + c) with
        | none =>
          simp only [hloop] at hih ⊢
          rw [hopt, hih]; rfl
        | some q =>
          rcases q with ⟨T', cost⟩
          simp only [hloop] at hih ⊢
          obtain ⟨hRed, hle_acc, hopt', hmeas', hglen', hslen', hmax'⟩ := hih
          refine ⟨hRed, by omega, ?_, hmeas'.trans hmeas, hglen'.trans hglen,
            hslen'.trans hslen, hmax'.trans hmax⟩
          rw [hopt, hopt', Option.map_map]
          congr 1; funext x; dsimp only [Function.comp_def]; omega

/-- Full specification of `scReduceAll`. -/
theorem scReduceAll_spec {S : SetSystem} (hS : NormalizedSC S) :
    match scReduceAll S with
    | none => scOpt S = none
    | some (T, cost) =>
        IsSCReduced T ∧
        scOpt S = (scOpt T).map (· + cost) ∧
        scMeasure T ≤ scMeasure S ∧
        T.ground.length ≤ S.ground.length ∧
        T.sets.length ≤ S.sets.length ∧
        scMaxElem T + T.ground.length ≤ scMaxElem S + S.ground.length := by
  have h := scReduceLoop_spec (S.ground.length + S.sets.length + 1) S 0 hS (by omega)
  unfold scReduceAll
  cases hr : scReduceLoop (S.ground.length + S.sets.length + 1) S 0 with
  | none => rw [hr] at h; exact h
  | some p =>
    rcases p with ⟨T, cost⟩
    rw [hr] at h
    obtain ⟨hRed, _, hopt, hmeas, hglen, hslen, hmax⟩ := h
    exact ⟨hRed, by simpa using hopt, hmeas, hglen, hslen, hmax⟩


theorem optionMin_none_left (y : Option ℕ) : optionMin none y = y := rfl
theorem optionMin_none_right (x : Option ℕ) : optionMin x none = x := by cases x <;> rfl
theorem optionMin_some_some (a b : ℕ) : optionMin (some a) (some b) = some (min a b) := rfl
theorem minCoverSmall_nil (U : List ℕ) (d : ℕ) :
    minCoverSmall U d [] = if U.isEmpty then some 0 else none := by cases d <;> rfl
theorem minCoverSmall_zero_cons (U A : List ℕ) (rest : List (List ℕ)) :
    minCoverSmall U 0 (A :: rest) = none := rfl
theorem minCoverSmall_succ_cons (U A : List ℕ) (d : ℕ) (rest : List (List ℕ)) :
    minCoverSmall U (d + 1) (A :: rest) =
      optionMin ((minCoverSmall (U.filter (fun e => decide (e ∉ A))) d rest).map (· + 1))
        (minCoverSmall U d rest) := rfl
theorem isClosedComp_eq_all (S : SetSystem) (comp : List (List ℕ)) :
    isClosedComp S comp =
      S.sets.all (fun B => !(comp.any (fun X => setsShareElem X B)) || decide (B ∈ comp)) := rfl

theorem scReduceStep_cost_le_five {S T : SetSystem} {c : ℕ}
    (h : scReduceStep S = some (some (T, c))) : c ≤ 5 := by
  unfold scReduceStep at h; split at h
  · rename_i _ h1; unfold scRule1Step at h1; split at h1 <;> cases h1; cases h; omega
  · split at h
    · rename_i _ h2; unfold scRule2Step at h2
      repeat' split at h2
      all_goals cases h2
      all_goals cases h
      omega
    · split at h
      · rename_i _ h3; unfold scRule3Step at h3; split at h3 <;> cases h3; cases h; omega
      · split at h
        · rename_i _ h4; unfold scRule4Step at h4
          repeat' split at h4
          all_goals cases h4
          cases h; omega
        · unfold scRule5Step at h; split at h <;> try cases h
          rename_i A hf; dsimp only at h; split at h <;> cases h
          rename_i hm; have h1 := List.find?_some hf
          simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
          rw [minCoverSmall_eq_scOpt _ 5 _ h1.1.2] at hm
          obtain ⟨hcov, rfl⟩ := scOpt_eq_some_iff.mp hm
          obtain ⟨C, _, hcard⟩ := SetSystem.exists_isCover_optCoverSize hcov
          have hle := Finset.card_le_univ C; simp at hle; omega

end Papers.arxiv_1503_02920
