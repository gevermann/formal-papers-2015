module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kevin Buchin, Tim Ophelders, Bettina
   Speckmann, "Computing the Similarity Between Moving Curves", arXiv:1507.03819v1,
   https://arxiv.org/abs/1507.03819v1. Original paper copyright (c) 2015 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Combinatorics.Expander.Basic
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_1507_03819.ComparatorNet
import CslibFrontier.Foundations.Combinatorics.Expander.Lazy
import CslibFrontier.Foundations.Combinatorics.Expander.Mixing
import CslibFrontier.Foundations.Combinatorics.Expander.Perm
import CslibFrontier.Foundations.Combinatorics.Expander.Power
import CslibFrontier.Foundations.Combinatorics.Expander.Random
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Constant-Depth Expander ε-Halver

This module builds a universal constant-depth bipartite `ε`-halver (`ε = 1 / 10 ^ 8`) on `2 * m`
wires from `Cslib.exists_perms_card_le_mul_card_filter_notMem`, `Cslib.RotationMap.ofPerms`,
`lazy`, `pow`, and the Expander Mixing Lemma (`Cslib.RotationMap.abs_card_interedges_sub_le`).
-/

public section

namespace Papers.arxiv_1507_03819

open Finset

/-! ## Permutation-based constant-degree expander -/

/-- Base `120`-regular permutation-based lazy expander on `Fin m` with spectral expansion
at most `1 - 1 / 360000` and every port label acting as a bijection on `Fin m`. -/
noncomputable def permExpanderBase (m : ℕ) :
    Cslib.RotationMap (Fin m) ((Fin 30 × Bool) ⊕ (Fin 30 × Bool)) :=
  (Cslib.RotationMap.ofPerms
    (Cslib.exists_perms_card_le_mul_card_filter_notMem (Fin m)).choose).lazy

theorem spectralExpansion_permExpanderBase_le (m : ℕ) :
    (permExpanderBase m).spectralExpansion ≤ 1 - 1 / 360000 := by
  classical
  set σ := (Cslib.exists_perms_card_le_mul_card_filter_notMem (Fin m)).choose
  have hσ := (Cslib.exists_perms_card_le_mul_card_filter_notMem (Fin m)).choose_spec
  change (Cslib.RotationMap.ofPerms σ).lazy.spectralExpansion ≤ 1 - 1 / 360000
  rcases subsingleton_or_nontrivial (Fin m) with hV | hV
  · rw [Cslib.RotationMap.spectralExpansion_eq_zero_of_subsingleton]
    norm_num
  refine (Cslib.RotationMap.spectralExpansion_lazy_le_of_mul_card_le_card_interedges_compl
      (G := Cslib.RotationMap.ofPerms σ) (c := 1 / 5) (by norm_num) fun S hS => ?_).trans
      (le_of_eq ?_)
  · obtain ⟨i, hi⟩ := hσ S hS
    have hle : #{v ∈ S | σ i v ∉ S} ≤ ∑ j, #{v ∈ S | σ j v ∉ S} :=
      Finset.single_le_sum (f := fun j => #{v ∈ S | σ j v ∉ S})
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    have hcast : (#S : ℝ) ≤ 10 * (∑ j, #{v ∈ S | σ j v ∉ S} : ℕ) := by
      exact_mod_cast hi.trans (Nat.mul_le_mul_left 10 hle)
    rw [Cslib.RotationMap.card_interedges_compl_ofPerms]
    push_cast at hcast ⊢
    linarith
  · simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    norm_num

theorem bijective_neighbor_permExpanderBase (m : ℕ)
    (d : (Fin 30 × Bool) ⊕ (Fin 30 × Bool)) :
    Function.Bijective fun v : Fin m => (permExpanderBase m).neighbor v d := by
  cases d with
  | inl p =>
    rcases p with ⟨k, b⟩
    cases b with
    | false =>
      have h : (fun v : Fin m => (permExpanderBase m).neighbor v (.inl (k, false))) =
          (Cslib.exists_perms_card_le_mul_card_filter_notMem (Fin m)).choose k := by
        funext v
        dsimp only [permExpanderBase]
        rw [Cslib.RotationMap.neighbor_lazy_inl, Cslib.RotationMap.neighbor_ofPerms_false]
      rw [h]
      exact Equiv.bijective _
    | true =>
      have h : (fun v : Fin m => (permExpanderBase m).neighbor v (.inl (k, true))) =
          ((Cslib.exists_perms_card_le_mul_card_filter_notMem (Fin m)).choose k).symm := by
        funext v
        dsimp only [permExpanderBase]
        rw [Cslib.RotationMap.neighbor_lazy_inl, Cslib.RotationMap.neighbor_ofPerms_true]
      rw [h]
      exact Equiv.bijective _
  | inr p =>
    have h : (fun v : Fin m => (permExpanderBase m).neighbor v (.inr p)) = id := by
      funext v
      simp [permExpanderBase, Cslib.RotationMap.neighbor_lazy_inr]
    rw [h]
    exact Function.bijective_id

private theorem exists_halverPow :
    ∃ t : ℕ, (1 - 1 / 360000 : ℝ) ^ t ≤ 1 / (2 * 10 ^ 8 : ℝ) := by
  obtain ⟨t, ht⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 1 / (2 * 10 ^ 8 : ℝ) by norm_num)
    (show (1 - 1 / 360000 : ℝ) < 1 by norm_num)
  exact ⟨t, ht.le⟩

/-- Universal constant expander power ensuring spectral expansion `≤ 1 / (2 * 10 ^ 8)`. -/
noncomputable def halverPow : ℕ := exists_halverPow.choose

theorem halverPow_spec : (1 - 1 / 360000 : ℝ) ^ halverPow ≤ 1 / (2 * 10 ^ 8 : ℝ) :=
  exists_halverPow.choose_spec

/-- Label type of the powered expander (`Fintype.card HalverLabel = 120 ^ halverPow`). -/
abbrev HalverLabel := Fin halverPow → ((Fin 30 × Bool) ⊕ (Fin 30 × Bool))

/-- Universal constant depth of `epsHalverNet m`. -/
noncomputable def halverDepth : ℕ := Fintype.card HalverLabel

/-- Powered permutation-based expander on `Fin m` with spectral expansion `≤ 1 / (2 * 10 ^ 8)`. -/
noncomputable def permExpanderPow (m : ℕ) : Cslib.RotationMap (Fin m) HalverLabel :=
  (permExpanderBase m).pow halverPow

theorem spectralExpansion_permExpanderPow_le (m : ℕ) :
    (permExpanderPow m).spectralExpansion ≤ 1 / (2 * 10 ^ 8 : ℝ) := by
  calc (permExpanderPow m).spectralExpansion
      ≤ (permExpanderBase m).spectralExpansion ^ halverPow :=
        Cslib.RotationMap.spectralExpansion_pow_le _ halverPow
    _ ≤ (1 - 1 / 360000 : ℝ) ^ halverPow := by
        have hnn : 0 ≤ (permExpanderBase m).spectralExpansion := by
          unfold Cslib.RotationMap.spectralExpansion
          exact norm_nonneg _
        exact pow_le_pow_left₀ hnn (spectralExpansion_permExpanderBase_le m) halverPow
    _ ≤ 1 / (2 * 10 ^ 8 : ℝ) := halverPow_spec

theorem bijective_neighbor_permExpanderPow (m : ℕ) (k : HalverLabel) :
    Function.Bijective fun v : Fin m => (permExpanderPow m).neighbor v k := by
  unfold permExpanderPow
  suffices ∀ (t : ℕ) (k : Fin t → ((Fin 30 × Bool) ⊕ (Fin 30 × Bool))),
      Function.Bijective fun v : Fin m => ((permExpanderBase m).pow t).neighbor v k from
    this halverPow k
  intro t
  induction t with
  | zero =>
    intro k
    have h : (fun v : Fin m => ((permExpanderBase m).pow 0).neighbor v k) = id := by
      funext v; exact Cslib.RotationMap.neighbor_pow_zero _ v k
    rw [h]
    exact Function.bijective_id
  | succ t ih =>
    intro k
    have h : (fun v : Fin m => ((permExpanderBase m).pow (t + 1)).neighbor v k) =
        (fun v => ((permExpanderBase m).pow t).neighbor v (Fin.tail k)) ∘
        (fun v => (permExpanderBase m).neighbor v (k 0)) := by
      funext v; exact Cslib.RotationMap.neighbor_pow_succ _ t v k
    rw [h]
    exact (ih (Fin.tail k)).comp (bijective_neighbor_permExpanderBase m (k 0))

/-! ## Constant-depth bipartite ε-halver -/

/-- The constant-depth bipartite `ε`-halver (`ε = 1 / 10 ^ 8`) on `2 * m` wires. -/
noncomputable def epsHalverNet (m : ℕ) : ComparatorNet (2 * m) :=
  (Finset.univ : Finset HalverLabel).toList.map fun k =>
    List.ofFn fun i : Fin m =>
      (⟨i.1, by omega⟩, ⟨m + ((permExpanderPow m).neighbor i k).1, by omega⟩)

theorem epsHalverNet_length (m : ℕ) : (epsHalverNet m).length = halverDepth := by
  simp [epsHalverNet, halverDepth]

theorem epsHalverNet_bipartite (m : ℕ) :
    ∀ layer ∈ epsHalverNet m, ∀ p ∈ layer, p.1.1 < m ∧ m ≤ p.2.1 := by
  intro layer hlayer p hp
  rw [epsHalverNet, List.mem_map] at hlayer
  obtain ⟨k, _, rfl⟩ := hlayer
  rw [List.mem_ofFn] at hp
  obtain ⟨i, rfl⟩ := hp
  exact ⟨i.2, by dsimp; omega⟩

theorem epsHalverNet_valid (m : ℕ) : NetValid (epsHalverNet m) := by
  rw [netValid_iff]
  intro layer hlayer
  rw [epsHalverNet, List.mem_map] at hlayer
  obtain ⟨k, _, rfl⟩ := hlayer
  rw [layerValid_iff]
  have hinj := (bijective_neighbor_permExpanderPow m k).1
  set baseL : List (Fin (2 * m) × Fin (2 * m)) :=
    List.ofFn fun i : Fin m =>
      ((⟨i.1, by omega⟩ : Fin (2 * m)),
       (⟨m + ((permExpanderPow m).neighbor i k).1, by omega⟩ : Fin (2 * m)))
  rw [List.nodup_iff_injective_getElem]
  intro a b hEq
  have haux_len : ∀ l : List (Fin (2 * m) × Fin (2 * m)),
      (l.flatMap fun p => [p.1, p.2]).length = 2 * l.length := by
    intro l
    induction l with
    | nil => simp
    | cons p ps ih => simp [ih]; omega
  have hflat_len : (baseL.flatMap fun p => [p.1, p.2]).length = 2 * m := by
    rw [haux_len]; simp [baseL]
  have haux_get : ∀ (l : List (Fin (2 * m) × Fin (2 * m))) (r : ℕ) (hr : r < 2 * l.length),
      (l.flatMap fun p => [p.1, p.2])[r]'(by rw [haux_len]; exact hr) =
      if r % 2 = 0 then (l[r / 2]'(by omega)).1 else (l[r / 2]'(by omega)).2 := by
    intro l
    induction l with
    | nil => intro r hr; simp at hr
    | cons p ps ih =>
      intro r hr
      match r with
      | 0 => simp
      | 1 => simp
      | r + 2 =>
        simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.getElem_cons_succ]
        have hr' : r < 2 * ps.length := by simp at hr; omega
        rw [ih r hr']
        have hmod : (r + 2) % 2 = r % 2 := by omega
        have hdiv : (r + 2) / 2 = r / 2 + 1 := by omega
        simp [hmod, hdiv]
  have hget : ∀ (u : ℕ) (hu : u < 2 * m),
      (baseL.flatMap fun p => [p.1, p.2])[u]'(by rw [hflat_len]; exact hu) =
      if u % 2 = 0 then ⟨u / 2, by omega⟩
      else ⟨m + ((permExpanderPow m).neighbor ⟨u / 2, by omega⟩ k).1, by omega⟩ := by
    intro u hu
    have hres := haux_get baseL u (by simp only [baseL, List.length_ofFn]; exact hu)
    simpa [baseL, List.getElem_ofFn] using hres
  have ha' : a.1 < 2 * m := by have := a.2; omega
  have hb' : b.1 < 2 * m := by have := b.2; omega
  have h1 := hget a.1 ha'
  have h2 := hget b.1 hb'
  dsimp only at hEq
  rw [h1, h2] at hEq
  apply Fin.ext
  split_ifs at hEq with ham hbm hbm
  · have : a.1 / 2 = b.1 / 2 := congrArg Fin.val hEq
    omega
  · have hval := congrArg Fin.val hEq; simp only at hval; omega
  · have hval := congrArg Fin.val hEq; simp only at hval; omega
  · have hval : ((permExpanderPow m).neighbor ⟨a.1 / 2, by omega⟩ k).1 =
        ((permExpanderPow m).neighbor ⟨b.1 / 2, by omega⟩ k).1 := by
      have := congrArg Fin.val hEq; simp only at this; omega
    have hfin : (⟨a.1 / 2, by omega⟩ : Fin m) = ⟨b.1 / 2, by omega⟩ := hinj (Fin.ext hval)
    have : a.1 / 2 = b.1 / 2 := congrArg Fin.val hfin
    omega

/-- In a bipartite network where every comparator connects a left wire `< m` to a right wire `≥ m`,
left wires are non-increasing and right wires are non-decreasing. -/
theorem applyLayer_bipartite_mono {m : ℕ} {α : Type*} [LinearOrder α]
    {layer : List (Fin (2 * m) × Fin (2 * m))}
    (hbip : ∀ p ∈ layer, p.1.1 < m ∧ m ≤ p.2.1) (x : Fin (2 * m) → α) :
    (∀ i : Fin m, applyLayer layer x ⟨i.1, by omega⟩ ≤ x ⟨i.1, by omega⟩) ∧
    (∀ j : Fin m, x ⟨m + j.1, by omega⟩ ≤ applyLayer layer x ⟨m + j.1, by omega⟩) := by
  induction layer generalizing x with
  | nil => exact ⟨fun _ => by rw [applyLayer_nil], fun _ => by rw [applyLayer_nil]⟩
  | cons p ps ih =>
    have hp := hbip p List.mem_cons_self
    have hps : ∀ q ∈ ps, q.1.1 < m ∧ m ≤ q.2.1 := fun q hq =>
      hbip q (List.mem_cons_of_mem p hq)
    obtain ⟨ihL, ihR⟩ := ih hps (applyComp p x)
    refine ⟨fun i => ?_, fun j => ?_⟩
    · rw [applyLayer_cons]
      refine (ihL i).trans ?_
      by_cases h1 : (⟨i.1, by omega⟩ : Fin (2 * m)) = p.1
      · rw [h1, applyComp_fst]; exact min_le_left _ _
      · have h2 : (⟨i.1, by omega⟩ : Fin (2 * m)) ≠ p.2 := fun h => by
          have := congrArg Fin.val h; dsimp at this; omega
        rw [applyComp_eq_of_ne h1 h2]
    · rw [applyLayer_cons]
      refine le_trans ?_ (ihR j)
      have h1 : (⟨m + j.1, by omega⟩ : Fin (2 * m)) ≠ p.1 := fun h => by
        have := congrArg Fin.val h; dsimp at this; omega
      by_cases h2 : (⟨m + j.1, by omega⟩ : Fin (2 * m)) = p.2
      · have hne : p.1 ≠ p.2 := fun h => by have := congrArg Fin.val h; omega
        rw [h2, applyComp_snd hne]; exact le_max_right _ _
      · rw [applyComp_eq_of_ne h1 h2]

theorem applyNet_bipartite_mono {m : ℕ} {α : Type*} [LinearOrder α]
    {net : ComparatorNet (2 * m)}
    (hbip : ∀ layer ∈ net, ∀ p ∈ layer, p.1.1 < m ∧ m ≤ p.2.1) (x : Fin (2 * m) → α) :
    (∀ i : Fin m, applyNet net x ⟨i.1, by omega⟩ ≤ x ⟨i.1, by omega⟩) ∧
    (∀ j : Fin m, x ⟨m + j.1, by omega⟩ ≤ applyNet net x ⟨m + j.1, by omega⟩) := by
  induction net generalizing x with
  | nil => exact ⟨fun _ => by rw [applyNet_nil], fun _ => by rw [applyNet_nil]⟩
  | cons l ls ih =>
    obtain ⟨hL1, hR1⟩ := applyLayer_bipartite_mono (hbip l List.mem_cons_self) x
    obtain ⟨hL2, hR2⟩ := ih (fun l' hl' => hbip l' (List.mem_cons_of_mem l hl')) (applyLayer l x)
    exact ⟨fun i => by rw [applyNet_cons]; exact (hL2 i).trans (hL1 i),
      fun j => by rw [applyNet_cons]; exact (hR1 j).trans (hR2 j)⟩

private theorem applyLayer_comp_le {m : ℕ} {α : Type*} [LinearOrder α]
    {layer : List (Fin (2 * m) × Fin (2 * m))} (hval : LayerValid layer)
    {p : Fin (2 * m) × Fin (2 * m)} (hp : p ∈ layer) (x : Fin (2 * m) → α) :
    applyLayer layer x p.1 ≤ applyLayer layer x p.2 := by
  induction layer generalizing x with
  | nil => cases hp
  | cons q qs ih =>
    have hval_split := (layerValid_cons_iff q qs).mp hval
    rw [applyLayer_cons]
    rcases List.mem_cons.mp hp with rfl | hmem
    · rw [applyLayer_eq_of_notMem hval_split.2.1, applyLayer_eq_of_notMem hval_split.2.2.1,
        applyComp_fst, applyComp_snd hval_split.1]
      exact min_le_max
    · exact ih hval_split.2.2.2 hmem (applyComp q x)

private theorem epsHalverNet_edge_le {m : ℕ} {α : Type*} [LinearOrder α] (x : Fin (2 * m) → α)
    (i : Fin m) (k : HalverLabel) :
    applyNet (epsHalverNet m) x ⟨i.1, by omega⟩ ≤
      applyNet (epsHalverNet m) x ⟨m + ((permExpanderPow m).neighbor i k).1, by omega⟩ := by
  have hbip := epsHalverNet_bipartite m
  have hmem_k : k ∈ (Finset.univ : Finset HalverLabel).toList := by simp
  obtain ⟨l₁, l₂, hl⟩ := List.append_of_mem hmem_k
  let f : HalverLabel → List (Fin (2 * m) × Fin (2 * m)) := fun k' =>
    List.ofFn fun i' : Fin m =>
      (⟨i'.1, by omega⟩, ⟨m + ((permExpanderPow m).neighbor i' k').1, by omega⟩)
  have hnet_eq : epsHalverNet m = l₁.map f ++ f k :: l₂.map f := by
    rw [epsHalverNet, hl, List.map_append, List.map_cons]
  rw [hnet_eq, applyNet_append, applyNet_cons]
  have hbip2 : ∀ layer ∈ l₂.map f, ∀ p ∈ layer, p.1.1 < m ∧ m ≤ p.2.1 := fun layer hlayer =>
    hbip layer (by rw [hnet_eq]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hlayer))
  have hval_k : LayerValid (f k) :=
    (netValid_iff _).mp (epsHalverNet_valid m) (f k)
      (by rw [hnet_eq]; exact List.mem_append_right _ List.mem_cons_self)
  set y := applyNet (l₁.map f) x
  have hstep1 := applyLayer_comp_le hval_k
    (p := (⟨i.1, by omega⟩, ⟨m + ((permExpanderPow m).neighbor i k).1, by omega⟩))
    (by rw [List.mem_ofFn]; exact ⟨i, rfl⟩) y
  obtain ⟨hL, hR⟩ := applyNet_bipartite_mono hbip2 (applyLayer (f k) y)
  exact (hL i).trans (hstep1.trans (hR ((permExpanderPow m).neighbor i k)))

private theorem expander_halver_card_bound {m k : ℕ} (hk : k ≤ m) {T S : Finset (Fin m)}
    (hzero : #((permExpanderPow m).interedges T S) = 0)
    (hTcard : #T = m - k + #S) (hSle : #S ≤ k) :
    (#S : ℝ) ≤ (1 / 10 ^ 8 : ℝ) * k := by
  by_cases hS0 : #S = 0
  · rw [hS0]; simp
  have hSpos : (0 : ℝ) < #S := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hS0)
  have hTge : #S ≤ #T := by omega
  have hTpos : (0 : ℝ) < #T := lt_of_lt_of_le hSpos (by exact_mod_cast hTge)
  have hmpos : (0 : ℝ) < m := by
    have : 0 < m := by omega
    exact_mod_cast this
  have hmix := (permExpanderPow m).abs_card_interedges_sub_le T S
  rw [hzero, Nat.cast_zero, zero_sub, abs_neg] at hmix
  have hDpos : (0 : ℝ) < Fintype.card HalverLabel := by
    have : 0 < Fintype.card HalverLabel := Fintype.card_pos
    exact_mod_cast this
  have hnonneg : (0 : ℝ) ≤
      Fintype.card HalverLabel * (#T : ℝ) * (#S : ℝ) / Fintype.card (Fin m) := by positivity
  rw [abs_of_nonneg hnonneg, Fintype.card_fin] at hmix
  have hspec := spectralExpansion_permExpanderPow_le m
  set lam : ℝ := 1 / (2 * 10 ^ 8 : ℝ)
  have hmix2 : (#T : ℝ) * (#S : ℝ) ≤
      lam * Real.sqrt ((#T : ℝ) * (#Tᶜ : ℝ) * (#S : ℝ) * (#Sᶜ : ℝ)) := by
    have h1 : Fintype.card HalverLabel * (#T : ℝ) * (#S : ℝ) / m ≤
        lam * Fintype.card HalverLabel *
          Real.sqrt ((#T : ℝ) * (#Tᶜ : ℝ) * (#S : ℝ) * (#Sᶜ : ℝ)) / m := by
      refine hmix.trans ?_
      have hsqnn : 0 ≤ Real.sqrt ((#T : ℝ) * (#Tᶜ : ℝ) * (#S : ℝ) * (#Sᶜ : ℝ)) :=
        Real.sqrt_nonneg _
      have hstep : (permExpanderPow m).spectralExpansion * Fintype.card HalverLabel *
          Real.sqrt ((#T : ℝ) * (#Tᶜ : ℝ) * (#S : ℝ) * (#Sᶜ : ℝ)) ≤
          lam * Fintype.card HalverLabel *
          Real.sqrt ((#T : ℝ) * (#Tᶜ : ℝ) * (#S : ℝ) * (#Sᶜ : ℝ)) := by
        nlinarith [mul_nonneg hDpos.le hsqnn]
      exact div_le_div_of_nonneg_right hstep hmpos.le
    have h2 : Fintype.card HalverLabel * ((#T : ℝ) * (#S : ℝ)) ≤
        Fintype.card HalverLabel *
          (lam * Real.sqrt ((#T : ℝ) * (#Tᶜ : ℝ) * (#S : ℝ) * (#Sᶜ : ℝ))) := by
      have := (div_le_div_iff_of_pos_right hmpos).mp h1
      linarith
    exact le_of_mul_le_mul_left h2 hDpos
  have hsq : ((#T : ℝ) * (#S : ℝ)) ^ 2 ≤
      lam ^ 2 * ((#T : ℝ) * (#Tᶜ : ℝ) * (#S : ℝ) * (#Sᶜ : ℝ)) := by
    have hprod_nn : 0 ≤ (#T : ℝ) * (#Tᶜ : ℝ) * (#S : ℝ) * (#Sᶜ : ℝ) := by positivity
    calc ((#T : ℝ) * (#S : ℝ)) ^ 2
        ≤ (lam * Real.sqrt ((#T : ℝ) * (#Tᶜ : ℝ) * (#S : ℝ) * (#Sᶜ : ℝ))) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hmix2 2
      _ = lam ^ 2 * (Real.sqrt ((#T : ℝ) * (#Tᶜ : ℝ) * (#S : ℝ) * (#Sᶜ : ℝ))) ^ 2 := by ring
      _ = lam ^ 2 * ((#T : ℝ) * (#Tᶜ : ℝ) * (#S : ℝ) * (#Sᶜ : ℝ)) := by
          rw [Real.sq_sqrt hprod_nn]
  have hTS_le : (#T : ℝ) * (#S : ℝ) ≤ lam ^ 2 * ((#Tᶜ : ℝ) * (#Sᶜ : ℝ)) := by
    have hTS_pos : 0 < (#T : ℝ) * (#S : ℝ) := mul_pos hTpos hSpos
    nlinarith
  have hTc : (#Tᶜ : ℝ) ≤ k := by
    have : #Tᶜ = m - #T := by rw [Finset.card_compl, Fintype.card_fin]
    have : #Tᶜ ≤ k := by omega
    exact_mod_cast this
  have hSc : (#Sᶜ : ℝ) ≤ m := by
    have : #Sᶜ ≤ m := by rw [Finset.card_compl, Fintype.card_fin]; omega
    exact_mod_cast this
  have hTS_km : (#T : ℝ) * (#S : ℝ) ≤ lam ^ 2 * ((k : ℝ) * (m : ℝ)) := by
    have hnn : 0 ≤ lam ^ 2 := sq_nonneg lam
    have hprod : (#Tᶜ : ℝ) * (#Sᶜ : ℝ) ≤ (k : ℝ) * (m : ℝ) :=
      mul_le_mul hTc hSc (by positivity) (by positivity)
    exact hTS_le.trans (mul_le_mul_of_nonneg_left hprod hnn)
  have hT_eq : (#T : ℝ) = (m : ℝ) - (k : ℝ) + (#S : ℝ) := by
    have : #T + k = m + #S := by omega
    have hcast : (#T : ℝ) + (k : ℝ) = (m : ℝ) + (#S : ℝ) := by exact_mod_cast this
    linarith
  have hlam_pos : 0 < lam := by positivity
  have hlam_eq : 2 * lam = 1 / 10 ^ 8 := by norm_num [lam]
  rw [← hlam_eq]
  by_cases hkm : 2 * (k : ℝ) ≤ (m : ℝ)
  · have hT_half : (m : ℝ) / 2 ≤ (#T : ℝ) := by linarith
    have h1 : ((m : ℝ) / 2) * (#S : ℝ) ≤ lam ^ 2 * ((k : ℝ) * (m : ℝ)) :=
      (mul_le_mul_of_nonneg_right hT_half hSpos.le).trans hTS_km
    have h2 : (#S : ℝ) ≤ 2 * lam ^ 2 * (k : ℝ) := by nlinarith
    have hlam1 : lam ≤ 1 := by norm_num [lam]
    nlinarith
  · push Not at hkm
    have hS_sq : (#S : ℝ) ^ 2 ≤ 2 * lam ^ 2 * (k : ℝ) ^ 2 := by
      have hT_ge_S : (#S : ℝ) ≤ (#T : ℝ) := by exact_mod_cast hTge
      have h1 : (#S : ℝ) ^ 2 ≤ (#T : ℝ) * (#S : ℝ) := by nlinarith
      have h2 : lam ^ 2 * ((k : ℝ) * (m : ℝ)) ≤ lam ^ 2 * ((k : ℝ) * (2 * (k : ℝ))) := by
        nlinarith [sq_nonneg lam]
      linarith
    have h2lam : (#S : ℝ) ^ 2 ≤ (2 * lam * (k : ℝ)) ^ 2 := by
      nlinarith [sq_nonneg (lam * (k : ℝ))]
    by_contra hgt; push Not at hgt
    have hnn_rhs : 0 ≤ 2 * lam * (k : ℝ) := by positivity
    have : (2 * lam * (k : ℝ)) ^ 2 < (#S : ℝ) ^ 2 := sq_lt_sq' (by linarith) hgt
    linarith

private theorem card_split_halves {m : ℕ} (y : Fin (2 * m) → Bool) (b : Bool) :
    #{i : Fin (2 * m) | y i = b} =
      #{i : Fin m | y ⟨i.1, by omega⟩ = b} + #{j : Fin m | y ⟨m + j.1, by omega⟩ = b} := by
  have hbi : Fintype.card {i : Fin (2 * m) // y i = b} =
      Fintype.card {i : Fin m // y ⟨i.1, by omega⟩ = b} +
      Fintype.card {j : Fin m // y ⟨m + j.1, by omega⟩ = b} := by
    rw [← Fintype.card_sum]
    refine Fintype.card_congr
      { toFun := fun a =>
          if h : a.1.1 < m then Sum.inl ⟨⟨a.1.1, h⟩, a.2⟩
          else Sum.inr ⟨⟨a.1.1 - m, by omega⟩, by
            have : (⟨m + (a.1.1 - m), by omega⟩ : Fin (2 * m)) = a.1 := Fin.ext (by dsimp; omega)
            rw [this]; exact a.2⟩
        invFun := fun s => match s with
          | Sum.inl a => ⟨⟨a.1.1, by omega⟩, a.2⟩
          | Sum.inr a => ⟨⟨m + a.1.1, by omega⟩, a.2⟩
        left_inv := fun a => by
          dsimp only; split_ifs with h
          · exact Subtype.ext (Fin.ext rfl)
          · exact Subtype.ext (Fin.ext (by dsimp; omega))
        right_inv := fun s => by
          cases s with
          | inl a => simp [a.1.2]
          | inr a =>
            have hnot : ¬m + a.1.1 < m := by omega
            simp only [hnot, ↓reduceDIte]
            exact congrArg Sum.inr (Subtype.ext (Fin.ext (by dsimp; omega))) }
  simpa [Fintype.card_subtype] using hbi

/-- **Left-to-right `ε`-halver property**: if a `{false, true}`-valued input on `2 * m` wires has
`k ≤ m` `false`s, then after `epsHalverNet m` at most `(1 / 10 ^ 8) * k` `false`s remain on the
right half. -/
theorem epsHalverNet_halves_false {m : ℕ} (x : Fin (2 * m) → Bool)
    (hk : #{i : Fin (2 * m) | x i = false} ≤ m) :
    (#{j : Fin m | applyNet (epsHalverNet m) x ⟨m + j.1, by omega⟩ = false} : ℝ) ≤
      (1 / 10 ^ 8 : ℝ) * #{i : Fin (2 * m) | x i = false} := by
  set y := applyNet (epsHalverNet m) x
  set k := #{i : Fin (2 * m) | x i = false}
  have hyk : #{i : Fin (2 * m) | y i = false} = k :=
    applyNet_card_eq (epsHalverNet m) x (· = false)
  let S : Finset (Fin m) := Finset.univ.filter fun j => y ⟨m + j.1, by omega⟩ = false
  let T : Finset (Fin m) := Finset.univ.filter fun i => y ⟨i.1, by omega⟩ = true
  have hzero : #((permExpanderPow m).interedges T S) = 0 := by
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro p hp
    rw [Cslib.RotationMap.mem_interedges] at hp
    have hi : y ⟨p.1.1, by omega⟩ = true := (Finset.mem_filter.mp hp.1).2
    have hj : y ⟨m + ((permExpanderPow m).neighbor p.1 p.2).1, by omega⟩ = false :=
      (Finset.mem_filter.mp hp.2).2
    have hle : y ⟨p.1.1, by omega⟩ ≤
        y ⟨m + ((permExpanderPow m).neighbor p.1 p.2).1, by omega⟩ :=
      epsHalverNet_edge_le x p.1 p.2
    rw [hi, hj] at hle
    exact absurd hle (by decide)
  have hsplit : #{i : Fin (2 * m) | y i = false} =
      #{i : Fin m | y ⟨i.1, by omega⟩ = false} + #S := card_split_halves y false
  have hTcomp : #{i : Fin m | y ⟨i.1, by omega⟩ = false} + #T = m := by
    have hdisj : Disjoint (Finset.univ.filter fun i : Fin m => y ⟨i.1, by omega⟩ = false) T := by
      rw [Finset.disjoint_filter]; intro i _ h1 h2; rw [h1] at h2; cases h2
    have hunion : (Finset.univ.filter fun i : Fin m => y ⟨i.1, by omega⟩ = false) ∪ T =
        Finset.univ := by
      ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, T]
      cases y ⟨i.1, by omega⟩ <;> simp
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  have hSle : #S ≤ k := by omega
  have hTcard : #T = m - k + #S := by omega
  exact expander_halver_card_bound hk hzero hTcard hSle

/-- **Right-to-left `ε`-halver property**: if a `{false, true}`-valued input on `2 * m` wires has
`k ≤ m` `true`s, then after `epsHalverNet m` at most `(1 / 10 ^ 8) * k` `true`s remain on the
left half. -/
theorem epsHalverNet_halves_true {m : ℕ} (x : Fin (2 * m) → Bool)
    (hk : #{i : Fin (2 * m) | x i = true} ≤ m) :
    (#{i : Fin m | applyNet (epsHalverNet m) x ⟨i.1, by omega⟩ = true} : ℝ) ≤
      (1 / 10 ^ 8 : ℝ) * #{i : Fin (2 * m) | x i = true} := by
  set y := applyNet (epsHalverNet m) x
  set k := #{i : Fin (2 * m) | x i = true}
  have hyk : #{i : Fin (2 * m) | y i = true} = k :=
    applyNet_card_eq (epsHalverNet m) x (· = true)
  let S : Finset (Fin m) := Finset.univ.filter fun i => y ⟨i.1, by omega⟩ = true
  let T : Finset (Fin m) := Finset.univ.filter fun j => y ⟨m + j.1, by omega⟩ = false
  have hzero : #((permExpanderPow m).interedges S T) = 0 := by
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro p hp
    rw [Cslib.RotationMap.mem_interedges] at hp
    have hi : y ⟨p.1.1, by omega⟩ = true := (Finset.mem_filter.mp hp.1).2
    have hj : y ⟨m + ((permExpanderPow m).neighbor p.1 p.2).1, by omega⟩ = false :=
      (Finset.mem_filter.mp hp.2).2
    have hle : y ⟨p.1.1, by omega⟩ ≤
        y ⟨m + ((permExpanderPow m).neighbor p.1 p.2).1, by omega⟩ :=
      epsHalverNet_edge_le x p.1 p.2
    rw [hi, hj] at hle
    exact absurd hle (by decide)
  have hzero_symm : #((permExpanderPow m).interedges T S) = 0 := by
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro p hp
    have hrot : (permExpanderPow m).rot p ∈ (permExpanderPow m).interedges S T := by
      rw [Cslib.RotationMap.mem_interedges] at hp ⊢
      refine ⟨hp.2, ?_⟩
      change ((permExpanderPow m).rot ((permExpanderPow m).rot p)).1 ∈ T
      rw [(permExpanderPow m).rot_involutive p]
      exact hp.1
    rw [Finset.card_eq_zero] at hzero
    rw [hzero] at hrot
    exact Finset.notMem_empty _ hrot
  have hsplit : #{i : Fin (2 * m) | y i = true} =
      #S + #{j : Fin m | y ⟨m + j.1, by omega⟩ = true} := card_split_halves y true
  have hTcomp : #{j : Fin m | y ⟨m + j.1, by omega⟩ = true} + #T = m := by
    have hdisj : Disjoint (Finset.univ.filter fun j : Fin m => y ⟨m + j.1, by omega⟩ = true) T := by
      rw [Finset.disjoint_filter]; intro j _ h1 h2; rw [h1] at h2; cases h2
    have hunion : (Finset.univ.filter fun j : Fin m => y ⟨m + j.1, by omega⟩ = true) ∪ T =
        Finset.univ := by
      ext j; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, T]
      cases y ⟨m + j.1, by omega⟩ <;> simp
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  have hSle : #S ≤ k := by omega
  have hTcard : #T = m - k + #S := by omega
  exact expander_halver_card_bound hk hzero_symm hTcard hSle

/-- Arbitrary-count left-half `true` bound for `epsHalverNet r`. -/
theorem epsHalverNet_left_true_any {r : ℕ} (x : Fin (2 * r) → Bool) :
    (#{i : Fin r | applyNet (epsHalverNet r) x ⟨i.1, by omega⟩ = true} : ℝ) ≤
      (1 / 10 ^ 8 : ℝ) * r + max (0 : ℝ) ((#{i : Fin (2 * r) | x i = true} : ℝ) - r) := by
  set k := #{i : Fin (2 * r) | x i = true}
  by_cases hkr : k ≤ r
  · have h := epsHalverNet_halves_true x hkr
    have hkr' : (k : ℝ) ≤ r := by exact_mod_cast hkr
    have hnn : (0 : ℝ) ≤ max 0 ((k : ℝ) - r) := le_max_left _ _
    nlinarith
  · push Not at hkr
    obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hkr.le
    let x' : Fin (2 * r) → Bool := fun i => decide (i ∈ S)
    have hle_pt : ∀ i, x' i ≤ x i := by
      intro i
      by_cases hi : i ∈ S
      · have hxi : x i = true := (Finset.mem_filter.mp (hSsub hi)).2
        simp [x', hi, hxi]
      · simp [x', hi]
    set y := applyNet (epsHalverNet r) x
    set y' := applyNet (epsHalverNet r) x'
    have hy'le : ∀ i, y' i ≤ y i := applyNet_pointwise_mono (epsHalverNet r) hle_pt
    have hcard_x' : #{i : Fin (2 * r) | x' i = true} = r := by
      have : Finset.univ.filter (fun i => x' i = true) = S := by ext i; simp [x']
      rw [this, hScard]
    have hcard_y : #{i : Fin (2 * r) | y i = true} = k :=
      applyNet_card_eq (epsHalverNet r) x (· = true)
    have hcard_y' : #{i : Fin (2 * r) | y' i = true} = r := by
      rw [applyNet_card_eq (epsHalverNet r) x' (· = true), hcard_x']
    have hdiff_left : #{i : Fin r | y ⟨i.1, by omega⟩ = true} ≤
        #{i : Fin r | y' ⟨i.1, by omega⟩ = true} + (k - r) := by
      have hsub1 : (Finset.univ.filter fun i : Fin (2 * r) => y' i = true) ⊆
          (Finset.univ.filter fun i : Fin (2 * r) => y i = true) := by
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        have := hy'le i; rw [hi] at this
        cases h : y i with
        | true => rfl
        | false => rw [h] at this; exact absurd this (by decide)
      have hdiff_tot : #(Finset.univ.filter (fun i : Fin (2 * r) => y i = true) \
          Finset.univ.filter (fun i : Fin (2 * r) => y' i = true)) = k - r := by
        rw [Finset.card_sdiff_of_subset hsub1, hcard_y, hcard_y']
      have hleft_sub : (Finset.univ.filter fun i : Fin r => y ⟨i.1, by omega⟩ = true) ⊆
          (Finset.univ.filter fun i : Fin r => y' ⟨i.1, by omega⟩ = true) ∪
          (Finset.univ.filter fun i : Fin r =>
            y ⟨i.1, by omega⟩ = true ∧ y' ⟨i.1, by omega⟩ = false) := by
        intro i hi
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        cases h : y' ⟨i.1, by omega⟩ <;> simp [hi]
      have hinj_diff : #{i : Fin r | y ⟨i.1, by omega⟩ = true ∧ y' ⟨i.1, by omega⟩ = false} ≤
          k - r := by
        rw [← hdiff_tot]
        refine Finset.card_le_card_of_injOn (fun i : Fin r => (⟨i.1, by omega⟩ : Fin (2 * r)))
          (fun i hi => ?_)
          (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))
        simp only [Finset.mem_coe, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ,
          true_and] at hi ⊢
        exact ⟨hi.1, by simp [hi.2]⟩
      calc #{i : Fin r | y ⟨i.1, by omega⟩ = true}
          ≤ #{i : Fin r | y' ⟨i.1, by omega⟩ = true} +
            #{i : Fin r | y ⟨i.1, by omega⟩ = true ∧ y' ⟨i.1, by omega⟩ = false} :=
            (Finset.card_le_card hleft_sub).trans (Finset.card_union_le _ _)
        _ ≤ #{i : Fin r | y' ⟨i.1, by omega⟩ = true} + (k - r) := Nat.add_le_add_left hinj_diff _
    have hhalve := epsHalverNet_halves_true x' hcard_x'.le
    rw [hcard_x'] at hhalve
    have hcast : (#{i : Fin r | y ⟨i.1, by omega⟩ = true} : ℝ) ≤
        (#{i : Fin r | y' ⟨i.1, by omega⟩ = true} : ℝ) + ((k : ℝ) - (r : ℝ)) := by
      have : (#{i : Fin r | y ⟨i.1, by omega⟩ = true} : ℝ) ≤
          (#{i : Fin r | y' ⟨i.1, by omega⟩ = true} : ℝ) + ((k - r : ℕ) : ℝ) := by
        exact_mod_cast hdiff_left
      rw [Nat.cast_sub hkr.le] at this
      exact this
    have hmax : (k : ℝ) - (r : ℝ) ≤ max 0 ((k : ℝ) - r) := le_max_right _ _
    linarith

/-- Arbitrary-count right-half `false` bound for `epsHalverNet r`. -/
theorem epsHalverNet_right_false_any {r : ℕ} (x : Fin (2 * r) → Bool) :
    (#{j : Fin r | applyNet (epsHalverNet r) x ⟨r + j.1, by omega⟩ = false} : ℝ) ≤
      (1 / 10 ^ 8 : ℝ) * r + max (0 : ℝ) ((#{i : Fin (2 * r) | x i = false} : ℝ) - r) := by
  set k := #{i : Fin (2 * r) | x i = false}
  by_cases hkr : k ≤ r
  · have h := epsHalverNet_halves_false x hkr
    have hkr' : (k : ℝ) ≤ r := by exact_mod_cast hkr
    have hnn : (0 : ℝ) ≤ max 0 ((k : ℝ) - r) := le_max_left _ _
    nlinarith
  · push Not at hkr
    obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hkr.le
    let x' : Fin (2 * r) → Bool := fun i => !decide (i ∈ S)
    have hle_pt : ∀ i, x i ≤ x' i := by
      intro i
      by_cases hi : i ∈ S
      · have hxi : x i = false := (Finset.mem_filter.mp (hSsub hi)).2
        simp [x', hi, hxi]
      · simp [x', hi]
    set y := applyNet (epsHalverNet r) x
    set y' := applyNet (epsHalverNet r) x'
    have hyle : ∀ i, y i ≤ y' i := applyNet_pointwise_mono (epsHalverNet r) hle_pt
    have hcard_x' : #{i : Fin (2 * r) | x' i = false} = r := by
      have : Finset.univ.filter (fun i => x' i = false) = S := by ext i; simp [x']
      rw [this, hScard]
    have hcard_y : #{i : Fin (2 * r) | y i = false} = k :=
      applyNet_card_eq (epsHalverNet r) x (· = false)
    have hcard_y' : #{i : Fin (2 * r) | y' i = false} = r := by
      rw [applyNet_card_eq (epsHalverNet r) x' (· = false), hcard_x']
    have hdiff_right : #{j : Fin r | y ⟨r + j.1, by omega⟩ = false} ≤
        #{j : Fin r | y' ⟨r + j.1, by omega⟩ = false} + (k - r) := by
      have hsub1 : (Finset.univ.filter fun i : Fin (2 * r) => y' i = false) ⊆
          (Finset.univ.filter fun i : Fin (2 * r) => y i = false) := by
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        have := hyle i; rw [hi] at this
        cases h : y i with
        | false => rfl
        | true => rw [h] at this; exact absurd this (by decide)
      have hdiff_tot : #(Finset.univ.filter (fun i : Fin (2 * r) => y i = false) \
          Finset.univ.filter (fun i : Fin (2 * r) => y' i = false)) = k - r := by
        rw [Finset.card_sdiff_of_subset hsub1, hcard_y, hcard_y']
      have hright_sub : (Finset.univ.filter fun j : Fin r => y ⟨r + j.1, by omega⟩ = false) ⊆
          (Finset.univ.filter fun j : Fin r => y' ⟨r + j.1, by omega⟩ = false) ∪
          (Finset.univ.filter fun j : Fin r =>
            y ⟨r + j.1, by omega⟩ = false ∧ y' ⟨r + j.1, by omega⟩ = true) := by
        intro j hj
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        cases h : y' ⟨r + j.1, by omega⟩ <;> simp [hj]
      have hinj_diff : #{j : Fin r | y ⟨r + j.1, by omega⟩ = false ∧
          y' ⟨r + j.1, by omega⟩ = true} ≤ k - r := by
        rw [← hdiff_tot]
        refine Finset.card_le_card_of_injOn (fun j : Fin r => (⟨r + j.1, by omega⟩ : Fin (2 * r)))
          (fun j hj => ?_)
          (fun a _ b _ h => by
            have := congrArg Fin.val h; exact Fin.ext (by dsimp at this; omega))
        simp only [Finset.mem_coe, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ,
          true_and] at hj ⊢
        exact ⟨hj.1, by simp [hj.2]⟩
      calc #{j : Fin r | y ⟨r + j.1, by omega⟩ = false}
          ≤ #{j : Fin r | y' ⟨r + j.1, by omega⟩ = false} +
            #{j : Fin r | y ⟨r + j.1, by omega⟩ = false ∧ y' ⟨r + j.1, by omega⟩ = true} :=
            (Finset.card_le_card hright_sub).trans (Finset.card_union_le _ _)
        _ ≤ #{j : Fin r | y' ⟨r + j.1, by omega⟩ = false} + (k - r) :=
            Nat.add_le_add_left hinj_diff _
    have hhalve := epsHalverNet_halves_false x' hcard_x'.le
    rw [hcard_x'] at hhalve
    have hcast : (#{j : Fin r | y ⟨r + j.1, by omega⟩ = false} : ℝ) ≤
        (#{j : Fin r | y' ⟨r + j.1, by omega⟩ = false} : ℝ) + ((k : ℝ) - (r : ℝ)) := by
      have : (#{j : Fin r | y ⟨r + j.1, by omega⟩ = false} : ℝ) ≤
          (#{j : Fin r | y' ⟨r + j.1, by omega⟩ = false} : ℝ) + ((k - r : ℕ) : ℝ) := by
        exact_mod_cast hdiff_right
      rw [Nat.cast_sub hkr.le] at this
      exact this
    have hmax : (k : ℝ) - (r : ℝ) ≤ max 0 ((k : ℝ) - r) := le_max_right _ _
    linarith

end Papers.arxiv_1507_03819
