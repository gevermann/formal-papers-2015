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

public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Linarith

/-!
# Layered Comparator Networks and Exact Bubble Sort

This module defines layered parallel comparator networks on `Fin N` with pairwise-disjoint wire
assignments per layer (`LayerValid`, `NetValid`), their evaluation (`applyNet`), monotone
commutation, the permutation sorting principle (`sorts_of_sorts_perm`), relabeling/embedding,
parallel layer zipping (`zipLayers`), and an exact bubble-sort network (`bubbleSortNet`) of depth
at most `N ^ 2` for constant-size bags.
-/

public section

namespace Papers.arxiv_1507_03819

open Finset

/-! ## Comparator networks -/

/-- Wire indices touched by a single parallel comparator layer. -/
def layerWires {N : ℕ} (l : List (Fin N × Fin N)) : List (Fin N) :=
  l.flatMap fun p => [p.1, p.2]

/-- A parallel comparator layer on `Fin N` is valid if every wire index appears at most once. -/
def LayerValid {N : ℕ} (layer : List (Fin N × Fin N)) : Prop :=
  (layerWires layer).Nodup

/-- A layered comparator network on `Fin N` is a list of parallel comparator layers. -/
abbrev ComparatorNet (N : ℕ) := List (List (Fin N × Fin N))

/-- Wire indices touched anywhere in a comparator network. -/
def netWires {N : ℕ} (net : ComparatorNet N) : List (Fin N) :=
  net.flatMap layerWires

/-- A comparator network is valid if every layer has pairwise-disjoint wire indices. -/
def NetValid {N : ℕ} (net : ComparatorNet N) : Prop :=
  ∀ layer ∈ net, LayerValid layer

theorem layerValid_iff {N : ℕ} (layer : List (Fin N × Fin N)) :
    LayerValid layer ↔ (layer.flatMap fun p => [p.1, p.2]).Nodup := Iff.rfl

theorem layerValid_cons_iff {N : ℕ} (p : Fin N × Fin N) (ps : List (Fin N × Fin N)) :
    LayerValid (p :: ps) ↔
      p.1 ≠ p.2 ∧ p.1 ∉ layerWires ps ∧ p.2 ∉ layerWires ps ∧ LayerValid ps := by
  simp only [LayerValid, layerWires, List.flatMap_cons, List.cons_append, List.nil_append,
    List.nodup_cons, List.mem_cons, not_or]
  tauto

theorem netValid_iff {N : ℕ} (net : ComparatorNet N) :
    NetValid net ↔ ∀ layer ∈ net, LayerValid layer := Iff.rfl

theorem netValid_append {N : ℕ} {net₁ net₂ : ComparatorNet N}
    (h1 : NetValid net₁) (h2 : NetValid net₂) : NetValid (net₁ ++ net₂) := by
  intro layer hl
  rcases List.mem_append.mp hl with hl1 | hl2
  · exact h1 layer hl1
  · exact h2 layer hl2

/-- Apply a single comparator `(i, j)` to a wire assignment `x : Fin N → α`, placing `min` at `i`
and `max` at `j`. -/
def applyComp {N : ℕ} {α : Type*} [LinearOrder α] (p : Fin N × Fin N) (x : Fin N → α) :
    Fin N → α :=
  fun k =>
    if k = p.1 then min (x p.1) (x p.2)
    else if k = p.2 then max (x p.1) (x p.2)
    else x k

/-- Apply all comparators in a layer sequentially. -/
def applyLayer {N : ℕ} {α : Type*} [LinearOrder α] (layer : List (Fin N × Fin N))
    (x : Fin N → α) : Fin N → α :=
  layer.foldl (fun acc p => applyComp p acc) x

/-- Apply a full layered comparator network. -/
def applyNet {N : ℕ} {α : Type*} [LinearOrder α] (net : ComparatorNet N)
    (x : Fin N → α) : Fin N → α :=
  net.foldl (fun acc layer => applyLayer layer acc) x

theorem applyLayer_nil {N : ℕ} {α : Type*} [LinearOrder α] (x : Fin N → α) :
    applyLayer ([] : List (Fin N × Fin N)) x = x := by
  rw [applyLayer]; rfl

theorem applyLayer_cons {N : ℕ} {α : Type*} [LinearOrder α] (p : Fin N × Fin N)
    (ps : List (Fin N × Fin N)) (x : Fin N → α) :
    applyLayer (p :: ps) x = applyLayer ps (applyComp p x) := by
  rw [applyLayer, List.foldl_cons, applyLayer]

theorem applyLayer_append {N : ℕ} {α : Type*} [LinearOrder α]
    (l₁ l₂ : List (Fin N × Fin N)) (x : Fin N → α) :
    applyLayer (l₁ ++ l₂) x = applyLayer l₂ (applyLayer l₁ x) := by
  simp [applyLayer, List.foldl_append]

theorem applyNet_nil {N : ℕ} {α : Type*} [LinearOrder α] (x : Fin N → α) :
    applyNet ([] : ComparatorNet N) x = x := by
  rw [applyNet]; rfl

theorem applyNet_cons {N : ℕ} {α : Type*} [LinearOrder α] (l : List (Fin N × Fin N))
    (net : ComparatorNet N) (x : Fin N → α) :
    applyNet (l :: net) x = applyNet net (applyLayer l x) := by
  rw [applyNet, List.foldl_cons, applyNet]

theorem applyNet_append {N : ℕ} {α : Type*} [LinearOrder α] (net₁ net₂ : ComparatorNet N)
    (x : Fin N → α) : applyNet (net₁ ++ net₂) x = applyNet net₂ (applyNet net₁ x) := by
  simp [applyNet, List.foldl_append]

theorem applyComp_eq_of_ne {N : ℕ} {α : Type*} [LinearOrder α] {p : Fin N × Fin N}
    {x : Fin N → α} {k : Fin N} (h1 : k ≠ p.1) (h2 : k ≠ p.2) :
    applyComp p x k = x k := by
  simp [applyComp, h1, h2]

theorem applyComp_fst {N : ℕ} {α : Type*} [LinearOrder α] (p : Fin N × Fin N) (x : Fin N → α) :
    applyComp p x p.1 = min (x p.1) (x p.2) := by
  simp [applyComp]

theorem applyComp_snd {N : ℕ} {α : Type*} [LinearOrder α] {p : Fin N × Fin N} (hne : p.1 ≠ p.2)
    (x : Fin N → α) : applyComp p x p.2 = max (x p.1) (x p.2) := by
  simp [applyComp, hne.symm]

theorem applyComp_comp_monotone {N : ℕ} {α β : Type*} [LinearOrder α] [LinearOrder β]
    {g : α → β} (hg : Monotone g) (p : Fin N × Fin N) (x : Fin N → α) :
    applyComp p (g ∘ x) = g ∘ applyComp p x := by
  funext k
  simp only [applyComp, Function.comp_apply]
  split_ifs
  · exact (hg.map_min).symm
  · exact (hg.map_max).symm
  · rfl

theorem applyLayer_comp_monotone {N : ℕ} {α β : Type*} [LinearOrder α] [LinearOrder β]
    {g : α → β} (hg : Monotone g) (layer : List (Fin N × Fin N)) (x : Fin N → α) :
    applyLayer layer (g ∘ x) = g ∘ applyLayer layer x := by
  induction layer generalizing x with
  | nil => rw [applyLayer_nil, applyLayer_nil]
  | cons p ps ih =>
    rw [applyLayer_cons, applyLayer_cons, applyComp_comp_monotone hg p x]
    exact ih (applyComp p x)

theorem applyNet_comp_monotone {N : ℕ} {α β : Type*} [LinearOrder α] [LinearOrder β]
    {g : α → β} (hg : Monotone g) (net : ComparatorNet N) (x : Fin N → α) :
    applyNet net (g ∘ x) = g ∘ applyNet net x := by
  induction net generalizing x with
  | nil => rw [applyNet_nil, applyNet_nil]
  | cons l ls ih =>
    rw [applyNet_cons, applyNet_cons, applyLayer_comp_monotone hg l x]
    exact ih (applyLayer l x)

theorem applyNet_pointwise_mono {N : ℕ} {α : Type*} [LinearOrder α]
    (net : ComparatorNet N) {a b : Fin N → α} (h : ∀ i, a i ≤ b i) :
    ∀ i, applyNet net a i ≤ applyNet net b i := by
  induction net generalizing a b with
  | nil => intro i; rw [applyNet_nil, applyNet_nil]; exact h i
  | cons l ls ih =>
    intro i
    rw [applyNet_cons, applyNet_cons]
    apply ih
    clear ih i
    induction l generalizing a b with
    | nil => intro j; rw [applyLayer_nil, applyLayer_nil]; exact h j
    | cons p ps ihl =>
      intro j
      rw [applyLayer_cons, applyLayer_cons]
      apply ihl
      intro u
      simp only [applyComp]
      split_ifs
      · exact min_le_min (h p.1) (h p.2)
      · exact max_le_max (h p.1) (h p.2)
      · exact h u

theorem applyComp_exists_perm {N : ℕ} {α : Type*} [LinearOrder α] (p : Fin N × Fin N)
    (x : Fin N → α) : ∃ σ : Equiv.Perm (Fin N), applyComp p x = x ∘ σ := by
  by_cases hle : x p.1 ≤ x p.2
  · refine ⟨Equiv.refl _, ?_⟩
    funext k
    simp only [applyComp, Function.comp_apply, Equiv.refl_apply]
    split_ifs with h1 h2
    · rw [h1, min_eq_left hle]
    · rw [h2, max_eq_right hle]
    · rfl
  · push Not at hle
    have hne : p.1 ≠ p.2 := fun heq => lt_irrefl (x p.1) (heq ▸ hle)
    refine ⟨Equiv.swap p.1 p.2, ?_⟩
    funext k
    simp only [applyComp, Function.comp_apply]
    split_ifs with h1 h2
    · rw [h1, Equiv.swap_apply_left, min_eq_right hle.le]
    · rw [h2, Equiv.swap_apply_right, max_eq_left hle.le]
    · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]

theorem applyLayer_exists_perm {N : ℕ} {α : Type*} [LinearOrder α]
    (layer : List (Fin N × Fin N)) (x : Fin N → α) :
    ∃ σ : Equiv.Perm (Fin N), applyLayer layer x = x ∘ σ := by
  induction layer generalizing x with
  | nil => exact ⟨Equiv.refl _, by rw [applyLayer_nil]; rfl⟩
  | cons p ps ih =>
    obtain ⟨σ₁, hσ₁⟩ := applyComp_exists_perm p x
    obtain ⟨σ₂, hσ₂⟩ := ih (applyComp p x)
    refine ⟨σ₂.trans σ₁, ?_⟩
    rw [applyLayer_cons, hσ₂, hσ₁]
    rfl

theorem applyNet_exists_perm {N : ℕ} {α : Type*} [LinearOrder α] (net : ComparatorNet N)
    (x : Fin N → α) : ∃ σ : Equiv.Perm (Fin N), applyNet net x = x ∘ σ := by
  induction net generalizing x with
  | nil => exact ⟨Equiv.refl _, by rw [applyNet_nil]; rfl⟩
  | cons l ls ih =>
    obtain ⟨σ₁, hσ₁⟩ := applyLayer_exists_perm l x
    obtain ⟨σ₂, hσ₂⟩ := ih (applyLayer l x)
    refine ⟨σ₂.trans σ₁, ?_⟩
    rw [applyNet_cons, hσ₂, hσ₁]
    rfl

theorem applyNet_card_eq {N : ℕ} {α : Type*} [LinearOrder α] (net : ComparatorNet N)
    (x : Fin N → α) (P : α → Prop) [DecidablePred P] :
    #{i : Fin N | P (applyNet net x i)} = #{i : Fin N | P (x i)} := by
  obtain ⟨σ, hσ⟩ := applyNet_exists_perm net x
  rw [hσ]
  refine Finset.card_bij (fun i _ => σ i) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] at hi ⊢
    exact hi
  · intro a _ b _ hab
    exact σ.injective hab
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    exact ⟨σ.symm j, by simp [hj], by simp⟩

/-- **Permutation Sorting Principle**: a comparator network sorts every input in every linear order
if it maps every permutation `π : Equiv.Perm (Fin N)` to the identity. -/
theorem sorts_of_sorts_perm {N : ℕ} (net : ComparatorNet N)
    (hperm : ∀ π : Equiv.Perm (Fin N), applyNet net (fun i => π i) = fun i => i) :
    ∀ {α : Type*} [LinearOrder α] (x : Fin N → α),
      Monotone (applyNet net x) ∧ (List.ofFn (applyNet net x)).Perm (List.ofFn x) := by
  intro α _ x
  let g : Fin N → α := x ∘ Tuple.sort x
  have hg : Monotone g := Tuple.monotone_sort x
  have hx : x = g ∘ (Tuple.sort x).symm := by
    funext i; simp [g]
  constructor
  · rw [hx, applyNet_comp_monotone hg net (fun i => (Tuple.sort x).symm i), hperm]
    exact hg
  · obtain ⟨σ, hσ⟩ := applyNet_exists_perm net x
    rw [hσ]
    exact Equiv.Perm.ofFn_comp_perm σ x

/-! ## Relabeling, Embedding, and Parallel Zipping -/

/-- Relabel every wire in a comparator network by an equivalence `e : Fin N ≃ Fin N`. -/
def relabelNet {N : ℕ} (e : Fin N ≃ Fin N) (net : ComparatorNet N) : ComparatorNet N :=
  net.map fun layer => layer.map fun p => (e p.1, e p.2)

theorem relabelNet_length {N : ℕ} (e : Fin N ≃ Fin N) (net : ComparatorNet N) :
    (relabelNet e net).length = net.length := by
  simp [relabelNet]

private theorem layerWires_map {m N : ℕ} (f : Fin m → Fin N) (l : List (Fin m × Fin m)) :
    layerWires (l.map fun p => (f p.1, f p.2)) = (layerWires l).map f := by
  induction l with
  | nil => rfl
  | cons p ps ih =>
    simp only [layerWires, List.map_cons, List.flatMap_cons, List.cons_append, List.nil_append]
      at ih ⊢
    rw [ih]

theorem relabelNet_valid {N : ℕ} (e : Fin N ≃ Fin N) {net : ComparatorNet N}
    (hnet : NetValid net) : NetValid (relabelNet e net) := by
  intro layer hlayer
  rw [relabelNet, List.mem_map] at hlayer
  obtain ⟨l, hl, rfl⟩ := hlayer
  unfold LayerValid
  rw [layerWires_map]
  exact (hnet l hl).map e.injective

theorem applyNet_relabelNet {N : ℕ} {α : Type*} [LinearOrder α] (e : Fin N ≃ Fin N)
    (net : ComparatorNet N) (x : Fin N → α) :
    applyNet (relabelNet e net) x = applyNet net (x ∘ e) ∘ e.symm := by
  have hcomp : ∀ (p : Fin N × Fin N) (y : Fin N → α),
      applyComp (e p.1, e p.2) y = applyComp p (y ∘ e) ∘ e.symm := by
    intro p y
    funext k
    simp only [applyComp, Function.comp_apply]
    have h1 : k = e p.1 ↔ e.symm k = p.1 := by
      constructor <;> intro h
      · rw [h, e.symm_apply_apply]
      · rw [← h, e.apply_symm_apply]
    have h2 : k = e p.2 ↔ e.symm k = p.2 := by
      constructor <;> intro h
      · rw [h, e.symm_apply_apply]
      · rw [← h, e.apply_symm_apply]
    by_cases hk1 : k = e p.1
    · subst hk1; simp
    · simp only [hk1, mt h1.mpr hk1, ↓reduceIte]
      by_cases hk2 : k = e p.2
      · subst hk2; simp
      · simp only [hk2, mt h2.mpr hk2, ↓reduceIte, e.apply_symm_apply]
  have hlayer : ∀ (l : List (Fin N × Fin N)) (y : Fin N → α),
      applyLayer (l.map fun p => (e p.1, e p.2)) y = applyLayer l (y ∘ e) ∘ e.symm := by
    intro l
    induction l with
    | nil =>
      intro y; funext k; simp [applyLayer_nil]
    | cons p ps ih =>
      intro y
      rw [List.map_cons, applyLayer_cons, applyLayer_cons, hcomp p y, ih]
      have hre : (applyComp p (y ∘ e) ∘ ⇑e.symm) ∘ ⇑e = applyComp p (y ∘ e) := by
        funext k; simp
      rw [hre]
  induction net generalizing x with
  | nil =>
    funext k; simp [relabelNet, applyNet_nil]
  | cons l ls ih =>
    rw [relabelNet, List.map_cons, applyNet_cons, applyNet_cons, hlayer l x]
    change applyNet (relabelNet e ls) (applyLayer l (x ∘ ⇑e) ∘ ⇑e.symm) =
      applyNet ls (applyLayer l (x ∘ ⇑e)) ∘ ⇑e.symm
    rw [ih]
    have hre : (applyLayer l (x ∘ ⇑e) ∘ ⇑e.symm) ∘ ⇑e = applyLayer l (x ∘ ⇑e) := by
      funext k; simp
    rw [hre]

/-- Embed a comparator network on `Fin m` into `Fin N` along a wire map `ι : Fin m → Fin N`. -/
def embedNet {m N : ℕ} (ι : Fin m → Fin N) (net : ComparatorNet m) : ComparatorNet N :=
  net.map fun layer => layer.map fun p => (ι p.1, ι p.2)

theorem embedNet_length {m N : ℕ} (ι : Fin m → Fin N) (net : ComparatorNet m) :
    (embedNet ι net).length = net.length := by
  simp [embedNet]

theorem embedNet_valid {m N : ℕ} {ι : Fin m → Fin N} (hι : Function.Injective ι)
    {net : ComparatorNet m} (hnet : NetValid net) : NetValid (embedNet ι net) := by
  intro layer hlayer
  rw [embedNet, List.mem_map] at hlayer
  obtain ⟨l, hl, rfl⟩ := hlayer
  unfold LayerValid
  rw [layerWires_map]
  exact (hnet l hl).map hι

theorem mem_netWires_embedNet {m N : ℕ} (ι : Fin m → Fin N) (net : ComparatorNet m) {w : Fin N}
    (hw : w ∈ netWires (embedNet ι net)) : ∃ i : Fin m, ι i = w := by
  rw [netWires, embedNet, List.mem_flatMap] at hw
  obtain ⟨layer, hlayer, hwl⟩ := hw
  rw [List.mem_map] at hlayer
  obtain ⟨l, _, rfl⟩ := hlayer
  rw [layerWires_map, List.mem_map] at hwl
  obtain ⟨i, _, rfl⟩ := hwl
  exact ⟨i, rfl⟩

theorem applyNet_embedNet_mem {m N : ℕ} {α : Type*} [LinearOrder α] {ι : Fin m → Fin N}
    (hι : Function.Injective ι) (net : ComparatorNet m) (x : Fin N → α) (i : Fin m) :
    applyNet (embedNet ι net) x (ι i) = applyNet net (x ∘ ι) i := by
  have hcomp : ∀ (p : Fin m × Fin m) (y : Fin N → α) (j : Fin m),
      applyComp (ι p.1, ι p.2) y (ι j) = applyComp p (y ∘ ι) j := by
    intro p y j
    simp only [applyComp, Function.comp_apply, hι.eq_iff]
  have hlayer : ∀ (l : List (Fin m × Fin m)) (y : Fin N → α),
      (applyLayer (l.map fun p => (ι p.1, ι p.2)) y) ∘ ι = applyLayer l (y ∘ ι) := by
    intro l
    induction l with
    | nil => intro y; rw [List.map_nil, applyLayer_nil, applyLayer_nil]
    | cons p ps ih =>
      intro y
      rw [List.map_cons, applyLayer_cons, applyLayer_cons, ih]
      congr 1; funext j; exact hcomp p y j
  suffices h : (applyNet (embedNet ι net) x) ∘ ι = applyNet net (x ∘ ι) from congrFun h i
  induction net generalizing x with
  | nil => rw [embedNet, List.map_nil, applyNet_nil, applyNet_nil]
  | cons l ls ih =>
    rw [embedNet, List.map_cons, applyNet_cons, applyNet_cons]
    change applyNet (embedNet ι ls) (applyLayer (l.map fun p => (ι p.1, ι p.2)) x) ∘ ι =
      applyNet ls (applyLayer l (x ∘ ι))
    rw [ih, hlayer l x]

theorem applyNet_embedNet_notMem {m N : ℕ} {α : Type*} [LinearOrder α] (ι : Fin m → Fin N)
    (net : ComparatorNet m) (x : Fin N → α) {k : Fin N} (hk : ∀ i : Fin m, ι i ≠ k) :
    applyNet (embedNet ι net) x k = x k := by
  have hcomp : ∀ (p : Fin m × Fin m) (y : Fin N → α),
      applyComp (ι p.1, ι p.2) y k = y k := fun p y =>
    applyComp_eq_of_ne (Ne.symm (hk p.1)) (Ne.symm (hk p.2))
  have hlayer : ∀ (l : List (Fin m × Fin m)) (y : Fin N → α),
      applyLayer (l.map fun p => (ι p.1, ι p.2)) y k = y k := by
    intro l
    induction l with
    | nil => intro y; rw [List.map_nil, applyLayer_nil]
    | cons p ps ih =>
      intro y
      rw [List.map_cons, applyLayer_cons, ih, hcomp p y]
  induction net generalizing x with
  | nil => rw [embedNet, List.map_nil, applyNet_nil]
  | cons l ls ih =>
    rw [embedNet, List.map_cons, applyNet_cons]
    change applyNet (embedNet ι ls) (applyLayer (l.map fun p => (ι p.1, ι p.2)) x) k = x k
    rw [ih, hlayer l x]

/-- Zip a finite list of parallel comparator networks layer-by-layer (running them in parallel). -/
def zipLayers {N : ℕ} (nets : List (ComparatorNet N)) : ComparatorNet N :=
  let maxD := nets.foldl (fun acc net => max acc net.length) 0
  (List.range maxD).map fun d =>
    nets.flatMap fun net => (net[d]?).getD []

theorem zipLayers_length {N : ℕ} (nets : List (ComparatorNet N)) :
    (zipLayers nets).length = nets.foldl (fun acc net => max acc net.length) 0 := by
  simp [zipLayers]

theorem zipLayers_length_le {N : ℕ} {nets : List (ComparatorNet N)} {M : ℕ}
    (h : ∀ net ∈ nets, net.length ≤ M) : (zipLayers nets).length ≤ M := by
  rw [zipLayers_length]
  suffices ∀ (a : ℕ) (ls : List (ComparatorNet N)),
      a ≤ M → (∀ n ∈ ls, n.length ≤ M) →
      ls.foldl (fun acc n => max acc n.length) a ≤ M from this 0 nets (Nat.zero_le _) h
  intro a ls
  induction ls generalizing a with
  | nil => intro ha _; exact ha
  | cons l ls' ih =>
    intro ha hls
    simp only [List.foldl_cons]
    exact ih (max a l.length) (max_le ha (hls l List.mem_cons_self))
      (fun n hn => hls n (List.mem_cons_of_mem l hn))

/-- Two comparators commute if their wire indices are disjoint. -/
theorem applyComp_comm {N : ℕ} {α : Type*} [LinearOrder α] {p q : Fin N × Fin N}
    (h1 : p.1 ≠ q.1) (h2 : p.1 ≠ q.2) (h3 : p.2 ≠ q.1) (h4 : p.2 ≠ q.2) (x : Fin N → α) :
    applyComp q (applyComp p x) = applyComp p (applyComp q x) := by
  funext k
  by_cases hkp1 : k = p.1
  · subst hkp1; simp [applyComp, h1, h2, h3, h4]
  · by_cases hkp2 : k = p.2
    · subst hkp2; simp [applyComp, h1, h2, h3, h4, hkp1]
    · by_cases hkq1 : k = q.1
      · subst hkq1; simp [applyComp, h1.symm, h2.symm, h3.symm, h4.symm]
      · by_cases hkq2 : k = q.2
        · subst hkq2; simp [applyComp, h1.symm, h2.symm, h3.symm, h4.symm, hkq1]
        · simp [applyComp, hkp1, hkp2, hkq1, hkq2]

theorem applyLayer_eq_of_notMem {N : ℕ} {α : Type*} [LinearOrder α]
    {l : List (Fin N × Fin N)} {k : Fin N} (hk : k ∉ layerWires l) (x : Fin N → α) :
    applyLayer l x k = x k := by
  induction l generalizing x with
  | nil => rw [applyLayer_nil]
  | cons p ps ih =>
    simp only [layerWires, List.flatMap_cons, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false, not_or] at hk
    rw [applyLayer_cons, ih hk.2, applyComp_eq_of_ne hk.1.1 hk.1.2]

private theorem applyComp_applyLayer_comm {N : ℕ} {α : Type*} [LinearOrder α]
    {p : Fin N × Fin N} {l : List (Fin N × Fin N)}
    (h1 : p.1 ∉ layerWires l) (h2 : p.2 ∉ layerWires l) (x : Fin N → α) :
    applyLayer l (applyComp p x) = applyComp p (applyLayer l x) := by
  induction l generalizing x with
  | nil => rw [applyLayer_nil, applyLayer_nil]
  | cons q qs ih =>
    simp only [layerWires, List.flatMap_cons, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false, not_or] at h1 h2
    rw [applyLayer_cons, applyLayer_cons, applyComp_comm h1.1.1 h1.1.2 h2.1.1 h2.1.2 x]
    exact ih h1.2 h2.2 (applyComp q x)

private theorem applyLayer_comm {N : ℕ} {α : Type*} [LinearOrder α]
    {l₁ l₂ : List (Fin N × Fin N)}
    (hdisj : ∀ w ∈ layerWires l₁, w ∉ layerWires l₂) (x : Fin N → α) :
    applyLayer l₂ (applyLayer l₁ x) = applyLayer l₁ (applyLayer l₂ x) := by
  induction l₁ generalizing x with
  | nil => rw [applyLayer_nil, applyLayer_nil]
  | cons p ps ih =>
    rw [applyLayer_cons, applyLayer_cons]
    have hp1 : p.1 ∉ layerWires l₂ := hdisj p.1 (by simp [layerWires])
    have hp2 : p.2 ∉ layerWires l₂ := hdisj p.2 (by simp [layerWires])
    have hps : ∀ w ∈ layerWires ps, w ∉ layerWires l₂ := fun w hw =>
      hdisj w (by
        rw [layerWires, List.flatMap_cons, List.mem_append]
        exact Or.inr hw)
    rw [ih hps (applyComp p x), applyComp_applyLayer_comm hp1 hp2 x]

private theorem applyNet_applyLayer_comm {N : ℕ} {α : Type*} [LinearOrder α]
    {net : ComparatorNet N} {l : List (Fin N × Fin N)}
    (hdisj : ∀ w ∈ netWires net, w ∉ layerWires l) (x : Fin N → α) :
    applyLayer l (applyNet net x) = applyNet net (applyLayer l x) := by
  induction net generalizing x with
  | nil => rw [applyNet_nil, applyNet_nil]
  | cons l₁ ls ih =>
    rw [applyNet_cons, applyNet_cons]
    have hl₁ : ∀ w ∈ layerWires l₁, w ∉ layerWires l := fun w hw =>
      hdisj w (by rw [netWires, List.flatMap_cons, List.mem_append]; exact Or.inl hw)
    have hls : ∀ w ∈ netWires ls, w ∉ layerWires l := fun w hw =>
      hdisj w (by rw [netWires, List.flatMap_cons, List.mem_append]; exact Or.inr hw)
    rw [ih hls, applyLayer_comm hl₁ x]

/-- Zipping pairwise wire-disjoint comparator networks produces a valid network whose evaluation
equals sequential composition of the component networks. -/
theorem zipLayers_valid_and_eval {N : ℕ} {nets : List (ComparatorNet N)}
    (hvalid : ∀ net ∈ nets, NetValid net)
    (hdisj : nets.Pairwise fun n₁ n₂ => ∀ w ∈ netWires n₁, w ∉ netWires n₂) :
    NetValid (zipLayers nets) ∧
      ∀ {α : Type*} [LinearOrder α] (x : Fin N → α),
        applyNet (zipLayers nets) x = nets.foldl (fun acc net => applyNet net acc) x := by
  have hlayer_sub : ∀ (net : ComparatorNet N) (d : ℕ) (w : Fin N),
      w ∈ layerWires ((net[d]?).getD []) → w ∈ netWires net := by
    intro net d w hw
    by_cases hd : d < net.length
    · rw [List.getElem?_eq_getElem hd, Option.getD_some] at hw
      exact List.mem_flatMap.mpr ⟨net[d], List.getElem_mem hd, hw⟩
    · rw [List.getElem?_eq_none (Nat.le_of_not_lt hd), Option.getD_none] at hw
      simp [layerWires] at hw
  have hflat_aux : ∀ (ls : List (ComparatorNet N)) (d : ℕ),
      layerWires (ls.flatMap fun net => (net[d]?).getD []) =
        ls.flatMap fun net => layerWires ((net[d]?).getD []) := by
    intro ls d
    induction ls with
    | nil => rfl
    | cons n ns ih =>
      simp only [layerWires, List.flatMap_cons, List.flatMap_append] at ih ⊢
      rw [ih]
  have hvalid_zip : NetValid (zipLayers nets) := by
    intro layer hlayer
    rw [zipLayers, List.mem_map] at hlayer
    obtain ⟨d, _, rfl⟩ := hlayer
    unfold LayerValid
    rw [hflat_aux, List.nodup_flatMap]
    refine ⟨fun net hnet => ?_, ?_⟩
    · by_cases hd : d < net.length
      · rw [List.getElem?_eq_getElem hd, Option.getD_some]
        exact hvalid net hnet net[d] (List.getElem_mem hd)
      · rw [List.getElem?_eq_none (Nat.le_of_not_lt hd), Option.getD_none]
        simp [layerWires]
    · exact hdisj.imp fun h w hw1 hw2 => h w (hlayer_sub _ d w hw1) (hlayer_sub _ d w hw2)
  refine ⟨hvalid_zip, fun {α} _ x => ?_⟩
  have hstep : ∀ (k : ℕ) (y : Fin N → α),
      applyNet ((List.range k).map fun d => nets.flatMap fun net => (net[d]?).getD []) y =
        nets.foldl (fun acc net => applyNet (net.take k) acc) y := by
    intro k
    induction k with
    | zero =>
      intro y
      simp only [List.range_zero, List.map_nil, applyNet_nil, List.take_zero]
      clear hvalid hdisj hvalid_zip
      induction nets generalizing y with
      | nil => rfl
      | cons n ns ih => exact ih y
    | succ k ih =>
      intro y
      rw [List.range_succ, List.map_append, List.map_singleton, applyNet_append, ih]
      simp only [applyNet_cons, applyNet_nil]
      have hcomm : ∀ (ms : List (ComparatorNet N)) (z : Fin N → α),
          (ms.Pairwise fun n₁ n₂ => ∀ w ∈ netWires n₁, w ∉ netWires n₂) →
          applyLayer (ms.flatMap fun net => (net[k]?).getD [])
            (ms.foldl (fun acc net => applyNet (net.take k) acc) z) =
          ms.foldl (fun acc net => applyNet (net.take (k + 1)) acc) z := by
        intro ms
        induction ms with
        | nil => intro z _; rw [List.flatMap_nil, applyLayer_nil]; rfl
        | cons m ms' ihm =>
          intro z hpw
          rw [List.pairwise_cons] at hpw
          simp only [List.flatMap_cons, List.foldl_cons, applyLayer_append]
          have hdisj_ms : ∀ w ∈ netWires (ms'.foldl (fun acc net => acc ++ net.take k) []),
              w ∉ layerWires ((m[k]?).getD []) := by
            intro w hw hwm
            have hm_w : w ∈ netWires m := hlayer_sub m k w hwm
            have hmem : ∃ n ∈ ms', w ∈ netWires n := by
              clear ihm
              suffices ∀ (acc : ComparatorNet N) (ls : List (ComparatorNet N)),
                  w ∈ netWires (ls.foldl (fun a net => a ++ net.take k) acc) →
                  w ∈ netWires acc ∨ ∃ n ∈ ls, w ∈ netWires n by
                rcases this [] ms' hw with hnil | h
                · simp [netWires] at hnil
                · exact h
              intro acc ls
              induction ls generalizing acc with
              | nil => intro h; exact Or.inl h
              | cons n ns ihn =>
                intro h
                rcases ihn (acc ++ n.take k) h with h1 | h2
                · simp only [netWires, List.flatMap_append, List.mem_append] at h1
                  rcases h1 with hacc | hnt
                  · exact Or.inl hacc
                  · refine Or.inr ⟨n, List.mem_cons_self, ?_⟩
                    simp only [netWires, List.mem_flatMap] at hnt ⊢
                    obtain ⟨l, hl, hwl⟩ := hnt
                    exact ⟨l, List.mem_of_mem_take hl, hwl⟩
                · obtain ⟨n', hn', hw'⟩ := h2
                  exact Or.inr ⟨n', List.mem_cons_of_mem n hn', hw'⟩
            obtain ⟨n, hn, hwn⟩ := hmem
            exact hpw.1 n hn w hm_w hwn
          have hfold_eq : ∀ (ls : List (ComparatorNet N)) (z₀ : Fin N → α),
              ls.foldl (fun acc net => applyNet (net.take k) acc) z₀ =
              applyNet (ls.foldl (fun acc net => acc ++ net.take k) []) z₀ := by
            intro ls z₀
            suffices ∀ (acc : ComparatorNet N) (rs : List (ComparatorNet N)) (w₀ : Fin N → α),
                rs.foldl (fun a net => applyNet (net.take k) a) (applyNet acc w₀) =
                applyNet (rs.foldl (fun a net => a ++ net.take k) acc) w₀ by
              have h0 := this [] ls z₀
              rwa [applyNet_nil] at h0
            intro acc rs
            induction rs generalizing acc with
            | nil => intro w₀; rfl
            | cons r rs' ihr =>
              intro w₀
              simp only [List.foldl_cons]
              rw [← applyNet_append, ihr]
          rw [hfold_eq ms' (applyNet (m.take k) z),
            applyNet_applyLayer_comm hdisj_ms, ← hfold_eq]
          have hstep_m : applyLayer ((m[k]?).getD []) (applyNet (m.take k) z) =
              applyNet (m.take (k + 1)) z := by
            by_cases hk : k < m.length
            · rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some,
                Option.getD_some, applyNet_append, applyNet_cons, applyNet_nil]
            · rw [List.getElem?_eq_none (Nat.le_of_not_lt hk), Option.getD_none,
                List.take_of_length_le (Nat.le_of_not_lt hk),
                List.take_of_length_le (by omega), applyLayer_nil]
          rw [hstep_m]
          exact ihm _ hpw.2
      exact hcomm nets y hdisj
  have hmax : ∀ net ∈ nets, net.length ≤ nets.foldl (fun acc net => max acc net.length) 0 := by
    suffices ∀ (a : ℕ) (ls : List (ComparatorNet N)),
        (∀ net ∈ ls, net.length ≤ ls.foldl (fun acc net => max acc net.length) a) ∧
        a ≤ ls.foldl (fun acc net => max acc net.length) a from (this 0 nets).1
    intro a ls
    induction ls generalizing a with
    | nil => exact ⟨by simp, le_rfl⟩
    | cons l ls' ih =>
      simp only [List.foldl_cons]
      have h1 := ih (max a l.length)
      refine ⟨fun net hnet => ?_, (le_max_left a l.length).trans h1.2⟩
      rcases List.mem_cons.mp hnet with rfl | hmem
      · exact (le_max_right a net.length).trans h1.2
      · exact h1.1 net hmem
  rw [zipLayers, hstep]
  have htake : ∀ (ls : List (ComparatorNet N)) (M : ℕ) (z : Fin N → α),
      (∀ net ∈ ls, net.length ≤ M) →
      ls.foldl (fun acc net => applyNet (net.take M) acc) z =
      ls.foldl (fun acc net => applyNet net acc) z := by
    intro ls M
    induction ls with
    | nil => intro z _; rfl
    | cons l ls' ih =>
      intro z hM
      simp only [List.foldl_cons]
      rw [List.take_of_length_le (hM l List.mem_cons_self)]
      exact ih _ fun n hn => hM n (List.mem_cons_of_mem l hn)
  exact htake nets _ x hmax

/-! ## Exact Bubble-Sort Network for Small Bags -/

/-- One bubble-sort pass moving the maximum of `0 .. k` to position `k`. -/
def bubblePass {N : ℕ} : (k : ℕ) → k < N → ComparatorNet N
  | 0, _ => []
  | k + 1, hk => bubblePass k (by omega) ++ [[(⟨k, by omega⟩, ⟨k + 1, hk⟩)]]

/-- First `r` bubble-sort passes placing the largest `N - r` elements into their final slots. -/
def bubbleSortPrefix {N : ℕ} : (r : ℕ) → r ≤ N → ComparatorNet N
  | 0, _ => []
  | r + 1, hr => bubblePass r (by omega) ++ bubbleSortPrefix r (by omega)

/-- Exact sequential bubble-sort comparator network on `Fin N` (depth `≤ N ^ 2`). -/
def bubbleSortNet (N : ℕ) : ComparatorNet N :=
  bubbleSortPrefix N le_rfl

theorem bubblePass_length {N : ℕ} : ∀ (k : ℕ) (hk : k < N), (bubblePass k hk).length = k
  | 0, _ => rfl
  | k + 1, hk => by simp [bubblePass, bubblePass_length (N := N) k (by omega)]

theorem bubblePass_valid {N : ℕ} : ∀ (k : ℕ) (hk : k < N), NetValid (bubblePass k hk)
  | 0, _ => fun _ h => by cases h
  | k + 1, hk => fun layer hlayer => by
    rw [bubblePass, List.mem_append] at hlayer
    rcases hlayer with h1 | h2
    · exact bubblePass_valid k (by omega) layer h1
    · rw [List.mem_singleton] at h2
      subst h2
      simp [LayerValid, layerWires, Fin.ext_iff]

theorem bubbleSortPrefix_valid {N : ℕ} : ∀ (r : ℕ) (hr : r ≤ N), NetValid (bubbleSortPrefix r hr)
  | 0, _ => fun _ h => by cases h
  | r + 1, hr => fun layer hlayer => by
    rw [bubbleSortPrefix, List.mem_append] at hlayer
    rcases hlayer with h1 | h2
    · exact bubblePass_valid r (by omega) layer h1
    · exact bubbleSortPrefix_valid r (by omega) layer h2

theorem bubbleSortNet_valid (N : ℕ) : NetValid (bubbleSortNet N) :=
  bubbleSortPrefix_valid N le_rfl

theorem bubbleSortPrefix_length_le {N : ℕ} :
    ∀ (r : ℕ) (hr : r ≤ N), (bubbleSortPrefix r hr).length ≤ r * N
  | 0, _ => by simp [bubbleSortPrefix]
  | r + 1, hr => by
    rw [bubbleSortPrefix, List.length_append, bubblePass_length]
    have ih := bubbleSortPrefix_length_le (N := N) r (by omega)
    nlinarith

theorem bubbleSortNet_length_le (N : ℕ) : (bubbleSortNet N).length ≤ N * N :=
  bubbleSortPrefix_length_le N le_rfl

private theorem applyNet_bubblePass_props {N : ℕ} {α : Type*} [LinearOrder α]
    (x : Fin N → α) : ∀ (k : ℕ) (hk : k < N),
    (∀ j : Fin N, j.1 ≤ k → applyNet (bubblePass k hk) x j ≤
        applyNet (bubblePass k hk) x ⟨k, hk⟩) ∧
    (∀ j : Fin N, k < j.1 → applyNet (bubblePass k hk) x j = x j) ∧
    (∀ bound : α, (∀ a : Fin N, a.1 ≤ k → x a ≤ bound) →
      ∀ a : Fin N, a.1 ≤ k → applyNet (bubblePass k hk) x a ≤ bound)
  | 0, hk => ⟨fun j hj => by
      have : j = ⟨0, hk⟩ := Fin.ext (by dsimp; omega)
      rw [this],
    fun j _ => by rw [bubblePass, applyNet_nil],
    fun bound hb a ha => by rw [bubblePass, applyNet_nil]; exact hb a ha⟩
  | k + 1, hk => by
    obtain ⟨ih_max, ih_fix, ih_ub⟩ := applyNet_bubblePass_props x k (by omega)
    rw [bubblePass, applyNet_append]
    set y := applyNet (bubblePass k (by omega)) x
    have hstep : ∀ z : Fin N → α,
        applyNet [[(⟨k, by omega⟩, ⟨k + 1, hk⟩)]] z =
          applyComp (⟨k, by omega⟩, ⟨k + 1, hk⟩) z := fun z => by
      rw [applyNet_cons, applyNet_nil, applyLayer_cons, applyLayer_nil]
    rw [hstep]
    have hne : (⟨k, by omega⟩ : Fin N) ≠ ⟨k + 1, hk⟩ := by simp [Fin.ext_iff]
    refine ⟨fun j hj => ?_, fun j hj => ?_, fun bound hb a ha => ?_⟩
    · rw [applyComp_snd hne]
      by_cases hjk : j.1 < k
      · rw [applyComp_eq_of_ne (by simp [Fin.ext_iff]; omega) (by simp [Fin.ext_iff]; omega)]
        exact (ih_max j hjk.le).trans (le_max_left _ _)
      · by_cases hjeq : j.1 = k
        · have hj' : j = ⟨k, by omega⟩ := Fin.ext hjeq
          rw [hj', applyComp_fst]; exact min_le_max
        · have hj' : j = ⟨k + 1, hk⟩ := Fin.ext (by dsimp; omega)
          rw [hj', applyComp_snd hne]
    · rw [applyComp_eq_of_ne (by simp [Fin.ext_iff]; omega) (by simp [Fin.ext_iff]; omega)]
      exact ih_fix j (by omega)
    · have hyk : ∀ b : Fin N, b.1 ≤ k → y b ≤ bound :=
        ih_ub bound (fun b hb' => hb b (by omega))
      have hyk1 : y ⟨k + 1, hk⟩ ≤ bound := by
        rw [ih_fix ⟨k + 1, hk⟩ (by dsimp; omega)]
        exact hb ⟨k + 1, hk⟩ le_rfl
      simp only [applyComp]
      split_ifs
      · exact min_le_of_left_le (hyk ⟨k, by omega⟩ le_rfl)
      · exact max_le (hyk ⟨k, by omega⟩ le_rfl) hyk1
      · by_cases hak : a.1 ≤ k
        · exact hyk a hak
        · have ha' : a = ⟨k + 1, hk⟩ := Fin.ext (by dsimp; omega)
          rw [ha']; exact hyk1

/-- `bubbleSortNet N` sorts every input in every linear order. -/
theorem bubbleSortNet_sorts (N : ℕ) {α : Type*} [LinearOrder α] (x : Fin N → α) :
    Monotone (applyNet (bubbleSortNet N) x) := by
  suffices h : ∀ (r : ℕ) (hr : r ≤ N) (y : Fin N → α),
      (∀ i j : Fin N, i ≤ j → r ≤ j.1 → y i ≤ y j) →
      Monotone (applyNet (bubbleSortPrefix r hr) y) from
    h N le_rfl x (fun _ j _ hj => by omega)
  intro r
  induction r with
  | zero =>
    intro hr y hy i j hij
    rw [bubbleSortPrefix, applyNet_nil]
    exact hy i j hij (Nat.zero_le _)
  | succ r ihr =>
    intro hr y hy
    rw [bubbleSortPrefix, applyNet_append]
    apply ihr (Nat.le_of_succ_le hr)
    intro i j hij hjr
    obtain ⟨hmax, hfix, hub⟩ := applyNet_bubblePass_props y r (by omega)
    by_cases hjr_eq : j.1 = r
    · have hj' : j = ⟨r, by omega⟩ := Fin.ext hjr_eq
      rw [hj']
      exact hmax i (by have : i.1 ≤ j.1 := hij; omega)
    · have hjgt : r < j.1 := by omega
      rw [hfix j hjgt]
      by_cases higt : r < i.1
      · rw [hfix i higt]
        exact hy i j hij (by omega)
      · exact hub (y j) (fun a ha => hy a j (Fin.le_iff_val_le_val.mpr (by omega)) (by omega))
          i (by omega)

end Papers.arxiv_1507_03819
