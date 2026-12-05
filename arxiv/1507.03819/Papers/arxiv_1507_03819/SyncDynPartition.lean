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

public import Papers.arxiv_1507_03819.SyncDynBimonotone
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Synchronous Dynamic Fréchet Distance via 3D Obstacle Partitions (`sec:dyn`)

This module formalizes Section 4.2 (`main.tex:415–475`) of Buchin–Ophelders–Speckmann
(`arXiv:1507.03819`):

* **Obstacle partition framework**: boundary obstacles `obsU`, `obsD`, elementary relation
  `obsRel`, transitive closure `obsRelTrans`, and finite obstacle covers `ObstacleCover`.
* **Lemma `lem:witnessIfNoD`** (`main.tex:433`): `lem_witnessIfNoD`, plus the strict lower bound
  `obsRelTrans_imp_lt_syncDynFrechetDist` showing `(d, u) ∈ R⁺ → ε < δ_F^{id}(A, B)`.
* **Sharp repair of Lemma `lem:matchIfD`** (`main.tex:445–463`): `lem_matchIfD_repaired`,
  showing that `(d, u) ∉ R⁺` at `ε` implies `∀ η > 0, ∃ μ : SyncDynMatching, cost ≤ ε + η`
  (see `SyncDynGrid.lean` for the counterexample to the literal unperturbed claim at `η = 0`).
* **Theorem `thm:fdrel`** (`main.tex:465`): `thm_fdrel`, showing
  `ε < syncDynFrechetDist A B ↔ obsRelTrans C.all (obsD P Q) (obsU P Q)` for every
  `ObstacleCover A B ε`.

## Main definitions

* `obsU`, `obsD`, `obsRel`, `obsRelOn`, `obsRelTrans`, `ObstacleCover`, `belowMatching`.

## Main results

* `lem_witnessIfNoD`, `obsRelTrans_imp_lt_syncDynFrechetDist`, `lem_matchIfD_repaired`,
  `thm_fdrel`.

## References

* K. Buchin, T. Ophelders, B. Speckmann, *Computing the Similarity Between Moving Curves*,
  arXiv:1507.03819, Section 4.2, Lemmas 4–5 (`lem:witnessIfNoD`, `lem:matchIfD`),
  Theorem 5 (`thm:fdrel`).
-/

public section

namespace Papers.arxiv_1507_03819

private def clampIcc (N : ℕ) (x : ℝ) : ParamIcc N :=
  ⟨max 0 (min (N : ℝ) x), le_max_left _ _, max_le (Nat.cast_nonneg N) (min_le_left _ _)⟩

private theorem continuous_clampIcc (N : ℕ) : Continuous (clampIcc N) :=
  Continuous.subtype_mk (continuous_const.max (continuous_const.min continuous_id)) _

private theorem clampIcc_mono (N : ℕ) {x₁ x₂ : ℝ} (h : x₁ ≤ x₂) :
    clampIcc N x₁ ≤ clampIcc N x₂ :=
  max_le_max le_rfl (min_le_min le_rfl h)

private theorem clampIcc_eq {N : ℕ} (x : ParamIcc N) : clampIcc N x.1 = x := by
  apply Subtype.ext
  change max 0 (min (N : ℝ) x.1) = x.1
  rw [min_eq_right x.2.2, max_eq_right x.2.1]

private theorem continuous_finset_sum' {α ι E : Type*} [TopologicalSpace α]
    [SeminormedAddCommGroup E] (s : Finset ι) (f : ι → α → E)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hfun : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x :=
      funext fun x => Finset.sum_insert ha
    rw [hfun]
    exact h1.add h2

private theorem convex_prod3_isPreconnected {S : Set (ℝ × ℝ × ℝ)} (hS : Convex ℝ S) :
    IsPreconnected S := by
  intro U V hU hV hsub ⟨p, hp, hpU⟩ ⟨q, hq, hqV⟩
  let γ : ℝ → ℝ × ℝ × ℝ := fun s => (1 - s) • p + s • q
  have hγ_cont : Continuous γ :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  have hγ_sub : γ '' Set.Icc (0 : ℝ) 1 ⊆ S := by
    rintro _ ⟨s, hs, rfl⟩
    exact hS hp hq (by linarith [hs.2]) hs.1 (by ring)
  obtain ⟨z, hz, hzU, hzV⟩ := (isPreconnected_Icc.image γ hγ_cont.continuousOn) U V hU hV
    (hγ_sub.trans hsub) ⟨p, ⟨0, ⟨le_rfl, by norm_num⟩, by simp [γ]⟩, hpU⟩
    ⟨q, ⟨1, ⟨by norm_num, le_rfl⟩, by simp [γ]⟩, hqV⟩
  exact ⟨z, hγ_sub hz, hzU, hzV⟩

/-! ## Obstacle Partitions, Boundary Obstacles `u`/`d`, and Relation `R` (`sec:dyn`) -/

/-- Upper boundary obstacle `u = {(x, y, t) | (x < 0 ∧ y > 0) ∨ (x < P ∧ y > Q)}`
(`main.tex:420`). -/
def obsU (P Q : ℕ) : Set (ℝ × ℝ × ℝ) :=
  {p | (p.1 < 0 ∧ 0 < p.2.1) ∨ (p.1 < (P : ℝ) ∧ (Q : ℝ) < p.2.1)}

theorem mem_obsU_iff {P Q : ℕ} {p : ℝ × ℝ × ℝ} :
    p ∈ obsU P Q ↔ (p.1 < 0 ∧ 0 < p.2.1) ∨ (p.1 < (P : ℝ) ∧ (Q : ℝ) < p.2.1) :=
  Iff.rfl

/-- Lower boundary obstacle `d = {(x, y, t) | (x > 0 ∧ y < 0) ∨ (x > P ∧ y < Q)}`
(`main.tex:421`). -/
def obsD (P Q : ℕ) : Set (ℝ × ℝ × ℝ) :=
  {p | (0 < p.1 ∧ p.2.1 < 0) ∨ ((P : ℝ) < p.1 ∧ p.2.1 < (Q : ℝ))}

theorem mem_obsD_iff {P Q : ℕ} {p : ℝ × ℝ × ℝ} :
    p ∈ obsD P Q ↔ (0 < p.1 ∧ p.2.1 < 0) ∨ ((P : ℝ) < p.1 ∧ p.2.1 < (Q : ℝ)) :=
  Iff.rfl

theorem obsU_nonempty (P Q : ℕ) : (obsU P Q).Nonempty :=
  ⟨(-1, 1, 0), Or.inl ⟨by norm_num, by norm_num⟩⟩

theorem obsD_nonempty (P Q : ℕ) : (obsD P Q).Nonempty :=
  ⟨(1, -1, 0), Or.inl ⟨by norm_num, by norm_num⟩⟩

theorem isOpen_obsU (P Q : ℕ) : IsOpen (obsU P Q) :=
  ((isOpen_Iio.preimage continuous_fst).inter
    (isOpen_Ioi.preimage (continuous_fst.comp continuous_snd))).union
  ((isOpen_Iio.preimage continuous_fst).inter
    (isOpen_Ioi.preimage (continuous_fst.comp continuous_snd)))

theorem isOpen_obsD (P Q : ℕ) : IsOpen (obsD P Q) :=
  ((isOpen_Ioi.preimage continuous_fst).inter
    (isOpen_Iio.preimage (continuous_fst.comp continuous_snd))).union
  ((isOpen_Ioi.preimage continuous_fst).inter
    (isOpen_Iio.preimage (continuous_fst.comp continuous_snd)))

theorem obsU_preconnected (P Q : ℕ) : IsPreconnected (obsU P Q) := by
  let s₁ : Set (ℝ × ℝ × ℝ) := {p | p.1 < 0 ∧ 0 < p.2.1}
  let s₂ : Set (ℝ × ℝ × ℝ) := {p | p.1 < (P : ℝ) ∧ (Q : ℝ) < p.2.1}
  have hc₁ : Convex ℝ s₁ := fun p hp q hq a b ha hb hab => by
    simp only [s₁, Set.mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
      smul_eq_mul] at hp hq ⊢
    rcases eq_or_lt_of_le ha with rfl | ha'
    · have hb1 : b = 1 := by linarith
      subst hb1; simp [hq]
    · exact ⟨by nlinarith, by nlinarith⟩
  have hc₂ : Convex ℝ s₂ := fun p hp q hq a b ha hb hab => by
    simp only [s₂, Set.mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
      smul_eq_mul] at hp hq ⊢
    rcases eq_or_lt_of_le ha with rfl | ha'
    · have hb1 : b = 1 := by linarith
      subst hb1; simp [hq]
    · exact ⟨by nlinarith, by nlinarith⟩
  have hmem : ((-1 : ℝ), (Q : ℝ) + 1, (0 : ℝ)) ∈ s₁ ∩ s₂ := by
    have hQ : (0 : ℝ) ≤ Q := Nat.cast_nonneg Q
    have hP : (0 : ℝ) ≤ P := Nat.cast_nonneg P
    exact ⟨⟨by norm_num, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  exact (convex_prod3_isPreconnected hc₁).union' ⟨_, hmem⟩ (convex_prod3_isPreconnected hc₂)

theorem obsD_preconnected (P Q : ℕ) : IsPreconnected (obsD P Q) := by
  let s₁ : Set (ℝ × ℝ × ℝ) := {p | 0 < p.1 ∧ p.2.1 < 0}
  let s₂ : Set (ℝ × ℝ × ℝ) := {p | (P : ℝ) < p.1 ∧ p.2.1 < (Q : ℝ)}
  have hc₁ : Convex ℝ s₁ := fun p hp q hq a b ha hb hab => by
    simp only [s₁, Set.mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
      smul_eq_mul] at hp hq ⊢
    rcases eq_or_lt_of_le ha with rfl | ha'
    · have hb1 : b = 1 := by linarith
      subst hb1; simp [hq]
    · exact ⟨by nlinarith, by nlinarith⟩
  have hc₂ : Convex ℝ s₂ := fun p hp q hq a b ha hb hab => by
    simp only [s₂, Set.mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
      smul_eq_mul] at hp hq ⊢
    rcases eq_or_lt_of_le ha with rfl | ha'
    · have hb1 : b = 1 := by linarith
      subst hb1; simp [hq]
    · exact ⟨by nlinarith, by nlinarith⟩
  have hmem : ((P : ℝ) + 1, (-1 : ℝ), (0 : ℝ)) ∈ s₁ ∩ s₂ := by
    have hQ : (0 : ℝ) ≤ Q := Nat.cast_nonneg Q
    have hP : (0 : ℝ) ≤ P := Nat.cast_nonneg P
    exact ⟨⟨by linarith, by norm_num⟩, ⟨by linarith, by linarith⟩⟩
  exact (convex_prod3_isPreconnected hc₁).union' ⟨_, hmem⟩ (convex_prod3_isPreconnected hc₂)

theorem obsD_disjoint_obsU (P Q : ℕ) : Disjoint (obsD P Q) (obsU P Q) := by
  rw [Set.disjoint_left]
  intro p hd hu
  have hP : (0 : ℝ) ≤ P := Nat.cast_nonneg P
  have hQ : (0 : ℝ) ≤ Q := Nat.cast_nonneg Q
  rcases hd with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hu with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> linarith

theorem obsD_ne_obsU (P Q : ℕ) : obsD P Q ≠ obsU P Q := fun h => by
  obtain ⟨p, hp⟩ := obsD_nonempty P Q
  exact Set.disjoint_left.mp (obsD_disjoint_obsU P Q) hp (h ▸ hp)

/-- Elementary obstacle relation `R` (`main.tex:430`): `a R b` iff `a` and `b` are nonempty with
`a ∪ b` connected (touching), or there exist `p ∈ a`, `q ∈ b` at the same timestamp with
`p.1 ≤ q.1` and `q.2.1 ≤ p.2.1`. -/
def obsRel (a b : Set (ℝ × ℝ × ℝ)) : Prop :=
  (a.Nonempty ∧ b.Nonempty ∧ IsPreconnected (a ∪ b)) ∨
  (∃ p ∈ a, ∃ q ∈ b, p.1 ≤ q.1 ∧ q.2.1 ≤ p.2.1 ∧ p.2.2 = q.2.2)

theorem obsRel_iff {a b : Set (ℝ × ℝ × ℝ)} :
    obsRel a b ↔
      (a.Nonempty ∧ b.Nonempty ∧ IsPreconnected (a ∪ b)) ∨
      (∃ p ∈ a, ∃ q ∈ b, p.1 ≤ q.1 ∧ q.2.1 ≤ p.2.1 ∧ p.2.2 = q.2.2) :=
  Iff.rfl

theorem obsRel_mono {a₁ a₂ b₁ b₂ : Set (ℝ × ℝ × ℝ)} (ha : a₁ ⊆ a₂) (hb : b₁ ⊆ b₂)
    (ha₂ : IsPreconnected a₂) (hb₂ : IsPreconnected b₂) (h : obsRel a₁ b₁) :
    obsRel a₂ b₂ := by
  rcases h with ⟨⟨pa, hpa⟩, ⟨pb, hpb⟩, hconn⟩ | ⟨p, hp, q, hq, h1, h2, h3⟩
  · left
    refine ⟨⟨pa, ha hpa⟩, ⟨pb, hb hpb⟩, ?_⟩
    have h1 : IsPreconnected (a₂ ∪ (a₁ ∪ b₁)) :=
      ha₂.union' ⟨pa, ha hpa, Or.inl hpa⟩ hconn
    have h2 : IsPreconnected ((a₂ ∪ (a₁ ∪ b₁)) ∪ b₂) :=
      h1.union' ⟨pb, Or.inr (Or.inr hpb), hb hpb⟩ hb₂
    have heq : (a₂ ∪ (a₁ ∪ b₁)) ∪ b₂ = a₂ ∪ b₂ := by
      ext x; constructor
      · rintro ((hx | hx | hx) | hx)
        · exact Or.inl hx
        · exact Or.inl (ha hx)
        · exact Or.inr (hb hx)
        · exact Or.inr hx
      · rintro (hx | hx)
        · exact Or.inl (Or.inl hx)
        · exact Or.inr hx
    rwa [heq] at h2
  · exact Or.inr ⟨p, ha hp, q, hb hq, h1, h2, h3⟩

theorem obsRel_nonempty {a b : Set (ℝ × ℝ × ℝ)} (h : obsRel a b) : a.Nonempty ∧ b.Nonempty := by
  rcases h with ⟨ha, hb, _⟩ | ⟨p, hp, q, hq, _⟩
  · exact ⟨ha, hb⟩
  · exact ⟨⟨p, hp⟩, ⟨q, hq⟩⟩

theorem not_obsRel_obsD_obsU (P Q : ℕ) : ¬obsRel (obsD P Q) (obsU P Q) := by
  have hP : (0 : ℝ) ≤ P := Nat.cast_nonneg P
  have hQ : (0 : ℝ) ≤ Q := Nat.cast_nonneg Q
  rintro (⟨hd, hu, hconn⟩ | ⟨p, hp, q, hq, hx, hy, _⟩)
  · have h1 : ((obsD P Q ∪ obsU P Q) ∩ obsD P Q).Nonempty :=
      let ⟨p, hp⟩ := hd; ⟨p, Or.inl hp, hp⟩
    have h2 : ((obsD P Q ∪ obsU P Q) ∩ obsU P Q).Nonempty :=
      let ⟨q, hq⟩ := hu; ⟨q, Or.inr hq, hq⟩
    obtain ⟨z, _, hzd, hzu⟩ := hconn (obsD P Q) (obsU P Q) (isOpen_obsD P Q) (isOpen_obsU P Q)
      le_rfl h1 h2
    exact Set.disjoint_left.mp (obsD_disjoint_obsU P Q) hzd hzu
  · rcases hp with ⟨hp1, hp2⟩ | ⟨hp1, hp2⟩ <;> rcases hq with ⟨hq1, hq2⟩ | ⟨hq1, hq2⟩ <;> linarith

/-- Restriction of `obsRel` to a family of obstacles `O`. -/
def obsRelOn (O : Set (Set (ℝ × ℝ × ℝ))) (a b : Set (ℝ × ℝ × ℝ)) : Prop :=
  a ∈ O ∧ b ∈ O ∧ obsRel a b

theorem obsRelOn_iff {O : Set (Set (ℝ × ℝ × ℝ))} {a b : Set (ℝ × ℝ × ℝ)} :
    obsRelOn O a b ↔ a ∈ O ∧ b ∈ O ∧ obsRel a b :=
  Iff.rfl

/-- Transitive closure `R⁺` of `obsRel` restricted to a family of obstacles `O` (`main.tex:429`). -/
def obsRelTrans (O : Set (Set (ℝ × ℝ × ℝ))) : Set (ℝ × ℝ × ℝ) → Set (ℝ × ℝ × ℝ) → Prop :=
  Relation.TransGen (obsRelOn O)

theorem obsRelTrans_iff {O : Set (Set (ℝ × ℝ × ℝ))} {a b : Set (ℝ × ℝ × ℝ)} :
    obsRelTrans O a b ↔ Relation.TransGen (obsRelOn O) a b :=
  Iff.rfl

theorem obsRelTrans_single {O : Set (Set (ℝ × ℝ × ℝ))} {a b : Set (ℝ × ℝ × ℝ)}
    (h : obsRelOn O a b) : obsRelTrans O a b :=
  Relation.TransGen.single h

theorem obsRelTrans_tail {O : Set (Set (ℝ × ℝ × ℝ))} {a b c : Set (ℝ × ℝ × ℝ)}
    (hab : obsRelTrans O a b) (hbc : obsRelOn O b c) : obsRelTrans O a c :=
  Relation.TransGen.tail hab hbc

theorem obsRelTrans_trans {O : Set (Set (ℝ × ℝ × ℝ))} {a b c : Set (ℝ × ℝ × ℝ)}
    (hab : obsRelTrans O a b) (hbc : obsRelTrans O b c) : obsRelTrans O a c :=
  Relation.TransGen.trans hab hbc

theorem obsRelTrans_head_induction_on {O : Set (Set (ℝ × ℝ × ℝ))}
    {P : Set (ℝ × ℝ × ℝ) → Prop} {a b : Set (ℝ × ℝ × ℝ)}
    (h : obsRelTrans O a b)
    (base : ∀ {x}, obsRelOn O x b → P x)
    (step : ∀ {x y}, obsRelOn O x y → obsRelTrans O y b → P y → P x) : P a :=
  Relation.TransGen.head_induction_on h (fun h1 => base h1) (fun h1 h2 ih => step h1 h2 ih)

theorem obsRelTrans_tail_induction_on {O : Set (Set (ℝ × ℝ × ℝ))}
    {P : Set (ℝ × ℝ × ℝ) → Prop} {a b : Set (ℝ × ℝ × ℝ)}
    (h : obsRelTrans O a b)
    (base : ∀ {y}, obsRelOn O a y → P y)
    (step : ∀ {y z}, obsRelTrans O a y → obsRelOn O y z → P y → P z) : P b := by
  induction h with
  | single h1 => exact base h1
  | tail h1 h2 ih => exact step h1 h2 ih

/-- A finite preconnected obstacle cover `O'` of `([0, P] × [0, Q] × [0, T]) \ F_ε`
(`main.tex:415–419, 476`). -/
structure ObstacleCover {P Q T : ℕ} {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (A : QuadMesh P T E) (B : QuadMesh Q T E) (ε : ℝ) where
  /-- The finite family `O'` of interior obstacles covering the complement of `F_ε`. -/
  inner : Set (Set (ℝ × ℝ × ℝ))
  /-- Finiteness of `O'`. -/
  inner_finite : inner.Finite
  /-- Every obstacle in `O'` is preconnected (including empty dummy obstacles). -/
  inner_preconnected : ∀ o ∈ inner, IsPreconnected o
  /-- `⋃ O' = ([0, P] × [0, Q] × [0, T]) \ F_ε`. -/
  sUnion_eq : ⋃₀ inner =
    (Set.Icc (0 : ℝ) P ×ˢ (Set.Icc (0 : ℝ) Q ×ˢ Set.Icc (0 : ℝ) T)) \ freeSpace3D A B ε

/-- The full obstacle set `O = {u, d} ∪ O'` (`main.tex:419`). -/
def ObstacleCover.all {P Q T : ℕ} {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {A : QuadMesh P T E} {B : QuadMesh Q T E} {ε : ℝ}
    (C : ObstacleCover A B ε) : Set (Set (ℝ × ℝ × ℝ)) :=
  insert (obsU P Q) (insert (obsD P Q) C.inner)

theorem ObstacleCover.mem_all_iff {P Q T : ℕ} {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {A : QuadMesh P T E} {B : QuadMesh Q T E} {ε : ℝ}
    (C : ObstacleCover A B ε) {o : Set (ℝ × ℝ × ℝ)} :
    o ∈ C.all ↔ o = obsU P Q ∨ o = obsD P Q ∨ o ∈ C.inner :=
  Iff.rfl

theorem ObstacleCover.all_finite {P Q T : ℕ} {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {A : QuadMesh P T E} {B : QuadMesh Q T E} {ε : ℝ}
    (C : ObstacleCover A B ε) : C.all.Finite :=
  (C.inner_finite.insert _).insert _

theorem ObstacleCover.all_preconnected {P Q T : ℕ} {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {A : QuadMesh P T E} {B : QuadMesh Q T E} {ε : ℝ}
    (C : ObstacleCover A B ε) {o : Set (ℝ × ℝ × ℝ)} (ho : o ∈ C.all) : IsPreconnected o := by
  rcases ho with rfl | rfl | ho
  · exact obsU_preconnected P Q
  · exact obsD_preconnected P Q
  · exact C.inner_preconnected o ho

/-- Continuous `y`-coordinate `y_μ(x, t)` of a synchronous dynamic matching `μ` extended to `ℝ²`
by clamping `(x, t)` into `[0, P] × [0, T]`. -/
def matchingY {P Q T : ℕ} (μ : SyncDynMatching P Q T) (x t : ℝ) : ℝ :=
  (μ.toHomeomorph (clampIcc P x, clampIcc T t)).1.1

theorem continuous_matchingY {P Q T : ℕ} (μ : SyncDynMatching P Q T) :
    Continuous (fun p : ℝ × ℝ × ℝ => matchingY μ p.1 p.2.2) :=
  continuous_subtype_val.comp (continuous_fst.comp (μ.toHomeomorph.continuous.comp
    (((continuous_clampIcc P).comp continuous_fst).prodMk
      ((continuous_clampIcc T).comp (continuous_snd.comp continuous_snd)))))

theorem matchingY_mono_x {P Q T : ℕ} (μ : SyncDynMatching P Q T) {x₁ x₂ : ℝ} (t : ℝ)
    (hx : x₁ ≤ x₂) : matchingY μ x₁ t ≤ matchingY μ x₂ t :=
  (μ.strictMono_fst (clampIcc T t)).monotone (clampIcc_mono P hx)

/-- Predicate `o ∈ D(μ)`: every point of obstacle `o` lies strictly below the surface `μ`
(`main.tex:424–425`). -/
def belowMatching {P Q T : ℕ} (μ : SyncDynMatching P Q T) (o : Set (ℝ × ℝ × ℝ)) : Prop :=
  ∀ p ∈ o, p.2.1 < matchingY μ p.1 p.2.2

theorem belowMatching_obsD {P Q T : ℕ} (μ : SyncDynMatching P Q T) :
    belowMatching μ (obsD P Q) := by
  intro p hp
  rcases hp with ⟨_, hy⟩ | ⟨hx, hy⟩
  · exact lt_of_lt_of_le hy (μ.toHomeomorph (clampIcc P p.1, clampIcc T p.2.2)).1.2.1
  · have hcl : clampIcc P p.1 = paramEnd P := by
      apply Subtype.ext
      rw [paramEnd_val]
      change max 0 (min (P : ℝ) p.1) = (P : ℝ)
      rw [min_eq_left hx.le, max_eq_right (Nat.cast_nonneg P)]
    unfold matchingY; rw [hcl, syncDyn_fst_end, paramEnd_val]; exact hy

theorem aboveMatching_obsU {P Q T : ℕ} (μ : SyncDynMatching P Q T) :
    ∀ p ∈ obsU P Q, matchingY μ p.1 p.2.2 < p.2.1 := by
  intro p hp
  rcases hp with ⟨hx, hy⟩ | ⟨_, hy⟩
  · have hcl : clampIcc P p.1 = paramZero P := by
      apply Subtype.ext
      rw [paramZero_val]
      change max 0 (min (P : ℝ) p.1) = 0
      have hmin : min (P : ℝ) p.1 = p.1 :=
        min_eq_right (by linarith [Nat.cast_nonneg (α := ℝ) P])
      rw [hmin, max_eq_left hx.le]
    unfold matchingY; rw [hcl, syncDyn_fst_zero, paramZero_val]; exact hy
  · exact lt_of_le_of_lt (μ.toHomeomorph (clampIcc P p.1, clampIcc T p.2.2)).1.2.2 hy

theorem not_belowMatching_obsU {P Q T : ℕ} (μ : SyncDynMatching P Q T) :
    ¬belowMatching μ (obsU P Q) := by
  intro h
  obtain ⟨p, hp⟩ := obsU_nonempty P Q
  exact lt_asymm (h p hp) (aboveMatching_obsU μ p hp)

section Lemma4AndThm5

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

private theorem inner_avoids_matching {P Q T : ℕ} {A : QuadMesh P T E} {B : QuadMesh Q T E}
    {ε : ℝ} (C : ObstacleCover A B ε) {μ : SyncDynMatching P Q T}
    (hμ : matchingCost A B μ.toHomeomorph ≤ ε) {o : Set (ℝ × ℝ × ℝ)} (ho : o ∈ C.inner)
    {p : ℝ × ℝ × ℝ} (hp : p ∈ o) : p.2.1 ≠ matchingY μ p.1 p.2.2 := by
  intro heq
  have hp_mem : p ∈ (Set.Icc (0 : ℝ) P ×ˢ (Set.Icc (0 : ℝ) Q ×ˢ Set.Icc (0 : ℝ) T)) \
      freeSpace3D A B ε := by
    rw [← C.sUnion_eq]; exact Set.mem_sUnion_of_mem hp ho
  rcases hp_mem with ⟨⟨hx, hy, ht⟩, hnot⟩
  apply hnot
  rw [show p = (p.1, p.2.1, p.2.2) from rfl, mem_freeSpace3D_iff]
  refine ⟨hx, hy, ht, ?_⟩
  let px : ParamIcc P := ⟨p.1, hx⟩
  let pt : ParamIcc T := ⟨p.2.2, ht⟩
  have hclx : clampIcc P p.1 = px := clampIcc_eq px
  have hclt : clampIcc T p.2.2 = pt := clampIcc_eq pt
  have hy_eq : p.2.1 = (μ.toHomeomorph (px, pt)).1.1 := by
    rw [heq]; unfold matchingY; rw [hclx, hclt]
  have hpt_le := (matchingCost_le_iff A B μ.toHomeomorph.continuous).mp hμ (px, pt)
  rw [μ.snd_eq px pt] at hpt_le
  simpa [px, pt, hy_eq] using hpt_le

private theorem preconnected_below_of_avoids {P Q T : ℕ} (μ : SyncDynMatching P Q T)
    {S : Set (ℝ × ℝ × ℝ)} (hconn : IsPreconnected S)
    (hav : ∀ p ∈ S, p.2.1 ≠ matchingY μ p.1 p.2.2)
    {p₀ : ℝ × ℝ × ℝ} (hp₀ : p₀ ∈ S) (hbelow : p₀.2.1 < matchingY μ p₀.1 p₀.2.2) :
    belowMatching μ S := by
  intro p hp
  by_contra hge; push Not at hge
  have hgt : matchingY μ p.1 p.2.2 < p.2.1 := lt_of_le_of_ne hge (hav p hp).symm
  let U := {q : ℝ × ℝ × ℝ | q.2.1 < matchingY μ q.1 q.2.2}
  let V := {q : ℝ × ℝ × ℝ | matchingY μ q.1 q.2.2 < q.2.1}
  have hU : IsOpen U := isOpen_lt (continuous_fst.comp continuous_snd) (continuous_matchingY μ)
  have hV : IsOpen V := isOpen_lt (continuous_matchingY μ) (continuous_fst.comp continuous_snd)
  have hsub : S ⊆ U ∪ V := fun q hq => lt_or_gt_of_ne (hav q hq)
  obtain ⟨z, _, hzU, hzV⟩ := hconn U V hU hV hsub ⟨p₀, hp₀, hbelow⟩ ⟨p, hp, hgt⟩
  exact lt_asymm (show z.2.1 < matchingY μ z.1 z.2.2 from hzU)
    (show matchingY μ z.1 z.2.2 < z.2.1 from hzV)

/-- **Lemma `lem:witnessIfNoD` (`main.tex:433`)**: If `μ` has cost `≤ ε` and `obsRelTrans C.all a b`
holds, then `a` lying below `μ` implies `b` lies below `μ`. -/
theorem lem_witnessIfNoD {P Q T : ℕ} {A : QuadMesh P T E} {B : QuadMesh Q T E} {ε : ℝ}
    (C : ObstacleCover A B ε) {μ : SyncDynMatching P Q T}
    (hμ : matchingCost A B μ.toHomeomorph ≤ ε) {a b : Set (ℝ × ℝ × ℝ)}
    (hrel : obsRelTrans C.all a b) :
    belowMatching μ a → belowMatching μ b := by
  have hav_all : ∀ o ∈ C.all, ∀ p ∈ o, p.2.1 ≠ matchingY μ p.1 p.2.2 := by
    intro o ho p hp
    rcases ho with rfl | rfl | ho
    · exact (aboveMatching_obsU μ p hp).ne'
    · exact (belowMatching_obsD μ p hp).ne
    · exact inner_avoids_matching C hμ ho hp
  have hstep : ∀ x y, obsRelOn C.all x y → belowMatching μ x → belowMatching μ y := by
    rintro x y ⟨hx, hy, hxy⟩ hbx
    rcases hxy with ⟨hxne, _, hconn⟩ | ⟨p, hp, q, hq, hpx, hpy, hpt⟩
    · obtain ⟨p₀, hp₀⟩ := hxne
      have hav_un : ∀ r ∈ x ∪ y, r.2.1 ≠ matchingY μ r.1 r.2.2 := fun r hr =>
        hr.elim (hav_all x hx r) (hav_all y hy r)
      have hbu := preconnected_below_of_avoids μ hconn hav_un (Or.inl hp₀) (hbx p₀ hp₀)
      exact fun r hr => hbu r (Or.inr hr)
    · have hq_lt : q.2.1 < matchingY μ q.1 q.2.2 := by
        calc q.2.1 ≤ p.2.1 := hpy
          _ < matchingY μ p.1 p.2.2 := hbx p hp
          _ ≤ matchingY μ q.1 p.2.2 := matchingY_mono_x μ p.2.2 hpx
          _ = matchingY μ q.1 q.2.2 := by rw [hpt]
      exact preconnected_below_of_avoids μ (C.all_preconnected hy) (hav_all y hy) hq hq_lt
  exact hrel.head_induction_on (fun h => hstep _ _ h) (fun h _ ih hba => ih (hstep _ _ h hba))

private theorem exists_closure_inter_of_union_preconnected {X : Type*} [TopologicalSpace X]
    {a b : Set X} (ha : a.Nonempty) (hb : b.Nonempty) (hconn : IsPreconnected (a ∪ b)) :
    (a ∩ closure b).Nonempty ∨ (closure a ∩ b).Nonempty := by
  by_contra h
  push Not at h
  have h1 : a ∩ closure b = ∅ := h.1
  have h2 : closure a ∩ b = ∅ := h.2
  have hsub : a ∪ b ⊆ (closure b)ᶜ ∪ (closure a)ᶜ := by
    rintro z (hza | hzb)
    · left; intro hzb'; exact Set.eq_empty_iff_forall_notMem.mp h1 z ⟨hza, hzb'⟩
    · right; intro hza'; exact Set.eq_empty_iff_forall_notMem.mp h2 z ⟨hza', hzb⟩
  obtain ⟨pa, hpa⟩ := ha
  obtain ⟨pb, hpb⟩ := hb
  have hna : ((a ∪ b) ∩ (closure b)ᶜ).Nonempty :=
    ⟨pa, Or.inl hpa, fun hb' => Set.eq_empty_iff_forall_notMem.mp h1 pa ⟨hpa, hb'⟩⟩
  have hnb : ((a ∪ b) ∩ (closure a)ᶜ).Nonempty :=
    ⟨pb, Or.inr hpb, fun ha' => Set.eq_empty_iff_forall_notMem.mp h2 pb ⟨ha', hpb⟩⟩
  obtain ⟨z, hz, hz1, hz2⟩ := hconn _ _ isClosed_closure.isOpen_compl isClosed_closure.isOpen_compl
    hsub hna hnb
  rcases hz with hza | hzb
  · exact hz2 (subset_closure hza)
  · exact hz1 (subset_closure hzb)

private theorem ball_prod3_convex (z : ℝ × ℝ × ℝ) (r : ℝ) : Convex ℝ (Metric.ball z r) := by
  intro u hu v hv a b ha hb hab
  rw [Metric.mem_ball, Prod.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq,
    Real.dist_eq] at hu hv ⊢
  have hu1 : |u.1 - z.1| < r := (max_lt_iff.mp hu).1
  have hu2 : |u.2.1 - z.2.1| < r := (max_lt_iff.mp (max_lt_iff.mp hu).2).1
  have hu3 : |u.2.2 - z.2.2| < r := (max_lt_iff.mp (max_lt_iff.mp hu).2).2
  have hv1 : |v.1 - z.1| < r := (max_lt_iff.mp hv).1
  have hv2 : |v.2.1 - z.2.1| < r := (max_lt_iff.mp (max_lt_iff.mp hv).2).1
  have hv3 : |v.2.2 - z.2.2| < r := (max_lt_iff.mp (max_lt_iff.mp hv).2).2
  have h1D : ∀ x₁ x₂ c : ℝ, |x₁ - c| < r → |x₂ - c| < r → |a * x₁ + b * x₂ - c| < r := by
    intro x₁ x₂ c h1 h2
    have h1' := abs_lt.mp h1; have h2' := abs_lt.mp h2
    have hsplit : a * x₁ + b * x₂ - c = a * (x₁ - c) + b * (x₂ - c) := by
      linear_combination c * hab
    rw [hsplit, abs_lt]
    rcases eq_or_lt_of_le ha with rfl | ha'
    · have hb1 : b = 1 := by linarith
      subst hb1; constructor <;> nlinarith
    · constructor <;> nlinarith
  exact max_lt (h1D u.1 v.1 z.1 hu1 hv1)
    (max_lt (h1D u.2.1 v.2.1 z.2.1 hu2 hv2) (h1D u.2.2 v.2.2 z.2.2 hu3 hv3))

/-- Path-connectedness inside `box \ F_ε` yields a positive margin `δ > 0` preserving
`p.2.1 < matchingY μ p.1 p.2.2`. -/
private theorem same_component_below {P Q T : ℕ} {A : QuadMesh P T E} {B : QuadMesh Q T E}
    {ε : ℝ} {S : Set (ℝ × ℝ × ℝ)}
    (hS_sub : S ⊆ (Set.Icc (0 : ℝ) P ×ˢ (Set.Icc (0 : ℝ) Q ×ˢ Set.Icc (0 : ℝ) T)) \
      freeSpace3D A B ε)
    (hS_conn : IsPreconnected S) {x y : ℝ × ℝ × ℝ} (hx : x ∈ S) (hy : y ∈ S) :
    ∃ δ > 0, ∀ μ : SyncDynMatching P Q T, matchingCost A B μ.toHomeomorph ≤ ε + δ →
      x.2.1 < matchingY μ x.1 x.2.2 → y.2.1 < matchingY μ y.1 y.2.2 := by
  let box : Set (ℝ × ℝ × ℝ) := Set.Icc (0 : ℝ) P ×ˢ (Set.Icc (0 : ℝ) Q ×ˢ Set.Icc (0 : ℝ) T)
  let Uε : Set (ℝ × ℝ × ℝ) := box \ freeSpace3D A B ε
  have hbox_conv : Convex ℝ box :=
    (convex_Icc (0 : ℝ) P).prod ((convex_Icc (0 : ℝ) Q).prod (convex_Icc (0 : ℝ) T))
  let PathIn : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) → Prop := fun a b =>
    ∃ γ : ℝ → ℝ × ℝ × ℝ, Continuous γ ∧ γ 0 = a ∧ γ 1 = b ∧
      ∀ s ∈ Set.Icc (0 : ℝ) 1, γ s ∈ Uε
  have hPath_refl : ∀ a ∈ Uε, PathIn a a := fun a ha =>
    ⟨fun _ => a, continuous_const, rfl, rfl, fun _ _ => ha⟩
  have hPath_symm : ∀ {a b}, PathIn a b → PathIn b a := by
    rintro a b ⟨γ, hc, h0, h1, hmem⟩
    refine ⟨fun s => γ (1 - s), hc.comp (continuous_const.sub continuous_id), ?_, ?_,
      fun s hs => ?_⟩
    · simpa using h1
    · simpa using h0
    · exact hmem (1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hPath_trans : ∀ {a b c}, PathIn a b → PathIn b c → PathIn a c := by
    rintro a b c ⟨γ₁, hc₁, h10, h11, hm₁⟩ ⟨γ₂, hc₂, h20, h21, hm₂⟩
    let γ : ℝ → ℝ × ℝ × ℝ := fun s => if s ≤ 1 / 2 then γ₁ (2 * s) else γ₂ (2 * s - 1)
    have hγ_cont : Continuous γ :=
      Continuous.if_le (hc₁.comp (continuous_const.mul continuous_id))
        (hc₂.comp ((continuous_const.mul continuous_id).sub continuous_const))
        continuous_id continuous_const (fun s hs => by
          have h1 : 2 * s = 1 := by linarith
          rw [h1, sub_self, h11, h20])
    refine ⟨γ, hγ_cont, ?_, ?_, fun s hs => ?_⟩
    · dsimp only [γ]; rw [ite_eq_left (by norm_num)]; simpa using h10
    · dsimp only [γ]; rw [ite_eq_right (by norm_num)]; norm_num; exact h21
    · dsimp only [γ]
      by_cases hle : s ≤ 1 / 2
      · rw [ite_eq_left hle]; exact hm₁ (2 * s) ⟨by linarith [hs.1], by linarith⟩
      · rw [ite_eq_right hle]; exact hm₂ (2 * s - 1) ⟨by linarith, by linarith [hs.2]⟩
  have hlocal_ball : ∀ z ∈ Uε, ∃ r > 0, ∀ w ∈ Metric.ball z r ∩ box, PathIn z w := by
    intro z hz
    have hopen : IsOpen (freeSpace3D A B ε)ᶜ := (isClosed_freeSpace3D A B ε).isOpen_compl
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen z hz.2
    refine ⟨r, hr, fun w hw => ?_⟩
    refine ⟨fun s => (1 - s) • z + s • w,
      ((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const), by simp, by simp, fun s hs => ?_⟩
    have hmem_box : (1 - s) • z + s • w ∈ box :=
      hbox_conv hz.1 hw.2 (by linarith [hs.2]) hs.1 (by ring)
    have hmem_ball : (1 - s) • z + s • w ∈ Metric.ball z r :=
      (ball_prod3_convex z r) (Metric.mem_ball_self hr) hw.1 (by linarith [hs.2]) hs.1 (by ring)
    exact ⟨hmem_box, hball hmem_ball⟩
  have hpath_xy : PathIn x y := by
    by_contra hno
    let O₁ : Set (ℝ × ℝ × ℝ) :=
      ⋃ (z : ℝ × ℝ × ℝ) (hz : z ∈ Uε ∧ PathIn x z),
        Metric.ball z (Classical.choose (hlocal_ball z hz.1))
    let O₂ : Set (ℝ × ℝ × ℝ) :=
      ⋃ (z : ℝ × ℝ × ℝ) (hz : z ∈ Uε ∧ ¬PathIn x z),
        Metric.ball z (Classical.choose (hlocal_ball z hz.1))
    have hO₁ : IsOpen O₁ := isOpen_iUnion fun _ => isOpen_iUnion fun _ => Metric.isOpen_ball
    have hO₂ : IsOpen O₂ := isOpen_iUnion fun _ => isOpen_iUnion fun _ => Metric.isOpen_ball
    have hsub : S ⊆ O₁ ∪ O₂ := fun z hz => by
      have hzU : z ∈ Uε := hS_sub hz
      by_cases hp : PathIn x z
      · left; exact Set.mem_iUnion₂.mpr ⟨z, ⟨hzU, hp⟩,
          Metric.mem_ball_self (Classical.choose_spec (hlocal_ball z hzU)).1⟩
      · right; exact Set.mem_iUnion₂.mpr ⟨z, ⟨hzU, hp⟩,
          Metric.mem_ball_self (Classical.choose_spec (hlocal_ball z hzU)).1⟩
    have hx1 : x ∈ O₁ := Set.mem_iUnion₂.mpr ⟨x, ⟨hS_sub hx, hPath_refl x (hS_sub hx)⟩,
      Metric.mem_ball_self (Classical.choose_spec (hlocal_ball x (hS_sub hx))).1⟩
    have hy2 : y ∈ O₂ := Set.mem_iUnion₂.mpr ⟨y, ⟨hS_sub hy, hno⟩,
      Metric.mem_ball_self (Classical.choose_spec (hlocal_ball y (hS_sub hy))).1⟩
    obtain ⟨w, hwS, hw1, hw2⟩ := hS_conn O₁ O₂ hO₁ hO₂ hsub ⟨x, hx, hx1⟩ ⟨y, hy, hy2⟩
    obtain ⟨z₁, hz₁, hwz₁⟩ := Set.mem_iUnion₂.mp hw1
    obtain ⟨z₂, hz₂, hwz₂⟩ := Set.mem_iUnion₂.mp hw2
    have hpw1 : PathIn z₁ w :=
      (Classical.choose_spec (hlocal_ball z₁ hz₁.1)).2 w ⟨hwz₁, (hS_sub hwS).1⟩
    have hpw2 : PathIn z₂ w :=
      (Classical.choose_spec (hlocal_ball z₂ hz₂.1)).2 w ⟨hwz₂, (hS_sub hwS).1⟩
    exact hz₂.2 (hPath_trans (hPath_trans hz₁.2 hpw1) (hPath_symm hpw2))
  obtain ⟨γ, hγ_cont, hγ0, hγ1, hγ_mem⟩ := hpath_xy
  let dFun : ℝ → ℝ := fun s => ‖A.eval (γ s).1 (γ s).2.2 - B.eval (γ s).2.1 (γ s).2.2‖
  have hd_cont : Continuous dFun :=
    ((A.continuous_eval_comp (continuous_fst.comp hγ_cont)
        (continuous_snd.comp (continuous_snd.comp hγ_cont))).sub
      (B.continuous_eval_comp (continuous_fst.comp (continuous_snd.comp hγ_cont))
        (continuous_snd.comp (continuous_snd.comp hγ_cont)))).norm
  obtain ⟨s₀, hs₀, hmin⟩ := isCompact_Icc.exists_isMinOn
    (Set.nonempty_Icc.mpr (by norm_num : (0 : ℝ) ≤ 1)) hd_cont.continuousOn
  have hgt : ε < dFun s₀ := by
    have hm := hγ_mem s₀ hs₀
    by_contra hle; push Not at hle
    apply hm.2
    rw [show γ s₀ = ((γ s₀).1, (γ s₀).2.1, (γ s₀).2.2) from rfl, mem_freeSpace3D_iff]
    exact ⟨hm.1.1, hm.1.2.1, hm.1.2.2, hle⟩
  refine ⟨(dFun s₀ - ε) / 2, by linarith, fun μ hμ hbx => ?_⟩
  have hconn_im : IsPreconnected (γ '' Set.Icc (0 : ℝ) 1) :=
    isPreconnected_Icc.image γ hγ_cont.continuousOn
  have hav : ∀ p ∈ γ '' Set.Icc (0 : ℝ) 1, p.2.1 ≠ matchingY μ p.1 p.2.2 := by
    rintro _ ⟨s, hs, rfl⟩ heq
    have hm := hγ_mem s hs
    have hd_ge : dFun s₀ ≤ dFun s := hmin hs
    let px : ParamIcc P := ⟨(γ s).1, hm.1.1⟩
    let pt : ParamIcc T := ⟨(γ s).2.2, hm.1.2.2⟩
    have hclx : clampIcc P (γ s).1 = px := clampIcc_eq px
    have hclt : clampIcc T (γ s).2.2 = pt := clampIcc_eq pt
    have hy_eq : (γ s).2.1 = (μ.toHomeomorph (px, pt)).1.1 := by
      rw [heq]; unfold matchingY; rw [hclx, hclt]
    have hpt_le := (matchingCost_le_iff A B μ.toHomeomorph.continuous).mp hμ (px, pt)
    rw [μ.snd_eq px pt] at hpt_le
    have hd_le : dFun s ≤ ε + (dFun s₀ - ε) / 2 := by simpa [dFun, px, pt, hy_eq] using hpt_le
    linarith
  have hbu := preconnected_below_of_avoids μ hconn_im hav ⟨0, ⟨le_rfl, by norm_num⟩, hγ0⟩ hbx
  exact hbu y ⟨1, ⟨by norm_num, le_rfl⟩, hγ1⟩

/-- If `(d, u) ∈ R⁺` for an obstacle cover `C` at threshold `ε`, then
`ε < syncDynFrechetDist A B`. -/
theorem obsRelTrans_imp_lt_syncDynFrechetDist {P Q T : ℕ} (hP : 0 < P) (hQ : 0 < Q)
    {A : QuadMesh P T E} {B : QuadMesh Q T E} {ε : ℝ}
    (C : ObstacleCover A B ε) (hrel : obsRelTrans C.all (obsD P Q) (obsU P Q)) :
    ε < syncDynFrechetDist A B := by
  let box : Set (ℝ × ℝ × ℝ) := Set.Icc (0 : ℝ) P ×ˢ (Set.Icc (0 : ℝ) Q ×ˢ Set.Icc (0 : ℝ) T)
  have hbox_closed : IsClosed box := isClosed_Icc.prod (isClosed_Icc.prod isClosed_Icc)
  have hinner_sub : ∀ o ∈ C.inner, o ⊆ box \ freeSpace3D A B ε := fun o ho p hp => by
    rw [← C.sUnion_eq]; exact Set.mem_sUnion_of_mem hp ho
  have hinner_disj_d : ∀ o ∈ C.inner, obsD P Q ∩ closure o = ∅ := fun o ho => by
    rw [Set.eq_empty_iff_forall_notMem]
    intro p ⟨hpd, hpo⟩
    have hpbox : p ∈ box :=
      closure_minimal ((hinner_sub o ho).trans Set.sdiff_subset) hbox_closed hpo
    rcases hpd with ⟨_, hy⟩ | ⟨hx, _⟩
    · linarith [hpbox.2.1.1]
    · linarith [hpbox.1.2]
  have hinner_disj_u : ∀ o ∈ C.inner, obsU P Q ∩ closure o = ∅ := fun o ho => by
    rw [Set.eq_empty_iff_forall_notMem]
    intro p ⟨hpu, hpo⟩
    have hpbox : p ∈ box :=
      closure_minimal ((hinner_sub o ho).trans Set.sdiff_subset) hbox_closed hpo
    rcases hpu with ⟨hx, _⟩ | ⟨_, hy⟩
    · linarith [hpbox.1.1]
    · linarith [hpbox.2.1.2]
  have hcl_d_le : ∀ (μ : SyncDynMatching P Q T) (p : ℝ × ℝ × ℝ),
      p ∈ closure (obsD P Q) → p.2.1 ≤ matchingY μ p.1 p.2.2 := fun μ p hp =>
    closure_minimal (fun q hq => (belowMatching_obsD μ q hq).le)
      (isClosed_le (continuous_fst.comp continuous_snd) (continuous_matchingY μ)) hp
  have hcl_u_ge : ∀ (μ : SyncDynMatching P Q T) (p : ℝ × ℝ × ℝ),
      p ∈ closure (obsU P Q) → matchingY μ p.1 p.2.2 ≤ p.2.1 := fun μ p hp =>
    closure_minimal (fun q hq => (aboveMatching_obsU μ q hq).le)
      (isClosed_le (continuous_matchingY μ) (continuous_fst.comp continuous_snd)) hp
  have hpt_strict_margin : ∀ p ∈ box \ freeSpace3D A B ε,
      ∃ δ > 0, ∀ μ : SyncDynMatching P Q T, matchingCost A B μ.toHomeomorph ≤ ε + δ →
        p.2.1 ≠ matchingY μ p.1 p.2.2 := by
    intro p hp
    have hgt : ε < ‖A.eval p.1 p.2.2 - B.eval p.2.1 p.2.2‖ := by
      by_contra hle; push Not at hle
      apply hp.2
      rw [show p = (p.1, p.2.1, p.2.2) from rfl, mem_freeSpace3D_iff]
      exact ⟨hp.1.1, hp.1.2.1, hp.1.2.2, hle⟩
    refine ⟨(‖A.eval p.1 p.2.2 - B.eval p.2.1 p.2.2‖ - ε) / 2, by linarith, fun μ hμ heq => ?_⟩
    let px : ParamIcc P := ⟨p.1, hp.1.1⟩
    let pt : ParamIcc T := ⟨p.2.2, hp.1.2.2⟩
    have hy_eq : p.2.1 = (μ.toHomeomorph (px, pt)).1.1 := by
      rw [heq]; unfold matchingY; rw [clampIcc_eq px, clampIcc_eq pt]
    have hpt_le := (matchingCost_le_iff A B μ.toHomeomorph.continuous).mp hμ (px, pt)
    rw [μ.snd_eq px pt] at hpt_le
    have hle : ‖A.eval p.1 p.2.2 - B.eval p.2.1 p.2.2‖ ≤
        ε + (‖A.eval p.1 p.2.2 - B.eval p.2.1 p.2.2‖ - ε) / 2 := by
      simpa [px, pt, hy_eq] using hpt_le
    linarith
  have hstep : ∀ a b, obsRelOn C.all a b →
      ∀ p ∈ a, ∀ q ∈ b, ∃ δ > 0, ∀ μ : SyncDynMatching P Q T,
        matchingCost A B μ.toHomeomorph ≤ ε + δ →
        p.2.1 < matchingY μ p.1 p.2.2 → q.2.1 < matchingY μ q.1 q.2.2 := by
    rintro a b ⟨ha, hb, hab⟩ p hp q hq
    rcases ha with rfl | rfl | ha_in
    · exact ⟨1, by norm_num, fun μ _ hbx => absurd hbx (not_lt.mpr (aboveMatching_obsU μ p hp).le)⟩
    · rcases hb with rfl | rfl | hb_in
      · exact absurd hab (not_obsRel_obsD_obsU P Q)
      · exact ⟨1, by norm_num, fun μ _ _ => belowMatching_obsD μ q hq⟩
      · rcases hab with ⟨hdne, hbne, hconn⟩ | ⟨p', hp', q', hq', hpx, hpy, hpt⟩
        · have hne := exists_closure_inter_of_union_preconnected hdne hbne hconn
          have hcl : (closure (obsD P Q) ∩ b).Nonempty := by
            rcases hne with h1 | h2
            · exfalso; rw [hinner_disj_d b hb_in] at h1; exact Set.not_nonempty_empty h1
            · exact h2
          obtain ⟨q', hq'cl, hq'b⟩ := hcl
          obtain ⟨δ₁, hδ₁, hne1⟩ := hpt_strict_margin q' (hinner_sub b hb_in hq'b)
          obtain ⟨δ₂, hδ₂, hcomp⟩ := same_component_below (hinner_sub b hb_in)
            (C.inner_preconnected b hb_in) hq'b hq
          refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun μ hμ _ => ?_⟩
          have hq'lt : q'.2.1 < matchingY μ q'.1 q'.2.2 :=
            lt_of_le_of_ne (hcl_d_le μ q' hq'cl)
              (hne1 μ (hμ.trans (by linarith [min_le_left δ₁ δ₂])))
          exact hcomp μ (hμ.trans (by linarith [min_le_right δ₁ δ₂])) hq'lt
        · obtain ⟨δ, hδ, hcomp⟩ := same_component_below (hinner_sub b hb_in)
            (C.inner_preconnected b hb_in) hq' hq
          refine ⟨δ, hδ, fun μ hμ _ => hcomp μ hμ ?_⟩
          calc q'.2.1 ≤ p'.2.1 := hpy
            _ < matchingY μ p'.1 p'.2.2 := belowMatching_obsD μ p' hp'
            _ ≤ matchingY μ q'.1 p'.2.2 := matchingY_mono_x μ p'.2.2 hpx
            _ = matchingY μ q'.1 q'.2.2 := by rw [hpt]
    · rcases hb with rfl | rfl | hb_in
      · rcases hab with ⟨hane, hune, hconn⟩ | ⟨p', hp', q', hq', hpx, hpy, hpt⟩
        · have hne := exists_closure_inter_of_union_preconnected hane hune hconn
          have hcl : (a ∩ closure (obsU P Q)).Nonempty := by
            rcases hne with h1 | h2
            · exact h1
            · exfalso
              have hdisj := hinner_disj_u a ha_in
              rw [Set.inter_comm] at hdisj; rw [hdisj] at h2; exact Set.not_nonempty_empty h2
          obtain ⟨p', hp'a, hp'cl⟩ := hcl
          obtain ⟨δ₁, hδ₁, hne1⟩ := hpt_strict_margin p' (hinner_sub a ha_in hp'a)
          obtain ⟨δ₂, hδ₂, hcomp⟩ := same_component_below (hinner_sub a ha_in)
            (C.inner_preconnected a ha_in) hp hp'a
          refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun μ hμ hbx => ?_⟩
          have hp'lt := hcomp μ (hμ.trans (by linarith [min_le_right δ₁ δ₂])) hbx
          have hp'ge := hcl_u_ge μ p' hp'cl
          exact absurd hp'lt (not_lt.mpr hp'ge)
        · obtain ⟨δ, hδ, hcomp⟩ := same_component_below (hinner_sub a ha_in)
            (C.inner_preconnected a ha_in) hp hp'
          refine ⟨δ, hδ, fun μ hμ hbx => ?_⟩
          have hp'lt := hcomp μ hμ hbx
          have hq'lt : q'.2.1 < matchingY μ q'.1 q'.2.2 := by
            calc q'.2.1 ≤ p'.2.1 := hpy
              _ < matchingY μ p'.1 p'.2.2 := hp'lt
              _ ≤ matchingY μ q'.1 p'.2.2 := matchingY_mono_x μ p'.2.2 hpx
              _ = matchingY μ q'.1 q'.2.2 := by rw [hpt]
          exact absurd hq'lt (not_lt.mpr (aboveMatching_obsU μ q' hq').le)
      · exact ⟨1, by norm_num, fun μ _ _ => belowMatching_obsD μ q hq⟩
      · rcases hab with ⟨_, _, hconn⟩ | ⟨p', hp', q', hq', hpx, hpy, hpt⟩
        · exact same_component_below
            (Set.union_subset (hinner_sub a ha_in) (hinner_sub b hb_in))
            hconn (Or.inl hp) (Or.inr hq)
        · obtain ⟨δ₁, hδ₁, hc1⟩ := same_component_below (hinner_sub a ha_in)
            (C.inner_preconnected a ha_in) hp hp'
          obtain ⟨δ₂, hδ₂, hc2⟩ := same_component_below (hinner_sub b hb_in)
            (C.inner_preconnected b hb_in) hq' hq
          refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun μ hμ hbx => ?_⟩
          have hp'lt := hc1 μ (hμ.trans (by linarith [min_le_left δ₁ δ₂])) hbx
          have hq'lt : q'.2.1 < matchingY μ q'.1 q'.2.2 := by
            calc q'.2.1 ≤ p'.2.1 := hpy
              _ < matchingY μ p'.1 p'.2.2 := hp'lt
              _ ≤ matchingY μ q'.1 p'.2.2 := matchingY_mono_x μ p'.2.2 hpx
              _ = matchingY μ q'.1 q'.2.2 := by rw [hpt]
          exact hc2 μ (hμ.trans (by linarith [min_le_right δ₁ δ₂])) hq'lt
  have htrans : ∀ a b, obsRelTrans C.all a b →
      ∀ p ∈ a, ∀ q ∈ b, ∃ δ > 0, ∀ μ : SyncDynMatching P Q T,
        matchingCost A B μ.toHomeomorph ≤ ε + δ →
        p.2.1 < matchingY μ p.1 p.2.2 → q.2.1 < matchingY μ q.1 q.2.2 := by
    intro a b htr
    refine htr.head_induction_on (fun h => hstep _ _ h) ?_
    intro x y hxy _ ih p hp q hq
    obtain ⟨r, hr⟩ := (obsRel_nonempty hxy.2.2).2
    obtain ⟨δ₁, hδ₁, h1⟩ := hstep x y hxy p hp r hr
    obtain ⟨δ₂, hδ₂, h2⟩ := ih r hr q hq
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun μ hμ hbp => ?_⟩
    exact h2 μ (hμ.trans (by linarith [min_le_right δ₁ δ₂]))
      (h1 μ (hμ.trans (by linarith [min_le_left δ₁ δ₂])) hbp)
  obtain ⟨pd, hpd⟩ := obsD_nonempty P Q
  obtain ⟨pu, hpu⟩ := obsU_nonempty P Q
  obtain ⟨δ, hδ, hno⟩ := htrans (obsD P Q) (obsU P Q) hrel pd hpd pu hpu
  have hle : ε + δ ≤ syncDynFrechetDist A B := by
    refine le_syncDynFrechetDist
      ⟨SyncDynMatching.ofMonoHomeomorph T (MonoHomeomorph.linear hP hQ)⟩ A B fun μ => ?_
    by_contra hlt; push Not at hlt
    have hbu := hno μ hlt.le (belowMatching_obsD μ pd hpd)
    exact lt_asymm hbu (aboveMatching_obsU μ pu hpu)
  linarith

/-! ## Sharp Repair of Lemma `lem:matchIfD` & Proof of Theorem `thm:fdrel` -/

private def lowerCone (p : ℝ × ℝ × ℝ) (s : ℝ) : ℝ :=
  min (s - 2 * p.1) (2 * p.2.1 - s)

private def upperCone (q : ℝ × ℝ × ℝ) (s : ℝ) : ℝ :=
  max (s - 2 * q.1) (2 * q.2.1 - s)

private theorem lowerCone_lipschitz (p : ℝ × ℝ × ℝ) (s₁ s₂ : ℝ) :
    |lowerCone p s₁ - lowerCone p s₂| ≤ |s₁ - s₂| := by
  have hdir : ∀ a b : ℝ, lowerCone p a - lowerCone p b ≤ |a - b| := fun a b => by
    unfold lowerCone
    have hab := abs_le.mp (le_refl |a - b|)
    have hle : min (a - 2 * p.1) (2 * p.2.1 - a) - |a - b| ≤
        min (b - 2 * p.1) (2 * p.2.1 - b) :=
      le_min (by linarith [min_le_left (a - 2 * p.1) (2 * p.2.1 - a)])
        (by linarith [min_le_right (a - 2 * p.1) (2 * p.2.1 - a)])
    linarith
  exact abs_le.mpr ⟨by have := hdir s₂ s₁; rw [abs_sub_comm] at this; linarith, hdir s₁ s₂⟩

private theorem isPreconnected_union_of_mem_closure {X : Type*} [TopologicalSpace X]
    {a b : Set X} (ha : IsPreconnected a) (hb : IsPreconnected b)
    {z : X} (hz1 : z ∈ closure a) (hz2 : z ∈ b) : IsPreconnected (a ∪ b) := by
  have haz : IsPreconnected (insert z a) :=
    ha.subset_closure (Set.subset_insert z a) (Set.insert_subset hz1 subset_closure)
  have hun : insert z a ∪ b = a ∪ b := by
    ext w; simp only [Set.mem_union, Set.mem_insert_iff]
    constructor
    · rintro ((rfl | h1) | h2)
      · exact Or.inr hz2
      · exact Or.inl h1
      · exact Or.inr h2
    · rintro (h1 | h2)
      · exact Or.inl (Or.inr h1)
      · exact Or.inr h2
  rw [← hun]
  exact haz.union' ⟨z, Set.mem_insert z a, hz2⟩ hb

/-- **Sharp repair of Lemma `lem:matchIfD` (`main.tex:445–463`)**: If `¬obsRelTrans C.all d u` at
threshold `ε`, then for every `η > 0` there exists `μ : SyncDynMatching P Q T` with
`matchingCost A B μ.toHomeomorph ≤ ε + η` (hence `syncDynFrechetDist A B ≤ ε`). -/
theorem lem_matchIfD_repaired {P Q T : ℕ} (hP : 0 < P) (hQ : 0 < Q)
    {A : QuadMesh P T E} {B : QuadMesh Q T E} {ε : ℝ}
    (C : ObstacleCover A B ε) (hno : ¬obsRelTrans C.all (obsD P Q) (obsU P Q))
    {η : ℝ} (hη : 0 < η) :
    ∃ μ : SyncDynMatching P Q T, matchingCost A B μ.toHomeomorph ≤ ε + η := by
  let D : Set (Set (ℝ × ℝ × ℝ)) := {o ∈ C.all | o = obsD P Q ∨ obsRelTrans C.all (obsD P Q) o}
  let U : Set (Set (ℝ × ℝ × ℝ)) := C.all \ D
  have hd_in_all : obsD P Q ∈ C.all := Or.inr (Or.inl rfl)
  have hu_in_all : obsU P Q ∈ C.all := Or.inl rfl
  have hd_in_D : obsD P Q ∈ D := ⟨hd_in_all, Or.inl rfl⟩
  have hu_in_U : obsU P Q ∈ U := ⟨hu_in_all, fun ⟨_, h⟩ =>
    h.elim (obsD_ne_obsU P Q).symm hno⟩
  have hD_fin : D.Finite := C.all_finite.subset fun _ h => h.1
  have hU_fin : U.Finite := C.all_finite.subset Set.sdiff_subset
  have hno_rel : ∀ a ∈ D, ∀ b ∈ U, ¬obsRel a b := by
    intro a ha b hb hrel
    apply hb.2
    refine ⟨hb.1, Or.inr ?_⟩
    rcases ha.2 with rfl | htr
    · exact Relation.TransGen.single ⟨hd_in_all, hb.1, hrel⟩
    · exact htr.tail ⟨ha.1, hb.1, hrel⟩
  have hcl_D_eq : closure (⋃₀ D) = ⋃ o ∈ D, closure o := by
    rw [Set.sUnion_eq_biUnion, hD_fin.closure_biUnion]
  have hcl_U_eq : closure (⋃₀ U) = ⋃ o ∈ U, closure o := by
    rw [Set.sUnion_eq_biUnion, hU_fin.closure_biUnion]
  have hsep_DU : closure (⋃₀ D) ∩ ⋃₀ U = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro z ⟨hzD, b, hbU, hzb⟩
    rw [hcl_D_eq, Set.mem_iUnion₂] at hzD
    obtain ⟨a, haD, hza⟩ := hzD
    have hane : a.Nonempty := by
      by_contra hempty; rw [Set.not_nonempty_iff_eq_empty] at hempty
      rw [hempty, closure_empty] at hza; exact hza
    exact hno_rel a haD b hbU (Or.inl ⟨hane, ⟨z, hzb⟩,
      isPreconnected_union_of_mem_closure (C.all_preconnected haD.1) (C.all_preconnected hbU.1)
        hza hzb⟩)
  have hsep_UD : ⋃₀ D ∩ closure (⋃₀ U) = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro z ⟨⟨a, haD, hza⟩, hzU⟩
    rw [hcl_U_eq, Set.mem_iUnion₂] at hzU
    obtain ⟨b, hbU, hzb⟩ := hzU
    have hbne : b.Nonempty := by
      by_contra hempty; rw [Set.not_nonempty_iff_eq_empty] at hempty
      rw [hempty, closure_empty] at hzb; exact hzb
    have hconn := isPreconnected_union_of_mem_closure (C.all_preconnected hbU.1)
      (C.all_preconnected haD.1) hzb hza
    rw [Set.union_comm] at hconn
    exact hno_rel a haD b hbU (Or.inl ⟨⟨z, hza⟩, hbne, hconn⟩)
  let box : Set (ℝ × ℝ × ℝ) := Set.Icc (0 : ℝ) P ×ˢ (Set.Icc (0 : ℝ) Q ×ˢ Set.Icc (0 : ℝ) T)
  have hcone_le : ∀ (s t : ℝ), ∀ p ∈ ⋃₀ D, p.2.2 = t → ∀ q ∈ ⋃₀ U, q.2.2 = t →
      lowerCone p s ≤ upperCone q s := by
    intro s t p ⟨a, haD, hpa⟩ hpt q ⟨b, hbU, hqb⟩ hqt
    by_contra hlt; push Not at hlt
    have h1 : s - 2 * q.1 < s - 2 * p.1 :=
      lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hlt (min_le_left _ _))
    have h2 : 2 * q.2.1 - s < 2 * p.2.1 - s :=
      lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hlt (min_le_right _ _))
    exact hno_rel a haD b hbU
      (Or.inr ⟨p, hpa, q, hqb, by linarith, by linarith, hpt.trans hqt.symm⟩)
  let S_D (s t : ℝ) : Set ℝ := {r | ∃ p ∈ ⋃₀ D, p.2.2 = t ∧ r = lowerCone p s}
  let S_U (s t : ℝ) : Set ℝ := {r | ∃ q ∈ ⋃₀ U, q.2.2 = t ∧ r = upperCone q s}
  let L (s t : ℝ) : ℝ := sSup (S_D s t)
  let Uenv (s t : ℝ) : ℝ := sInf (S_U s t)
  have hSD_ne : ∀ s t, (S_D s t).Nonempty := fun s t =>
    ⟨lowerCone (1, -1, t) s, (1, -1, t),
      Set.mem_sUnion_of_mem (Or.inl ⟨by norm_num, by norm_num⟩) hd_in_D, rfl, rfl⟩
  have hSU_ne : ∀ s t, (S_U s t).Nonempty := fun s t =>
    ⟨upperCone (-1, 1, t) s, (-1, 1, t),
      Set.mem_sUnion_of_mem (Or.inl ⟨by norm_num, by norm_num⟩) hu_in_U, rfl, rfl⟩
  have hSD_bdd : ∀ s t, BddAbove (S_D s t) := fun s t => by
    refine ⟨upperCone (-1, 1, t) s, ?_⟩
    rintro _ ⟨p, hp, hpt, rfl⟩
    exact hcone_le s t p hp hpt (-1, 1, t)
      (Set.mem_sUnion_of_mem (Or.inl ⟨by norm_num, by norm_num⟩) hu_in_U) rfl
  have hSU_bdd : ∀ s t, BddBelow (S_U s t) := fun s t => by
    refine ⟨lowerCone (1, -1, t) s, ?_⟩
    rintro _ ⟨q, hq, hqt, rfl⟩
    exact hcone_le s t (1, -1, t)
      (Set.mem_sUnion_of_mem (Or.inl ⟨by norm_num, by norm_num⟩) hd_in_D) rfl q hq hqt
  have hL_le_U : ∀ s t, L s t ≤ Uenv s t := fun s t =>
    le_csInf (hSU_ne s t) fun _ ⟨q, hq, hqt, hrq⟩ => hrq ▸
      csSup_le (hSD_ne s t) fun _ ⟨p, hp, hpt, hrp⟩ => hrp ▸ hcone_le s t p hp hpt q hq hqt
  have hL_bounds : ∀ s t, 0 ≤ s → s ≤ (P : ℝ) + (Q : ℝ) →
      max (-s) (s - 2 * (P : ℝ)) ≤ L s t ∧ Uenv s t ≤ min s (2 * (Q : ℝ) - s) := by
    intro s t hs0 hsPQ
    constructor
    · refine max_le ?_ ?_
      · refine le_of_forall_pos_le_add fun r hr => ?_
        have hmem : lowerCone (r / 2, -(r / 2), t) s ∈ S_D s t :=
          ⟨(r / 2, -(r / 2), t),
            Set.mem_sUnion_of_mem (Or.inl ⟨by linarith, by linarith⟩) hd_in_D, rfl, rfl⟩
        have hle := le_csSup (hSD_bdd s t) hmem
        have hval : lowerCone (r / 2, -(r / 2), t) s = -s - r := by
          unfold lowerCone
          rw [min_eq_right (by linarith : 2 * -(r / 2) - s ≤ s - 2 * (r / 2))]
          ring
        change -s ≤ sSup (S_D s t) + r; linarith
      · refine le_of_forall_pos_le_add fun r hr => ?_
        have hmem : lowerCone ((P : ℝ) + r / 2, (Q : ℝ) - r / 2, t) s ∈ S_D s t :=
          ⟨((P : ℝ) + r / 2, (Q : ℝ) - r / 2, t),
            Set.mem_sUnion_of_mem (Or.inr ⟨by linarith, by linarith⟩) hd_in_D, rfl, rfl⟩
        have hle := le_csSup (hSD_bdd s t) hmem
        have hval : lowerCone ((P : ℝ) + r / 2, (Q : ℝ) - r / 2, t) s = s - 2 * (P : ℝ) - r := by
          unfold lowerCone
          rw [min_eq_left (by linarith : s - 2 * ((P : ℝ) + r / 2) ≤ 2 * ((Q : ℝ) - r / 2) - s)]
          ring
        change s - 2 * (P : ℝ) ≤ sSup (S_D s t) + r; linarith
    · refine le_min ?_ ?_
      · refine le_of_forall_pos_le_add fun r hr => ?_
        have hmem : upperCone (-(r / 2), r / 2, t) s ∈ S_U s t :=
          ⟨(-(r / 2), r / 2, t),
            Set.mem_sUnion_of_mem (Or.inl ⟨by linarith, by linarith⟩) hu_in_U, rfl, rfl⟩
        have hle := csInf_le (hSU_bdd s t) hmem
        have hval : upperCone (-(r / 2), r / 2, t) s = s + r := by
          unfold upperCone
          rw [max_eq_left (by linarith : 2 * (r / 2) - s ≤ s - 2 * -(r / 2))]
          ring
        change sInf (S_U s t) ≤ s + r; linarith
      · refine le_of_forall_pos_le_add fun r hr => ?_
        have hmem : upperCone ((P : ℝ) - r / 2, (Q : ℝ) + r / 2, t) s ∈ S_U s t :=
          ⟨((P : ℝ) - r / 2, (Q : ℝ) + r / 2, t),
            Set.mem_sUnion_of_mem (Or.inr ⟨by linarith, by linarith⟩) hu_in_U, rfl, rfl⟩
        have hle := csInf_le (hSU_bdd s t) hmem
        have hval : upperCone ((P : ℝ) - r / 2, (Q : ℝ) + r / 2, t) s = 2 * (Q : ℝ) - s + r := by
          unfold upperCone
          rw [max_eq_right (by linarith : s - 2 * ((P : ℝ) - r / 2) ≤ 2 * ((Q : ℝ) + r / 2) - s)]
          ring
        change sInf (S_U s t) ≤ 2 * (Q : ℝ) - s + r; linarith
  have hL_lip : ∀ t s₁ s₂, |L s₁ t - L s₂ t| ≤ |s₁ - s₂| := by
    intro t s₁ s₂
    have hdir : ∀ a b, L a t - L b t ≤ |a - b| := fun a b => by
      have hle : L a t ≤ L b t + |a - b| := by
        refine csSup_le (hSD_ne a t) ?_
        rintro _ ⟨p, hp, hpt, rfl⟩
        have hpb : lowerCone p b ≤ L b t := le_csSup (hSD_bdd b t) ⟨p, hp, hpt, rfl⟩
        have hlp := (abs_le.mp (lowerCone_lipschitz p a b)).2
        linarith
      linarith
    exact abs_le.mpr ⟨by have := hdir s₂ s₁; rw [abs_sub_comm] at this; linarith, hdir s₁ s₂⟩
  have hL_cont : ∀ t, Continuous (fun s => L s t) := fun t =>
    Metric.continuous_iff.mpr fun s ε₀ hε₀ => ⟨ε₀, hε₀, fun s' hs' => by
      rw [Real.dist_eq] at hs' ⊢; exact lt_of_le_of_lt (hL_lip t s' s) hs'⟩
  have hD_strict_L : ∀ x y t, (x, y, t) ∈ box \ freeSpace3D A B ε →
      (x, y, t) ∈ ⋃₀ D → y - x < L (x + y) t := by
    intro x y t hbox hD
    have hnot_clU : (x, y, t) ∉ closure (⋃₀ U) := fun h =>
      Set.eq_empty_iff_forall_notMem.mp hsep_UD (x, y, t) ⟨hD, h⟩
    have hx_pos : 0 < x := by
      by_contra hle; push Not at hle
      have hx0 : x = 0 := le_antisymm hle hbox.1.1.1
      apply hnot_clU
      rw [Metric.mem_closure_iff]
      intro r hr
      refine ⟨(-(r / 2), y + r / 2, t),
        Set.mem_sUnion_of_mem (Or.inl ⟨by linarith, by linarith [hbox.1.2.1.1]⟩) hu_in_U, ?_⟩
      rw [Prod.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq, Real.dist_eq]
      simp only [hx0, sub_self, abs_zero]
      have h1 : |0 - -(r / 2)| = r / 2 := by rw [sub_neg_eq_add, zero_add, abs_of_pos (by linarith)]
      have h2 : |y - (y + r / 2)| = r / 2 := by
        have : y - (y + r / 2) = -(r / 2) := by ring
        rw [this, abs_neg, abs_of_pos (by linarith)]
      rw [h1, h2]; exact max_lt (by linarith) (max_lt (by linarith) hr)
    have hy_ltQ : y < (Q : ℝ) := by
      by_contra hge; push Not at hge
      have hyQ : y = (Q : ℝ) := le_antisymm hbox.1.2.1.2 hge
      apply hnot_clU
      rw [Metric.mem_closure_iff]
      intro r hr
      refine ⟨(x - r / 2, (Q : ℝ) + r / 2, t),
        Set.mem_sUnion_of_mem (Or.inr ⟨by linarith [hbox.1.1.2], by linarith⟩) hu_in_U, ?_⟩
      rw [Prod.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq, Real.dist_eq]
      simp only [hyQ, sub_self, abs_zero]
      have h1 : |x - (x - r / 2)| = r / 2 := by
        have : x - (x - r / 2) = r / 2 := by ring
        rw [this, abs_of_pos (by linarith)]
      have h2 : |(Q : ℝ) - ((Q : ℝ) + r / 2)| = r / 2 := by
        have : (Q : ℝ) - ((Q : ℝ) + r / 2) = -(r / 2) := by ring
        rw [this, abs_neg, abs_of_pos (by linarith)]
      rw [h1, h2]; exact max_lt (by linarith) (max_lt (by linarith) hr)
    have hopen : IsOpen ((freeSpace3D A B ε)ᶜ ∩ (closure (⋃₀ U))ᶜ) :=
      (isClosed_freeSpace3D A B ε).isOpen_compl.inter isClosed_closure.isOpen_compl
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen (x, y, t) ⟨hbox.2, hnot_clU⟩
    let d := min (r / 2) (min x ((Q : ℝ) - y))
    have hd_pos : 0 < d := lt_min (by linarith) (lt_min hx_pos (by linarith))
    let p' : ℝ × ℝ × ℝ := (x - d, y + d, t)
    have hp'_box : p' ∈ box :=
      ⟨⟨by linarith [min_le_right (r / 2) (min x ((Q : ℝ) - y)), min_le_left x ((Q : ℝ) - y)],
        by linarith [hbox.1.1.2]⟩,
       ⟨by linarith [hbox.1.2.1.1],
        by linarith [min_le_right (r / 2) (min x ((Q : ℝ) - y)), min_le_right x ((Q : ℝ) - y)]⟩,
       hbox.1.2.2⟩
    have hp'_ball : p' ∈ Metric.ball (x, y, t) r := by
      rw [Metric.mem_ball, Prod.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq, Real.dist_eq]
      dsimp only [p']
      have h1 : |x - d - x| = d := by
        have : x - d - x = -d := by ring
        rw [this, abs_neg, abs_of_pos hd_pos]
      have h2 : |y + d - y| = d := by
        have : y + d - y = d := by ring
        rw [this, abs_of_pos hd_pos]
      have hd_lt : d < r := lt_of_le_of_lt (min_le_left _ _) (by linarith)
      rw [h1, h2, sub_self, abs_zero]
      exact max_lt hd_lt (max_lt hd_lt hr)
    have hp'_spec := hball hp'_ball
    have hp'_sUnion : p' ∈ ⋃₀ C.inner := by rw [C.sUnion_eq]; exact ⟨hp'_box, hp'_spec.1⟩
    obtain ⟨o, ho, hp'o⟩ := hp'_sUnion
    have hp'_in_D : p' ∈ ⋃₀ D := by
      by_cases hoD : o ∈ D
      · exact Set.mem_sUnion_of_mem hp'o hoD
      · exfalso
        have hoU : o ∈ U := ⟨Or.inr (Or.inr ho), hoD⟩
        exact hp'_spec.2 (subset_closure (Set.mem_sUnion_of_mem hp'o hoU))
    have hle := le_csSup (hSD_bdd (x + y) t) ⟨p', hp'_in_D, rfl, rfl⟩
    have hval : lowerCone p' (x + y) = y - x + 2 * d := by
      unfold lowerCone; dsimp only [p']; rw [show x + y - 2 * (x - d) = y - x + 2 * d by ring,
        show 2 * (y + d) - (x + y) = y - x + 2 * d by ring, min_self]
    change y - x < sSup (S_D (x + y) t); linarith
  have hU_strict_Uenv : ∀ x y t, (x, y, t) ∈ box \ freeSpace3D A B ε →
      (x, y, t) ∈ ⋃₀ U → Uenv (x + y) t < y - x := by
    intro x y t hbox hU
    have hnot_clD : (x, y, t) ∉ closure (⋃₀ D) := fun h =>
      Set.eq_empty_iff_forall_notMem.mp hsep_DU (x, y, t) ⟨h, hU⟩
    have hy_pos : 0 < y := by
      by_contra hle; push Not at hle
      have hy0 : y = 0 := le_antisymm hle hbox.1.2.1.1
      apply hnot_clD
      rw [Metric.mem_closure_iff]
      intro r hr
      refine ⟨(x + r / 2, -(r / 2), t),
        Set.mem_sUnion_of_mem (Or.inl ⟨by linarith [hbox.1.1.1], by linarith⟩) hd_in_D, ?_⟩
      rw [Prod.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq, Real.dist_eq]
      simp only [hy0, sub_self, abs_zero]
      have h1 : |x - (x + r / 2)| = r / 2 := by
        have : x - (x + r / 2) = -(r / 2) := by ring
        rw [this, abs_neg, abs_of_pos (by linarith)]
      have h2 : |0 - -(r / 2)| = r / 2 := by rw [sub_neg_eq_add, zero_add, abs_of_pos (by linarith)]
      rw [h1, h2]; exact max_lt (by linarith) (max_lt (by linarith) hr)
    have hx_ltP : x < (P : ℝ) := by
      by_contra hge; push Not at hge
      have hxP : x = (P : ℝ) := le_antisymm hbox.1.1.2 hge
      apply hnot_clD
      rw [Metric.mem_closure_iff]
      intro r hr
      refine ⟨((P : ℝ) + r / 2, y - r / 2, t),
        Set.mem_sUnion_of_mem (Or.inr ⟨by linarith, by linarith [hbox.1.2.1.2]⟩) hd_in_D, ?_⟩
      rw [Prod.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq, Real.dist_eq]
      simp only [hxP, sub_self, abs_zero]
      have h1 : |(P : ℝ) - ((P : ℝ) + r / 2)| = r / 2 := by
        have : (P : ℝ) - ((P : ℝ) + r / 2) = -(r / 2) := by ring
        rw [this, abs_neg, abs_of_pos (by linarith)]
      have h2 : |y - (y - r / 2)| = r / 2 := by
        have : y - (y - r / 2) = r / 2 := by ring
        rw [this, abs_of_pos (by linarith)]
      rw [h1, h2]; exact max_lt (by linarith) (max_lt (by linarith) hr)
    have hopen : IsOpen ((freeSpace3D A B ε)ᶜ ∩ (closure (⋃₀ D))ᶜ) :=
      (isClosed_freeSpace3D A B ε).isOpen_compl.inter isClosed_closure.isOpen_compl
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen (x, y, t) ⟨hbox.2, hnot_clD⟩
    let d := min (r / 2) (min y ((P : ℝ) - x))
    have hd_pos : 0 < d := lt_min (by linarith) (lt_min hy_pos (by linarith))
    let q' : ℝ × ℝ × ℝ := (x + d, y - d, t)
    have hq'_box : q' ∈ box :=
      ⟨⟨by linarith [hbox.1.1.1],
        by linarith [min_le_right (r / 2) (min y ((P : ℝ) - x)), min_le_right y ((P : ℝ) - x)]⟩,
       ⟨by linarith [min_le_right (r / 2) (min y ((P : ℝ) - x)), min_le_left y ((P : ℝ) - x)],
        by linarith [hbox.1.2.1.2]⟩,
       hbox.1.2.2⟩
    have hq'_ball : q' ∈ Metric.ball (x, y, t) r := by
      rw [Metric.mem_ball, Prod.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq, Real.dist_eq]
      dsimp only [q']
      have h1 : |x + d - x| = d := by
        have : x + d - x = d := by ring
        rw [this, abs_of_pos hd_pos]
      have h2 : |y - d - y| = d := by
        have : y - d - y = -d := by ring
        rw [this, abs_neg, abs_of_pos hd_pos]
      have hd_lt : d < r := lt_of_le_of_lt (min_le_left _ _) (by linarith)
      rw [h1, h2, sub_self, abs_zero]
      exact max_lt hd_lt (max_lt hd_lt hr)
    have hq'_spec := hball hq'_ball
    have hq'_sUnion : q' ∈ ⋃₀ C.inner := by rw [C.sUnion_eq]; exact ⟨hq'_box, hq'_spec.1⟩
    obtain ⟨o, ho, hq'o⟩ := hq'_sUnion
    have hq'_in_U : q' ∈ ⋃₀ U := by
      by_cases hoD : o ∈ D
      · exfalso; exact hq'_spec.2 (subset_closure (Set.mem_sUnion_of_mem hq'o hoD))
      · exact Set.mem_sUnion_of_mem hq'o ⟨Or.inr (Or.inr ho), hoD⟩
    have hle := csInf_le (hSU_bdd (x + y) t) ⟨q', hq'_in_U, rfl, rfl⟩
    have hval : upperCone q' (x + y) = y - x - 2 * d := by
      unfold upperCone; dsimp only [q']; rw [show x + y - 2 * (x + d) = y - x - 2 * d by ring,
        show 2 * (y - d) - (x + y) = y - x - 2 * d by ring, max_self]
    change sInf (S_U (x + y) t) < y - x; linarith
  have hL_zero : ∀ t, L 0 t = 0 := fun t => by
    have hb := hL_bounds 0 t le_rfl (by positivity)
    have hLU := hL_le_U 0 t
    have h1 : max (-(0 : ℝ)) (0 - 2 * (P : ℝ)) = 0 := by
      rw [neg_zero, max_eq_left (by linarith [Nat.cast_nonneg (α := ℝ) P])]
    have h2 : min (0 : ℝ) (2 * (Q : ℝ) - 0) = 0 := by
      rw [sub_zero, min_eq_left (by linarith [Nat.cast_nonneg (α := ℝ) Q])]
    linarith
  have hL_end : ∀ t, L ((P : ℝ) + (Q : ℝ)) t = (Q : ℝ) - (P : ℝ) := fun t => by
    have hb := hL_bounds ((P : ℝ) + (Q : ℝ)) t (by positivity) le_rfl
    have hLU := hL_le_U ((P : ℝ) + (Q : ℝ)) t
    have h1 : max (-((P : ℝ) + (Q : ℝ))) (((P : ℝ) + (Q : ℝ)) - 2 * (P : ℝ)) =
        (Q : ℝ) - (P : ℝ) := by
      rw [show ((P : ℝ) + (Q : ℝ)) - 2 * (P : ℝ) = (Q : ℝ) - (P : ℝ) by ring,
        max_eq_right (by linarith [Nat.cast_nonneg (α := ℝ) Q])]
    have h2 : min ((P : ℝ) + (Q : ℝ)) (2 * (Q : ℝ) - ((P : ℝ) + (Q : ℝ))) =
        (Q : ℝ) - (P : ℝ) := by
      rw [show 2 * (Q : ℝ) - ((P : ℝ) + (Q : ℝ)) = (Q : ℝ) - (P : ℝ) by ring,
        min_eq_right (by linarith [Nat.cast_nonneg (α := ℝ) P])]
    linarith
  obtain ⟨δA, hδA_pos, hδA⟩ := A.exists_uniform_delta (show 0 < η / 4 by linarith)
  obtain ⟨δB, hδB_pos, hδB⟩ := B.exists_uniform_delta (show 0 < η / 4 by linarith)
  set δ := min δA δB
  have hδ_pos : 0 < δ := lt_min hδA_pos hδB_pos
  let M : ℕ := Nat.floor ((T : ℝ) / δ) + 1
  have hM_pos : 0 < M := Nat.succ_pos _
  have hMr_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM_pos
  have hstep_lt : (T : ℝ) / M < δ := by
    rw [div_lt_iff₀ hMr_pos]
    have hlt := Nat.lt_floor_add_one ((T : ℝ) / δ)
    have h1 : (T : ℝ) / δ < (M : ℝ) := by exact_mod_cast hlt
    have h2 := (div_lt_iff₀ hδ_pos).mp h1
    linarith
  let tk : Fin (M + 1) → ℝ := fun k => (k.1 : ℝ) * (T : ℝ) / (M : ℝ)
  have htk_mem : ∀ k : Fin (M + 1), tk k ∈ Set.Icc (0 : ℝ) T := fun k =>
    ⟨by positivity, by
      dsimp only [tk]
      rw [div_le_iff₀ hMr_pos]
      have hk : (k.1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast Nat.le_of_lt_succ k.2
      nlinarith [Nat.cast_nonneg (α := ℝ) T]⟩
  let uOfT (t : ℝ) : ℝ := if T = 0 then 0 else (M : ℝ) * t / (T : ℝ)
  have hu_cont : Continuous uOfT := by
    unfold uOfT; split_ifs
    · exact continuous_const
    · exact (continuous_const.mul continuous_id).div_const _
  let wFun : ParamIcc 1 × ParamIcc T → ℝ := fun x =>
    let s := ((P : ℝ) + (Q : ℝ)) * x.1.1
    ∑ k : Fin (M + 1), hatBasis M k (uOfT x.2.1) * L s (tk k)
  have hw_cont : Continuous wFun := by
    refine continuous_finset_sum' _ _ fun k _ => ?_
    have h1 : Continuous (fun x : ParamIcc 1 × ParamIcc T => hatBasis M k (uOfT x.2.1)) :=
      (continuous_hatBasis M k).comp (hu_cont.comp (continuous_subtype_val.comp continuous_snd))
    have h2 : Continuous (fun x : ParamIcc 1 × ParamIcc T =>
        L (((P : ℝ) + (Q : ℝ)) * x.1.1) (tk k)) :=
      (hL_cont (tk k)).comp (continuous_const.mul (continuous_subtype_val.comp continuous_fst))
    exact h1.mul h2
  have hw_lip : ∀ t (s₁ s₂ : ParamIcc 1),
      |wFun (s₁, t) - wFun (s₂, t)| ≤ ((P : ℝ) + (Q : ℝ)) * |s₁.1 - s₂.1| := by
    intro t s₁ s₂
    dsimp only [wFun]
    rw [← Finset.sum_sub_distrib]
    have hPQ_nn : (0 : ℝ) ≤ (P : ℝ) + (Q : ℝ) := by positivity
    calc |∑ k : Fin (M + 1), (hatBasis M k (uOfT t.1) * L (((P : ℝ) + (Q : ℝ)) * s₁.1) (tk k) -
            hatBasis M k (uOfT t.1) * L (((P : ℝ) + (Q : ℝ)) * s₂.1) (tk k))|
        ≤ ∑ k : Fin (M + 1), |hatBasis M k (uOfT t.1) * L (((P : ℝ) + (Q : ℝ)) * s₁.1) (tk k) -
            hatBasis M k (uOfT t.1) * L (((P : ℝ) + (Q : ℝ)) * s₂.1) (tk k)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k : Fin (M + 1), hatBasis M k (uOfT t.1) * (((P : ℝ) + (Q : ℝ)) * |s₁.1 - s₂.1|) := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [← mul_sub, abs_mul, abs_of_nonneg (hatBasis_nonneg M k _)]
          refine mul_le_mul_of_nonneg_left ?_ (hatBasis_nonneg M k _)
          have hl := hL_lip (tk k) (((P : ℝ) + (Q : ℝ)) * s₁.1) (((P : ℝ) + (Q : ℝ)) * s₂.1)
          rw [← mul_sub, abs_mul, abs_of_nonneg hPQ_nn] at hl
          exact hl
      _ = ((P : ℝ) + (Q : ℝ)) * |s₁.1 - s₂.1| := by
          rw [← Finset.sum_mul, sum_hatBasis, one_mul]
  let Γ : SyncDynBimonotone P Q T :=
    { fst := fun x => (((P : ℝ) + (Q : ℝ)) * x.1.1 - wFun x) / 2
      snd := fun x => (((P : ℝ) + (Q : ℝ)) * x.1.1 + wFun x) / 2
      fst_continuous := ((continuous_const.mul (continuous_subtype_val.comp continuous_fst)).sub
        hw_cont).div_const 2
      snd_continuous := ((continuous_const.mul (continuous_subtype_val.comp continuous_fst)).add
        hw_cont).div_const 2
      mono_fst := fun t s₁ s₂ hle => by
        have h1 : |wFun (s₂, t) - wFun (s₁, t)| ≤ ((P : ℝ) + (Q : ℝ)) * |s₂.1 - s₁.1| :=
          hw_lip t s₂ s₁
        have habs : |s₂.1 - s₁.1| = s₂.1 - s₁.1 := abs_of_nonneg (sub_nonneg.mpr hle)
        rw [habs] at h1
        have := (abs_le.mp h1).2
        linarith
      mono_snd := fun t s₁ s₂ hle => by
        have h1 : |wFun (s₂, t) - wFun (s₁, t)| ≤ ((P : ℝ) + (Q : ℝ)) * |s₂.1 - s₁.1| :=
          hw_lip t s₂ s₁
        have habs : |s₂.1 - s₁.1| = s₂.1 - s₁.1 := abs_of_nonneg (sub_nonneg.mpr hle)
        rw [habs] at h1
        have := (abs_le.mp h1).1
        linarith
      fst_zero := fun t => by
        have hw0 : wFun (paramZero 1, t) = 0 := by dsimp only [wFun]; simp [hL_zero]
        simp [hw0]
      snd_zero := fun t => by
        have hw0 : wFun (paramZero 1, t) = 0 := by dsimp only [wFun]; simp [hL_zero]
        simp [hw0]
      fst_one := fun t => by
        have hw1 : wFun (paramEnd 1, t) = (Q : ℝ) - (P : ℝ) := by
          dsimp only [wFun]; simp only [paramEnd_val, Nat.cast_one, mul_one, hL_end]
          rw [← Finset.sum_mul, sum_hatBasis, one_mul]
        simp only [paramEnd_val, Nat.cast_one, mul_one, hw1]; ring
      snd_one := fun t => by
        have hw1 : wFun (paramEnd 1, t) = (Q : ℝ) - (P : ℝ) := by
          dsimp only [wFun]; simp only [paramEnd_val, Nat.cast_one, mul_one, hL_end]
          rw [← Finset.sum_mul, sum_hatBasis, one_mul]
        simp only [paramEnd_val, Nat.cast_one, mul_one, hw1]; ring }
  have hΓ_cost : bimonotoneSyncDynCost A B Γ ≤ ε + η / 2 := by
    rw [bimonotoneSyncDynCost_le_iff]
    intro s t
    set x := Γ.fst (s, t)
    set y := Γ.snd (s, t)
    set σ := ((P : ℝ) + (Q : ℝ)) * s.1
    set w := wFun (s, t)
    have hxy_sum : x + y = σ := by dsimp only [x, y, Γ, σ, w]; ring
    have hxy_diff : y - x = w := by dsimp only [x, y, Γ, σ, w]; ring
    have hx_mem : x ∈ Set.Icc (0 : ℝ) P := Γ.fst_mem s t
    have hy_mem : y ∈ Set.Icc (0 : ℝ) Q := Γ.snd_mem s t
    by_contra hgt; push Not at hgt
    rcases Nat.eq_zero_or_pos T with rfl | hT
    · have ht0 : t.1 = 0 := le_antisymm (by simpa using t.2.2) t.2.1
      have htk0 : ∀ k : Fin (M + 1), tk k = 0 := fun k => by simp [tk]
      have hw_eq : w = L σ 0 := by
        dsimp only [w, wFun, σ]; simp only [htk0, ← Finset.sum_mul, sum_hatBasis, one_mul]
      have hp_notF : (x, y, (0 : ℝ)) ∈ box \ freeSpace3D A B ε := by
        refine ⟨⟨hx_mem, hy_mem, ⟨le_rfl, by simp⟩⟩, fun hF => ?_⟩
        rw [mem_freeSpace3D_iff] at hF
        have hle := hF.2.2.2; rw [ht0] at hgt; linarith
      have hp_sU : (x, y, (0 : ℝ)) ∈ ⋃₀ C.inner := by rw [C.sUnion_eq]; exact hp_notF
      obtain ⟨o, ho, hpo⟩ := hp_sU
      by_cases hoD : o ∈ D
      · have hlt := hD_strict_L x y 0 hp_notF (Set.mem_sUnion_of_mem hpo hoD)
        rw [hxy_sum, hxy_diff, hw_eq] at hlt; linarith
      · have hlt := hU_strict_Uenv x y 0 hp_notF
          (Set.mem_sUnion_of_mem hpo ⟨Or.inr (Or.inr ho), hoD⟩)
        have hLU := hL_le_U σ 0
        rw [hxy_sum, hxy_diff, hw_eq] at hlt; linarith
    · have hTr_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
      have hu_mem : uOfT t.1 ∈ Set.Icc (0 : ℝ) M := by
        unfold uOfT; rw [ite_eq_right hT.ne']
        refine ⟨div_nonneg (mul_nonneg hMr_pos.le t.2.1) hTr_pos.le,
          (div_le_iff₀ hTr_pos).mpr ?_⟩
        nlinarith [t.2.2]
      obtain ⟨k, hk, hu0, hu1⟩ := exists_unit_cell hM_pos hu_mem
      let k₀ : Fin (M + 1) := ⟨k, Nat.lt_succ_of_lt hk⟩
      let k₁ : Fin (M + 1) := ⟨k + 1, Nat.succ_lt_succ hk⟩
      have hk_ne : k₀ ≠ k₁ := fun h => by have := congrArg Fin.val h; simp [k₀, k₁] at this
      have hw_interp : w = (1 - (uOfT t.1 - (k : ℝ))) * L σ (tk k₀) +
          (uOfT t.1 - (k : ℝ)) * L σ (tk k₁) := by
        dsimp only [w, wFun, σ]
        rw [Finset.sum_eq_add k₀ k₁ hk_ne]
        · rw [hatBasis_cell_left hk hu0 hu1, hatBasis_cell_right hk hu0 hu1]
        · intro j _ ⟨hj1, hj2⟩
          rw [hatBasis_eq_zero_of_not_cell hk hu0 hu1 j
            (fun h => hj1 (Fin.ext h)) (fun h => hj2 (Fin.ext h)), zero_mul]
        · intro h; exact absurd (Finset.mem_univ k₀) h
        · intro h; exact absurd (Finset.mem_univ k₁) h
      have ht_in : t.1 ∈ Set.Icc (tk k₀) (tk k₁) := by
        unfold uOfT at hu0 hu1; rw [ite_eq_right hT.ne'] at hu0 hu1
        dsimp only [tk, k₀, k₁]
        constructor
        · rw [div_le_iff₀ hMr_pos]
          have := (le_div_iff₀ hTr_pos).mp hu0; linarith
        · rw [le_div_iff₀ hMr_pos]
          have := (div_le_iff₀ hTr_pos).mp hu1; push_cast; linarith
      have hseg_out : ∀ τ ∈ Set.Icc (tk k₀) (tk k₁), (x, y, τ) ∈ box \ freeSpace3D A B ε := by
        intro τ hτ
        have hτT : τ ∈ Set.Icc (0 : ℝ) T :=
          ⟨(htk_mem k₀).1.trans hτ.1, hτ.2.trans (htk_mem k₁).2⟩
        have hdt : |t.1 - τ| < δ := by
          have hgap : tk k₁ - tk k₀ = (T : ℝ) / (M : ℝ) := by
            dsimp only [tk, k₀, k₁]; push_cast; ring
          have habs : |t.1 - τ| ≤ tk k₁ - tk k₀ :=
            abs_le.mpr ⟨by linarith [ht_in.1, hτ.2], by linarith [ht_in.2, hτ.1]⟩
          exact lt_of_le_of_lt (habs.trans_eq hgap) hstep_lt
        have hA_near : ‖A.eval x t.1 - A.eval x τ‖ < (η / 2) / 2 := by
          have := hδA x x hx_mem hx_mem t.1 τ t.2 hτT (by simpa using hδA_pos)
            (lt_of_lt_of_le hdt (min_le_left _ _))
          linarith
        have hB_near : ‖B.eval y t.1 - B.eval y τ‖ < (η / 2) / 2 := by
          have := hδB y y hy_mem hy_mem t.1 τ t.2 hτT (by simpa using hδB_pos)
            (lt_of_lt_of_le hdt (min_le_right _ _))
          linarith
        refine ⟨⟨hx_mem, hy_mem, hτT⟩, fun hF => ?_⟩
        rw [mem_freeSpace3D_iff] at hF
        have hle := norm_sub_le_of_perturb hA_near hB_near hF.2.2.2
        linarith
      let V : Set (ℝ × ℝ × ℝ) := (fun τ => (x, y, τ)) '' Set.Icc (tk k₀) (tk k₁)
      have hV_conn : IsPreconnected V :=
        isPreconnected_Icc.image _
          (continuous_const.prodMk (continuous_const.prodMk continuous_id)).continuousOn
      have hV_sub : V ⊆ ⋃₀ D ∪ ⋃₀ U := by
        rintro _ ⟨τ, hτ, rfl⟩
        have hm : (x, y, τ) ∈ ⋃₀ C.inner := by rw [C.sUnion_eq]; exact hseg_out τ hτ
        obtain ⟨o, ho, hpo⟩ := hm
        by_cases hoD : o ∈ D
        · exact Or.inl (Set.mem_sUnion_of_mem hpo hoD)
        · exact Or.inr (Set.mem_sUnion_of_mem hpo ⟨Or.inr (Or.inr ho), hoD⟩)
      have hV_split : V ⊆ ⋃₀ D ∨ V ⊆ ⋃₀ U := by
        by_contra hboth
        rw [not_or] at hboth
        obtain ⟨h1, h2⟩ := hboth
        rw [Set.not_subset] at h1 h2
        obtain ⟨p1, hp1V, hp1notD⟩ := h1
        obtain ⟨p2, hp2V, hp2notU⟩ := h2
        have hp1U : p1 ∈ ⋃₀ U := (hV_sub hp1V).resolve_left hp1notD
        have hp2D : p2 ∈ ⋃₀ D := (hV_sub hp2V).resolve_right hp2notU
        have hsub' : V ⊆ (closure (⋃₀ U))ᶜ ∪ (closure (⋃₀ D))ᶜ := fun p hp => by
          rcases hV_sub hp with hpD | hpU
          · left; intro hc; exact Set.eq_empty_iff_forall_notMem.mp hsep_UD p ⟨hpD, hc⟩
          · right; intro hc; exact Set.eq_empty_iff_forall_notMem.mp hsep_DU p ⟨hc, hpU⟩
        obtain ⟨z, hzV, hz1, hz2⟩ := hV_conn _ _ isClosed_closure.isOpen_compl
          isClosed_closure.isOpen_compl hsub'
          ⟨p2, hp2V, fun hc => Set.eq_empty_iff_forall_notMem.mp hsep_UD p2 ⟨hp2D, hc⟩⟩
          ⟨p1, hp1V, fun hc => Set.eq_empty_iff_forall_notMem.mp hsep_DU p1 ⟨hc, hp1U⟩⟩
        rcases hV_sub hzV with hzD | hzU
        · exact hz2 (subset_closure hzD)
        · exact hz1 (subset_closure hzU)
      have htk_le : tk k₀ ≤ tk k₁ := by
        dsimp only [tk, k₀, k₁]; push_cast
        exact div_le_div_of_nonneg_right (by nlinarith [Nat.cast_nonneg (α := ℝ) T]) hMr_pos.le
      have h0_mem : (x, y, tk k₀) ∈ V := ⟨tk k₀, ⟨le_rfl, htk_le⟩, rfl⟩
      have h1_mem : (x, y, tk k₁) ∈ V := ⟨tk k₁, ⟨htk_le, le_rfl⟩, rfl⟩
      set θ := uOfT t.1 - (k : ℝ)
      have hθ0 : 0 ≤ θ := by dsimp only [θ]; linarith
      have hθ1 : 0 ≤ 1 - θ := by dsimp only [θ]; linarith
      rcases hV_split with hVD | hVU
      · have hlt0 := hD_strict_L x y (tk k₀) (hseg_out (tk k₀) ⟨le_rfl, htk_le⟩) (hVD h0_mem)
        have hlt1 := hD_strict_L x y (tk k₁) (hseg_out (tk k₁) ⟨htk_le, le_rfl⟩) (hVD h1_mem)
        rw [hxy_sum, hxy_diff] at hlt0 hlt1
        rcases eq_or_lt_of_le hθ0 with h0eq | h0pos
        · have hw0 : w = L σ (tk k₀) := by rw [hw_interp]; dsimp only [θ] at h0eq; nlinarith
          linarith
        · nlinarith [hw_interp]
      · have hlt0 := hU_strict_Uenv x y (tk k₀) (hseg_out (tk k₀) ⟨le_rfl, htk_le⟩) (hVU h0_mem)
        have hlt1 := hU_strict_Uenv x y (tk k₁) (hseg_out (tk k₁) ⟨htk_le, le_rfl⟩) (hVU h1_mem)
        rw [hxy_sum, hxy_diff] at hlt0 hlt1
        have hLU0 := hL_le_U σ (tk k₀)
        have hLU1 := hL_le_U σ (tk k₁)
        rcases eq_or_lt_of_le hθ0 with h0eq | h0pos
        · have hw0 : w = L σ (tk k₀) := by rw [hw_interp]; dsimp only [θ] at h0eq; nlinarith
          linarith
        · nlinarith [hw_interp]
  obtain ⟨μ, hμ⟩ := Γ.exists_matching_close hP hQ A B hΓ_cost (half_pos hη)
  exact ⟨μ, by linarith⟩

/-- **Theorem `thm:fdrel` (`main.tex:465`)**: The synchronous dynamic Fréchet distance is strictly
greater than `ε` if and only if `(d, u) ∈ R⁺` for any finite preconnected obstacle cover `C` at
threshold `ε`. -/
theorem thm_fdrel {P Q T : ℕ} (hP : 0 < P) (hQ : 0 < Q)
    {A : QuadMesh P T E} {B : QuadMesh Q T E} {ε : ℝ}
    (C : ObstacleCover A B ε) :
    ε < syncDynFrechetDist A B ↔ obsRelTrans C.all (obsD P Q) (obsU P Q) := by
  constructor
  · intro hlt
    by_contra hno
    have hle : syncDynFrechetDist A B ≤ ε := by
      refine le_of_forall_pos_le_add fun η hη => ?_
      obtain ⟨μ, hμ⟩ := lem_matchIfD_repaired hP hQ C hno hη
      exact (syncDynFrechetDist_le A B μ).trans hμ
    linarith
  · exact obsRelTrans_imp_lt_syncDynFrechetDist hP hQ C

end Lemma4AndThm5

end Papers.arxiv_1507_03819
