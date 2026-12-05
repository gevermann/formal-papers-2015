module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Silke Czarnetzki, Andreas Krebs, "Using
   Duality in Circuit Complexity", arXiv:1510.04849, https://arxiv.org/abs/1510.04849. Original
   paper copyright (c) 2015 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.MetricSpace.Completion
public import Papers.arxiv_1510_04849.StoneDuality
public import Papers.arxiv_1510_04849.Varieties

import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Quotient
import Mathlib.Data.Fintype.Sigma
import Mathlib.Topology.UniformSpace.Cauchy
import Mathlib.Topology.UniformSpace.Compact

/-!
# The Free Profinite Monoid, Almeida's Theorem, and Pippenger's Duality

This module formalizes Section 2.3 and Theorem `AhatSReg` of Section 2.4 of Czarnetzki and Krebs,
*Using Duality in Circuit Complexity* (`arXiv:1510.04849`).

## Main definitions

* `MonoidSeparates`, `sepRank`, `profiniteDist`: separation rank and profinite ultrametric on
  `FreeMonoid A`.
* `ProfiniteWordSpace`: `FreeMonoid A` equipped with the profinite metric.
* `FreeProfiniteMonoid`: completion `Â` of `ProfiniteWordSpace A`.
* `FreeProfiniteMonoid.extendHom`: unique continuous extension `φ̂ : Â →* M` to any finite monoid.
* `FreeProfiniteMonoid.toStoneReg`: map `Â → S(Reg)`.

## Main results

* `FreeProfiniteMonoid.isRegular_iff_isClopen_closure`: Almeida's clopen characterization
  (`paper_long.tex:344-346`).
* `FreeProfiniteMonoid.freeProfiniteMonoidHomeoStoneReg`: Pippenger's homeomorphism
  `Â ≃ₜ S(Reg)` (`AhatSReg`, `paper_long.tex:398-400`).
-/

public section

namespace Papers.arxiv_1510_04849

open Set Filter Topology FreeMonoid

section FreeProfiniteMonoid

/-- Subword monoid separating a word `x : List A` from every distinct word `y ≠ x`. -/
private def FactorCarrier {A : Type} (x : List A) : Type :=
  Option {u : List A // u <:+: x}

private instance instFiniteFactorCarrier {A : Type} (x : List A) : Finite (FactorCarrier x) := by
  classical
  have hfin : Finite {u : List A // u <:+: x} := by
    let g : Fin (x.length + 1) × Fin (x.length + 1) → List A := fun p ↦ (x.drop p.1).take p.2
    have hsub : {u : List A | u <:+: x} ⊆ Set.range g := by
      rintro u ⟨s, t, rfl⟩
      refine ⟨(⟨s.length, by simp⟩, ⟨u.length, by simp; omega⟩), ?_⟩
      simp [g]
    exact Finite.Set.subset (Set.range g) hsub
  change Finite (Option {u : List A // u <:+: x})
  infer_instance

private noncomputable def factorOpt {A : Type} (x w : List A) : FactorCarrier x :=
  @dite _ (w <:+: x) (Classical.propDecidable _) (fun h ↦ some ⟨w, h⟩) (fun _ ↦ none)

private theorem factorOpt_of_infix {A : Type} {x w : List A} (h : w <:+: x) :
    factorOpt x w = some ⟨w, h⟩ := by
  simp [factorOpt, h]
  rfl

private theorem factorOpt_of_not_infix {A : Type} {x w : List A} (h : ¬ w <:+: x) :
    factorOpt x w = none := by
  simp [factorOpt, h]
  rfl

private noncomputable def factorMul {A : Type} (x : List A)
    (a b : FactorCarrier x) : FactorCarrier x :=
  match a, b with
  | some u, some v => factorOpt x (u.1 ++ v.1)
  | _, _ => none

private noncomputable instance instMonoidFactorCarrier {A : Type} (x : List A) :
    Monoid (FactorCarrier x) where
  one := some ⟨[], List.nil_infix⟩
  mul := factorMul x
  one_mul a := by
    cases a with
    | none => rfl
    | some u =>
      change factorOpt x ([] ++ u.1) = some u
      rw [List.nil_append, factorOpt_of_infix u.2]
  mul_one a := by
    cases a with
    | none => rfl
    | some u =>
      change factorOpt x (u.1 ++ []) = some u
      rw [List.append_nil, factorOpt_of_infix u.2]
  mul_assoc a b c := by
    cases a with
    | none => rfl
    | some u =>
      cases b with
      | none => rfl
      | some v =>
        cases c with
        | none =>
          change factorMul x (factorOpt x (u.1 ++ v.1)) none = none
          cases factorOpt x (u.1 ++ v.1) <;> rfl
        | some w =>
          change factorMul x (factorOpt x (u.1 ++ v.1)) (some w) =
            factorMul x (some u) (factorOpt x (v.1 ++ w.1))
          by_cases huv : u.1 ++ v.1 <:+: x <;> by_cases hvw : v.1 ++ w.1 <:+: x
          · rw [factorOpt_of_infix huv, factorOpt_of_infix hvw]
            change factorOpt x (u.1 ++ v.1 ++ w.1) = factorOpt x (u.1 ++ (v.1 ++ w.1))
            rw [List.append_assoc]
          · rw [factorOpt_of_infix huv, factorOpt_of_not_infix hvw]
            change factorOpt x (u.1 ++ v.1 ++ w.1) = none
            have hnot : ¬ (u.1 ++ v.1 ++ w.1 <:+: x) := fun h ↦
              hvw ((List.suffix_append u.1 (v.1 ++ w.1)).isInfix.trans
                (by simpa [List.append_assoc] using h))
            exact factorOpt_of_not_infix hnot
          · rw [factorOpt_of_not_infix huv, factorOpt_of_infix hvw]
            change none = factorOpt x (u.1 ++ (v.1 ++ w.1))
            have hnot : ¬ (u.1 ++ (v.1 ++ w.1) <:+: x) := fun h ↦
              huv ((List.prefix_append (u.1 ++ v.1) w.1).isInfix.trans
                (by simpa [List.append_assoc] using h))
            exact (factorOpt_of_not_infix hnot).symm
          · rw [factorOpt_of_not_infix huv, factorOpt_of_not_infix hvw]
            rfl

private noncomputable def factorHom {A : Type} (x : List A) :
    FreeMonoid A →* FactorCarrier x :=
  FreeMonoid.lift fun a ↦ factorOpt x [a]

private theorem factorHom_ofList {A : Type} (x w : List A) :
    factorHom x (ofList w) = factorOpt x w := by
  induction w with
  | nil =>
    change (1 : FactorCarrier x) = factorOpt x []
    exact (factorOpt_of_infix List.nil_infix).symm
  | cons a w ih =>
    have hcons : ofList (a :: w) = of a * ofList w := rfl
    rw [hcons, map_mul, ih]
    change factorMul x (factorOpt x [a]) (factorOpt x w) = factorOpt x (a :: w)
    by_cases ha : [a] <:+: x <;> by_cases hw : w <:+: x
    · rw [factorOpt_of_infix ha, factorOpt_of_infix hw]
      rfl
    · rw [factorOpt_of_infix ha, factorOpt_of_not_infix hw]
      have hnot : ¬ (a :: w <:+: x) := fun h ↦ hw ((List.suffix_cons a w).isInfix.trans h)
      exact (factorOpt_of_not_infix hnot).symm
    · rw [factorOpt_of_not_infix ha, factorOpt_of_infix hw]
      have hnot : ¬ (a :: w <:+: x) := fun h ↦
        ha ((List.prefix_append [a] w).isInfix.trans (by simpa using h))
      exact (factorOpt_of_not_infix hnot).symm
    · rw [factorOpt_of_not_infix ha, factorOpt_of_not_infix hw]
      have hnot : ¬ (a :: w <:+: x) := fun h ↦ hw ((List.suffix_cons a w).isInfix.trans h)
      exact (factorOpt_of_not_infix hnot).symm

/-- Predicate: a finite monoid of cardinality `n` separates `x` and `y` in `FreeMonoid A`
(`paper_long.tex:336`). -/
def MonoidSeparates {A : Type} (x y : FreeMonoid A) (n : ℕ) : Prop :=
  ∃ (M : Type) (_ : Monoid M) (_ : Fintype M),
    Fintype.card M = n ∧ ∃ φ : FreeMonoid A →* M, φ x ≠ φ y

/-- Distinct words in `FreeMonoid A` are separated by a finite monoid. -/
theorem exists_monoidSeparates {A : Type} {x y : FreeMonoid A} (hxy : x ≠ y) :
    ∃ n : ℕ, MonoidSeparates x y n := by
  classical
  have _ : Fintype (FactorCarrier x.toList) := Fintype.ofFinite _
  refine ⟨Fintype.card (FactorCarrier x.toList), FactorCarrier x.toList, inferInstance,
    inferInstance, rfl, factorHom x.toList, ?_⟩
  rw [← ofList_toList x, ← ofList_toList y, factorHom_ofList, factorHom_ofList]
  rw [factorOpt_of_infix (List.infix_refl x.toList)]
  by_cases hy : y.toList <:+: x.toList
  · rw [factorOpt_of_infix hy]
    intro heq
    have hval : x.toList = y.toList := congrArg Subtype.val (Option.some.inj heq)
    exact hxy (by rw [← ofList_toList x, ← ofList_toList y, hval])
  · rw [factorOpt_of_not_infix hy]
    exact Option.some_ne_none _

/-- Separation rank `r(x, y) = min { |M| | M separates x and y }` for `x ≠ y`. -/
noncomputable def sepRank {A : Type} (x y : FreeMonoid A) : ℕ := by
  classical
  exact if h : ∃ n, MonoidSeparates x y n then Nat.find h else 0

/-- Profinite ultrametric `d(x, y) = 2^{-r(x, y)}` on `FreeMonoid A` (`paper_long.tex:337`). -/
noncomputable def profiniteDist {A : Type} (x y : FreeMonoid A) : ℝ := by
  classical
  exact if x = y then 0 else (2 : ℝ)⁻¹ ^ sepRank x y

private theorem monoidSeparates_symm {A : Type} {x y : FreeMonoid A} {n : ℕ}
    (h : MonoidSeparates x y n) : MonoidSeparates y x n := by
  obtain ⟨M, _, _, hc, φ, hne⟩ := h
  exact ⟨M, _, _, hc, φ, hne.symm⟩

private theorem sepRank_symm {A : Type} (x y : FreeMonoid A) : sepRank x y = sepRank y x := by
  classical
  simp only [sepRank]
  by_cases h : ∃ n, MonoidSeparates x y n
  · have h' : ∃ n, MonoidSeparates y x n := let ⟨n, hn⟩ := h; ⟨n, monoidSeparates_symm hn⟩
    simp only [h, h', ↓reduceDIte]
    exact le_antisymm
      (Nat.find_min' h (monoidSeparates_symm (Nat.find_spec h')))
      (Nat.find_min' h' (monoidSeparates_symm (Nat.find_spec h)))
  · have h' : ¬ ∃ n, MonoidSeparates y x n := fun ⟨n, hn⟩ ↦ h ⟨n, monoidSeparates_symm hn⟩
    simp only [h, h', ↓reduceDIte]

private theorem profiniteDist_ultrametric {A : Type} (x y z : FreeMonoid A) :
    profiniteDist x z ≤ max (profiniteDist x y) (profiniteDist y z) := by
  classical
  by_cases hxz : x = z
  · subst hxz
    simp only [profiniteDist, ↓reduceIte]
    refine le_trans ?_ (le_max_left _ _)
    split_ifs
    · exact le_rfl
    · positivity
  · have hex : ∃ n, MonoidSeparates x z n := exists_monoidSeparates hxz
    obtain ⟨M, _, _, hcard, φ, hφ⟩ := Nat.find_spec hex
    have hsep_split : φ x ≠ φ y ∨ φ y ≠ φ z := by
      by_contra h
      push Not at h
      exact hφ (h.1.trans h.2)
    have hbase : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ∧ (2 : ℝ)⁻¹ ≤ 1 := by norm_num
    rcases hsep_split with hxy' | hyz'
    · have hxy : x ≠ y := fun h ↦ hxy' (congrArg φ h)
      have hexxy : ∃ n, MonoidSeparates x y n := exists_monoidSeparates hxy
      have hle : sepRank x y ≤ sepRank x z := by
        simp only [sepRank, hexxy, hex, ↓reduceDIte]
        exact Nat.find_min' hexxy ⟨M, _, _, hcard, φ, hxy'⟩
      refine le_trans ?_ (le_max_left _ _)
      simp only [profiniteDist, hxz, hxy, ↓reduceIte]
      exact pow_le_pow_of_le_one hbase.1 hbase.2 hle
    · have hyz : y ≠ z := fun h ↦ hyz' (congrArg φ h)
      have hexyz : ∃ n, MonoidSeparates y z n := exists_monoidSeparates hyz
      have hle : sepRank y z ≤ sepRank x z := by
        simp only [sepRank, hexyz, hex, ↓reduceDIte]
        exact Nat.find_min' hexyz ⟨M, _, _, hcard, φ, hyz'⟩
      refine le_trans ?_ (le_max_right _ _)
      simp only [profiniteDist, hxz, hyz, ↓reduceIte]
      exact pow_le_pow_of_le_one hbase.1 hbase.2 hle

/-- Wrapper type equipping `FreeMonoid A` with the profinite metric (`paper_long.tex:336-338`). -/
@[ext]
structure ProfiniteWordSpace (A : Type) where
  /-- The underlying word in `FreeMonoid A`. -/
  val : FreeMonoid A

namespace ProfiniteWordSpace

instance {A : Type} : Monoid (ProfiniteWordSpace A) where
  one := ⟨1⟩
  mul x y := ⟨x.val * y.val⟩
  mul_assoc a b c := congrArg mk (mul_assoc a.val b.val c.val)
  one_mul a := congrArg mk (one_mul a.val)
  mul_one a := congrArg mk (mul_one a.val)

noncomputable instance {A : Type} : MetricSpace (ProfiniteWordSpace A) where
  dist x y := profiniteDist x.val y.val
  dist_self x := by simp [profiniteDist]
  dist_comm x y := by
    classical
    simp only [profiniteDist, eq_comm (a := x.val), sepRank_symm]
  dist_triangle x y z := by
    have hu := profiniteDist_ultrametric x.val y.val z.val
    have h1 : 0 ≤ profiniteDist x.val y.val := by
      classical simp only [profiniteDist]; split_ifs <;> positivity
    have h2 : 0 ≤ profiniteDist y.val z.val := by
      classical simp only [profiniteDist]; split_ifs <;> positivity
    exact hu.trans (max_le (le_add_of_nonneg_right h2) (le_add_of_nonneg_left h1))
  eq_of_dist_eq_zero {x y} h := by
    classical
    by_contra hne
    have hval : x.val ≠ y.val := fun hv ↦ hne (by cases x; cases y; exact congrArg mk hv)
    have hpos : (0 : ℝ) < profiniteDist x.val y.val := by
      simp only [profiniteDist, hval, ↓reduceIte]
      positivity
    linarith

/-- If a finite monoid `M` separates `x` and `y`, then `dist x y ≥ 2^{-|M|}`. -/
theorem dist_ge_of_separates {A M : Type} [Monoid M] [Fintype M]
    (φ : FreeMonoid A →* M) {x y : ProfiniteWordSpace A} (hne : φ x.val ≠ φ y.val) :
    (2 : ℝ)⁻¹ ^ Fintype.card M ≤ dist x y := by
  classical
  have hxy : x.val ≠ y.val := fun h ↦ hne (congrArg φ h)
  have hex : ∃ n, MonoidSeparates x.val y.val n := exists_monoidSeparates hxy
  have hle : sepRank x.val y.val ≤ Fintype.card M := by
    simp only [sepRank, hex, ↓reduceDIte]
    exact Nat.find_min' hex ⟨M, _, _, rfl, φ, hne⟩
  change (2 : ℝ)⁻¹ ^ Fintype.card M ≤ profiniteDist x.val y.val
  simp only [profiniteDist, hxy, ↓reduceIte]
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hle

/-- If `dist x y < 2^{-|M|}`, then every morphism into `M` agrees on `x` and `y`. -/
theorem map_eq_of_dist_lt {A M : Type} [Monoid M] [Fintype M]
    (φ : FreeMonoid A →* M) {x y : ProfiniteWordSpace A}
    (hdist : dist x y < (2 : ℝ)⁻¹ ^ Fintype.card M) : φ x.val = φ y.val := by
  by_contra hne
  exact not_le_of_gt hdist (dist_ge_of_separates φ hne)

/-- If every monoid of cardinality `≤ k` fails to separate `x` and `y`, then
`dist ⟨x⟩ ⟨y⟩ ≤ 2^{-(k + 1)}`. -/
theorem dist_le_of_forall_hom_eq {A : Type} {x y : FreeMonoid A} {k : ℕ}
    (h : ∀ (M : Type) [Monoid M] [Fintype M], Fintype.card M ≤ k →
      ∀ φ : FreeMonoid A →* M, φ x = φ y) :
    dist (ProfiniteWordSpace.mk x) (ProfiniteWordSpace.mk y) ≤ (2 : ℝ)⁻¹ ^ (k + 1) := by
  classical
  change profiniteDist x y ≤ _
  by_cases heq : x = y
  · simp only [profiniteDist, heq, ↓reduceIte]
    positivity
  · have hrank : k + 1 ≤ sepRank x y := by
      by_contra hlt
      push Not at hlt
      have hex : ∃ n, MonoidSeparates x y n := exists_monoidSeparates heq
      have hlt' : Nat.find hex < k + 1 := by simpa only [sepRank, hex, ↓reduceDIte] using hlt
      obtain ⟨M, _, _, hcard, φ, hφ⟩ := Nat.find_spec hex
      exact hφ (h M (Nat.lt_succ_iff.mp (hcard ▸ hlt')) φ)
    simp only [profiniteDist, heq, ↓reduceIte]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hrank

/-- Multiplication in `ProfiniteWordSpace A` is 1-Lipschitz in the max metric. -/
theorem dist_mul_le {A : Type} (x₁ y₁ x₂ y₂ : ProfiniteWordSpace A) :
    dist (x₁ * y₁) (x₂ * y₂) ≤ max (dist x₁ x₂) (dist y₁ y₂) := by
  classical
  change profiniteDist (x₁.val * y₁.val) (x₂.val * y₂.val) ≤
    max (profiniteDist x₁.val x₂.val) (profiniteDist y₁.val y₂.val)
  by_cases heq : x₁.val * y₁.val = x₂.val * y₂.val
  · simp only [profiniteDist, heq, ↓reduceIte]
    refine le_trans ?_ (le_max_left _ _)
    split_ifs <;> positivity
  · have hex : ∃ n, MonoidSeparates (x₁.val * y₁.val) (x₂.val * y₂.val) n :=
      exists_monoidSeparates heq
    obtain ⟨M, _, _, hcard, φ, hφ⟩ := Nat.find_spec hex
    rw [map_mul, map_mul] at hφ
    have hsplit : φ x₁.val ≠ φ x₂.val ∨ φ y₁.val ≠ φ y₂.val := by
      by_contra h
      push Not at h
      exact hφ (by rw [h.1, h.2])
    rcases hsplit with hx | hy
    · have hne : x₁.val ≠ x₂.val := fun h ↦ hx (congrArg φ h)
      have hex' : ∃ n, MonoidSeparates x₁.val x₂.val n := exists_monoidSeparates hne
      have hle : sepRank x₁.val x₂.val ≤ sepRank (x₁.val * y₁.val) (x₂.val * y₂.val) := by
        simp only [sepRank, hex', hex, ↓reduceDIte]
        exact Nat.find_min' hex' ⟨M, _, _, hcard, φ, hx⟩
      refine le_trans ?_ (le_max_left _ _)
      simp only [profiniteDist, heq, hne, ↓reduceIte]
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hle
    · have hne : y₁.val ≠ y₂.val := fun h ↦ hy (congrArg φ h)
      have hex' : ∃ n, MonoidSeparates y₁.val y₂.val n := exists_monoidSeparates hne
      have hle : sepRank y₁.val y₂.val ≤ sepRank (x₁.val * y₁.val) (x₂.val * y₂.val) := by
        simp only [sepRank, hex', hex, ↓reduceDIte]
        exact Nat.find_min' hex' ⟨M, _, _, hcard, φ, hy⟩
      refine le_trans ?_ (le_max_right _ _)
      simp only [profiniteDist, heq, hne, ↓reduceIte]
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hle

private structure FinMonoidCarrier (m : ℕ) where
  val : Fin m

private instance instFiniteFinMonoidCarrier (m : ℕ) : Finite (FinMonoidCarrier m) :=
  Finite.of_injective FinMonoidCarrier.val fun a b h ↦ by cases a; cases b; exact congrArg _ h

private structure FinMonoidTable (m : ℕ) where
  mul : Fin m → Fin m → Fin m
  one : Fin m
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a

private instance instFiniteFinMonoidTable (m : ℕ) : Finite (FinMonoidTable m) := by
  let f : FinMonoidTable m → (Fin m → Fin m → Fin m) × Fin m := fun T ↦ (T.mul, T.one)
  refine Finite.of_injective f fun T₁ T₂ h ↦ ?_
  cases T₁; cases T₂
  simp only [f, Prod.mk.injEq] at h
  cases h.1; cases h.2; rfl

@[instance_reducible]
private def FinMonoidTable.toMonoid {m : ℕ} (T : FinMonoidTable m) :
    Monoid (FinMonoidCarrier m) where
  mul a b := ⟨T.mul a.val b.val⟩
  one := ⟨T.one⟩
  mul_assoc a b c := congrArg FinMonoidCarrier.mk (T.mul_assoc a.val b.val c.val)
  one_mul a := congrArg FinMonoidCarrier.mk (T.one_mul a.val)
  mul_one a := congrArg FinMonoidCarrier.mk (T.mul_one a.val)

/-- For a finite alphabet `A`, `ProfiniteWordSpace A` is totally bounded. -/
theorem totallyBounded_univ {A : Type} [Finite A] :
    TotallyBounded (univ : Set (ProfiniteWordSpace A)) := by
  classical
  rw [Metric.totallyBounded_iff]
  intro ε hε
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (2 : ℝ)⁻¹ ^ (k + 1) < ε := by
    have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹)
      (by norm_num : (2 : ℝ)⁻¹ < 1)
    obtain ⟨k, hk⟩ := Metric.tendsto_atTop.mp ht ε hε
    have hk1 := hk (k + 1) (Nat.le_succ k)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hk1
    exact ⟨k, hk1⟩
  let Idx := Σ (m : Fin (k + 1)), Σ (_ : FinMonoidTable m.1), (A → FinMonoidCarrier m.1)
  have _ : Finite Idx := inferInstance
  let evalAll : ProfiniteWordSpace A → (∀ idx : Idx, FinMonoidCarrier idx.1.1) := fun w idx ↦
    let _ : Monoid (FinMonoidCarrier idx.1.1) := idx.2.1.toMonoid
    FreeMonoid.lift idx.2.2 w.val
  have _ : Finite (Set.range evalAll) := (Set.toFinite (Set.range evalAll)).to_subtype
  let t : Set (ProfiniteWordSpace A) :=
    Set.range (fun y : Set.range evalAll ↦ Classical.choose y.2)
  refine ⟨t, Set.finite_range _, ?_⟩
  intro x _
  let y : Set.range evalAll := ⟨evalAll x, ⟨x, rfl⟩⟩
  let x₀ : ProfiniteWordSpace A := Classical.choose y.2
  have hx₀t : x₀ ∈ t := ⟨y, rfl⟩
  have heq : evalAll x₀ = evalAll x := Classical.choose_spec y.2
  refine mem_iUnion₂.mpr ⟨x₀, hx₀t, ?_⟩
  rw [Metric.mem_ball]
  by_cases hxx₀ : x.val = x₀.val
  · have hEq : x = x₀ := ProfiniteWordSpace.ext hxx₀
    simpa [hEq] using hε
  · have hrank : k + 1 ≤ sepRank x.val x₀.val := by
      by_contra hlt
      push Not at hlt
      have hex : ∃ n, MonoidSeparates x.val x₀.val n := exists_monoidSeparates hxx₀
      have hlt' : Nat.find hex < k + 1 := by simpa only [sepRank, hex, ↓reduceDIte] using hlt
      obtain ⟨M, _, _, hcard, φ, hφ⟩ := Nat.find_spec hex
      let m : Fin (k + 1) := ⟨Nat.find hex, hlt'⟩
      let e : M ≃ Fin m.1 := Fintype.equivFinOfCardEq hcard
      let T : FinMonoidTable m.1 :=
        { mul := fun a b ↦ e (e.symm a * e.symm b)
          one := e 1
          mul_assoc := fun a b c ↦ by simp [mul_assoc]
          one_mul := fun a ↦ by simp
          mul_one := fun a ↦ by simp }
      let idx : Idx := ⟨m, T, fun a ↦ ⟨e (φ (of a))⟩⟩
      have heval : ∀ w : FreeMonoid A, (evalAll ⟨w⟩ idx).val = e (φ w) := by
        intro w
        let _ : Monoid (FinMonoidCarrier m.1) := T.toMonoid
        let eHom : M →* FinMonoidCarrier m.1 :=
          { toFun := fun a ↦ ⟨e a⟩
            map_one' := rfl
            map_mul' := fun a b ↦ by
              apply congrArg FinMonoidCarrier.mk
              change e (a * b) = e (e.symm (e a) * e.symm (e b))
              simp }
        have hcomp : FreeMonoid.lift (fun a ↦ (⟨e (φ (of a))⟩ : FinMonoidCarrier m.1)) =
            eHom.comp φ := by
          apply FreeMonoid.hom_eq
          intro a; rfl
        exact congrArg FinMonoidCarrier.val
          (congrArg (fun f : FreeMonoid A →* FinMonoidCarrier m.1 ↦ f w) hcomp)
      have h1 := congrArg FinMonoidCarrier.val (congrFun heq idx)
      rw [heval x₀.val, heval x.val] at h1
      exact hφ (e.injective h1).symm
    have hdist : dist x x₀ ≤ (2 : ℝ)⁻¹ ^ (k + 1) := by
      change profiniteDist x.val x₀.val ≤ _
      simp only [profiniteDist, hxx₀, ↓reduceIte]
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hrank
    exact hdist.trans_lt hk

end ProfiniteWordSpace

/-- The free profinite monoid `Â` over a finite alphabet `A` (`paper_long.tex:338`). -/
abbrev FreeProfiniteMonoid (A : Type) :=
  UniformSpace.Completion (ProfiniteWordSpace A)

namespace FreeProfiniteMonoid

/-- Embedding of a word `w : List A` into the free profinite monoid `Â`
(`paper_long.tex:340`). -/
noncomputable def ofWord {A : Type} (w : List A) : FreeProfiniteMonoid A :=
  ((ProfiniteWordSpace.mk (ofList w) : ProfiniteWordSpace A) : FreeProfiniteMonoid A)

/-- `ofWord` is injective. -/
theorem ofWord_injective {A : Type} : Function.Injective (@ofWord A) := fun _ _ h ↦ by
  have h1 := UniformSpace.Completion.coe_injective (ProfiniteWordSpace A) h
  have h2 := congrArg ProfiniteWordSpace.val h1
  simpa using congrArg FreeMonoid.toList h2

/-- `ofWord` has dense range in `FreeProfiniteMonoid A`. -/
theorem denseRange_ofWord {A : Type} : DenseRange (@ofWord A) := by
  have hsurj : Function.Surjective (fun w : List A ↦ ProfiniteWordSpace.mk (ofList w)) := by
    rintro ⟨w⟩
    exact ⟨w.toList, congrArg ProfiniteWordSpace.mk (ofList_toList w)⟩
  have hEq : Set.range (@ofWord A) =
      Set.range ((↑) : ProfiniteWordSpace A → FreeProfiniteMonoid A) := by
    ext u
    simp only [Set.mem_range, ofWord]
    constructor
    · rintro ⟨w, rfl⟩; exact ⟨_, rfl⟩
    · rintro ⟨p, rfl⟩; obtain ⟨w, rfl⟩ := hsurj p; exact ⟨w, rfl⟩
  rw [DenseRange, hEq]
  exact UniformSpace.Completion.denseRange_coe

/-- For a finite alphabet `A`, `FreeProfiniteMonoid A` is compact (`paper_long.tex:342`). -/
noncomputable instance instCompactSpace {A : Type} [Finite A] :
    CompactSpace (FreeProfiniteMonoid A) := by
  constructor
  rw [isCompact_iff_totallyBounded_isComplete]
  refine ⟨?_, isClosed_univ.isComplete⟩
  have htb : TotallyBounded
      (Set.range ((↑) : ProfiniteWordSpace A → FreeProfiniteMonoid A)) := by
    rw [← Set.image_univ]
    exact ProfiniteWordSpace.totallyBounded_univ.image
      (UniformSpace.Completion.uniformContinuous_coe (ProfiniteWordSpace A))
  have hcl : TotallyBounded (closure (Set.range
      ((↑) : ProfiniteWordSpace A → FreeProfiniteMonoid A))) := htb.closure
  rwa [UniformSpace.Completion.denseRange_coe.closure_eq] at hcl

private theorem uniformContinuous_mul_word {A : Type} :
    UniformContinuous (fun p : ProfiniteWordSpace A × ProfiniteWordSpace A ↦ p.1 * p.2) := by
  rw [Metric.uniformContinuous_iff]
  intro ε hε
  refine ⟨ε, hε, fun {p q} hpq ↦ ?_⟩
  have hle := ProfiniteWordSpace.dist_mul_le p.1 p.2 q.1 q.2
  exact hle.trans_lt (by simpa [Prod.dist_eq] using hpq)

/-- Continuous monoid structure on `FreeProfiniteMonoid A`. -/
noncomputable instance instMonoid {A : Type} : Monoid (FreeProfiniteMonoid A) where
  one := ((1 : ProfiniteWordSpace A) : FreeProfiniteMonoid A)
  mul := UniformSpace.Completion.map₂ (· * ·)
  mul_assoc a b c := by
    refine UniformSpace.Completion.induction_on₃ a b c ?_ ?_
    · refine isClosed_eq ?_ ?_
      · exact UniformSpace.Completion.continuous_map₂
          (UniformSpace.Completion.continuous_map₂ continuous_fst
            (continuous_fst.comp continuous_snd))
          (continuous_snd.comp continuous_snd)
      · exact UniformSpace.Completion.continuous_map₂ continuous_fst
          (UniformSpace.Completion.continuous_map₂ (continuous_fst.comp continuous_snd)
            (continuous_snd.comp continuous_snd))
    · intro x y z
      change UniformSpace.Completion.map₂ (· * ·)
          (UniformSpace.Completion.map₂ (· * ·) (x : FreeProfiniteMonoid A) y) z =
        UniformSpace.Completion.map₂ (· * ·) (x : FreeProfiniteMonoid A)
          (UniformSpace.Completion.map₂ (· * ·) (y : FreeProfiniteMonoid A) z)
      rw [UniformSpace.Completion.map₂_coe_coe _ _ _ uniformContinuous_mul_word,
        UniformSpace.Completion.map₂_coe_coe _ _ _ uniformContinuous_mul_word,
        UniformSpace.Completion.map₂_coe_coe _ _ _ uniformContinuous_mul_word,
        UniformSpace.Completion.map₂_coe_coe _ _ _ uniformContinuous_mul_word,
        mul_assoc]
  one_mul a := by
    refine UniformSpace.Completion.induction_on a ?_ ?_
    · exact isClosed_eq
        (UniformSpace.Completion.continuous_map₂ continuous_const continuous_id)
        continuous_id
    · intro x
      change UniformSpace.Completion.map₂ (· * ·)
          ((1 : ProfiniteWordSpace A) : FreeProfiniteMonoid A) x = x
      rw [UniformSpace.Completion.map₂_coe_coe _ _ _ uniformContinuous_mul_word, one_mul]
  mul_one a := by
    refine UniformSpace.Completion.induction_on a ?_ ?_
    · exact isClosed_eq
        (UniformSpace.Completion.continuous_map₂ continuous_id continuous_const)
        continuous_id
    · intro x
      change UniformSpace.Completion.map₂ (· * ·)
          (x : FreeProfiniteMonoid A) ((1 : ProfiniteWordSpace A) : FreeProfiniteMonoid A) = x
      rw [UniformSpace.Completion.map₂_coe_coe _ _ _ uniformContinuous_mul_word, mul_one]

/-- `ofWord []` is the identity `1` of `FreeProfiniteMonoid A`. -/
theorem ofWord_nil {A : Type} : ofWord ([] : List A) = 1 := by rfl

/-- `ofWord` preserves word concatenation. -/
theorem ofWord_append {A : Type} (u v : List A) :
    ofWord (u ++ v) = ofWord u * ofWord v := by
  change ((ProfiniteWordSpace.mk (ofList (u ++ v))) : FreeProfiniteMonoid A) =
    UniformSpace.Completion.map₂ (· * ·)
      ((ProfiniteWordSpace.mk (ofList u)) : FreeProfiniteMonoid A)
      ((ProfiniteWordSpace.mk (ofList v)) : FreeProfiniteMonoid A)
  rw [UniformSpace.Completion.map₂_coe_coe _ _ _ uniformContinuous_mul_word]
  exact congrArg _ (congrArg ProfiniteWordSpace.mk (ofList_append u v))

/-- Powers of `ofWord w` correspond to powers in `ProfiniteWordSpace A`. -/
theorem ofWord_pow {A : Type} (w : List A) (r : ℕ) :
    (ofWord w) ^ r = ((ProfiniteWordSpace.mk ((ofList w) ^ r)) : FreeProfiniteMonoid A) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [pow_succ, ih, pow_succ]
    change UniformSpace.Completion.map₂ (· * ·)
        ((ProfiniteWordSpace.mk ((ofList w) ^ r)) : FreeProfiniteMonoid A)
        ((ProfiniteWordSpace.mk (ofList w)) : FreeProfiniteMonoid A) = _
    rw [UniformSpace.Completion.map₂_coe_coe _ _ _ uniformContinuous_mul_word]
    rfl

private theorem uniformContinuous_hom_discrete {A M : Type} [Monoid M] [Finite M]
    (φ : FreeMonoid A →* M) :
    let _ : UniformSpace M := ⊥
    UniformContinuous (fun p : ProfiniteWordSpace A ↦ φ p.val) := by
  classical
  let _ : Fintype M := Fintype.ofFinite M
  let _ : UniformSpace M := ⊥
  rw [uniformContinuous_def]
  intro s hs
  rw [Metric.mem_uniformity_dist]
  refine ⟨(2 : ℝ)⁻¹ ^ Fintype.card M, by positivity, fun {a b} hab ↦ ?_⟩
  have heq : φ a.val = φ b.val := ProfiniteWordSpace.map_eq_of_dist_lt φ hab
  change (φ a.val, φ b.val) ∈ s
  rw [heq]
  exact refl_mem_uniformity hs

/-- Unique continuous extension `φ̂ : Â →* M` of a monoid homomorphism `φ : A* →* M` into a
finite monoid `M` equipped with the discrete topology (`paper_long.tex:352`). -/
noncomputable def extendHom {A M : Type} [Monoid M] [Finite M]
    (φ : FreeMonoid A →* M) : FreeProfiniteMonoid A →* M := by
  classical
  let _ : UniformSpace M := ⊥
  have _ : DiscreteUniformity M := ⟨rfl⟩
  have _ : CompleteSpace M := inferInstance
  have huc : UniformContinuous (fun p : ProfiniteWordSpace A ↦ φ p.val) :=
    uniformContinuous_hom_discrete φ
  let extFun : FreeProfiniteMonoid A → M :=
    UniformSpace.Completion.extension (fun p : ProfiniteWordSpace A ↦ φ p.val)
  have hext_coe : ∀ p : ProfiniteWordSpace A, extFun p = φ p.val :=
    UniformSpace.Completion.extension_coe huc
  have hcont : Continuous extFun := UniformSpace.Completion.continuous_extension
  refine
    { toFun := extFun
      map_one' := by
        change extFun ((1 : ProfiniteWordSpace A) : FreeProfiniteMonoid A) = 1
        rw [hext_coe]
        exact φ.map_one
      map_mul' := fun a b ↦ ?_ }
  refine UniformSpace.Completion.induction_on₂ a b ?_ ?_
  · have hmul_cont : Continuous (fun p : FreeProfiniteMonoid A × FreeProfiniteMonoid A ↦
        p.1 * p.2) :=
      UniformSpace.Completion.continuous_map₂ continuous_fst continuous_snd
    have h1 : Continuous (fun p : FreeProfiniteMonoid A × FreeProfiniteMonoid A ↦
        extFun (p.1 * p.2)) := hcont.comp hmul_cont
    have h2 : Continuous (fun p : FreeProfiniteMonoid A × FreeProfiniteMonoid A ↦
        extFun p.1 * extFun p.2) :=
      (continuous_of_discreteTopology (f := fun p : M × M ↦ p.1 * p.2)).comp
        ((hcont.comp continuous_fst).prodMk (hcont.comp continuous_snd))
    exact isClosed_eq h1 h2
  · intro x y
    change extFun (UniformSpace.Completion.map₂ (· * ·) (x : FreeProfiniteMonoid A) y) =
      extFun x * extFun y
    rw [UniformSpace.Completion.map₂_coe_coe _ _ _ uniformContinuous_mul_word,
      hext_coe, hext_coe, hext_coe]
    exact φ.map_mul x.val y.val

/-- `extendHom φ` agrees with `φ` on words `ofWord w`. -/
@[simp]
theorem extendHom_ofWord {A M : Type} [Monoid M] [Finite M]
    (φ : FreeMonoid A →* M) (w : List A) :
    extendHom φ (ofWord w) = φ (ofList w) := by
  classical
  let _ : UniformSpace M := ⊥
  have _ : DiscreteUniformity M := ⟨rfl⟩
  exact UniformSpace.Completion.extension_coe (uniformContinuous_hom_discrete φ) ⟨ofList w⟩

/-- `extendHom φ` is continuous into discrete `M`. -/
theorem continuous_extendHom {A M : Type} [Monoid M] [Finite M]
    [TopologicalSpace M] [DiscreteTopology M] (φ : FreeMonoid A →* M) :
    Continuous (extendHom φ) := by
  classical
  let _ : UniformSpace M := ⊥
  have htop : (⊥ : UniformSpace M).toTopologicalSpace = ‹TopologicalSpace M› :=
    DiscreteTopology.eq_bot.symm
  rw [← htop]
  exact UniformSpace.Completion.continuous_extension

/-- Uniqueness of the continuous extension `extendHom φ` (`paper_long.tex:352`). -/
theorem extendHom_unique {A M : Type} [Monoid M] [Finite M]
    [TopologicalSpace M] [DiscreteTopology M] (φ : FreeMonoid A →* M)
    {g : FreeProfiniteMonoid A → M} (hg : Continuous g)
    (hagree : ∀ w : List A, g (ofWord w) = φ (ofList w)) :
    g = extendHom φ := by
  apply Continuous.ext_on denseRange_ofWord hg (continuous_extendHom φ)
  rintro _ ⟨w, rfl⟩
  rw [hagree w, extendHom_ofWord]

/-- For a monoid-recognized language `L = (φ ∘ ofList)⁻¹(S)`, its closure in `Â` equals
`(extendHom φ)⁻¹(S)`. -/
theorem closure_ofWord_image_of_recognized {A M : Type} [Monoid M] [Finite M]
    (φ : FreeMonoid A →* M) (S : Set M) :
    closure (ofWord '' ((φ ∘ ofList) ⁻¹' S)) = (extendHom φ) ⁻¹' S := by
  classical
  let _ : TopologicalSpace M := ⊥
  have _ : DiscreteTopology M := ⟨rfl⟩
  have hcont : Continuous (extendHom φ) := continuous_extendHom φ
  have hcl : IsClosed ((extendHom φ) ⁻¹' S) := (isClosed_discrete S).preimage hcont
  have hop : IsOpen ((extendHom φ) ⁻¹' S) := (isOpen_discrete S).preimage hcont
  apply subset_antisymm
  · refine hcl.closure_subset_iff.mpr ?_
    rintro _ ⟨w, hw, rfl⟩
    simpa [extendHom_ofWord] using hw
  · intro u hu
    rw [mem_closure_iff]
    intro U hU huU
    have hopen : IsOpen (U ∩ (extendHom φ) ⁻¹' S) := hU.inter hop
    have hne : (U ∩ (extendHom φ) ⁻¹' S).Nonempty := ⟨u, huU, hu⟩
    obtain ⟨w, hxU, hxS⟩ := denseRange_ofWord.exists_mem_open hopen hne
    refine ⟨ofWord w, hxU, w, ?_, rfl⟩
    simpa [extendHom_ofWord] using hxS

/-- `ofWord ⁻¹' closure (ofWord '' L) = L`. -/
theorem preimage_ofWord_closure {A : Type} (L : Set (List A)) :
    ofWord ⁻¹' closure (ofWord '' L) = L := by
  classical
  ext w
  constructor
  · intro hw
    change ofWord w ∈ closure (ofWord '' L) at hw
    have _ : Fintype (FactorCarrier w) := Fintype.ofFinite _
    let ε : ℝ := (2 : ℝ)⁻¹ ^ Fintype.card (FactorCarrier w)
    have hε : 0 < ε := by positivity
    rw [Metric.mem_closure_iff] at hw
    obtain ⟨_, ⟨v, hvL, rfl⟩, hdist⟩ := hw ε hε
    have hdist' : dist (ProfiniteWordSpace.mk (ofList w))
        (ProfiniteWordSpace.mk (ofList v)) < ε := by
      simpa only [ofWord, UniformSpace.Completion.dist_eq] using hdist
    have hfeq := ProfiniteWordSpace.map_eq_of_dist_lt (factorHom w) hdist'
    rw [factorHom_ofList, factorHom_ofList, factorOpt_of_infix (List.infix_refl w)] at hfeq
    by_cases hv : v <:+: w
    · rw [factorOpt_of_infix hv] at hfeq
      have hwv : w = v := congrArg Subtype.val (Option.some.inj hfeq)
      exact hwv ▸ hvL
    · rw [factorOpt_of_not_infix hv] at hfeq
      exact (Option.some_ne_none _ hfeq).elim
  · intro hw
    exact subset_closure ⟨w, hw, rfl⟩

/-- Theorem of Almeida (`paper_long.tex:344-346`): for a finite alphabet `A`, a language
`L ⊆ A*` is regular if and only if the closure of `ofWord '' L` in `Â` is clopen. -/
theorem isRegular_iff_isClopen_closure {A : Type} [Finite A] (L : Set (List A)) :
    Language.IsRegular L ↔ IsClopen (closure (ofWord '' L)) := by
  classical
  constructor
  · intro hL
    obtain ⟨M, _, _, φ, S, rfl⟩ := Language.IsRegular.iff_finite_monoid.mp hL
    rw [closure_ofWord_image_of_recognized]
    let _ : TopologicalSpace M := ⊥
    have _ : DiscreteTopology M := ⟨rfl⟩
    have hcont : Continuous (extendHom φ) := continuous_extendHom φ
    exact ⟨(isClosed_discrete S).preimage hcont, (isOpen_discrete S).preimage hcont⟩
  · rintro ⟨hcl, hop⟩
    have hcomp : IsCompact (closure (ofWord '' L)) := hcl.isCompact
    choose r hrpos hrsub using fun u : closure (ofWord '' L) ↦
      Metric.isOpen_iff.mp hop u.1 u.2
    have hcov : closure (ofWord '' L) ⊆
        ⋃ u : closure (ofWord '' L), Metric.ball u.1 (r u / 2) := fun u hu ↦
      mem_iUnion.mpr ⟨⟨u, hu⟩, Metric.mem_ball_self (half_pos (hrpos ⟨u, hu⟩))⟩
    obtain ⟨t, ht⟩ := hcomp.elim_finite_subcover
      (fun u : closure (ofWord '' L) ↦ Metric.ball u.1 (r u / 2))
      (fun _ ↦ Metric.isOpen_ball) hcov
    obtain ⟨δ, hδpos, hδ⟩ : ∃ δ > 0, ∀ u ∈ closure (ofWord '' L), ∀ v : FreeProfiniteMonoid A,
        dist v u < δ → v ∈ closure (ofWord '' L) := by
      by_cases ht_empty : t.Nonempty
      · let δ := t.inf' ht_empty (fun u ↦ r u / 2)
        have hδpos : 0 < δ := (Finset.lt_inf'_iff ht_empty).mpr fun u _ ↦ half_pos (hrpos u)
        refine ⟨δ, hδpos, fun u hu v hvu ↦ ?_⟩
        obtain ⟨c, hct, huc⟩ := mem_iUnion₂.mp (ht hu)
        have hδle : δ ≤ r c / 2 := Finset.inf'_le _ hct
        have hvc : dist v c.1 < r c := by
          have htri := dist_triangle v u c.1
          have hball := Metric.mem_ball.mp huc
          linarith
        exact hrsub c hvc
      · rw [Finset.not_nonempty_iff_eq_empty] at ht_empty
        subst ht_empty
        refine ⟨1, one_pos, fun u hu _ _ ↦ ?_⟩
        have := ht hu
        simp at this
    obtain ⟨k, hk⟩ : ∃ k : ℕ, (2 : ℝ)⁻¹ ^ (k + 1) < δ := by
      have ht' := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹)
        (by norm_num : (2 : ℝ)⁻¹ < 1)
      obtain ⟨k, hk⟩ := Metric.tendsto_atTop.mp ht' δ hδpos
      have hk1 := hk (k + 1) (Nat.le_succ k)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hk1
      exact ⟨k, hk1⟩
    let Idx := Σ (m : Fin (k + 1)),
      Σ (_ : ProfiniteWordSpace.FinMonoidTable m.1), (A → ProfiniteWordSpace.FinMonoidCarrier m.1)
    let M : Type := ∀ idx : Idx, ProfiniteWordSpace.FinMonoidCarrier idx.1.1
    let _ : ∀ idx : Idx, Monoid (ProfiniteWordSpace.FinMonoidCarrier idx.1.1) :=
      fun idx ↦ idx.2.1.toMonoid
    let _ : Monoid M := Pi.monoid
    have _ : Finite M := inferInstance
    let Φ : FreeMonoid A →* M :=
      MonoidHom.pi fun idx ↦ FreeMonoid.lift idx.2.2
    have hrec : (Φ ∘ ofList) ⁻¹' ((Φ ∘ ofList) '' L) = L := by
      ext v
      constructor
      · rintro ⟨u, huL, huv⟩
        by_cases heq : u = v
        · exact heq ▸ huL
        · have hne : ofList v ≠ ofList u := fun h ↦
            heq (by simpa using congrArg FreeMonoid.toList h.symm)
          have hrank : k + 1 ≤ sepRank (ofList v) (ofList u) := by
            by_contra hlt
            push Not at hlt
            have hex : ∃ n, MonoidSeparates (ofList v) (ofList u) n :=
              exists_monoidSeparates hne
            have hlt' : Nat.find hex < k + 1 := by
              simpa only [sepRank, hex, ↓reduceDIte] using hlt
            obtain ⟨N, _, _, hcard, ψ, hψ⟩ := Nat.find_spec hex
            let m : Fin (k + 1) := ⟨Nat.find hex, hlt'⟩
            let e : N ≃ Fin m.1 := Fintype.equivFinOfCardEq hcard
            let T : ProfiniteWordSpace.FinMonoidTable m.1 :=
              { mul := fun a b ↦ e (e.symm a * e.symm b)
                one := e 1
                mul_assoc := fun a b c ↦ by simp [mul_assoc]
                one_mul := fun a ↦ by simp
                mul_one := fun a ↦ by simp }
            let idx : Idx := ⟨m, T, fun a ↦ ⟨e (ψ (of a))⟩⟩
            have heval : ∀ w : FreeMonoid A, (Φ w idx).val = e (ψ w) := fun w ↦ by
              let _ : Monoid (ProfiniteWordSpace.FinMonoidCarrier m.1) := T.toMonoid
              let eHom : N →* ProfiniteWordSpace.FinMonoidCarrier m.1 :=
                { toFun := fun a ↦ ⟨e a⟩
                  map_one' := rfl
                  map_mul' := fun a b ↦ by
                    apply congrArg ProfiniteWordSpace.FinMonoidCarrier.mk
                    change e (a * b) = e (e.symm (e a) * e.symm (e b))
                    simp }
              have hcomp : FreeMonoid.lift
                  (fun a ↦ (⟨e (ψ (of a))⟩ : ProfiniteWordSpace.FinMonoidCarrier m.1)) =
                  eHom.comp ψ := by
                apply FreeMonoid.hom_eq
                intro a; rfl
              exact congrArg ProfiniteWordSpace.FinMonoidCarrier.val
                (congrArg (fun f : FreeMonoid A →* ProfiniteWordSpace.FinMonoidCarrier m.1 ↦ f w)
                  hcomp)
            have h1 := congrArg ProfiniteWordSpace.FinMonoidCarrier.val (congrFun huv idx)
            simp only [Function.comp_apply] at h1
            rw [heval, heval] at h1
            exact hψ (e.injective h1).symm
          have hdist : dist (ofWord v) (ofWord u) < δ := by
            have h1 : dist (ofWord v) (ofWord u) ≤ (2 : ℝ)⁻¹ ^ (k + 1) := by
              change dist ((ProfiniteWordSpace.mk (ofList v)) : FreeProfiniteMonoid A)
                (ProfiniteWordSpace.mk (ofList u)) ≤ _
              rw [UniformSpace.Completion.dist_eq]
              change profiniteDist (ofList v) (ofList u) ≤ _
              simp only [profiniteDist, hne, ↓reduceIte]
              exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hrank
            exact h1.trans_lt hk
          have hvcl : ofWord v ∈ closure (ofWord '' L) :=
            hδ (ofWord u) (subset_closure ⟨u, huL, rfl⟩) (ofWord v) hdist
          exact (preimage_ofWord_closure L).subset hvcl
      · intro hvL
        exact ⟨v, hvL, rfl⟩
    rw [← hrec]
    exact Language.IsRegular.of_finite_monoid Φ ((Φ ∘ ofList) '' L)

/-- Map `Â → S(Reg)` sending a profinite word `u` to `{L ∈ Reg | u ∈ cl(L)}`
(`paper_long.tex:411-415`). -/
noncomputable def toStoneReg {A : Type} (u : FreeProfiniteMonoid A) :
    StoneSpace (regularLanguages A) where
  sets := {L | L ∈ regularLanguages A ∧ u ∈ closure (ofWord '' L)}
  mem_subalgebra _ h := h.1
  empty_notMem h := by simp at h
  upward_closed _ _ hs ht hst := ⟨ht, closure_mono (image_mono hst) hs.2⟩
  inter_mem L₁ L₂ h₁ h₂ := by
    refine ⟨(regularLanguages A).inf_mem h₁.1 h₂.1, ?_⟩
    obtain ⟨M₁, _, _, φ₁, S₁, rfl⟩ :=
      Language.IsRegular.iff_finite_monoid.mp (mem_regularLanguages.mp h₁.1)
    obtain ⟨M₂, _, _, φ₂, S₂, rfl⟩ :=
      Language.IsRegular.iff_finite_monoid.mp (mem_regularLanguages.mp h₂.1)
    have hu₁ := h₁.2
    have hu₂ := h₂.2
    rw [closure_ofWord_image_of_recognized] at hu₁ hu₂
    have hEq : (φ₁ ∘ ofList) ⁻¹' S₁ ∩ (φ₂ ∘ ofList) ⁻¹' S₂ =
        ((φ₁.prod φ₂) ∘ ofList) ⁻¹' (S₁ ×ˢ S₂) := by
      ext w; simp
    rw [hEq, closure_ofWord_image_of_recognized]
    have hprod_eq : ∀ u : FreeProfiniteMonoid A,
        extendHom (φ₁.prod φ₂) u = (extendHom φ₁ u, extendHom φ₂ u) := by
      let _ : TopologicalSpace M₁ := ⊥
      let _ : TopologicalSpace M₂ := ⊥
      have _ : DiscreteTopology M₁ := ⟨rfl⟩
      have _ : DiscreteTopology M₂ := ⟨rfl⟩
      have hfun : (fun u ↦ (extendHom φ₁ u, extendHom φ₂ u)) = extendHom (φ₁.prod φ₂) :=
        extendHom_unique (φ₁.prod φ₂)
          ((continuous_extendHom φ₁).prodMk (continuous_extendHom φ₂))
          (fun w ↦ by simp)
      intro u'
      exact (congrFun hfun u').symm
    change extendHom (φ₁.prod φ₂) u ∈ S₁ ×ˢ S₂
    rw [hprod_eq]
    exact ⟨hu₁, hu₂⟩
  mem_or_compl_mem L hL := by
    obtain ⟨M, _, _, φ, S, rfl⟩ :=
      Language.IsRegular.iff_finite_monoid.mp (mem_regularLanguages.mp hL)
    have hcompl : ((φ ∘ ofList) ⁻¹' S)ᶜ = (φ ∘ ofList) ⁻¹' Sᶜ := by ext w; simp
    by_cases h : extendHom φ u ∈ S
    · left
      exact ⟨hL, by rw [closure_ofWord_image_of_recognized]; exact h⟩
    · right
      refine ⟨(regularLanguages A).compl_mem hL, ?_⟩
      rw [hcompl, closure_ofWord_image_of_recognized]
      exact h

/-- Membership in `toStoneReg u`. -/
@[simp]
theorem mem_toStoneReg {A : Type} {u : FreeProfiniteMonoid A} {L : Set (List A)} :
    L ∈ toStoneReg u ↔ Language.IsRegular L ∧ u ∈ closure (ofWord '' L) := by
  change (L ∈ regularLanguages A ∧ u ∈ closure (ofWord '' L)) ↔ _
  rw [mem_regularLanguages]

/-- `toStoneReg` on an embedded word `ofWord w` is `StoneSpace.ofPoint`. -/
theorem toStoneReg_ofWord {A : Type} (w : List A) :
    toStoneReg (ofWord w) = StoneSpace.ofPoint (regularLanguages A) w := by
  apply StoneSpace.ext
  ext L
  change L ∈ toStoneReg (ofWord w) ↔ L ∈ StoneSpace.ofPoint (regularLanguages A) w
  rw [mem_toStoneReg, StoneSpace.mem_ofPoint, mem_regularLanguages]
  constructor
  · rintro ⟨hreg, hcl⟩
    exact ⟨hreg, (preimage_ofWord_closure L).subset hcl⟩
  · rintro ⟨hreg, hw⟩
    exact ⟨hreg, subset_closure ⟨w, hw, rfl⟩⟩

/-- Theorem `AhatSReg` (Pippenger 1997, `paper_long.tex:398-400`): for a finite alphabet `A`,
the free profinite monoid `Â` is homeomorphic to the Stone space `S(Reg)` of regular languages. -/
noncomputable def freeProfiniteMonoidHomeoStoneReg (A : Type) [Finite A] :
    FreeProfiniteMonoid A ≃ₜ StoneSpace (regularLanguages A) := by
  classical
  have hcont : Continuous (@toStoneReg A) := by
    rw [continuous_generateFrom_iff]
    rintro _ ⟨L, hL, rfl⟩
    have hreg : Language.IsRegular L := mem_regularLanguages.mp (SetLike.mem_coe.mp hL)
    have hpre : toStoneReg ⁻¹' StoneSpace.clopenHat (regularLanguages A) L =
        closure (ofWord '' L) := by
      ext u
      simp [hreg]
    rw [hpre]
    exact ((isRegular_iff_isClopen_closure L).mp hreg).isOpen
  have hinj : Function.Injective (@toStoneReg A) := by
    intro u v huv
    by_contra hne
    have hpos : (0 : ℝ) < dist u v := dist_pos.mpr hne
    obtain ⟨k, hk⟩ : ∃ k : ℕ, (2 : ℝ)⁻¹ ^ (k + 1) < dist u v / 3 := by
      have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹)
        (by norm_num : (2 : ℝ)⁻¹ < 1)
      obtain ⟨k, hk⟩ := Metric.tendsto_atTop.mp ht (dist u v / 3) (by positivity)
      have hk1 := hk (k + 1) (Nat.le_succ k)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hk1
      exact ⟨k, hk1⟩
    obtain ⟨_, ⟨x₁, rfl⟩, hx₁⟩ :=
      Metric.mem_closure_iff.mp (denseRange_ofWord u) ((2 : ℝ)⁻¹ ^ (k + 1)) (by positivity)
    obtain ⟨_, ⟨x₂, rfl⟩, hx₂⟩ :=
      Metric.mem_closure_iff.mp (denseRange_ofWord v) ((2 : ℝ)⁻¹ ^ (k + 1)) (by positivity)
    have hdist_x : (2 : ℝ)⁻¹ ^ (k + 1) < dist (ofWord x₁) (ofWord x₂) := by
      have h1 := dist_triangle u (ofWord x₁) v
      have h2 := dist_triangle (ofWord x₁) (ofWord x₂) v
      rw [dist_comm v (ofWord x₂)] at hx₂
      linarith
    have hnex : ofList x₁ ≠ ofList x₂ := by
      intro h
      have hEqW : ofWord x₁ = ofWord x₂ :=
        congrArg (fun z ↦ ((ProfiniteWordSpace.mk z) : FreeProfiniteMonoid A)) h
      rw [hEqW, dist_self] at hdist_x
      linarith [show (0 : ℝ) < (2 : ℝ)⁻¹ ^ (k + 1) by positivity]
    have hexx : ∃ n, MonoidSeparates (ofList x₁) (ofList x₂) n := exists_monoidSeparates hnex
    have hrankx : Nat.find hexx < k + 1 := by
      by_contra hge
      push Not at hge
      have hle : dist (ofWord x₁) (ofWord x₂) ≤ (2 : ℝ)⁻¹ ^ (k + 1) := by
        change dist ((ProfiniteWordSpace.mk (ofList x₁)) : FreeProfiniteMonoid A)
          (ProfiniteWordSpace.mk (ofList x₂)) ≤ _
        rw [UniformSpace.Completion.dist_eq]
        change profiniteDist (ofList x₁) (ofList x₂) ≤ _
        simp only [profiniteDist, hnex, ↓reduceIte, sepRank, hexx, ↓reduceDIte]
        exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hge
      linarith
    obtain ⟨N, _, _, hcardN, ψ, hψ⟩ := Nat.find_spec hexx
    have hcard_le : Fintype.card N ≤ k := Nat.lt_succ_iff.mp (hcardN ▸ hrankx)
    have hrad : (2 : ℝ)⁻¹ ^ (k + 1) < (2 : ℝ)⁻¹ ^ Fintype.card N :=
      pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) (Nat.lt_succ_of_le hcard_le)
    have hagree : ∀ (z : FreeProfiniteMonoid A) (x : List A),
        dist z (ofWord x) < (2 : ℝ)⁻¹ ^ Fintype.card N → extendHom ψ z = ψ (ofList x) := by
      intro z x hzx
      let _ : TopologicalSpace N := ⊥
      have _ : DiscreteTopology N := ⟨rfl⟩
      have hcontψ := continuous_extendHom ψ
      have hopen : IsOpen ((extendHom ψ) ⁻¹' {extendHom ψ z}) :=
        (isOpen_discrete _).preimage hcontψ
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen z rfl
      have hε : 0 < min δ ((2 : ℝ)⁻¹ ^ Fintype.card N - dist z (ofWord x)) :=
        lt_min hδ (sub_pos.mpr hzx)
      obtain ⟨_, ⟨y, rfl⟩, hyz⟩ := Metric.mem_closure_iff.mp (denseRange_ofWord z) _ hε
      have hyx : dist (ProfiniteWordSpace.mk (ofList y)) (ProfiniteWordSpace.mk (ofList x)) <
          (2 : ℝ)⁻¹ ^ Fintype.card N := by
        rw [← UniformSpace.Completion.dist_eq]
        change dist (ofWord y) (ofWord x) < (2 : ℝ)⁻¹ ^ Fintype.card N
        have htri := dist_triangle (ofWord y) z (ofWord x)
        have hcomm : dist (ofWord y) z = dist z (ofWord y) := dist_comm _ _
        have hle : dist z (ofWord y) < (2 : ℝ)⁻¹ ^ Fintype.card N - dist z (ofWord x) :=
          lt_of_lt_of_le hyz (min_le_right _ _)
        linarith
      have hψyx : ψ (ofList y) = ψ (ofList x) := ProfiniteWordSpace.map_eq_of_dist_lt ψ hyx
      have hclose : extendHom ψ (ofWord y) = extendHom ψ z :=
        hball (by rw [Metric.mem_ball, dist_comm]; exact lt_of_lt_of_le hyz (min_le_left _ _))
      rw [← hψyx, ← extendHom_ofWord ψ y, hclose]
    have hu_eq : extendHom ψ u = ψ (ofList x₁) := hagree u x₁ (hx₁.trans hrad)
    have hv_eq : extendHom ψ v = ψ (ofList x₂) := hagree v x₂ (hx₂.trans hrad)
    let L : Set (List A) := (ψ ∘ ofList) ⁻¹' {ψ (ofList x₁)}
    have hLreg : Language.IsRegular L := Language.IsRegular.of_finite_monoid ψ _
    have huL : L ∈ toStoneReg u := mem_toStoneReg.mpr ⟨hLreg, by
      rw [closure_ofWord_image_of_recognized]
      exact hu_eq⟩
    have hvL : L ∉ toStoneReg v := by
      intro hvmem
      have hvcl := (mem_toStoneReg.mp hvmem).2
      rw [closure_ofWord_image_of_recognized] at hvcl
      exact hψ (hv_eq.symm.trans hvcl).symm
    rw [huv] at huL
    exact hvL huL
  have hsurj : Function.Surjective (@toStoneReg A) := by
    intro γ
    have hcl : ∀ L : γ.sets, IsClosed (closure (ofWord '' L.1)) := fun _ ↦ isClosed_closure
    have hfip : ∀ t : Finset γ.sets, (⋂ L ∈ t, closure (ofWord '' L.1)).Nonempty := fun t ↦ by
      have hne : (⋂ L ∈ t, L.1).Nonempty := γ.nonempty_biInter (fun L _ ↦ L.2)
      obtain ⟨w, hw⟩ := hne
      refine ⟨ofWord w, mem_iInter₂.mpr fun L hLt ↦
        subset_closure ⟨w, mem_iInter₂.mp hw L hLt, rfl⟩⟩
    obtain ⟨u, hu⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
      (fun t : Finset γ.sets ↦ ⋂ L ∈ t, closure (ofWord '' L.1))
      (fun t₁ t₂ ↦ ⟨t₁ ∪ t₂, fun x hx ↦ mem_iInter₂.mpr fun L hL ↦
          mem_iInter₂.mp hx L (Finset.mem_union_left _ hL),
        fun x hx ↦ mem_iInter₂.mpr fun L hL ↦
          mem_iInter₂.mp hx L (Finset.mem_union_right _ hL)⟩)
      hfip
      (fun t ↦ (isClosed_biInter fun L _ ↦ hcl L).isCompact)
      (fun t ↦ isClosed_biInter fun L _ ↦ hcl L)
    refine ⟨u, StoneSpace.ext ?_⟩
    ext L
    change L ∈ toStoneReg u ↔ L ∈ γ
    rw [mem_toStoneReg]
    constructor
    · rintro ⟨hreg, hucl⟩
      by_contra hnot
      have hcompl : Lᶜ ∈ γ := (γ.compl_mem_iff_notMem (mem_regularLanguages.mpr hreg)).mpr hnot
      have huc : u ∈ closure (ofWord '' Lᶜ) := by
        have hu1 := mem_iInter.mp hu {⟨Lᶜ, hcompl⟩}
        simpa using hu1
      obtain ⟨M, _, _, φ, S, rfl⟩ := Language.IsRegular.iff_finite_monoid.mp hreg
      have hEqc : ((φ ∘ ofList) ⁻¹' S)ᶜ = (φ ∘ ofList) ⁻¹' Sᶜ := by ext w; simp
      rw [closure_ofWord_image_of_recognized] at hucl
      rw [hEqc, closure_ofWord_image_of_recognized] at huc
      exact huc hucl
    · intro hL
      have hreg : Language.IsRegular L := mem_regularLanguages.mp (γ.mem_subalgebra hL)
      have hu1 := mem_iInter.mp hu {⟨L, hL⟩}
      exact ⟨hreg, by simpa using hu1⟩
  exact Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective toStoneReg ⟨hinj, hsurj⟩) hcont

/-- Underlying function of `freeProfiniteMonoidHomeoStoneReg A` is `toStoneReg`. -/
@[simp]
theorem freeProfiniteMonoidHomeoStoneReg_apply {A : Type} [Finite A] (u : FreeProfiniteMonoid A) :
    freeProfiniteMonoidHomeoStoneReg A u = toStoneReg u := by rfl

end FreeProfiniteMonoid

end FreeProfiniteMonoid

end Papers.arxiv_1510_04849
