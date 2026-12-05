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

public import Papers.arxiv_1510_04849.ProfiniteMonoid

import Mathlib.Algebra.Group.Submonoid.Operations
import Mathlib.Data.Fintype.Pi
import Mathlib.Topology.UniformSpace.Cauchy

/-!
# Profinite Identities, Reiterman's Theorem, and Profinite ω-Powers

This module formalizes the profinite equational characterizations (Gehrke–Grigorieff–Pin for
regular languages and Reiterman's theorem) and profinite ω-powers from Section 2.4 and Section 6
of Czarnetzki and Krebs, *Using Duality in Circuit Complexity* (`arXiv:1510.04849`).

## Main definitions

* `MonoidSatisfiesProfiniteId` and `VarietySatisfiesProfiniteId`: satisfaction of profinite
  identities `[u = v]`.
* `profiniteOmega`: the profinite ω-power `w^ω = lim_{n → ∞} w^{n!} ∈ Â`.

## Main results

* `mem_regularSubalgebra_iff_profiniteEquations`: GGP profinite equational theorem
  (`paper_long.tex:461-463`).
* `reiterman_monoidVariety` and `reiterman_languageVariety`: Reiterman's theorem
  (`paper_long.tex:473-475`).
* `varJ1_satisfies_110_eq_100` and `varGCom_satisfies_zeroOmega_eq_oneOmega`: profinite
  identities of `J₁` and `GCom` used for circuit separations.
-/

public section

namespace Papers.arxiv_1510_04849

open Set Filter Topology FreeMonoid

section ProfiniteIdentities

/-- Theorem of Gehrke, Grigorieff, and Pin for regular languages (`paper_long.tex:461-463`):
every Boolean subalgebra `B` of regular languages is defined by its profinite equations
`[u ↔ v]` with `u, v ∈ Â`. -/
theorem mem_regularSubalgebra_iff_profiniteEquations {A : Type} [Finite A]
    {B : BooleanSubalgebra (Set (List A))} (hB : B ≤ regularLanguages A)
    {K : Set (List A)} (hKreg : Language.IsRegular K) :
    K ∈ B ↔ ∀ u v : FreeProfiniteMonoid A,
      (∀ L ∈ B, L ∈ FreeProfiniteMonoid.toStoneReg u ↔ L ∈ FreeProfiniteMonoid.toStoneReg v) →
      (K ∈ FreeProfiniteMonoid.toStoneReg u ↔ K ∈ FreeProfiniteMonoid.toStoneReg v) := by
  rw [mem_subalgebra_iff_stoneEquations hB (mem_regularLanguages.mpr hKreg)]
  have hsurj := (FreeProfiniteMonoid.freeProfiniteMonoidHomeoStoneReg A).surjective
  constructor
  · intro h u v huv
    exact h (FreeProfiniteMonoid.toStoneReg u) (FreeProfiniteMonoid.toStoneReg v) huv
  · intro h γ₁ γ₂ hγ
    obtain ⟨u, rfl⟩ := hsurj γ₁
    obtain ⟨v, rfl⟩ := hsurj γ₂
    simpa only [FreeProfiniteMonoid.freeProfiniteMonoidHomeoStoneReg_apply] using
      h u v (by simpa only [FreeProfiniteMonoid.freeProfiniteMonoidHomeoStoneReg_apply] using hγ)

/-- A finite monoid `M` satisfies the profinite identity `u = v` over a finite alphabet `A`
(`paper_long.tex:479`). -/
def MonoidSatisfiesProfiniteId {A : Type} (M : Type) [Monoid M] [Finite M]
    (u v : FreeProfiniteMonoid A) : Prop :=
  ∀ φ : FreeMonoid A →* M, FreeProfiniteMonoid.extendHom φ u = FreeProfiniteMonoid.extendHom φ v

/-- Unfolding characterization for `MonoidSatisfiesProfiniteId`. -/
theorem monoidSatisfiesProfiniteId_iff {A : Type} (M : Type) [Monoid M] [Finite M]
    (u v : FreeProfiniteMonoid A) :
    MonoidSatisfiesProfiniteId M u v ↔
      ∀ φ : FreeMonoid A →* M,
        FreeProfiniteMonoid.extendHom φ u = FreeProfiniteMonoid.extendHom φ v :=
  Iff.rfl

/-- A variety of languages `𝒱` satisfies the profinite identity `[u = v]` over `A`
(`paper_long.tex:669-672`). -/
def VarietySatisfiesProfiniteId (𝒱 : LanguageVariety) {A : Type} [Finite A]
    (u v : FreeProfiniteMonoid A) : Prop :=
  ∀ L ∈ 𝒱.langs A,
    L ∈ FreeProfiniteMonoid.toStoneReg u ↔ L ∈ FreeProfiniteMonoid.toStoneReg v

/-- Unfolding characterization for `VarietySatisfiesProfiniteId`. -/
theorem varietySatisfiesProfiniteId_iff_forall (𝒱 : LanguageVariety) {A : Type} [Finite A]
    (u v : FreeProfiniteMonoid A) :
    VarietySatisfiesProfiniteId 𝒱 u v ↔
      ∀ L ∈ 𝒱.langs A,
        L ∈ FreeProfiniteMonoid.toStoneReg u ↔ L ∈ FreeProfiniteMonoid.toStoneReg v :=
  Iff.rfl

/-- Connection between profinite identities for `V` and `monoidsToLanguages V`
(`paper_long.tex:479`). -/
theorem varietySatisfiesProfiniteId_iff (V : FiniteMonoidVariety) {A : Type} [Finite A]
    (u v : FreeProfiniteMonoid A) :
    VarietySatisfiesProfiniteId (monoidsToLanguages V) u v ↔
      ∀ (M : Type) [Monoid M] [Finite M], V.mem M → MonoidSatisfiesProfiniteId M u v := by
  constructor
  · intro h M _ _ hM φ
    have hL : (φ ∘ ofList) ⁻¹' {FreeProfiniteMonoid.extendHom φ u} ∈
        (monoidsToLanguages V).langs A :=
      mem_monoidsToLanguages_langs.mpr
        (FiniteMonoidVariety.recognizedBy_iff.mpr ⟨M, _, _, hM, φ, _, rfl⟩)
    have hiff := h _ hL
    have hu : (φ ∘ ofList) ⁻¹' {FreeProfiniteMonoid.extendHom φ u} ∈
        FreeProfiniteMonoid.toStoneReg u :=
      FreeProfiniteMonoid.mem_toStoneReg.mpr
        ⟨Language.IsRegular.of_finite_monoid φ _, by
          rw [FreeProfiniteMonoid.closure_ofWord_image_of_recognized]; rfl⟩
    have hv := hiff.mp hu
    rw [FreeProfiniteMonoid.mem_toStoneReg,
      FreeProfiniteMonoid.closure_ofWord_image_of_recognized] at hv
    exact hv.2.symm
  · intro h L hL
    obtain ⟨M, _, _, hM, φ, S, rfl⟩ :=
      FiniteMonoidVariety.recognizedBy_iff.mp (mem_monoidsToLanguages_langs.mp hL)
    have hreg : Language.IsRegular ((φ ∘ ofList) ⁻¹' S) :=
      Language.IsRegular.of_finite_monoid φ S
    simp only [FreeProfiniteMonoid.mem_toStoneReg, hreg, true_and,
      FreeProfiniteMonoid.closure_ofWord_image_of_recognized, mem_preimage, h M hM φ]

/-- Reiterman's Theorem for varieties of finite monoids (`paper_long.tex:473-475`):
every variety of finite monoids `V` is defined by the set of profinite identities over finite
alphabets `Fin n` satisfied by all monoids in `V`. -/
theorem reiterman_monoidVariety (V : FiniteMonoidVariety) :
    ∀ (N : Type) [Monoid N] [Finite N],
      V.mem N ↔
        ∀ (n : ℕ) (u v : FreeProfiniteMonoid (Fin n)),
          (∀ (M : Type) [Monoid M] [Finite M], V.mem M → MonoidSatisfiesProfiniteId M u v) →
          MonoidSatisfiesProfiniteId N u v := by
  classical
  intro N _ _
  constructor
  · intro hNV n u v hV
    exact hV N hNV
  · intro hN
    have _ : Fintype N := Fintype.ofFinite N
    let n := Fintype.card N
    let e : Fin n ≃ N := (Fintype.equivFin N).symm
    let π : FreeMonoid (Fin n) →* N := FreeMonoid.lift e
    have hπsurj : Function.Surjective π := fun x ↦ ⟨of (e.symm x), by simp [π]⟩
    let _ : TopologicalSpace N := ⊥
    have _ : DiscreteTopology N := ⟨rfl⟩
    have hπcont : Continuous (FreeProfiniteMonoid.extendHom π) :=
      FreeProfiniteMonoid.continuous_extendHom π
    have hpair : ∀ p : {p : N × N // p.1 ≠ p.2},
        ∃ (M : Type) (_ : Monoid M) (_ : Finite M), V.mem M ∧
          ∃ φ : FreeMonoid (Fin n) →* M,
            ∀ u v : FreeProfiniteMonoid (Fin n),
              FreeProfiniteMonoid.extendHom π u = p.1.1 →
              FreeProfiniteMonoid.extendHom π v = p.1.2 →
              FreeProfiniteMonoid.extendHom φ u ≠ FreeProfiniteMonoid.extendHom φ v := by
      rintro ⟨⟨x, y⟩, hxy⟩
      let Cx : Set (FreeProfiniteMonoid (Fin n)) := (FreeProfiniteMonoid.extendHom π) ⁻¹' {x}
      let Cy : Set (FreeProfiniteMonoid (Fin n)) := (FreeProfiniteMonoid.extendHom π) ⁻¹' {y}
      have hCx : IsCompact Cx := ((isClosed_discrete {x}).preimage hπcont).isCompact
      have hCy : IsCompact Cy := ((isClosed_discrete {y}).preimage hπcont).isCompact
      have hsep : ∀ z : Cx × Cy, ∃ (M : Type) (_ : Monoid M) (_ : Finite M),
          V.mem M ∧ ∃ φ : FreeMonoid (Fin n) →* M,
            FreeProfiniteMonoid.extendHom φ z.1.1 ≠ FreeProfiniteMonoid.extendHom φ z.2.1 := by
        rintro ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
        by_contra hall
        push Not at hall
        have hEq := hN n u v (fun M _ _ hMV φ ↦ hall M _ _ hMV φ) π
        exact hxy (hu.symm.trans (hEq.trans hv))
      choose M hMon hFin hMV φ hφ using hsep
      let U : Cx × Cy → Set (FreeProfiniteMonoid (Fin n) × FreeProfiniteMonoid (Fin n)) :=
        fun z ↦
          ((FreeProfiniteMonoid.extendHom (φ z)) ⁻¹'
              {FreeProfiniteMonoid.extendHom (φ z) z.1.1}) ×ˢ
          ((FreeProfiniteMonoid.extendHom (φ z)) ⁻¹'
              {FreeProfiniteMonoid.extendHom (φ z) z.2.1})
      have hUopen : ∀ z : Cx × Cy, IsOpen (U z) := fun z ↦ by
        let _ : TopologicalSpace (M z) := ⊥
        have _ : DiscreteTopology (M z) := ⟨rfl⟩
        exact ((isOpen_discrete _).preimage
            (FreeProfiniteMonoid.continuous_extendHom (φ z))).prod
          ((isOpen_discrete _).preimage (FreeProfiniteMonoid.continuous_extendHom (φ z)))
      have hcov : Cx ×ˢ Cy ⊆ ⋃ z : Cx × Cy, U z := fun ⟨u, v⟩ ⟨hu, hv⟩ ↦
        mem_iUnion.mpr ⟨(⟨u, hu⟩, ⟨v, hv⟩), ⟨rfl, rfl⟩⟩
      obtain ⟨t, ht⟩ := (hCx.prod hCy).elim_finite_subcover U hUopen hcov
      let Mprod : Type := ∀ z : t, M z.1
      let _ : Monoid Mprod := Pi.monoid
      have _ : Finite Mprod := inferInstance
      let Φ : FreeMonoid (Fin n) →* Mprod := MonoidHom.pi fun z ↦ φ z.1
      refine ⟨Mprod, inferInstance, inferInstance, V.pi (fun z : t ↦ M z.1) (fun z ↦ hMV z.1),
        Φ, fun u v hu hv hEq ↦ ?_⟩
      obtain ⟨z, hzt, huz, hvz⟩ := mem_iUnion₂.mp (ht (show (u, v) ∈ Cx ×ˢ Cy from ⟨hu, hv⟩))
      have heval : ∀ w : FreeProfiniteMonoid (Fin n),
          FreeProfiniteMonoid.extendHom Φ w ⟨z, hzt⟩ =
            FreeProfiniteMonoid.extendHom (φ z) w := by
        let _ : TopologicalSpace (M z) := ⊥
        have _ : DiscreteTopology (M z) := ⟨rfl⟩
        let _ : TopologicalSpace Mprod := ⊥
        have _ : DiscreteTopology Mprod := ⟨rfl⟩
        have hfun : (fun w ↦ FreeProfiniteMonoid.extendHom Φ w ⟨z, hzt⟩) =
            FreeProfiniteMonoid.extendHom (φ z) :=
          FreeProfiniteMonoid.extendHom_unique (φ z)
            ((continuous_of_discreteTopology (f := fun p : Mprod ↦ p ⟨z, hzt⟩)).comp
              (FreeProfiniteMonoid.continuous_extendHom Φ))
            (fun w ↦ by rw [FreeProfiniteMonoid.extendHom_ofWord]; rfl)
        intro w
        exact congrFun hfun w
      have h1 : FreeProfiniteMonoid.extendHom (φ z) u =
          FreeProfiniteMonoid.extendHom (φ z) v := by
        rw [← heval u, ← heval v, hEq]
      have huz' : FreeProfiniteMonoid.extendHom (φ z) u =
          FreeProfiniteMonoid.extendHom (φ z) z.1.1 := huz
      have hvz' : FreeProfiniteMonoid.extendHom (φ z) v =
          FreeProfiniteMonoid.extendHom (φ z) z.2.1 := hvz
      exact hφ z (huz'.symm.trans (h1.trans hvz'))
    choose Mp hMonp hFinp hMVp φp hφp using hpair
    let Mtot : Type := ∀ p : {p : N × N // p.1 ≠ p.2}, Mp p
    let _ : Monoid Mtot := Pi.monoid
    have _ : Finite Mtot := inferInstance
    let Φtot : FreeMonoid (Fin n) →* Mtot := MonoidHom.pi φp
    have hMtot : V.mem Mtot := V.pi _ hMVp
    let Img : Submonoid Mtot := MonoidHom.mrange Φtot
    have _ : Finite Img := Subtype.finite
    have hImg : V.mem Img := V.of_injective Img.subtype Subtype.val_injective hMtot
    have hfac : ∀ w₁ w₂ : FreeMonoid (Fin n), Φtot w₁ = Φtot w₂ → π w₁ = π w₂ := by
      intro w₁ w₂ hEq
      by_contra hne
      let p : {p : N × N // p.1 ≠ p.2} := ⟨(π w₁, π w₂), hne⟩
      have h1 : FreeProfiniteMonoid.extendHom (φp p) (FreeProfiniteMonoid.ofWord w₁.toList) =
          φp p w₁ := by rw [FreeProfiniteMonoid.extendHom_ofWord, ofList_toList]
      have h2 : FreeProfiniteMonoid.extendHom (φp p) (FreeProfiniteMonoid.ofWord w₂.toList) =
          φp p w₂ := by rw [FreeProfiniteMonoid.extendHom_ofWord, ofList_toList]
      have h3 : φp p w₁ = φp p w₂ := congrFun hEq p
      have hπ1 : FreeProfiniteMonoid.extendHom π (FreeProfiniteMonoid.ofWord w₁.toList) = π w₁ := by
        rw [FreeProfiniteMonoid.extendHom_ofWord, ofList_toList]
      have hπ2 : FreeProfiniteMonoid.extendHom π (FreeProfiniteMonoid.ofWord w₂.toList) = π w₂ := by
        rw [FreeProfiniteMonoid.extendHom_ofWord, ofList_toList]
      exact hφp p _ _ hπ1 hπ2 (h1.trans (h3.trans h2.symm))
    let qFun : Img → N := fun m ↦ π (Classical.choose m.2)
    have hq_eq : ∀ w : FreeMonoid (Fin n), qFun (Φtot.mrangeRestrict w) = π w := fun w ↦
      hfac _ _ (Classical.choose_spec (Φtot.mrangeRestrict w).2)
    let q : Img →* N :=
      { toFun := qFun
        map_one' := by rw [← map_one Φtot.mrangeRestrict, hq_eq, map_one]
        map_mul' := fun m₁ m₂ ↦ by
          obtain ⟨w₁, hw₁⟩ := m₁.2
          obtain ⟨w₂, hw₂⟩ := m₂.2
          have hm₁ : m₁ = Φtot.mrangeRestrict w₁ := Subtype.ext hw₁.symm
          have hm₂ : m₂ = Φtot.mrangeRestrict w₂ := Subtype.ext hw₂.symm
          rw [hm₁, hm₂, ← map_mul Φtot.mrangeRestrict, hq_eq, map_mul, hq_eq, hq_eq] }
    refine V.of_surjective q (fun x ↦ ?_) hImg
    obtain ⟨w, rfl⟩ := hπsurj x
    exact ⟨Φtot.mrangeRestrict w, hq_eq w⟩

/-- Reiterman's Theorem for varieties of regular languages (`paper_long.tex:473-475`):
every variety of regular languages `𝒱` is defined by the profinite identities satisfied by
its corresponding variety of finite monoids. -/
theorem reiterman_languageVariety (𝒱 : LanguageVariety) {A : Type} [Finite A]
    {L : Language A} [Finite (Language.SyntacticMonoid L)] :
    L ∈ 𝒱.langs A ↔
      ∀ (n : ℕ) (u v : FreeProfiniteMonoid (Fin n)),
        VarietySatisfiesProfiniteId 𝒱 u v →
        MonoidSatisfiesProfiniteId (Language.SyntacticMonoid L) u v := by
  let V := languagesToMonoids 𝒱
  have h𝒱 : monoidsToLanguages V = 𝒱 := monoidsToLanguages_languagesToMonoids 𝒱
  constructor
  · intro hL n u v hVuv
    have hSyn : V.mem (Language.SyntacticMonoid L) :=
      syntacticMonoid_mem_languagesToMonoids 𝒱 hL
    have hVuv' : VarietySatisfiesProfiniteId (monoidsToLanguages V) u v := by rwa [h𝒱]
    exact (varietySatisfiesProfiniteId_iff V u v).mp hVuv' _ hSyn
  · intro hSynId
    have hSyn : V.mem (Language.SyntacticMonoid L) := by
      rw [reiterman_monoidVariety V]
      intro n u v hVuv
      apply hSynId n u v
      rw [← h𝒱]
      exact (varietySatisfiesProfiniteId_iff V u v).mpr hVuv
    rw [← h𝒱]
    refine mem_monoidsToLanguages_langs.mpr (FiniteMonoidVariety.recognizedBy_iff.mpr ?_)
    refine ⟨Language.SyntacticMonoid L, inferInstance, inferInstance, hSyn,
      Language.homSyntacticMonoid L,
      (Language.homSyntacticMonoid L ∘ ofList) '' L, ?_⟩
    ext w
    constructor
    · rintro ⟨u, hu, heq⟩
      simp only [Function.comp_apply] at heq
      rw [Language.homSyntacticMonoid_iff_myhillCongruence] at heq
      have hspec := heq [] []
      simp only [List.nil_append, List.append_nil] at hspec
      exact hspec.mp hu
    · intro hw
      exact ⟨w, hw, rfl⟩

/-- The sequence `n ↦ (ofWord w) ^ n!` is Cauchy in `FreeProfiniteMonoid A`. -/
theorem cauchySeq_pow_factorial {A : Type} (w : List A) :
    CauchySeq (fun n : ℕ ↦ (FreeProfiniteMonoid.ofWord w) ^ n.factorial) := by
  classical
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (2 : ℝ)⁻¹ ^ (k + 1) < ε := by
    have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹)
      (by norm_num : (2 : ℝ)⁻¹ < 1)
    obtain ⟨k, hk⟩ := Metric.tendsto_atTop.mp ht ε hε
    have hk1 := hk (k + 1) (Nat.le_succ k)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hk1
    exact ⟨k, hk1⟩
  refine ⟨k, fun m hm n hn ↦ ?_⟩
  rw [FreeProfiniteMonoid.ofWord_pow, FreeProfiniteMonoid.ofWord_pow,
    UniformSpace.Completion.dist_eq]
  have hle : dist (ProfiniteWordSpace.mk ((ofList w) ^ m.factorial))
      (ProfiniteWordSpace.mk ((ofList w) ^ n.factorial)) ≤ (2 : ℝ)⁻¹ ^ (k + 1) := by
    apply ProfiniteWordSpace.dist_le_of_forall_hom_eq
    intro M _ _ hcard φ
    have h1 := (pow_factorial_const_of_finite (φ (ofList w))).1 m (hcard.trans hm)
    have h2 := (pow_factorial_const_of_finite (φ (ofList w))).1 n (hcard.trans hn)
    rw [map_pow, map_pow, h1, h2]
  exact hle.trans_lt hk

/-- The profinite ω-power `w^ω = lim_{n → ∞} w^{n!}` in `FreeProfiniteMonoid A`
(`paper_long.tex:432, 728`). -/
noncomputable def profiniteOmega {A : Type} (w : List A) : FreeProfiniteMonoid A :=
  Classical.choose (cauchySeq_tendsto_of_complete (cauchySeq_pow_factorial w))

/-- `(ofWord w) ^ n!` converges to `profiniteOmega w`. -/
theorem tendsto_profiniteOmega {A : Type} (w : List A) :
    Tendsto (fun n : ℕ ↦ (FreeProfiniteMonoid.ofWord w) ^ n.factorial)
      atTop (𝓝 (profiniteOmega w)) :=
  Classical.choose_spec (cauchySeq_tendsto_of_complete (cauchySeq_pow_factorial w))

/-- Image of `profiniteOmega w` under `extendHom φ` into a finite monoid `M`. -/
theorem extendHom_profiniteOmega {A M : Type} [Monoid M] [Fintype M]
    (φ : FreeMonoid A →* M) (w : List A) :
    FreeProfiniteMonoid.extendHom φ (profiniteOmega w) =
      (φ (ofList w)) ^ (Fintype.card M).factorial := by
  let _ : TopologicalSpace M := ⊥
  have _ : DiscreteTopology M := ⟨rfl⟩
  have ht : Tendsto (fun n : ℕ ↦ FreeProfiniteMonoid.extendHom φ
      ((FreeProfiniteMonoid.ofWord w) ^ n.factorial))
      atTop (𝓝 (FreeProfiniteMonoid.extendHom φ (profiniteOmega w))) :=
    (FreeProfiniteMonoid.continuous_extendHom φ).continuousAt.tendsto.comp
      (tendsto_profiniteOmega w)
  have hev : ∀ᶠ n : ℕ in atTop, FreeProfiniteMonoid.extendHom φ
      ((FreeProfiniteMonoid.ofWord w) ^ n.factorial) =
      FreeProfiniteMonoid.extendHom φ (profiniteOmega w) :=
    ht.eventually
      ((isOpen_discrete {FreeProfiniteMonoid.extendHom φ (profiniteOmega w)}).mem_nhds rfl)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
  let m := max N (Fintype.card M)
  have hm1 := hN m (le_max_left _ _)
  rw [map_pow, FreeProfiniteMonoid.extendHom_ofWord] at hm1
  rw [← hm1]
  exact (pow_factorial_const_of_finite (φ (ofList w))).1 m (le_max_right _ _)

/-- Membership of a regular language `L` in `profiniteOmega w` (`paper_long.tex:432, 728`):
`L ∈ w^ω` iff `(List.replicate n! w).flatten ∈ L` for all sufficiently large `n`. -/
theorem mem_toStoneReg_profiniteOmega {A : Type} [Finite A] (w : List A)
    {L : Set (List A)} (hreg : Language.IsRegular L) :
    L ∈ FreeProfiniteMonoid.toStoneReg (profiniteOmega w) ↔
      ∃ n₀ : ℕ, ∀ n ≥ n₀, (List.replicate n.factorial w).flatten ∈ L := by
  have hrep : ∀ k : ℕ, (FreeProfiniteMonoid.ofWord w) ^ k =
      FreeProfiniteMonoid.ofWord (List.replicate k w).flatten := by
    intro k
    induction k with
    | zero =>
      rw [pow_zero, List.replicate_zero, List.flatten_nil, FreeProfiniteMonoid.ofWord_nil]
    | succ k ih =>
      rw [pow_succ', ih, List.replicate_succ, List.flatten_cons, FreeProfiniteMonoid.ofWord_append]
  have hclopen := (FreeProfiniteMonoid.isRegular_iff_isClopen_closure L).mp hreg
  constructor
  · intro hL
    have hu : profiniteOmega w ∈ closure (FreeProfiniteMonoid.ofWord '' L) :=
      (FreeProfiniteMonoid.mem_toStoneReg.mp hL).2
    have hev := (tendsto_profiniteOmega w) (hclopen.isOpen.mem_nhds hu)
    obtain ⟨n₀, hn₀⟩ := Filter.eventually_atTop.mp hev
    refine ⟨n₀, fun n hn ↦ ?_⟩
    have hmem : FreeProfiniteMonoid.ofWord (List.replicate n.factorial w).flatten ∈
        closure (FreeProfiniteMonoid.ofWord '' L) := by
      rw [← hrep]
      exact hn₀ n hn
    exact (FreeProfiniteMonoid.preimage_ofWord_closure L).subset hmem
  · rintro ⟨n₀, hn₀⟩
    refine FreeProfiniteMonoid.mem_toStoneReg.mpr ⟨hreg, ?_⟩
    exact hclopen.isClosed.mem_of_tendsto (tendsto_profiniteOmega w)
      (Filter.eventually_atTop.mpr ⟨n₀, fun n hn ↦ by
        rw [hrep]
        exact subset_closure ⟨_, hn₀ n hn, rfl⟩⟩)

/-- `varJ1` satisfies `[110 = 100]` (`paper_long.tex:736, 766`). -/
theorem varJ1_satisfies_110_eq_100 :
    VarietySatisfiesProfiniteId (monoidsToLanguages varJ1)
      (FreeProfiniteMonoid.ofWord [true, true, false])
      (FreeProfiniteMonoid.ofWord [true, false, false]) := by
  rw [varietySatisfiesProfiniteId_iff]
  intro M _ _ hM φ
  have hM' := mem_varJ1_iff.mp hM
  rw [FreeProfiniteMonoid.extendHom_ofWord, FreeProfiniteMonoid.extendHom_ofWord]
  have h1 : ofList [true, true, false] = of true * of true * of false := by simp [mul_assoc]
  have h2 : ofList [true, false, false] = of true * (of false * of false) := by simp
  rw [h1, h2, map_mul, map_mul, map_mul, map_mul]
  have ht : φ (of true) * φ (of true) = φ (of true) := by simpa [sq] using hM'.2 (φ (of true))
  have hf : φ (of false) * φ (of false) = φ (of false) := by simpa [sq] using hM'.2 (φ (of false))
  rw [ht, hf]

/-- `varGCom` satisfies `[0^ω = 1^ω]` (`paper_long.tex:738, 753`). -/
theorem varGCom_satisfies_zeroOmega_eq_oneOmega :
    VarietySatisfiesProfiniteId (monoidsToLanguages varGCom)
      (profiniteOmega [false]) (profiniteOmega [true]) := by
  classical
  rw [varietySatisfiesProfiniteId_iff]
  intro M _ _ hM φ
  have hM' := mem_varGCom_iff.mp hM
  have _ : Fintype M := Fintype.ofFinite M
  rw [extendHom_profiniteOmega, extendHom_profiniteOmega]
  have hone : ∀ x : M, x ^ (Fintype.card M).factorial = 1 := fun x ↦ by
    obtain ⟨y, hy⟩ := hM'.2 x
    have hidem := (pow_factorial_const_of_finite x).2
    have hxy : x ^ (Fintype.card M).factorial * y ^ (Fintype.card M).factorial = 1 := by
      clear hidem
      induction (Fintype.card M).factorial with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, pow_succ]
        calc
          x ^ k * x * (y ^ k * y) = (x ^ k * y ^ k) * (x * y) := by
            simp only [mul_assoc]
            congr 1
            rw [← mul_assoc x, hM'.1 x (y ^ k), mul_assoc]
          _ = 1 * 1 := by rw [ih, hy]
          _ = 1 := one_mul 1
    calc
      x ^ (Fintype.card M).factorial = x ^ (Fintype.card M).factorial * 1 := (mul_one _).symm
      _ = x ^ (Fintype.card M).factorial *
            (x ^ (Fintype.card M).factorial * y ^ (Fintype.card M).factorial) := by rw [hxy]
      _ = (x ^ (Fintype.card M).factorial * x ^ (Fintype.card M).factorial) *
            y ^ (Fintype.card M).factorial := (mul_assoc _ _ _).symm
      _ = x ^ (Fintype.card M).factorial * y ^ (Fintype.card M).factorial := by rw [hidem]
      _ = 1 := hxy
  rw [hone, hone]

end ProfiniteIdentities

end Papers.arxiv_1510_04849
