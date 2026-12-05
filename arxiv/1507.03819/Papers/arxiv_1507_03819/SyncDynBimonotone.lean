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

public import Papers.arxiv_1507_03819.IdentityAndConvexity
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bimonotone Surface Equivalence for Synchronous Dynamic Matchings (`sec:dyn`)

This module establishes the density and perturbation equivalence between continuous families of
bimonotone paths (`SyncDynBimonotone`) and time-preserving homeomorphisms (`SyncDynMatching`) for
Section 4 (`main.tex:370–410`, Footnote 1) of Buchin–Ophelders–Speckmann (`arXiv:1507.03819`).

## Main results

* `syncDyn_fst_zero`, `syncDyn_fst_end`: boundary behavior of `SyncDynMatching.toHomeomorph`.
* `SyncDynBimonotone.exists_perturb_pair`, `SyncDynBimonotone.exists_matching_close`:
  perturbing any continuous family of bimonotone paths into a `SyncDynMatching` with cost
  arbitrarily close to `bimonotoneSyncDynCost`.
* `exists_bimonotone_le_matchingCost`, `syncDynFrechetDist_eq_bimonotone`:
  `syncDynFrechetDist A B` equals the infimum of `bimonotoneSyncDynCost A B Γ`.
-/

public section

namespace Papers.arxiv_1507_03819

private def clampIccBim (N : ℕ) (x : ℝ) : ParamIcc N :=
  ⟨max 0 (min (N : ℝ) x), le_max_left _ _, max_le (Nat.cast_nonneg N) (min_le_left _ _)⟩

private theorem continuous_clampIccBim (N : ℕ) : Continuous (clampIccBim N) :=
  Continuous.subtype_mk (continuous_const.max (continuous_const.min continuous_id)) _

private theorem clampIccBim_eq {N : ℕ} (x : ParamIcc N) : clampIccBim N x.1 = x := by
  apply Subtype.ext
  change max 0 (min (N : ℝ) x.1) = x.1
  rw [min_eq_right x.2.2, max_eq_right x.2.1]

/-- First coordinate of a `SyncDynMatching` sends `0` to `0` at every timestamp. -/
theorem syncDyn_fst_zero {P Q T : ℕ} (μ : SyncDynMatching P Q T) (t : ParamIcc T) :
    (μ.toHomeomorph (paramZero P, t)).1 = paramZero Q := by
  obtain ⟨⟨p, t'⟩, hpt⟩ := μ.toHomeomorph.surjective (paramZero Q, t)
  have ht : t' = t := by simpa [μ.snd_eq] using congrArg Prod.snd hpt
  subst t'
  have hfst : (μ.toHomeomorph (p, t)).1 = paramZero Q := congrArg Prod.fst hpt
  have hle : (μ.toHomeomorph (paramZero P, t)).1.1 ≤ (paramZero Q).1 := by
    rw [← hfst]
    exact (μ.strictMono_fst t).monotone (show paramZero P ≤ p by
      change (paramZero P).1 ≤ p.1; rw [paramZero_val]; exact p.2.1)
  apply Subtype.ext
  exact le_antisymm hle (by rw [paramZero_val]; exact (μ.toHomeomorph (paramZero P, t)).1.2.1)

/-- First coordinate of a `SyncDynMatching` sends `P` to `Q` at every timestamp. -/
theorem syncDyn_fst_end {P Q T : ℕ} (μ : SyncDynMatching P Q T) (t : ParamIcc T) :
    (μ.toHomeomorph (paramEnd P, t)).1 = paramEnd Q := by
  obtain ⟨⟨p, t'⟩, hpt⟩ := μ.toHomeomorph.surjective (paramEnd Q, t)
  have ht : t' = t := by simpa [μ.snd_eq] using congrArg Prod.snd hpt
  subst t'
  have hfst : (μ.toHomeomorph (p, t)).1 = paramEnd Q := congrArg Prod.fst hpt
  have hge : (paramEnd Q).1 ≤ (μ.toHomeomorph (paramEnd P, t)).1.1 := by
    rw [← hfst]
    exact (μ.strictMono_fst t).monotone (show p ≤ paramEnd P by
      change p.1 ≤ (paramEnd P).1; rw [paramEnd_val]; exact p.2.2)
  apply Subtype.ext
  exact le_antisymm (by rw [paramEnd_val]; exact (μ.toHomeomorph (paramEnd P, t)).1.2.2) hge

/-- Perturb a continuous family `f : ParamIcc 1 × ParamIcc T → ℝ` by `θ ∈ (0, 1)` into a
time-preserving homeomorphism `(ParamIcc 1 × ParamIcc T) ≃ₜ (ParamIcc N × ParamIcc T)`. -/
private noncomputable def perturbSyncHomeo {N T : ℕ} (hN : 0 < N) {θ : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (f : ParamIcc 1 × ParamIcc T → ℝ)
    (hf_cont : Continuous f) (hf_mono : ∀ t, Monotone (fun s => f (s, t)))
    (hf_zero : ∀ t, f (paramZero 1, t) = 0) (hf_one : ∀ t, f (paramEnd 1, t) = N) :
    (ParamIcc 1 × ParamIcc T) ≃ₜ (ParamIcc N × ParamIcc T) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have h1θ : 0 ≤ 1 - θ := by linarith
  have hθN : 0 < θ * (N : ℝ) := mul_pos hθ0 hNpos
  have hf_mem : ∀ s t, f (s, t) ∈ Set.Icc (0 : ℝ) N := fun s t =>
    ⟨hf_zero t ▸ hf_mono t (show paramZero 1 ≤ s by
        change (paramZero 1).1 ≤ s.1; rw [paramZero_val]; exact s.2.1),
     hf_one t ▸ hf_mono t (show s ≤ paramEnd 1 by
        change s.1 ≤ (paramEnd 1).1; rw [paramEnd_val]; exact s.2.2)⟩
  let gVal : ParamIcc 1 × ParamIcc T → ℝ := fun x =>
    (1 - θ) * f x + θ * ((N : ℝ) * x.1.1)
  have hg_mem : ∀ x, gVal x ∈ Set.Icc (0 : ℝ) N := fun x => by
    have hfx := hf_mem x.1 x.2
    have hx1 : x.1.1 ≤ 1 := by simpa using x.1.2.2
    dsimp only [gVal]
    exact ⟨by nlinarith [hfx.1, x.1.2.1], by nlinarith [hfx.2, hx1]⟩
  have hg_strict : ∀ t, StrictMono (fun s => gVal (s, t)) := fun t s₁ s₂ hlt => by
    dsimp only [gVal]
    have hm : f (s₁, t) ≤ f (s₂, t) := hf_mono t hlt.le
    have hlt' : (s₁ : ℝ) < (s₂ : ℝ) := hlt
    have hmul : θ * ((N : ℝ) * s₁.1) < θ * ((N : ℝ) * s₂.1) := by
      have : θ * ((N : ℝ) * s₁.1) = (θ * (N : ℝ)) * s₁.1 := by ring
      have : θ * ((N : ℝ) * s₂.1) = (θ * (N : ℝ)) * s₂.1 := by ring
      nlinarith
    nlinarith
  let gMap : ParamIcc 1 × ParamIcc T → ParamIcc N × ParamIcc T :=
    fun x => (⟨gVal x, hg_mem x⟩, x.2)
  have hg_cont : Continuous gMap :=
    (Continuous.subtype_mk
      ((continuous_const.mul hf_cont).add
        (continuous_const.mul (continuous_const.mul
          (continuous_subtype_val.comp continuous_fst)))) _).prodMk continuous_snd
  have hg_bij : Function.Bijective gMap := by
    constructor
    · rintro ⟨s₁, t₁⟩ ⟨s₂, t₂⟩ h
      have ht : t₁ = t₂ := congrArg Prod.snd h
      subst ht
      have hval : gVal (s₁, t₁) = gVal (s₂, t₁) :=
        congrArg (fun p : ParamIcc N × ParamIcc T => p.1.1) h
      exact Prod.ext ((hg_strict t₁).injective hval) rfl
    · rintro ⟨p, t⟩
      let h : ℝ → ℝ := fun r => gVal (clampIccBim 1 r, t)
      have hh_cont : Continuous h :=
        ((continuous_const.mul (hf_cont.comp
          ((continuous_clampIccBim 1).prodMk continuous_const))).add
          (continuous_const.mul (continuous_const.mul
            (continuous_subtype_val.comp (continuous_clampIccBim 1)))))
      have hh0 : h 0 = 0 := by
        have hc : clampIccBim 1 0 = paramZero 1 := by
          simpa [paramZero_val] using clampIccBim_eq (paramZero 1)
        dsimp only [h, gVal]; rw [hc, hf_zero, paramZero_val]; ring
      have hh1 : h 1 = N := by
        have hc : clampIccBim 1 1 = paramEnd 1 := by
          simpa [paramEnd_val] using clampIccBim_eq (paramEnd 1)
        dsimp only [h, gVal]; rw [hc, hf_one, paramEnd_val]; ring
      have hp_mem : p.1 ∈ Set.Icc (h 0) (h 1) := by rw [hh0, hh1]; exact p.2
      obtain ⟨r, hr, hhr⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1)
        hh_cont.continuousOn hp_mem
      let s : ParamIcc 1 := ⟨r, hr.1, by simpa using hr.2⟩
      have hcs : clampIccBim 1 r = s := clampIccBim_eq s
      refine ⟨(s, t), Prod.ext (Subtype.ext ?_) rfl⟩
      simpa [gMap, h, hcs] using hhr
  exact hg_cont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective gMap hg_bij)

/-- Perturbing a `SyncDynBimonotone` by `θ ∈ (0, 1)` yields a `SyncDynMatching` within
`θ * P` and `θ * Q` of `(Γ.fst, Γ.snd)`. -/
theorem SyncDynBimonotone.exists_perturb_pair {P Q T : ℕ} (hP : 0 < P) (hQ : 0 < Q)
    (Γ : SyncDynBimonotone P Q T) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ∃ μ : SyncDynMatching P Q T, ∀ (p : ParamIcc P) (t : ParamIcc T), ∃ s : ParamIcc 1,
      |p.1 - Γ.fst (s, t)| ≤ θ * P ∧ |(μ.toHomeomorph (p, t)).1.1 - Γ.snd (s, t)| ≤ θ * Q := by
  let eα := perturbSyncHomeo hP hθ0 hθ1 Γ.fst Γ.fst_continuous Γ.mono_fst Γ.fst_zero Γ.fst_one
  let eβ := perturbSyncHomeo hQ hθ0 hθ1 Γ.snd Γ.snd_continuous Γ.mono_snd Γ.snd_zero Γ.snd_one
  have heα_val : ∀ s t, (eα (s, t)).1.1 = (1 - θ) * Γ.fst (s, t) + θ * ((P : ℝ) * s.1) ∧
      (eα (s, t)).2 = t := fun s t => ⟨rfl, rfl⟩
  have heβ_val : ∀ s t, (eβ (s, t)).1.1 = (1 - θ) * Γ.snd (s, t) + θ * ((Q : ℝ) * s.1) ∧
      (eβ (s, t)).2 = t := fun s t => ⟨rfl, rfl⟩
  have heα_symm_snd : ∀ p t, (eα.symm (p, t)).2 = t := fun p t => by
    have h := (heα_val (eα.symm (p, t)).1 (eα.symm (p, t)).2).2
    have happ : eα (eα.symm (p, t)) = (p, t) := eα.apply_symm_apply (p, t)
    simpa [happ] using h.symm
  have hθP : 0 < θ * (P : ℝ) := mul_pos hθ0 (Nat.cast_pos.mpr hP)
  have hθQ : 0 < θ * (Q : ℝ) := mul_pos hθ0 (Nat.cast_pos.mpr hQ)
  have heα_strict : ∀ t s₁ s₂, s₁ < s₂ → (eα (s₁, t)).1 < (eα (s₂, t)).1 := fun t s₁ s₂ hlt => by
    change (eα (s₁, t)).1.1 < (eα (s₂, t)).1.1
    rw [(heα_val s₁ t).1, (heα_val s₂ t).1]
    have hm := Γ.mono_fst t hlt.le
    have hlt' : (s₁ : ℝ) < (s₂ : ℝ) := hlt
    have hmul : θ * ((P : ℝ) * s₁.1) < θ * ((P : ℝ) * s₂.1) := by
      have : θ * ((P : ℝ) * s₁.1) = (θ * (P : ℝ)) * s₁.1 := by ring
      have : θ * ((P : ℝ) * s₂.1) = (θ * (P : ℝ)) * s₂.1 := by ring
      nlinarith
    nlinarith
  have heβ_strict : ∀ t s₁ s₂, s₁ < s₂ → (eβ (s₁, t)).1 < (eβ (s₂, t)).1 := fun t s₁ s₂ hlt => by
    change (eβ (s₁, t)).1.1 < (eβ (s₂, t)).1.1
    rw [(heβ_val s₁ t).1, (heβ_val s₂ t).1]
    have hm := Γ.mono_snd t hlt.le
    have hlt' : (s₁ : ℝ) < (s₂ : ℝ) := hlt
    have hmul : θ * ((Q : ℝ) * s₁.1) < θ * ((Q : ℝ) * s₂.1) := by
      have : θ * ((Q : ℝ) * s₁.1) = (θ * (Q : ℝ)) * s₁.1 := by ring
      have : θ * ((Q : ℝ) * s₂.1) = (θ * (Q : ℝ)) * s₂.1 := by ring
      nlinarith
    nlinarith
  let μ : SyncDynMatching P Q T :=
    { toHomeomorph := eα.symm.trans eβ
      snd_eq := fun p t => by
        change (eβ (eα.symm (p, t))).2 = t
        rw [(heβ_val _ _).2, heα_symm_snd]
      strictMono_fst := fun t p₁ p₂ hlt => by
        change (eβ (eα.symm (p₁, t))).1 < (eβ (eα.symm (p₂, t))).1
        set s₁ := (eα.symm (p₁, t)).1
        set s₂ := (eα.symm (p₂, t)).1
        have h1 : eα.symm (p₁, t) = (s₁, t) := Prod.ext rfl (heα_symm_snd p₁ t)
        have h2 : eα.symm (p₂, t) = (s₂, t) := Prod.ext rfl (heα_symm_snd p₂ t)
        rw [h1, h2]
        refine heβ_strict t s₁ s₂ ?_
        by_contra hge; push Not at hge
        have hp1 : (eα (s₁, t)).1 = p₁ := by
          have := congrArg Prod.fst (eα.apply_symm_apply (p₁, t)); rwa [h1] at this
        have hp2 : (eα (s₂, t)).1 = p₂ := by
          have := congrArg Prod.fst (eα.apply_symm_apply (p₂, t)); rwa [h2] at this
        rcases eq_or_lt_of_le hge with heq | hlt'
        · rw [heq] at hp2; exact hlt.ne (hp1.symm.trans hp2)
        · exact not_lt_of_gt (heα_strict t s₂ s₁ hlt') (by rwa [hp1, hp2]) }
  refine ⟨μ, fun p t => ?_⟩
  set s := (eα.symm (p, t)).1
  have hs_eq : eα.symm (p, t) = (s, t) := Prod.ext rfl (heα_symm_snd p t)
  have hs1 : s.1 ≤ 1 := by simpa using s.2.2
  refine ⟨s, ?_, ?_⟩
  · have hp : p.1 = (eα (s, t)).1.1 := by
      have := congrArg (fun q : ParamIcc P × ParamIcc T => q.1.1) (eα.apply_symm_apply (p, t))
      rw [hs_eq] at this; exact this.symm
    rw [hp, (heα_val s t).1]
    have hdiff : (1 - θ) * Γ.fst (s, t) + θ * ((P : ℝ) * s.1) - Γ.fst (s, t) =
        θ * ((P : ℝ) * s.1 - Γ.fst (s, t)) := by ring
    rw [hdiff, abs_mul, abs_of_pos hθ0]
    have hf := Γ.fst_mem s t
    have hbd : |(P : ℝ) * s.1 - Γ.fst (s, t)| ≤ (P : ℝ) :=
      abs_le.mpr ⟨by nlinarith [s.2.1, hf.2, Nat.cast_nonneg (α := ℝ) P],
        by nlinarith [hs1, hf.1, Nat.cast_nonneg (α := ℝ) P]⟩
    exact mul_le_mul_of_nonneg_left hbd hθ0.le
  · have hq : (μ.toHomeomorph (p, t)).1.1 = (eβ (s, t)).1.1 := by
      change (eβ (eα.symm (p, t))).1.1 = (eβ (s, t)).1.1; rw [hs_eq]
    rw [hq, (heβ_val s t).1]
    have hdiff : (1 - θ) * Γ.snd (s, t) + θ * ((Q : ℝ) * s.1) - Γ.snd (s, t) =
        θ * ((Q : ℝ) * s.1 - Γ.snd (s, t)) := by ring
    rw [hdiff, abs_mul, abs_of_pos hθ0]
    have hf := Γ.snd_mem s t
    have hbd : |(Q : ℝ) * s.1 - Γ.snd (s, t)| ≤ (Q : ℝ) :=
      abs_le.mpr ⟨by nlinarith [s.2.1, hf.2, Nat.cast_nonneg (α := ℝ) Q],
        by nlinarith [hs1, hf.1, Nat.cast_nonneg (α := ℝ) Q]⟩
    exact mul_le_mul_of_nonneg_left hbd hθ0.le

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- Perturbing a `SyncDynBimonotone` yields a `SyncDynMatching` with cost within `ε + η`. -/
theorem SyncDynBimonotone.exists_matching_close {P Q T : ℕ} (hP : 0 < P) (hQ : 0 < Q)
    (A : QuadMesh P T E) (B : QuadMesh Q T E) (Γ : SyncDynBimonotone P Q T)
    {ε η : ℝ} (hΓ : bimonotoneSyncDynCost A B Γ ≤ ε) (hη : 0 < η) :
    ∃ μ : SyncDynMatching P Q T, matchingCost A B μ.toHomeomorph ≤ ε + η := by
  obtain ⟨δA, hδA_pos, hδA⟩ := A.exists_uniform_delta (half_pos hη)
  obtain ⟨δB, hδB_pos, hδB⟩ := B.exists_uniform_delta (half_pos hη)
  set δ := min δA δB
  have hδ_pos : 0 < δ := lt_min hδA_pos hδB_pos
  set M := max (P : ℝ) (Q : ℝ)
  have hM_pos : 0 < M := lt_of_lt_of_le (Nat.cast_pos.mpr hP) (le_max_left _ _)
  set θ := min (1 / 2) (δ / (2 * M))
  have hθ0 : 0 < θ := lt_min (by norm_num) (div_pos hδ_pos (by positivity))
  have hθ1 : θ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hθM : θ * M < δ := by
    have h1 : θ ≤ δ / (2 * M) := min_le_right _ _
    have h2 : θ * M ≤ δ / 2 := by
      calc θ * M ≤ (δ / (2 * M)) * M := mul_le_mul_of_nonneg_right h1 hM_pos.le
        _ = δ / 2 := by field_simp [hM_pos.ne']
    linarith
  obtain ⟨μ, hμ⟩ := Γ.exists_perturb_pair hP hQ hθ0 hθ1
  refine ⟨μ, (matchingCost_le_iff A B μ.toHomeomorph.continuous).mpr fun ⟨p, t⟩ => ?_⟩
  obtain ⟨s, hsP, hsQ⟩ := hμ p t
  rw [μ.snd_eq p t]
  have hdP : |p.1 - Γ.fst (s, t)| < δA :=
    lt_of_le_of_lt (hsP.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) hθ0.le))
      (lt_of_lt_of_le hθM (min_le_left _ _))
  have hdQ : |(μ.toHomeomorph (p, t)).1.1 - Γ.snd (s, t)| < δB :=
    lt_of_le_of_lt (hsQ.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) hθ0.le))
      (lt_of_lt_of_le hθM (min_le_right _ _))
  exact norm_sub_le_of_perturb
    (hδA p.1 (Γ.fst (s, t)) p.2 (Γ.fst_mem s t) t.1 t.1 t.2 t.2 hdP (by simpa using hδA_pos))
    (hδB (μ.toHomeomorph (p, t)).1.1 (Γ.snd (s, t)) (μ.toHomeomorph (p, t)).1.2 (Γ.snd_mem s t)
      t.1 t.1 t.2 t.2 hdQ (by simpa using hδB_pos))
    ((bimonotoneSyncDynCost_le_iff A B Γ).mp hΓ s t)

/-- Any `SyncDynMatching` induces a `SyncDynBimonotone` with `bimonotoneSyncDynCost ≤ matchingCost`.
-/
theorem exists_bimonotone_le_matchingCost {P Q T : ℕ} (A : QuadMesh P T E) (B : QuadMesh Q T E)
    (μ : SyncDynMatching P Q T) :
    ∃ Γ : SyncDynBimonotone P Q T,
      bimonotoneSyncDynCost A B Γ ≤ matchingCost A B μ.toHomeomorph := by
  let pOf : ParamIcc 1 → ParamIcc P := fun s =>
    ⟨(P : ℝ) * s.1, mul_nonneg (Nat.cast_nonneg P) s.2.1,
      by simpa using mul_le_mul_of_nonneg_left s.2.2 (Nat.cast_nonneg P)⟩
  have hp_cont : Continuous pOf :=
    Continuous.subtype_mk (continuous_const.mul continuous_subtype_val) _
  let Γ : SyncDynBimonotone P Q T :=
    { fst := fun x => (P : ℝ) * x.1.1
      snd := fun x => (μ.toHomeomorph (pOf x.1, x.2)).1.1
      fst_continuous := continuous_const.mul (continuous_subtype_val.comp continuous_fst)
      snd_continuous := continuous_subtype_val.comp (continuous_fst.comp
        (μ.toHomeomorph.continuous.comp ((hp_cont.comp continuous_fst).prodMk continuous_snd)))
      mono_fst := fun _ _ _ h => mul_le_mul_of_nonneg_left h (Nat.cast_nonneg P)
      mono_snd := fun t _ _ h =>
        (μ.strictMono_fst t).monotone (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg P))
      fst_zero := fun _ => by simp
      snd_zero := fun t => by
        have h0 : pOf (paramZero 1) = paramZero P := Subtype.ext (by simp [pOf])
        rw [h0, syncDyn_fst_zero, paramZero_val]
      fst_one := fun _ => by simp
      snd_one := fun t => by
        have h1 : pOf (paramEnd 1) = paramEnd P := Subtype.ext (by simp [pOf])
        rw [h1, syncDyn_fst_end, paramEnd_val] }
  refine ⟨Γ, (bimonotoneSyncDynCost_le_iff A B Γ).mpr fun s t => ?_⟩
  have h := norm_sub_le_matchingCost A B μ.toHomeomorph.continuous (pOf s, t)
  rw [μ.snd_eq (pOf s) t] at h
  exact h

/-- `syncDynFrechetDist` equals the infimum of costs over `SyncDynBimonotone` surfaces. -/
theorem syncDynFrechetDist_eq_bimonotone {P Q T : ℕ} (hP : 0 < P) (hQ : 0 < Q)
    (A : QuadMesh P T E) (B : QuadMesh Q T E) :
    syncDynFrechetDist A B =
      sInf (Set.range fun Γ : SyncDynBimonotone P Q T => bimonotoneSyncDynCost A B Γ) := by
  have hne_bim : (Set.range fun Γ : SyncDynBimonotone P Q T =>
      bimonotoneSyncDynCost A B Γ).Nonempty :=
    ⟨_, ⟨SyncDynBimonotone.ofSyncDynMatching
      (SyncDynMatching.ofMonoHomeomorph T (MonoHomeomorph.linear hP hQ)), rfl⟩⟩
  have hbdd_bim : BddBelow (Set.range fun Γ : SyncDynBimonotone P Q T =>
      bimonotoneSyncDynCost A B Γ) := by
    refine ⟨0, fun _ ⟨Γ, hΓ⟩ => hΓ ▸ ?_⟩
    exact le_trans (norm_nonneg _)
      ((bimonotoneSyncDynCost_le_iff A B Γ).mp le_rfl (paramZero 1) (paramZero T))
  apply le_antisymm
  · refine le_csInf hne_bim ?_
    rintro _ ⟨Γ, rfl⟩
    refine le_of_forall_pos_le_add fun η hη => ?_
    obtain ⟨μ, hμ⟩ := Γ.exists_matching_close hP hQ A B le_rfl hη
    exact le_trans (syncDynFrechetDist_le A B μ) hμ
  · refine le_syncDynFrechetDist
      ⟨SyncDynMatching.ofMonoHomeomorph T (MonoHomeomorph.linear hP hQ)⟩ A B fun μ => ?_
    obtain ⟨Γ, hΓ⟩ := exists_bimonotone_le_matchingCost A B μ
    exact le_trans (csInf_le hbdd_bim ⟨Γ, rfl⟩) hΓ

end Papers.arxiv_1507_03819
