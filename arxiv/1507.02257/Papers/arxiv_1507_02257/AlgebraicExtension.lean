module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir V. Kisil, "Poincare Extension of
   Moebius Transformations", arXiv:1507.02257, https://arxiv.org/abs/1507.02257, DOI:
   https://doi.org/10.1080/17476933.2016.1250399. Original paper copyright (c) 2015 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1507_02257.AlignedTriples
public import Papers.arxiv_1507_02257.TripleDiscriminant
public import Papers.arxiv_1507_02257.CycleOrbits

import Mathlib.Tactic.Group

/-!
# Algebraic Poincaré Extension via Equivalence Classes of Aligned Triples

This module formalizes the five-step generalized algebraic Poincaré extension procedure of
Section 8 and the $H_\tau$-invariant interval family characterization (Lemma 16(1)) from
Vladimir V. Kisil, "Poincaré Extension of Möbius Transformations" (`arXiv:1507.02257`), under
standard Lean axioms:

1. Non-degenerate aligned triples `NonDegAlignedTriple`, diagonal $\mathrm{SL}(2, \mathbb{R})$
   action, canonical subgroups, reparametrization equivalence `tripleRel`, and `ExtendedSpacePoint`.
2. Unique EPH type `extendedPointType q ∈ {-1, 0, 1}`, $\mathrm{SL}(2, \mathbb{R})$ invariance,
   and `tripleDiscriminant` trichotomy on finite real endpoints.
3. Step 5 conjugation-order counterexample ($g^{-1} \iota_\tau g$ vs. $g \iota_\tau g^{-1}$),
   repaired $\tau$-isotropic matrix `extendedPointRep q`, and EPH normalizer classification.
4. Recovery of $H_\tau$ and `extendedPointType` from $I_{\tau, t}$ triples, plus joint EPH
   non-vacuity across all $\tau \in \{-1, 0, 1\}$.

## Main declarations

* `NonDegAlignedTriple`, `NonDegAlignedTriple.subgroup`, `tripleRel`, `tripleRel_iff_reparam`,
  `tripleSetoid`, `ExtendedSpacePoint`, `extendedPointSubgroup`: aligned triples, reparametrization
  equivalence, extended-space quotient, and associated one-parameter subgroup.
* `extendedPointType`, `extendedPointType_spec`, `extendedPointType_eq_iff`,
  `extendedPointType_smul`, `extendedPointType_ofReal_trichotomy`: EPH geometry type and
  discriminant sign trichotomy.
* `step5_conjugation_order_counterexample`, `conj_iotaMat_isTauIsotropic_and_invariant`,
  `extendedPointRep`, `normalizer_subgroupK_conj_iotaMat`, `normalizer_subgroupH_one_conj_iotaMat`,
  `normalizer_subgroupH_zero_conj_iotaMat_ray`: Step 5 counterexample, repaired $\tau$-isotropic
  representation, and EPH normalizer classification.
* `tripleOfAffineITauSet`, `tripleSubgroup_eq_subgroupH_of_mem_affineITauSet`,
  `eph_extended_space_nonvacuity`: $I_{\tau, t}$ subgroup bridge and joint EPH non-vacuity.

## Source correspondence

Citing `poincare-extension.tex` (`arXiv:1507.02257`):

* Section 8 (Steps 1–5, lines 1682–1717):
  `NonDegAlignedTriple`, `NonDegAlignedTriple.subgroup`, `tripleRel`, `tripleRel_iff_reparam`,
  `tripleSetoid`, `ExtendedSpacePoint`, `extendedPointSubgroup`, `extendedPointType`,
  `extendedPointType_ofReal_trichotomy`, `step5_conjugation_order_counterexample`,
  `conj_iotaMat_isTauIsotropic_and_invariant`, `extendedPointRep`,
  `normalizer_subgroupK_conj_iotaMat`, `normalizer_subgroupH_one_conj_iotaMat`,
  `normalizer_subgroupH_zero_conj_iotaMat_ray`.
* Section 6, Lemma 16(1) (Eq. (25), lines 1446–1458):
  `tripleOfAffineITauSet`, `tripleSubgroup_eq_subgroupH_of_eq_ofReal_mem_affineITauSet`,
  `tripleSubgroup_eq_subgroupH_of_mem_affineITauSet`, `eph_extended_space_nonvacuity`.

## Formalization notes

* Section 8 (Step 5, lines 1707–1716 of `poincare-extension.tex` in `arXiv:1507.02257`): when
  $S = g H_\tau g^{-1}$, the $S$-invariant $\tau$-isotropic form is $g \iota_\tau g^{-1}$,
  whereas $g^{-1} \iota_\tau g$ fails $S$-invariance for all $\tau \in \{-1, 0, 1\}$ with
  $g = N(1)$ (`step5_conjugation_order_counterexample`, repaired by
  `conj_iotaMat_isTauIsotropic_and_invariant` and `extendedPointRep`). Uniqueness of
  $g \iota_\tau g^{-1}$ across conjugators $g$ holds unconditionally only for $\tau = -1$
  (`normalizer_subgroupK_conj_iotaMat`, `conj_iotaMat_neg_one_unique`), fails up to sign flip
  under $K(\pi/2)$ for $\tau = 1$ (`normalizer_subgroupH_one_conj_iotaMat`), and sweeps a
  non-proportional ray under $A(u)$ for $\tau = 0$ (`normalizer_subgroupH_zero_conj_iotaMat_ray`).
  See `README.md#formalization-notes`.
-/

public section

open scoped LinearAlgebra.Projectivization MatrixGroups
open Matrix Set

namespace Papers.arxiv_1507_02257

/-! ### 1. Non-Degenerate Aligned Triples, Equivalence Relation, and Extended Space -/

/-- An aligned triple of non-degenerate projective intervals `(p₁, p₂, p₃)` on
`ℙ ℝ (Fin 2 → ℝ)`. -/
@[ext] structure NonDegAlignedTriple where
  /-- First non-degenerate projective interval. -/
  p₁ : ℙ ℝ (Fin 2 → ℝ) × ℙ ℝ (Fin 2 → ℝ)
  /-- Second non-degenerate projective interval. -/
  p₂ : ℙ ℝ (Fin 2 → ℝ) × ℙ ℝ (Fin 2 → ℝ)
  /-- Third non-degenerate projective interval. -/
  p₃ : ℙ ℝ (Fin 2 → ℝ) × ℙ ℝ (Fin 2 → ℝ)
  /-- Alignment condition for `(p₁, p₂, p₃)`. -/
  aligned : IsAlignedTriple p₁ p₂ p₃
  /-- Non-degeneracy of the first interval. -/
  fst_ne : p₁.1 ≠ p₁.2
  /-- Non-degeneracy of the second interval. -/
  snd_ne : p₂.1 ≠ p₂.2
  /-- Non-degeneracy of the third interval. -/
  trd_ne : p₃.1 ≠ p₃.2

/-- Diagonal `SL(2, ℝ)` action on non-degenerate aligned triples. -/
noncomputable instance instMulActionSL2NonDegAlignedTriple :
    MulAction SL(2, ℝ) NonDegAlignedTriple where
  smul g T :=
    { p₁ := g • T.p₁
      p₂ := g • T.p₂
      p₃ := g • T.p₃
      aligned := (isAlignedTriple_sl2_smul g T.p₁ T.p₂ T.p₃).mpr T.aligned
      fst_ne := by
        simpa only [Prod.smul_fst, Prod.smul_snd] using (MulAction.injective g).ne T.fst_ne
      snd_ne := by
        simpa only [Prod.smul_fst, Prod.smul_snd] using (MulAction.injective g).ne T.snd_ne
      trd_ne := by
        simpa only [Prod.smul_fst, Prod.smul_snd] using (MulAction.injective g).ne T.trd_ne }
  one_smul T := NonDegAlignedTriple.ext (one_smul _ _) (one_smul _ _) (one_smul _ _)
  mul_smul g h T := NonDegAlignedTriple.ext (mul_smul g h _) (mul_smul g h _) (mul_smul g h _)

@[simp, grind =] theorem NonDegAlignedTriple.smul_p₁ (g : SL(2, ℝ))
    (T : NonDegAlignedTriple) : (g • T).p₁ = g • T.p₁ := by rfl

@[simp, grind =] theorem NonDegAlignedTriple.smul_p₂ (g : SL(2, ℝ))
    (T : NonDegAlignedTriple) : (g • T).p₂ = g • T.p₂ := by rfl

@[simp, grind =] theorem NonDegAlignedTriple.smul_p₃ (g : SL(2, ℝ))
    (T : NonDegAlignedTriple) : (g • T).p₃ = g • T.p₃ := by rfl

/-- Canonical continuous one-parameter subgroup of `SL(2, ℝ)` associated to `T`. -/
noncomputable def NonDegAlignedTriple.subgroup (T : NonDegAlignedTriple) : Subgroup SL(2, ℝ) :=
  tripleSubgroup T.p₁ T.p₂ T.p₃ T.aligned T.fst_ne

theorem NonDegAlignedTriple.subgroup_def (T : NonDegAlignedTriple) :
    T.subgroup = tripleSubgroup T.p₁ T.p₂ T.p₃ T.aligned T.fst_ne := by rfl

/-- The one-parameter subgroup associated to a non-degenerate aligned triple is nontrivial. -/
theorem NonDegAlignedTriple.subgroup_ne_bot (T : NonDegAlignedTriple) : T.subgroup ≠ ⊥ := by
  rw [NonDegAlignedTriple.subgroup_def, tripleSubgroup_def]; exact pslOneParamSubgroup_ne_bot _ _

/-- Diagonal `SL(2, ℝ)` action conjugates `NonDegAlignedTriple.subgroup`. -/
theorem NonDegAlignedTriple.subgroup_smul (g : SL(2, ℝ)) (T : NonDegAlignedTriple) :
    (g • T).subgroup = Subgroup.map (MulAut.conj g).toMonoidHom T.subgroup :=
  (@tripleSubgroup_sl2_smul g T.p₁ T.p₂ T.p₃ T.aligned T.fst_ne
    (g • T).aligned (g • T).fst_ne).symm

/-- Equivalence relation identifying two non-degenerate aligned triples when they determine the
same continuous one-parameter subgroup of `SL(2, ℝ)`. -/
def tripleRel (T₁ T₂ : NonDegAlignedTriple) : Prop := T₁.subgroup = T₂.subgroup

theorem tripleRel_def (T₁ T₂ : NonDegAlignedTriple) :
    tripleRel T₁ T₂ = (T₁.subgroup = T₂.subgroup) := by rfl

@[simp, grind =] theorem tripleRel_iff (T₁ T₂ : NonDegAlignedTriple) :
    tripleRel T₁ T₂ ↔ T₁.subgroup = T₂.subgroup := Iff.rfl

private lemma continuousMonoidHom_ne_one_of_psl_eval_ne_one
    {ψ : ContinuousMonoidHom (Multiplicative ℝ) SL(2, ℝ)} {φ : PSL(2, ℝ)}
    (hφ : φ ≠ 1) (hψ : (ψ (Multiplicative.ofAdd 1) : PSL(2, ℝ)) = φ) : ψ ≠ 1 := by
  intro h1; apply hφ
  have h1' : ψ (Multiplicative.ofAdd 1) = 1 := by rw [h1]; rfl
  rw [← hψ, h1', QuotientGroup.mk_one]

/-- Reparametrization characterization of `tripleRel`: two non-degenerate aligned triples are
equivalent iff continuous one-parameter subgroups evaluating at `1` to their canonical endpoint
Möbius transformations differ by a nonzero real parameter scaling `t ↦ c * t`. -/
theorem tripleRel_iff_reparam (T₁ T₂ : NonDegAlignedTriple) :
    tripleRel T₁ T₂ ↔
      ∃ (ψ₁ ψ₂ : ContinuousMonoidHom (Multiplicative ℝ) SL(2, ℝ)) (c : ℝ),
        c ≠ 0 ∧
        (ψ₁ (Multiplicative.ofAdd 1) : PSL(2, ℝ)) =
          alignedPhi T₁.p₁ T₁.p₂ T₁.p₃ T₁.aligned ∧
        (ψ₂ (Multiplicative.ofAdd 1) : PSL(2, ℝ)) =
          alignedPhi T₂.p₁ T₂.p₂ T₂.p₃ T₂.aligned ∧
        ∀ t : ℝ, ψ₂ (Multiplicative.ofAdd t) = ψ₁ (Multiplicative.ofAdd (c * t)) := by
  let φ₁ := alignedPhi T₁.p₁ T₁.p₂ T₁.p₃ T₁.aligned
  let φ₂ := alignedPhi T₂.p₁ T₂.p₂ T₂.p₃ T₂.aligned
  have hφ₁ : φ₁ ≠ 1 := alignedPhi_ne_one_of_first_ne T₁.aligned T₁.fst_ne
  have hφ₂ : φ₂ ≠ 1 := alignedPhi_ne_one_of_first_ne T₂.aligned T₂.fst_ne
  constructor
  · intro hrel
    rw [tripleRel_iff, NonDegAlignedTriple.subgroup_def, NonDegAlignedTriple.subgroup_def,
      tripleSubgroup_def, tripleSubgroup_def, pslOneParamSubgroup_def,
      pslOneParamSubgroup_def] at hrel
    obtain ⟨c, hc, hrep⟩ := (continuousMonoidHom_range_eq_iff
      (pslOneParamHom_ne_one φ₁ hφ₁) (pslOneParamHom_ne_one φ₂ hφ₂)).mp hrel
    exact ⟨pslOneParamHom φ₁ hφ₁, pslOneParamHom φ₂ hφ₂, c, hc,
      pslOneParamHom_apply_one φ₁ hφ₁, pslOneParamHom_apply_one φ₂ hφ₂, hrep⟩
  · rintro ⟨ψ₁, ψ₂, c, hc, hψ₁, hψ₂, hrep⟩
    have h1 := continuousMonoidHom_ne_one_of_psl_eval_ne_one hφ₁ hψ₁
    have h2 := continuousMonoidHom_ne_one_of_psl_eval_ne_one hφ₂ hψ₂
    have hr₁ : ψ₁.toMonoidHom.range = T₁.subgroup := by
      rw [NonDegAlignedTriple.subgroup_def, tripleSubgroup_def]
      exact (range_eq_pslOneParamSubgroup_of_eval_eq hφ₁ hψ₁).2
    have hr₂ : ψ₂.toMonoidHom.range = T₂.subgroup := by
      rw [NonDegAlignedTriple.subgroup_def, tripleSubgroup_def]
      exact (range_eq_pslOneParamSubgroup_of_eval_eq hφ₂ hψ₂).2
    rw [tripleRel_iff, ← hr₁, ← hr₂]
    exact (continuousMonoidHom_range_eq_iff h1 h2).mpr ⟨c, hc, hrep⟩

/-- Setoid of non-degenerate aligned triples under `tripleRel`. -/
@[expose] def tripleSetoid : Setoid NonDegAlignedTriple where
  r := tripleRel
  iseqv :=
    ⟨fun _ ↦ (tripleRel_iff _ _).mpr rfl,
     fun h ↦ (tripleRel_iff _ _).mpr ((tripleRel_iff _ _).mp h).symm,
     fun h₁ h₂ ↦ (tripleRel_iff _ _).mpr
       (((tripleRel_iff _ _).mp h₁).trans ((tripleRel_iff _ _).mp h₂))⟩

/-- Canonical setoid instance on `NonDegAlignedTriple`. -/
instance instSetoidNonDegAlignedTriple : Setoid NonDegAlignedTriple := tripleSetoid

/-- Point of the algebraic extended space, defined as an equivalence class of non-degenerate
aligned triples under subgroup equality. -/
abbrev ExtendedSpacePoint : Type := Quotient tripleSetoid

@[simp, grind =] theorem extendedSpacePoint_mk_eq_iff (T₁ T₂ : NonDegAlignedTriple) :
    (⟦T₁⟧ : ExtendedSpacePoint) = ⟦T₂⟧ ↔ T₁.subgroup = T₂.subgroup := Quotient.eq

/-- Induced `SL(2, ℝ)` action on points of the algebraic extended space `ExtendedSpacePoint`. -/
noncomputable instance instMulActionSL2ExtendedSpacePoint :
    MulAction SL(2, ℝ) ExtendedSpacePoint where
  smul g q := Quotient.liftOn q (fun T ↦ (⟦g • T⟧ : ExtendedSpacePoint)) fun T₁ T₂ h ↦ by
    apply Quotient.sound
    change tripleRel (g • T₁) (g • T₂)
    rw [tripleRel_iff, NonDegAlignedTriple.subgroup_smul, NonDegAlignedTriple.subgroup_smul,
      (tripleRel_iff T₁ T₂).mp h]
  one_smul q := by
    induction q using Quotient.ind with | _ T =>
    exact congrArg (Quotient.mk tripleSetoid) (one_smul SL(2, ℝ) T)
  mul_smul g h q := by
    induction q using Quotient.ind with | _ T =>
    exact congrArg (Quotient.mk tripleSetoid) (mul_smul g h T)

@[simp, grind =] theorem extendedSpacePoint_smul_mk (g : SL(2, ℝ)) (T : NonDegAlignedTriple) :
    g • (⟦T⟧ : ExtendedSpacePoint) = ⟦g • T⟧ := by rfl

/-- Canonical continuous one-parameter subgroup of `SL(2, ℝ)` attached to `q`. -/
noncomputable def extendedPointSubgroup (q : ExtendedSpacePoint) : Subgroup SL(2, ℝ) :=
  Quotient.liftOn q NonDegAlignedTriple.subgroup fun _ _ h ↦ h

@[simp, grind =] theorem extendedPointSubgroup_mk (T : NonDegAlignedTriple) :
    extendedPointSubgroup ⟦T⟧ = T.subgroup := by rfl

/-- For every point `q : ExtendedSpacePoint`, `extendedPointSubgroup q` is nontrivial. -/
theorem extendedPointSubgroup_ne_bot (q : ExtendedSpacePoint) : extendedPointSubgroup q ≠ ⊥ := by
  induction q using Quotient.ind with | _ T => exact T.subgroup_ne_bot

/-- `SL(2, ℝ)` action covariance of `extendedPointSubgroup`. -/
theorem extendedPointSubgroup_smul (g : SL(2, ℝ)) (q : ExtendedSpacePoint) :
    extendedPointSubgroup (g • q) =
      Subgroup.map (MulAut.conj g).toMonoidHom (extendedPointSubgroup q) := by
  induction q using Quotient.ind with | _ T => exact T.subgroup_smul g

/-! ### 2. EPH Geometry Classification and Discriminant Trichotomy -/

private lemma conj_subgroup_symm {S₁ S₂ : Subgroup SL(2, ℝ)} {g : SL(2, ℝ)}
    (h : Subgroup.map (MulAut.conj g).toMonoidHom S₁ = S₂) :
    Subgroup.map (MulAut.conj g⁻¹).toMonoidHom S₂ = S₁ := by
  rw [← h, Subgroup.map_map]
  have hid : (MulAut.conj g⁻¹).toMonoidHom.comp (MulAut.conj g).toMonoidHom = MonoidHom.id _ :=
    MonoidHom.ext fun x ↦ by simp [MulAut.conj_apply]; group
  rw [hid, Subgroup.map_id]

private lemma conj_subgroup_trans {S₁ S₂ S₃ : Subgroup SL(2, ℝ)} {g₁ g₂ : SL(2, ℝ)}
    (h₁ : Subgroup.map (MulAut.conj g₁).toMonoidHom S₁ = S₂)
    (h₂ : Subgroup.map (MulAut.conj g₂).toMonoidHom S₂ = S₃) :
    Subgroup.map (MulAut.conj (g₂ * g₁)).toMonoidHom S₁ = S₃ := by
  have hmul : (MulAut.conj (g₂ * g₁)).toMonoidHom =
      (MulAut.conj g₂).toMonoidHom.comp (MulAut.conj g₁).toMonoidHom :=
    MonoidHom.ext fun x ↦ by simp [MulAut.conj_apply, mul_assoc]
  rw [hmul, ← Subgroup.map_map, h₁, h₂]

private lemma exists_continuousMonoidHom_range_eq_extendedPointSubgroup
    (q : ExtendedSpacePoint) :
    ∃ φ : ContinuousMonoidHom (Multiplicative ℝ) SL(2, ℝ),
      (∃ t : Multiplicative ℝ, φ t ≠ 1) ∧ φ.toMonoidHom.range = extendedPointSubgroup q := by
  have hne := extendedPointSubgroup_ne_bot q
  induction q using Quotient.ind with | _ T =>
  let γ := alignedPhi T.p₁ T.p₂ T.p₃ T.aligned
  let φ := pslOneParamHom γ (alignedPhi_ne_one_of_first_ne T.aligned T.fst_ne)
  have hrange : φ.toMonoidHom.range = extendedPointSubgroup ⟦T⟧ := by
    rw [extendedPointSubgroup_mk, NonDegAlignedTriple.subgroup_def, tripleSubgroup_def,
      pslOneParamSubgroup_def]
  exact ⟨φ, (nontrivial_continuousMonoidHom_iff_range_ne_bot φ).mpr (hrange ▸ hne), hrange⟩

private lemma existsUnique_tau_conj_subgroupH_extendedPointSubgroup (q : ExtendedSpacePoint) :
    ∃! τ : ℝ, τ ∈ ({-1, 0, 1} : Set ℝ) ∧
      ∃ g : SL(2, ℝ),
        Subgroup.map (MulAut.conj g).toMonoidHom (subgroupH τ) = extendedPointSubgroup q := by
  obtain ⟨φ, hφ_ne, hφ_range⟩ := exists_continuousMonoidHom_range_eq_extendedPointSubgroup q
  obtain ⟨τ, ⟨hτ, g, hg⟩, huniq⟩ := existsUnique_tau_conj_subgroupH_of_nontrivial hφ_ne
  exact ⟨τ, ⟨hτ, g⁻¹, hφ_range ▸ conj_subgroup_symm hg⟩,
    fun τ' ⟨hτ', g', hg'⟩ ↦ huniq τ' ⟨hτ', g'⁻¹, hφ_range ▸ conj_subgroup_symm hg'⟩⟩

/-- Unique EPH geometry parameter `τ ∈ {-1, 0, 1}` characterizing the conjugacy class of
`extendedPointSubgroup q`. -/
noncomputable def extendedPointType (q : ExtendedSpacePoint) : ℝ :=
  Classical.choose (existsUnique_tau_conj_subgroupH_extendedPointSubgroup q).exists

/-- Specification of `extendedPointType q`: it lies in `{-1, 0, 1}` and `extendedPointSubgroup q`
is conjugate in `SL(2, ℝ)` to `subgroupH (extendedPointType q)`. -/
theorem extendedPointType_spec (q : ExtendedSpacePoint) :
    extendedPointType q ∈ ({-1, 0, 1} : Set ℝ) ∧
      ∃ g : SL(2, ℝ),
        Subgroup.map (MulAut.conj g).toMonoidHom (subgroupH (extendedPointType q)) =
          extendedPointSubgroup q :=
  Classical.choose_spec (existsUnique_tau_conj_subgroupH_extendedPointSubgroup q).exists

/-- Characterization of `extendedPointType q = τ` for `τ ∈ {-1, 0, 1}` as `SL(2, ℝ)`-conjugacy
between `subgroupH τ` and `extendedPointSubgroup q`. -/
theorem extendedPointType_eq_iff {q : ExtendedSpacePoint} {τ : ℝ}
    (hτ : τ ∈ ({-1, 0, 1} : Set ℝ)) :
    extendedPointType q = τ ↔
      ∃ g : SL(2, ℝ),
        Subgroup.map (MulAut.conj g).toMonoidHom (subgroupH τ) = extendedPointSubgroup q := by
  constructor
  · rintro rfl; exact (extendedPointType_spec q).2
  · intro hg
    obtain ⟨_, -, huniq⟩ := existsUnique_tau_conj_subgroupH_extendedPointSubgroup q
    exact (huniq _ (extendedPointType_spec q)).trans (huniq τ ⟨hτ, hg⟩).symm

/-- Invariance of `extendedPointType` under the `SL(2, ℝ)` action on `ExtendedSpacePoint`. -/
theorem extendedPointType_smul (g : SL(2, ℝ)) (q : ExtendedSpacePoint) :
    extendedPointType (g • q) = extendedPointType q := by
  rw [extendedPointType_eq_iff (extendedPointType_spec q).1]
  obtain ⟨g₀, hg₀⟩ := (extendedPointType_spec q).2
  exact ⟨g * g₀, by rw [extendedPointSubgroup_smul]; exact conj_subgroup_trans hg₀ rfl⟩

private lemma pslOneParamSubgroup_congr {γ₁ γ₂ : PSL(2, ℝ)} (h : γ₁ = γ₂)
    (h₁ : γ₁ ≠ 1) (h₂ : γ₂ ≠ 1) : pslOneParamSubgroup γ₁ h₁ = pslOneParamSubgroup γ₂ h₂ := by
  subst h; rfl

/-- Complete EPH trichotomy for any non-degenerate aligned triple `T` with finite real endpoints
`(x_j, y_j)` (`j = 1, 2, 3`): `extendedPointType ⟦T⟧` equals `-1`, `0`, or `1` if and only if
`tripleDiscriminant x₁ x₂ x₃ y₁ y₂ y₃` is negative, zero, or positive, respectively. -/
theorem extendedPointType_ofReal_trichotomy (T : NonDegAlignedTriple)
    {x₁ x₂ x₃ y₁ y₂ y₃ : ℝ}
    (hp₁ : T.p₁ = (Projectivization.ofReal x₁, Projectivization.ofReal y₁))
    (hp₂ : T.p₂ = (Projectivization.ofReal x₂, Projectivization.ofReal y₂))
    (hp₃ : T.p₃ = (Projectivization.ofReal x₃, Projectivization.ofReal y₃)) :
    (extendedPointType ⟦T⟧ = -1 ↔ tripleDiscriminant x₁ x₂ x₃ y₁ y₂ y₃ < 0) ∧
    (extendedPointType ⟦T⟧ = 0 ↔ tripleDiscriminant x₁ x₂ x₃ y₁ y₂ y₃ = 0) ∧
    (extendedPointType ⟦T⟧ = 1 ↔ 0 < tripleDiscriminant x₁ x₂ x₃ y₁ y₂ y₃) := by
  have hal : IsAlignedTriple (Projectivization.ofReal x₁, Projectivization.ofReal y₁)
      (Projectivization.ofReal x₂, Projectivization.ofReal y₂)
      (Projectivization.ofReal x₃, Projectivization.ofReal y₃) := by
    rw [← hp₁, ← hp₂, ← hp₃]; exact T.aligned
  have hor := (isAlignedTriple_iff _ _ _).mp hal
  let φ := phiXY (Projectivization.ofReal x₁) (Projectivization.ofReal x₂)
    (Projectivization.ofReal x₃) (Projectivization.ofReal y₁) (Projectivization.ofReal y₂)
    (Projectivization.ofReal y₃) hor
  have hφ_eq : φ = alignedPhi T.p₁ T.p₂ T.p₃ T.aligned := by
    rw [eq_alignedPhi_iff]
    exact ⟨by rw [hp₁]; exact phiXY_smul_first _ _ _ _ _ _ hor,
      by rw [hp₂]; exact phiXY_smul_second _ _ _ _ _ _ hor,
      by rw [hp₃]; exact phiXY_smul_third _ _ _ _ _ _ hor⟩
  have hne : φ ≠ 1 := by rw [hφ_eq]; exact alignedPhi_ne_one_of_first_ne T.aligned T.fst_ne
  let ψ := pslOneParamHom φ hne
  have hψ1 : (ψ (Multiplicative.ofAdd 1) : PSL(2, ℝ)) = φ := pslOneParamHom_apply_one φ hne
  have hsub : ψ.toMonoidHom.range = extendedPointSubgroup ⟦T⟧ := by
    rw [extendedPointSubgroup_mk, NonDegAlignedTriple.subgroup_def, tripleSubgroup_def,
      ← pslOneParamSubgroup_def φ hne]
    exact pslOneParamSubgroup_congr hφ_eq _ _
  have hmem_of_type {τ : ℝ} (hτ : τ ∈ ({-1, 0, 1} : Set ℝ))
      (heq : extendedPointType ⟦T⟧ = τ) :
      ∃ g : SL(2, ℝ), g⁻¹ * ψ (Multiplicative.ofAdd 1) * g ∈ subgroupH τ := by
    obtain ⟨g, hg⟩ := (extendedPointType_eq_iff hτ).mp heq
    have hconj := conj_subgroup_symm hg; rw [← hsub] at hconj
    refine ⟨g, ?_⟩
    have hm : (MulAut.conj g⁻¹).toMonoidHom (ψ (Multiplicative.ofAdd 1)) ∈ subgroupH τ :=
      hconj ▸ Subgroup.mem_map_of_mem _ ⟨Multiplicative.ofAdd 1, rfl⟩
    simpa [MulAut.conj_apply] using hm
  have hpsl_conj {k : SL(2, ℝ)} {H : Subgroup SL(2, ℝ)}
      (hk : k * ψ (Multiplicative.ofAdd 1) * k⁻¹ ∈ H) :
      (k : PSL(2, ℝ)) * φ * (k : PSL(2, ℝ))⁻¹ ∈
        Subgroup.map (QuotientGroup.mk' (Subgroup.center SL(2, ℝ))) H := by
    rw [← hψ1, ← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul]
    exact Subgroup.mem_map_of_mem _ hk
  have h_neg : extendedPointType ⟦T⟧ = -1 → tripleDiscriminant x₁ x₂ x₃ y₁ y₂ y₃ < 0 := by
    intro heq; obtain ⟨g, hg⟩ := hmem_of_type (by simp) heq; rw [subgroupH_neg_one] at hg
    exact (phiXY_ncard_fixedPoints_eq_zero_iff hor hne).mp
      ((psl_mem_conj_subgroupK_iff_ncard_fixedPoints_eq_zero hne).mp
        ⟨_, pslSubgroupK_def ▸ hpsl_conj (k := g⁻¹) (by simpa [inv_inv] using hg)⟩)
  have h_zero : extendedPointType ⟦T⟧ = 0 → tripleDiscriminant x₁ x₂ x₃ y₁ y₂ y₃ = 0 := by
    intro heq; obtain ⟨g, hg⟩ := hmem_of_type (by simp) heq; rw [subgroupH_zero] at hg
    obtain ⟨c, hc⟩ := exists_conj_subgroupN_eq_subgroupNPrime
    have hm : (c⁻¹ * g⁻¹) * ψ (Multiplicative.ofAdd 1) * (c⁻¹ * g⁻¹)⁻¹ ∈ subgroupN := by
      have hm' : (MulAut.conj c⁻¹).toMonoidHom (g⁻¹ * ψ (Multiplicative.ofAdd 1) * g) ∈
          subgroupN := (conj_subgroup_symm hc) ▸ Subgroup.mem_map_of_mem _ hg
      simpa [MulAut.conj_apply, mul_assoc] using hm'
    exact (phiXY_ncard_fixedPoints_eq_one_iff hor hne).mp
      ((psl_mem_conj_subgroupN_iff_ncard_fixedPoints_eq_one hne).mp
        ⟨_, pslSubgroupN_def ▸ hpsl_conj hm⟩)
  have h_pos : extendedPointType ⟦T⟧ = 1 → 0 < tripleDiscriminant x₁ x₂ x₃ y₁ y₂ y₃ := by
    intro heq; obtain ⟨g, hg⟩ := hmem_of_type (by simp) heq; rw [subgroupH_one] at hg
    obtain ⟨c, hc⟩ := exists_conj_subgroupA_eq_subgroupAPrime
    have hm : (c⁻¹ * g⁻¹) * ψ (Multiplicative.ofAdd 1) * (c⁻¹ * g⁻¹)⁻¹ ∈ subgroupA := by
      have hm' : (MulAut.conj c⁻¹).toMonoidHom (g⁻¹ * ψ (Multiplicative.ofAdd 1) * g) ∈
          subgroupA := (conj_subgroup_symm hc) ▸ Subgroup.mem_map_of_mem _ hg
      simpa [MulAut.conj_apply, mul_assoc] using hm'
    exact (phiXY_ncard_fixedPoints_eq_two_iff hor hne).mp
      ((psl_mem_conj_subgroupA_iff_ncard_fixedPoints_eq_two hne).mp
        ⟨_, pslSubgroupA_def ▸ hpsl_conj hm⟩)
  have htype : extendedPointType ⟦T⟧ = -1 ∨ extendedPointType ⟦T⟧ = 0 ∨
      extendedPointType ⟦T⟧ = 1 := by
    simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using (extendedPointType_spec ⟦T⟧).1
  refine ⟨⟨h_neg, fun hd ↦ ?_⟩, ⟨h_zero, fun hd ↦ ?_⟩, ⟨h_pos, fun hd ↦ ?_⟩⟩ <;>
    · rcases htype with h | h | h
      · first | exact h | linarith [h_neg h]
      · first | exact h | linarith [h_zero h]
      · first | exact h | linarith [h_pos h]

/-! ### 3. Conjugation Order, Repaired Representation, and Normalizer Classification -/

/-- Counterexample showing that for `S = Subgroup.map (MulAut.conj g) (subgroupH τ)` with
`g = matN 1` and any `τ ∈ {-1, 0, 1}`, the reversed-order matrix `g⁻¹ * iotaMat τ * g` fails to
be `S`-invariant under conjugation. -/
theorem step5_conjugation_order_counterexample :
    let g : SL(2, ℝ) := matN 1
    ∀ τ ∈ ({-1, 0, 1} : Set ℝ),
      let S : Subgroup SL(2, ℝ) := Subgroup.map (MulAut.conj g).toMonoidHom (subgroupH τ)
      let Q_bad : Matrix (Fin 2) (Fin 2) ℝ :=
        ((g⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) * iotaMat τ *
          (g : Matrix (Fin 2) (Fin 2) ℝ)
      ∃ s ∈ S,
        (s : Matrix (Fin 2) (Fin 2) ℝ) * Q_bad *
          ((s⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) ≠ Q_bad := by
  intro g τ hτ S Q_bad
  have hQbad : Q_bad = Matrix.of ![![0, τ - 1], ![1, 2]] := by
    dsimp only [Q_bad]
    rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, coe_matN, iotaMat_def]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  rcases hτ with rfl | rfl | rfl
  · let h : SL(2, ℝ) := matK (Real.pi / 2)
    have hh : h ∈ subgroupH (-1) := by
      rw [subgroupH_neg_one, mem_subgroupK_iff]; exact ⟨Real.pi / 2, rfl⟩
    refine ⟨g * h * g⁻¹, Subgroup.mem_map.mpr ⟨h, hh, rfl⟩, fun heq ↦ ?_⟩
    have hs : ((g * h * g⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) =
        Matrix.of ![![1, -2], ![1, -1]] := by
      rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
        Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, coe_matN, coe_matK,
        Real.cos_pi_div_two, Real.sin_pi_div_two]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two]; norm_num
    have hsi : (((g * h * g⁻¹)⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) =
        Matrix.of ![![-1, 2], ![-1, 1]] := by
      rw [Matrix.SpecialLinearGroup.coe_inv, hs, Matrix.adjugate_fin_two]
      ext i j; fin_cases i <;> fin_cases j <;> simp
    have h00 := congrFun (congrFun heq 0) 0
    rw [hs, hsi, hQbad] at h00; simp [Matrix.mul_apply, Fin.sum_univ_two] at h00; norm_num at h00
  · let h : SL(2, ℝ) := matNPrime 1
    have hh : h ∈ subgroupH 0 := by rw [subgroupH_zero, mem_subgroupNPrime_iff]; exact ⟨1, rfl⟩
    refine ⟨g * h * g⁻¹, Subgroup.mem_map.mpr ⟨h, hh, rfl⟩, fun heq ↦ ?_⟩
    have hs : ((g * h * g⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) =
        Matrix.of ![![2, -1], ![1, 0]] := by
      rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
        Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, coe_matN, coe_matNPrime]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two]; norm_num
    have hsi : (((g * h * g⁻¹)⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) =
        Matrix.of ![![0, 1], ![-1, 2]] := by
      rw [Matrix.SpecialLinearGroup.coe_inv, hs, Matrix.adjugate_fin_two]
      ext i j; fin_cases i <;> fin_cases j <;> simp
    have h00 := congrFun (congrFun heq 0) 0
    rw [hs, hsi, hQbad] at h00; simp [Matrix.mul_apply, Fin.sum_univ_two] at h00
  · let h : SL(2, ℝ) := matAPrime (Real.log 2)
    have hh : h ∈ subgroupH 1 := by
      rw [subgroupH_one, mem_subgroupAPrime_iff]; exact ⟨Real.log 2, rfl⟩
    refine ⟨g * h * g⁻¹, Subgroup.mem_map.mpr ⟨h, hh, rfl⟩, fun heq ↦ ?_⟩
    have hcosh : Real.cosh (Real.log 2) = 5 / 4 := by
      rw [Real.cosh_eq, Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
    have hsinh : Real.sinh (Real.log 2) = 3 / 4 := by
      rw [Real.sinh_eq, Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
    have hs : ((g * h * g⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) =
        Matrix.of ![![2, 0], ![3 / 4, 1 / 2]] := by
      rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
        Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, coe_matN, coe_matAPrime,
        hcosh, hsinh]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
    have hsi : (((g * h * g⁻¹)⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) =
        Matrix.of ![![1 / 2, 0], ![-(3 / 4), 2]] := by
      rw [Matrix.SpecialLinearGroup.coe_inv, hs, Matrix.adjugate_fin_two]
      ext i j; fin_cases i <;> fin_cases j <;> simp
    have h10 := congrFun (congrFun heq 1) 0
    rw [hs, hsi, hQbad] at h10; simp [Matrix.mul_apply, Fin.sum_univ_two] at h10; norm_num at h10

/-- Conjugating `iotaMat τ` by `g` (in the forward order `g * iotaMat τ * g⁻¹`) produces a
`τ`-isotropic matrix invariant under conjugation by every element of `g * subgroupH τ * g⁻¹`. -/
theorem conj_iotaMat_isTauIsotropic_and_invariant {τ : ℝ} (hτ : τ ∈ ({-1, 0, 1} : Set ℝ))
    {g : SL(2, ℝ)} {S : Subgroup SL(2, ℝ)}
    (hS : Subgroup.map (MulAut.conj g).toMonoidHom (subgroupH τ) = S) :
    let Q : Matrix (Fin 2) (Fin 2) ℝ :=
      (g : Matrix (Fin 2) (Fin 2) ℝ) * iotaMat τ *
        ((g⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ)
    IsTauIsotropic τ Q ∧
      ∀ s ∈ S,
        (s : Matrix (Fin 2) (Fin 2) ℝ) * Q *
          ((s⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) = Q := by
  refine ⟨isTauIsotropic_sl2_conj g τ (iotaMat_isTauIsotropic τ), fun s hs ↦ ?_⟩
  rw [← hS, Subgroup.mem_map] at hs
  obtain ⟨h, hh, rfl⟩ := hs
  have hinv_g : ((g⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) *
      (g : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
    rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one]
  have hconj_iota := conj_iotaMat_of_mem_subgroupHFull (subgroupH_le_subgroupHFull hτ hh)
  simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  rw [show (g * h * g⁻¹)⁻¹ = g * h⁻¹ * g⁻¹ by group]
  simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc ((g⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ)
      (g : Matrix (Fin 2) (Fin 2) ℝ), hinv_g, Matrix.one_mul,
    ← Matrix.mul_assoc ((g⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ)
      (g : Matrix (Fin 2) (Fin 2) ℝ), hinv_g, Matrix.one_mul]
  calc (g : Matrix (Fin 2) (Fin 2) ℝ) * ((h : Matrix (Fin 2) (Fin 2) ℝ) *
        (iotaMat τ * (((h⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) *
          ((g⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ))))
      = (g : Matrix (Fin 2) (Fin 2) ℝ) * (((h : Matrix (Fin 2) (Fin 2) ℝ) * iotaMat τ *
          ((h⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ)) *
          ((g⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ)) := by simp only [Matrix.mul_assoc]
    _ = (g : Matrix (Fin 2) (Fin 2) ℝ) * (iotaMat τ *
          ((g⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ)) := by rw [hconj_iota]

/-- Chosen `(extendedPointType q)`-isotropic `2 × 2` matrix representing `q : ExtendedSpacePoint`
and invariant under `extendedPointSubgroup q`. -/
noncomputable def extendedPointRep (q : ExtendedSpacePoint) : Matrix (Fin 2) (Fin 2) ℝ :=
  let g := Classical.choose (extendedPointType_spec q).2
  (g : Matrix (Fin 2) (Fin 2) ℝ) * iotaMat (extendedPointType q) *
    ((g⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ)

/-- `extendedPointRep q` is `(extendedPointType q)`-isotropic and invariant under conjugation by
every element of `extendedPointSubgroup q`. -/
theorem extendedPointRep_spec (q : ExtendedSpacePoint) :
    IsTauIsotropic (extendedPointType q) (extendedPointRep q) ∧
      ∀ s ∈ extendedPointSubgroup q,
        (s : Matrix (Fin 2) (Fin 2) ℝ) * extendedPointRep q *
          ((s⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) = extendedPointRep q :=
  conj_iotaMat_isTauIsotropic_and_invariant (extendedPointType_spec q).1
    (Classical.choose_spec (extendedPointType_spec q).2)

private lemma trace_sl2_conj_iotaMat (n : SL(2, ℝ)) (τ : ℝ) :
    ((n : Matrix (Fin 2) (Fin 2) ℝ) * iotaMat τ *
      ((n⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ)).trace = 2 := by
  have hni : ((n⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) *
      (n : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
    rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one]
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hni, Matrix.one_mul, iotaMat_def,
    Matrix.trace_fin_two]
  norm_num

/-- Elliptic normalizer uniqueness: every `n : SL(2, ℝ)` normalizing `subgroupH (-1)` fixes
`iotaMat (-1)` under conjugation. -/
theorem normalizer_subgroupK_conj_iotaMat {n : SL(2, ℝ)}
    (hn : Subgroup.map (MulAut.conj n).toMonoidHom (subgroupH (-1)) = subgroupH (-1)) :
    (n : Matrix (Fin 2) (Fin 2) ℝ) * iotaMat (-1) *
        ((n⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) = iotaMat (-1) := by
  set Q : Matrix (Fin 2) (Fin 2) ℝ :=
    (n : Matrix (Fin 2) (Fin 2) ℝ) * iotaMat (-1) *
      ((n⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ)
  obtain ⟨hiso, hinv⟩ := conj_iotaMat_isTauIsotropic_and_invariant (by simp) hn
  have hcent : Q ∈ hTauCentralizer (-1) := (mem_hTauCentralizer_iff (-1) Q).mpr hinv
  have htr : Q.trace = 2 := trace_sl2_conj_iotaMat n (-1)
  have h10 : 0 ≤ Q 1 0 := by
    have hq10 : Q 1 0 = n 1 0 ^ 2 + n 1 1 ^ 2 := by
      change ((n : Matrix (Fin 2) (Fin 2) ℝ) * iotaMat (-1) *
        ((n⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ)) 1 0 = _
      rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, iotaMat_def]
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one]; ring
    rw [hq10]; positivity
  rcases (mem_hTauCentralizer_and_isTauIsotropic_iff (by simp) Q).mp ⟨hcent, hiso⟩ with
    ⟨c, hc⟩ | ⟨c, hc⟩
  · rw [hc, Matrix.trace_smul, iotaMat_def, Matrix.trace_fin_two] at htr
    have hc1 : c = 1 := by
      simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul] at htr
      linarith
    rw [hc, hc1, one_smul]
  · rw [hc, Matrix.trace_smul, Matrix.trace_fin_two] at htr
    have hcm1 : c = -1 := by
      simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul] at htr
      linarith
    rw [hc, hcm1] at h10; simp at h10; norm_num at h10

private lemma conj_iotaMat_neg_one_eq_of_conj_eq {S : Subgroup SL(2, ℝ)} {g₁ g₂ : SL(2, ℝ)}
    (h₁ : Subgroup.map (MulAut.conj g₁).toMonoidHom (subgroupH (-1)) = S)
    (h₂ : Subgroup.map (MulAut.conj g₂).toMonoidHom (subgroupH (-1)) = S) :
    (g₁ : Matrix (Fin 2) (Fin 2) ℝ) * iotaMat (-1) *
        ((g₁⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) =
      (g₂ : Matrix (Fin 2) (Fin 2) ℝ) * iotaMat (-1) *
        ((g₂⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) := by
  have hnorm : Subgroup.map (MulAut.conj (g₂⁻¹ * g₁)).toMonoidHom (subgroupH (-1)) =
      subgroupH (-1) := conj_subgroup_trans h₁ (conj_subgroup_symm h₂)
  have hmul : (g₂ : Matrix (Fin 2) (Fin 2) ℝ) *
      (((g₂⁻¹ * g₁ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) * iotaMat (-1) *
        (((g₂⁻¹ * g₁)⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ)) *
      ((g₂⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) =
      (g₂ : Matrix (Fin 2) (Fin 2) ℝ) * iotaMat (-1) *
        ((g₂⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [normalizer_subgroupK_conj_iotaMat hnorm]
  have hinv_g2 : (g₂ : Matrix (Fin 2) (Fin 2) ℝ) *
      ((g₂⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
    rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one]
  rw [Matrix.SpecialLinearGroup.coe_mul, _root_.mul_inv_rev, inv_inv,
    Matrix.SpecialLinearGroup.coe_mul] at hmul
  calc (g₁ : Matrix (Fin 2) (Fin 2) ℝ) * iotaMat (-1) *
        ((g₁⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ)
      = ((g₂ : Matrix (Fin 2) (Fin 2) ℝ) * ((g₂⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ)) *
          (g₁ : Matrix (Fin 2) (Fin 2) ℝ) * iotaMat (-1) *
          ((g₁⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) *
          ((g₂ : Matrix (Fin 2) (Fin 2) ℝ) *
            ((g₂⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ)) := by
          rw [hinv_g2, Matrix.one_mul, Matrix.mul_one]
    _ = (g₂ : Matrix (Fin 2) (Fin 2) ℝ) *
          (((g₂⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) *
            (g₁ : Matrix (Fin 2) (Fin 2) ℝ) * iotaMat (-1) *
            (((g₁⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) *
              (g₂ : Matrix (Fin 2) (Fin 2) ℝ))) *
          ((g₂⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) := by simp only [Matrix.mul_assoc]
    _ = (g₂ : Matrix (Fin 2) (Fin 2) ℝ) * iotaMat (-1) *
          ((g₂⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) := hmul

/-- For an elliptic extended-space point `q` (`extendedPointType q = -1`), any conjugator `g`
sending `subgroupH (-1)` onto `extendedPointSubgroup q` yields `extendedPointRep q`. -/
theorem conj_iotaMat_neg_one_eq_extendedPointRep {q : ExtendedSpacePoint}
    (hq : extendedPointType q = -1) {g : SL(2, ℝ)}
    (hg : Subgroup.map (MulAut.conj g).toMonoidHom (subgroupH (-1)) =
      extendedPointSubgroup q) :
    (g : Matrix (Fin 2) (Fin 2) ℝ) * iotaMat (-1) *
        ((g⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) = extendedPointRep q := by
  let g₀ : SL(2, ℝ) := Classical.choose (extendedPointType_spec q).2
  have hg₀ : Subgroup.map (MulAut.conj g₀).toMonoidHom (subgroupH (-1)) =
      extendedPointSubgroup q := by
    rw [← hq]; exact Classical.choose_spec (extendedPointType_spec q).2
  have hrep : extendedPointRep q =
      (g₀ : Matrix (Fin 2) (Fin 2) ℝ) * iotaMat (-1) *
        ((g₀⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) := by
    change (g₀ : Matrix (Fin 2) (Fin 2) ℝ) * iotaMat (extendedPointType q) *
        ((g₀⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) = _
    rw [hq]
  rw [hrep]
  exact conj_iotaMat_neg_one_eq_of_conj_eq hg hg₀

/-- For an elliptic extended-space point `q` (`extendedPointType q = -1`), any two conjugators
`g₁, g₂` sending `subgroupH (-1)` onto `extendedPointSubgroup q` yield the same matrix
`g₁ * iotaMat (-1) * g₁⁻¹ = g₂ * iotaMat (-1) * g₂⁻¹`. -/
theorem conj_iotaMat_neg_one_unique {q : ExtendedSpacePoint}
    (hq : extendedPointType q = -1) {g₁ g₂ : SL(2, ℝ)}
    (h₁ : Subgroup.map (MulAut.conj g₁).toMonoidHom (subgroupH (-1)) =
      extendedPointSubgroup q)
    (h₂ : Subgroup.map (MulAut.conj g₂).toMonoidHom (subgroupH (-1)) =
      extendedPointSubgroup q) :
    (g₁ : Matrix (Fin 2) (Fin 2) ℝ) * iotaMat (-1) *
        ((g₁⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) =
      (g₂ : Matrix (Fin 2) (Fin 2) ℝ) * iotaMat (-1) *
        ((g₂⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) :=
  (conj_iotaMat_neg_one_eq_extendedPointRep hq h₁).trans
    (conj_iotaMat_neg_one_eq_extendedPointRep hq h₂).symm

/-- Hyperbolic normalizer classification: any `n : SL(2, ℝ)` normalizing `subgroupH 1` conjugates
`iotaMat 1` to either `iotaMat 1` or `[[1, -1], [-1, 1]]`, and `matK (Real.pi / 2)` witnesses the
latter sign flip. -/
theorem normalizer_subgroupH_one_conj_iotaMat :
    (∀ n : SL(2, ℝ),
      Subgroup.map (MulAut.conj n).toMonoidHom (subgroupH 1) = subgroupH 1 →
        (n : Matrix (Fin 2) (Fin 2) ℝ) * iotaMat 1 *
            ((n⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) = iotaMat 1 ∨
          (n : Matrix (Fin 2) (Fin 2) ℝ) * iotaMat 1 *
            ((n⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) =
            Matrix.of ![![(1 : ℝ), -1], ![-1, 1]]) ∧
      (Subgroup.map (MulAut.conj (matK (Real.pi / 2))).toMonoidHom (subgroupH 1) =
          subgroupH 1 ∧
        (matK (Real.pi / 2) : Matrix (Fin 2) (Fin 2) ℝ) * iotaMat 1 *
            (((matK (Real.pi / 2))⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) =
          Matrix.of ![![(1 : ℝ), -1], ![-1, 1]] ∧
        Matrix.of ![![(1 : ℝ), -1], ![-1, 1]] ≠ iotaMat 1) := by
  constructor
  · intro n hn
    set Q : Matrix (Fin 2) (Fin 2) ℝ :=
      (n : Matrix (Fin 2) (Fin 2) ℝ) * iotaMat 1 *
        ((n⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ)
    obtain ⟨hiso, hinv⟩ := conj_iotaMat_isTauIsotropic_and_invariant (by simp) hn
    have hcent : Q ∈ hTauCentralizer 1 := (mem_hTauCentralizer_iff 1 Q).mpr hinv
    have htr : Q.trace = 2 := trace_sl2_conj_iotaMat n 1
    rcases (mem_hTauCentralizer_and_isTauIsotropic_iff (by simp) Q).mp ⟨hcent, hiso⟩ with
      ⟨c, hc⟩ | ⟨c, hc⟩
    · left
      rw [hc, Matrix.trace_smul, iotaMat_def, Matrix.trace_fin_two] at htr
      have hc1 : c = 1 := by
        simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul] at htr
        linarith
      rw [hc, hc1, one_smul]
    · right
      rw [hc, Matrix.trace_smul, Matrix.trace_fin_two] at htr
      have hcm1 : c = -1 := by
        simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul] at htr
        linarith
      rw [hc, hcm1]; ext i j; fin_cases i <;> fin_cases j <;> simp
  · let k : SL(2, ℝ) := matK (Real.pi / 2)
    have hconj_A (t : ℝ) : k * matAPrime t * k⁻¹ = matAPrime (-t) := by
      apply Matrix.SpecialLinearGroup.ext; intro i j
      rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
        Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, coe_matK,
        Real.cos_pi_div_two, Real.sin_pi_div_two, coe_matAPrime, coe_matAPrime,
        Real.cosh_neg, Real.sinh_neg]
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    refine ⟨?_, ?_, ?_⟩
    · ext x
      simp only [subgroupH_one, Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
        mem_subgroupAPrime_iff]
      constructor
      · rintro ⟨_, ⟨t, rfl⟩, rfl⟩; exact ⟨-t, (hconj_A t).symm⟩
      · rintro ⟨t, rfl⟩; exact ⟨matAPrime (-t), ⟨-t, rfl⟩, by simpa using hconj_A (-t)⟩
    · rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, coe_matK,
        Real.cos_pi_div_two, Real.sin_pi_div_two, iotaMat_def]
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    · intro h; have h01 := congrFun (congrFun h 0) 1; simp [iotaMat_def] at h01; norm_num at h01

/-- Parabolic normalizer ray: for every `u : ℝ`, `matA u` normalizes `subgroupH 0` and conjugates
`iotaMat 0` to `(Real.exp (2 * u)) • normIsoMat 0 (0, Real.exp (-2 * u))`. -/
theorem normalizer_subgroupH_zero_conj_iotaMat_ray (u : ℝ) :
    Subgroup.map (MulAut.conj (matA u)).toMonoidHom (subgroupH 0) = subgroupH 0 ∧
      (matA u : Matrix (Fin 2) (Fin 2) ℝ) * iotaMat 0 *
          (((matA u)⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) =
        (Real.exp (2 * u)) • normIsoMat 0 (0, Real.exp (-2 * u)) := by
  have h1 : Real.exp (-u) * Real.exp u = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have h1' : Real.exp u * Real.exp (-u) = 1 := by rw [mul_comm]; exact h1
  have h2 : Real.exp u * Real.exp u = Real.exp (2 * u) := by rw [← Real.exp_add, two_mul]
  have hconj_N (t : ℝ) : matA u * matNPrime t * (matA u)⁻¹ =
      matNPrime (t * Real.exp (2 * u)) := by
    apply Matrix.SpecialLinearGroup.ext; intro i j
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
      Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, coe_matA, coe_matNPrime,
      coe_matNPrime]
    have h2' : Real.exp u * t * Real.exp u = t * Real.exp (2 * u) := by
      linear_combination t * h2
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, h1, h1', h2']
  refine ⟨?_, ?_⟩
  · ext x
    simp only [subgroupH_zero, Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
      mem_subgroupNPrime_iff]
    constructor
    · rintro ⟨_, ⟨t, rfl⟩, rfl⟩; exact ⟨t * Real.exp (2 * u), (hconj_N t).symm⟩
    · rintro ⟨t, rfl⟩
      refine ⟨matNPrime (t * Real.exp (-2 * u)), ⟨t * Real.exp (-2 * u), rfl⟩, ?_⟩
      rw [hconj_N, mul_assoc, ← Real.exp_add, show -2 * u + 2 * u = 0 by ring, Real.exp_zero,
        mul_one]
  · rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, coe_matA, iotaMat_def,
      normIsoMat_def, extCycleEquiv_apply_def]
    have h3 : Real.exp (2 * u) * Real.exp (-(2 * u)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, h1, h1', h2, h3]

/-- Projective non-proportionality corollary for the parabolic normalizer ray: distinct parameters
`u₁ ≠ u₂` produce `subgroupH 0`-invariant `0`-isotropic matrices that are not scalar multiples of
one another. -/
theorem normalizer_subgroupH_zero_conj_iotaMat_not_proportional {u₁ u₂ : ℝ} (hu : u₁ ≠ u₂) :
    let Q₁ : Matrix (Fin 2) (Fin 2) ℝ :=
      (matA u₁ : Matrix (Fin 2) (Fin 2) ℝ) * iotaMat 0 *
        (((matA u₁)⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ)
    let Q₂ : Matrix (Fin 2) (Fin 2) ℝ :=
      (matA u₂ : Matrix (Fin 2) (Fin 2) ℝ) * iotaMat 0 *
        (((matA u₂)⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ)
    Q₁ ∈ hTauCentralizer 0 ∧ IsTauIsotropic 0 Q₁ ∧
      Q₂ ∈ hTauCentralizer 0 ∧ IsTauIsotropic 0 Q₂ ∧ ¬ ∃ c : ℝ, Q₁ = c • Q₂ := by
  intro Q₁ Q₂
  obtain ⟨hn₁, hray₁⟩ := normalizer_subgroupH_zero_conj_iotaMat_ray u₁
  obtain ⟨hn₂, hray₂⟩ := normalizer_subgroupH_zero_conj_iotaMat_ray u₂
  obtain ⟨hiso₁, hinv₁⟩ := conj_iotaMat_isTauIsotropic_and_invariant (by simp) hn₁
  obtain ⟨hiso₂, hinv₂⟩ := conj_iotaMat_isTauIsotropic_and_invariant (by simp) hn₂
  refine ⟨(mem_hTauCentralizer_iff 0 Q₁).mpr hinv₁, hiso₁,
    (mem_hTauCentralizer_iff 0 Q₂).mpr hinv₂, hiso₂, fun ⟨c, hc⟩ ↦ ?_⟩
  have he (u : ℝ) : ((Real.exp (2 * u)) • normIsoMat 0 (0, Real.exp (-2 * u))) 0 0 = 1 ∧
      ((Real.exp (2 * u)) • normIsoMat 0 (0, Real.exp (-2 * u))) 1 0 = Real.exp (2 * u) := by
    rw [normIsoMat_def, extCycleEquiv_apply_def]
    simp only [Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, smul_eq_mul, zero_add]
    exact ⟨by rw [← Real.exp_add, show 2 * u + -2 * u = 0 by ring, Real.exp_zero],
      mul_one _⟩
  have h00 := congrFun (congrFun hc 0) 0
  have h10 := congrFun (congrFun hc 1) 0
  dsimp only [Q₁, Q₂] at h00 h10
  rw [hray₁, hray₂] at h00 h10
  simp only [Matrix.smul_apply, smul_eq_mul, (he u₁).1, (he u₂).1, (he u₁).2, (he u₂).2,
    mul_one] at h00 h10
  subst h00; rw [one_mul] at h10
  exact hu (by linarith [Real.exp_injective h10])

/-! ### 4. Invariant Family Subgroup Bridge and Joint Non-Vacuity -/

/-- Construct a `NonDegAlignedTriple` from three pairwise distinct non-degenerate endpoint pairs
belonging to the affine invariant interval family `affineITauSet τ t`. -/
noncomputable def tripleOfAffineITauSet {τ t : ℝ} (hpos : 0 < 1 - τ * t ^ 2)
    {x₁ x₂ x₃ y₁ y₂ y₃ : ℝ}
    (h₁ : (x₁, y₁) ∈ affineITauSet τ t) (h₂ : (x₂, y₂) ∈ affineITauSet τ t)
    (h₃ : (x₃, y₃) ∈ affineITauSet τ t)
    (h12 : x₁ ≠ x₂) (h23 : x₂ ≠ x₃) (h31 : x₃ ≠ x₁)
    (hxy₁ : x₁ ≠ y₁) (hxy₂ : x₂ ≠ y₂) (hxy₃ : x₃ ≠ y₃) :
    NonDegAlignedTriple where
  p₁ := (Projectivization.ofReal x₁, Projectivization.ofReal y₁)
  p₂ := (Projectivization.ofReal x₂, Projectivization.ofReal y₂)
  p₃ := (Projectivization.ofReal x₃, Projectivization.ofReal y₃)
  aligned := by
    have hs₁ : iTauGen τ t hpos • Projectivization.ofReal x₁ = Projectivization.ofReal y₁ :=
      ((mem_projITauSet_iff hpos _).mp ((ofReal_prod_mem_projITauSet_iff hpos x₁ y₁).mpr h₁)).symm
    have hs₂ : iTauGen τ t hpos • Projectivization.ofReal x₂ = Projectivization.ofReal y₂ :=
      ((mem_projITauSet_iff hpos _).mp ((ofReal_prod_mem_projITauSet_iff hpos x₂ y₂).mpr h₂)).symm
    have hs₃ : iTauGen τ t hpos • Projectivization.ofReal x₃ = Projectivization.ofReal y₃ :=
      ((mem_projITauSet_iff hpos _).mp ((ofReal_prod_mem_projITauSet_iff hpos x₃ y₃).mpr h₃)).symm
    rw [isAlignedTriple_iff]
    refine ⟨?_, ?_⟩
    · rcases Projectivization.tripleOrient_eq_one_or_neg_one_iff.mpr
        ⟨Projectivization.ofReal_injective.ne h12,
         Projectivization.ofReal_injective.ne h23,
         Projectivization.ofReal_injective.ne h31⟩ with h | h <;> simp [h]
    · rw [← hs₁, ← hs₂, ← hs₃,
        ← Matrix.ProjectiveSpecialLinearGroup.smul_proj_mk (iTauGen τ t hpos),
        ← Matrix.ProjectiveSpecialLinearGroup.smul_proj_mk (iTauGen τ t hpos),
        ← Matrix.ProjectiveSpecialLinearGroup.smul_proj_mk (iTauGen τ t hpos),
        Projectivization.tripleOrient_psl_smul]
  fst_ne := Projectivization.ofReal_injective.ne hxy₁
  snd_ne := Projectivization.ofReal_injective.ne hxy₂
  trd_ne := Projectivization.ofReal_injective.ne hxy₃

@[simp, grind =] theorem tripleOfAffineITauSet_p₁ {τ t : ℝ} (hpos : 0 < 1 - τ * t ^ 2)
    {x₁ x₂ x₃ y₁ y₂ y₃ : ℝ} (h₁ : (x₁, y₁) ∈ affineITauSet τ t)
    (h₂ : (x₂, y₂) ∈ affineITauSet τ t) (h₃ : (x₃, y₃) ∈ affineITauSet τ t)
    (h12 : x₁ ≠ x₂) (h23 : x₂ ≠ x₃) (h31 : x₃ ≠ x₁)
    (hxy₁ : x₁ ≠ y₁) (hxy₂ : x₂ ≠ y₂) (hxy₃ : x₃ ≠ y₃) :
    (tripleOfAffineITauSet hpos h₁ h₂ h₃ h12 h23 h31 hxy₁ hxy₂ hxy₃).p₁ =
      (Projectivization.ofReal x₁, Projectivization.ofReal y₁) := by rfl

@[simp, grind =] theorem tripleOfAffineITauSet_p₂ {τ t : ℝ} (hpos : 0 < 1 - τ * t ^ 2)
    {x₁ x₂ x₃ y₁ y₂ y₃ : ℝ} (h₁ : (x₁, y₁) ∈ affineITauSet τ t)
    (h₂ : (x₂, y₂) ∈ affineITauSet τ t) (h₃ : (x₃, y₃) ∈ affineITauSet τ t)
    (h12 : x₁ ≠ x₂) (h23 : x₂ ≠ x₃) (h31 : x₃ ≠ x₁)
    (hxy₁ : x₁ ≠ y₁) (hxy₂ : x₂ ≠ y₂) (hxy₃ : x₃ ≠ y₃) :
    (tripleOfAffineITauSet hpos h₁ h₂ h₃ h12 h23 h31 hxy₁ hxy₂ hxy₃).p₂ =
      (Projectivization.ofReal x₂, Projectivization.ofReal y₂) := by rfl

@[simp, grind =] theorem tripleOfAffineITauSet_p₃ {τ t : ℝ} (hpos : 0 < 1 - τ * t ^ 2)
    {x₁ x₂ x₃ y₁ y₂ y₃ : ℝ} (h₁ : (x₁, y₁) ∈ affineITauSet τ t)
    (h₂ : (x₂, y₂) ∈ affineITauSet τ t) (h₃ : (x₃, y₃) ∈ affineITauSet τ t)
    (h12 : x₁ ≠ x₂) (h23 : x₂ ≠ x₃) (h31 : x₃ ≠ x₁)
    (hxy₁ : x₁ ≠ y₁) (hxy₂ : x₂ ≠ y₂) (hxy₃ : x₃ ≠ y₃) :
    (tripleOfAffineITauSet hpos h₁ h₂ h₃ h12 h23 h31 hxy₁ hxy₂ hxy₃).p₃ =
      (Projectivization.ofReal x₃, Projectivization.ofReal y₃) := by rfl

/-- If `(x, y) ∈ affineITauSet τ t` is non-degenerate (`x ≠ y`), then automatically `t ≠ 0`. -/
theorem ne_zero_of_mem_affineITauSet_of_ne {τ t x y : ℝ} (hxy : (x, y) ∈ affineITauSet τ t)
    (hne : x ≠ y) : t ≠ 0 := by
  intro ht0; subst ht0
  rw [mem_affineITauSet_iff] at hxy
  apply hne; linarith [show y = x by simpa using hxy.2]

/-- Any non-degenerate aligned triple `T` whose endpoints are three distinct finite pairs in
`affineITauSet τ t` (`0 < 1 - τ t²`, `τ ∈ {-1, 0, 1}`; non-degeneracy `T.fst_ne` entails `t ≠ 0`)
has `T.subgroup = subgroupH τ` and `extendedPointType ⟦T⟧ = τ`. -/
theorem tripleSubgroup_eq_subgroupH_of_eq_ofReal_mem_affineITauSet
    (T : NonDegAlignedTriple) {τ t : ℝ} (hτ : τ ∈ ({-1, 0, 1} : Set ℝ))
    (hpos : 0 < 1 - τ * t ^ 2) {x₁ x₂ x₃ y₁ y₂ y₃ : ℝ}
    (hp₁ : T.p₁ = (Projectivization.ofReal x₁, Projectivization.ofReal y₁))
    (hp₂ : T.p₂ = (Projectivization.ofReal x₂, Projectivization.ofReal y₂))
    (hp₃ : T.p₃ = (Projectivization.ofReal x₃, Projectivization.ofReal y₃))
    (h₁ : (x₁, y₁) ∈ affineITauSet τ t) (h₂ : (x₂, y₂) ∈ affineITauSet τ t)
    (h₃ : (x₃, y₃) ∈ affineITauSet τ t)
    (h12 : x₁ ≠ x₂) (h23 : x₂ ≠ x₃) (h31 : x₃ ≠ x₁) :
    T.subgroup = subgroupH τ ∧ extendedPointType ⟦T⟧ = τ := by
  obtain ⟨hor, hphi, -⟩ :=
    phiXY_eq_iTauGen_of_mem_affineITauSet hτ hpos h₁ h₂ h₃ h12 h23 h31
  have hphi_T : alignedPhi T.p₁ T.p₂ T.p₃ T.aligned = (iTauGen τ t hpos : PSL(2, ℝ)) := by
    rw [← hphi]; symm; rw [eq_alignedPhi_iff]
    exact ⟨by rw [hp₁]; exact phiXY_smul_first _ _ _ _ _ _ hor,
      by rw [hp₂]; exact phiXY_smul_second _ _ _ _ _ _ hor,
      by rw [hp₃]; exact phiXY_smul_third _ _ _ _ _ _ hor⟩
  have hmem : iTauGen τ t hpos ∈ (homH τ).toMonoidHom.range := by
    rw [homH_range τ]; exact iTauGen_mem_subgroupH hτ hpos
  obtain ⟨s₀, hs₀⟩ := hmem
  simp only [ContinuousMonoidHom.coe_toMonoidHom] at hs₀
  have hs : (homH τ (Multiplicative.ofAdd (Multiplicative.toAdd s₀)) : PSL(2, ℝ)) =
      alignedPhi T.p₁ T.p₂ T.p₃ T.aligned := by
    rw [ofAdd_toAdd]
    exact (congrArg (QuotientGroup.mk : SL(2, ℝ) → PSL(2, ℝ)) hs₀).trans hphi_T.symm
  have hne : alignedPhi T.p₁ T.p₂ T.p₃ T.aligned ≠ 1 :=
    alignedPhi_ne_one_of_first_ne T.aligned T.fst_ne
  have hsub : T.subgroup = subgroupH τ := by
    rw [NonDegAlignedTriple.subgroup_def, tripleSubgroup_def,
      ← (range_eq_pslOneParamSubgroup_of_eval_eq hne hs).2, homH_range]
  refine ⟨hsub, ?_⟩
  rw [extendedPointType_eq_iff hτ]
  refine ⟨1, ?_⟩
  rw [extendedPointSubgroup_mk, hsub]; ext x; simp

/-- Specialization of `tripleSubgroup_eq_subgroupH_of_eq_ofReal_mem_affineITauSet` to
`tripleOfAffineITauSet`. -/
theorem tripleSubgroup_eq_subgroupH_of_mem_affineITauSet
    {τ t : ℝ} (hτ : τ ∈ ({-1, 0, 1} : Set ℝ))
    (hpos : 0 < 1 - τ * t ^ 2) {x₁ x₂ x₃ y₁ y₂ y₃ : ℝ}
    (h₁ : (x₁, y₁) ∈ affineITauSet τ t) (h₂ : (x₂, y₂) ∈ affineITauSet τ t)
    (h₃ : (x₃, y₃) ∈ affineITauSet τ t)
    (h12 : x₁ ≠ x₂) (h23 : x₂ ≠ x₃) (h31 : x₃ ≠ x₁)
    (hxy₁ : x₁ ≠ y₁) (hxy₂ : x₂ ≠ y₂) (hxy₃ : x₃ ≠ y₃) :
    let T := tripleOfAffineITauSet hpos h₁ h₂ h₃ h12 h23 h31 hxy₁ hxy₂ hxy₃
    T.subgroup = subgroupH τ ∧ extendedPointType ⟦T⟧ = τ :=
  tripleSubgroup_eq_subgroupH_of_eq_ofReal_mem_affineITauSet _ hτ hpos
    (tripleOfAffineITauSet_p₁ hpos h₁ h₂ h₃ h12 h23 h31 hxy₁ hxy₂ hxy₃)
    (tripleOfAffineITauSet_p₂ hpos h₁ h₂ h₃ h12 h23 h31 hxy₁ hxy₂ hxy₃)
    (tripleOfAffineITauSet_p₃ hpos h₁ h₂ h₃ h12 h23 h31 hxy₁ hxy₂ hxy₃)
    h₁ h₂ h₃ h12 h23 h31

/-- Joint EPH non-vacuity benchmark across all three geometries `τ ∈ {-1, 0, 1}`: explicit
non-degenerate aligned triples constructed from `affineITauSet τ (1 / 2)` at `x₁ = 2, x₂ = 3,
x₃ = 4` realize `extendedPointType ⟦T⟧ = τ`, `T.subgroup = subgroupH τ`, `T.subgroup`-invariance
of `iotaMat τ`, and the corresponding `tripleDiscriminant` sign. -/
theorem eph_extended_space_nonvacuity :
    ∀ τ ∈ ({-1, 0, 1} : Set ℝ),
      let t : ℝ := 1 / 2
      let x₁ : ℝ := 2; let x₂ : ℝ := 3; let x₃ : ℝ := 4
      let y₁ : ℝ := (x₁ + τ * t) / (t * x₁ + 1)
      let y₂ : ℝ := (x₂ + τ * t) / (t * x₂ + 1)
      let y₃ : ℝ := (x₃ + τ * t) / (t * x₃ + 1)
      ∃ T : NonDegAlignedTriple,
        T.p₁ = (Projectivization.ofReal x₁, Projectivization.ofReal y₁) ∧
        T.p₂ = (Projectivization.ofReal x₂, Projectivization.ofReal y₂) ∧
        T.p₃ = (Projectivization.ofReal x₃, Projectivization.ofReal y₃) ∧
        extendedPointType ⟦T⟧ = τ ∧
        T.subgroup = subgroupH τ ∧
        IsTauIsotropic τ (iotaMat τ) ∧
        (∀ s ∈ T.subgroup,
          (s : Matrix (Fin 2) (Fin 2) ℝ) * iotaMat τ *
            ((s⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) = iotaMat τ) ∧
        (τ = -1 → tripleDiscriminant x₁ x₂ x₃ y₁ y₂ y₃ < 0) ∧
        (τ = 0 → tripleDiscriminant x₁ x₂ x₃ y₁ y₂ y₃ = 0) ∧
        (τ = 1 → 0 < tripleDiscriminant x₁ x₂ x₃ y₁ y₂ y₃) := by
  intro τ hτ t x₁ x₂ x₃ y₁ y₂ y₃
  have hpos : 0 < 1 - τ * t ^ 2 := by rcases hτ with rfl | rfl | rfl <;> norm_num [t]
  have h₁ : (x₁, y₁) ∈ affineITauSet τ t := by
    rw [mem_affineITauSet_iff]; exact ⟨by norm_num [t, x₁], rfl⟩
  have h₂ : (x₂, y₂) ∈ affineITauSet τ t := by
    rw [mem_affineITauSet_iff]; exact ⟨by norm_num [t, x₂], rfl⟩
  have h₃ : (x₃, y₃) ∈ affineITauSet τ t := by
    rw [mem_affineITauSet_iff]; exact ⟨by norm_num [t, x₃], rfl⟩
  have hxy₁ : x₁ ≠ y₁ := by rcases hτ with rfl | rfl | rfl <;> norm_num [t, x₁, y₁]
  have hxy₂ : x₂ ≠ y₂ := by rcases hτ with rfl | rfl | rfl <;> norm_num [t, x₂, y₂]
  have hxy₃ : x₃ ≠ y₃ := by rcases hτ with rfl | rfl | rfl <;> norm_num [t, x₃, y₃]
  let T := tripleOfAffineITauSet hpos h₁ h₂ h₃ (by norm_num [x₁, x₂])
    (by norm_num [x₂, x₃]) (by norm_num [x₃, x₁]) hxy₁ hxy₂ hxy₃
  obtain ⟨hsub, htype⟩ :=
    tripleSubgroup_eq_subgroupH_of_mem_affineITauSet hτ hpos h₁ h₂ h₃
      (by norm_num [x₁, x₂]) (by norm_num [x₂, x₃]) (by norm_num [x₃, x₁]) hxy₁ hxy₂ hxy₃
  obtain ⟨hcent, hiso⟩ := iotaMat_mem_hTauCentralizer hτ
  have hinv : ∀ s ∈ T.subgroup,
      (s : Matrix (Fin 2) (Fin 2) ℝ) * iotaMat τ *
        ((s⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) = iotaMat τ := fun s hs ↦
    (mem_hTauCentralizer_iff τ (iotaMat τ)).mp hcent s (hsub ▸ hs)
  obtain ⟨htr_neg, htr_zero, htr_pos⟩ :=
    extendedPointType_ofReal_trichotomy T
      (tripleOfAffineITauSet_p₁ hpos h₁ h₂ h₃ _ _ _ hxy₁ hxy₂ hxy₃)
      (tripleOfAffineITauSet_p₂ hpos h₁ h₂ h₃ _ _ _ hxy₁ hxy₂ hxy₃)
      (tripleOfAffineITauSet_p₃ hpos h₁ h₂ h₃ _ _ _ hxy₁ hxy₂ hxy₃)
  refine ⟨T, rfl, rfl, rfl, htype, hsub, hiso, hinv,
    fun h ↦ htr_neg.mp (htype.trans h),
    fun h ↦ htr_zero.mp (htype.trans h),
    fun h ↦ htr_pos.mp (htype.trans h)⟩

end Papers.arxiv_1507_02257
