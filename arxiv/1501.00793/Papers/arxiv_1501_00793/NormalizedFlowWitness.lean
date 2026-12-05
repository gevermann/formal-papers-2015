module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Songbo Hou, "Quasi-convergence of the Ricci
   flow on locally homogeneous closed 4-manifolds", arXiv:1501.00793,
   https://arxiv.org/abs/1501.00793. Original paper copyright (c) 2015 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1501_00793.ClassA4

import PaperLib.Geometry.GeometricFlowsMinMax.GeneralMetricFlows
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Curvature
import TauCeti.Geometry.Manifold.Riemannian.LieGroup.LeftInvariant
import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic

/-!
# Unconditional Normalized Ricci Flow Witness on `CompactManifoldA4`

Non-degenerate closed-manifold witness instantiating `IsSmoothNormalizedRicciFlowOn` and
`IsSmoothNormalizedRicciFlowOn.metricTotalVolume_eq` (`main.tex:107`) on the compact non-abelian
4-manifold `CompactManifoldA4 = LatticeA4 \ GroupA4`:

* `normalizedRicciFlowA4Quotient s`: explicit volume-normalized rescaling
  `(1 + 11/4 * s)^{-1/11} • ricciFlowA4Quotient ... (((1 + 11/4 * s)^{12/11} - 1) / 3)` on
  `Set.Ioi (-(4 / 11 : ℝ))` with unit initial weights `λ₁ = λ₂ = λ₃ = λ₄ = 1`.
* `isSmoothNormalizedRicciFlowOn_normalizedRicciFlowA4Quotient`: proves
  `IsSmoothNormalizedRicciFlowOn` under standard Lean axioms.
* `normalizedRicciFlowA4Quotient_metricTotalVolume_eq`: applies
  `IsSmoothNormalizedRicciFlowOn.metricTotalVolume_eq`, showing positive constant total volume and
  nonzero Ricci curvature (`metricRicciCLM ≠ 0` at `s = 0`).

## Source correspondence

* `main.tex`, Section 1 (line 107, Eq. (2)) and Section 5
  (lines 351–353).
-/

@[expose] public noncomputable section

open Bundle FiberBundle Filter Function Manifold MeasureTheory Module Set TauCeti Topology
open scoped ContDiff InnerProductSpace Manifold Matrix RealInnerProductSpace TauCeti Topology

namespace Papers.arxiv_1501_00793

section NormalizedWitness

/-- Affine time base `1 + (11 / 4) * s` for the volume-normalized **A4** Ricci flow on
`CompactManifoldA4`. -/
def normA4Base (s : ℝ) : ℝ := 1 + (11 / 4 : ℝ) * s

/-- Reparametrized unnormalized **A4** time `t(s) = ((1 + (11 / 4) s)^{12 / 11} - 1) / 3`. -/
def normA4Time (s : ℝ) : ℝ := (normA4Base s ^ ((12 : ℝ) / 11) - 1) / 3

/-- Volume-normalization conformal factor `c(s) = (1 + (11 / 4) s)^{-1 / 11}` on `s > -4 / 11`
(totalized to `1` outside). -/
def normA4Scale (s : ℝ) : ℝ :=
  if 0 < normA4Base s then normA4Base s ^ (-(1 : ℝ) / 11) else 1

/-- Positivity of `normA4Scale`. -/
theorem normA4Scale_pos (s : ℝ) : 0 < normA4Scale s := by
  dsimp only [normA4Scale]
  split_ifs with h
  · exact Real.rpow_pos_of_pos h _
  · exact zero_lt_one

/-- Explicit volume-normalized Ricci flow `g̃(s)` on the closed non-abelian 4-manifold
`CompactManifoldA4` (`main.tex:107`), obtained by rescaling `ricciFlowA4Quotient` with unit
initial weights: `g̃(s) = normA4Scale s • ricciFlowA4Quotient ... (normA4Time s)`. -/
def normalizedRicciFlowA4Quotient (s : ℝ) :
    ContMDiffRiemannianMetric I4Solv ∞ (E3 × ℝ)
      (fun x : CompactManifoldA4 ↦ TangentSpace I4Solv x) :=
  (ricciFlowA4Quotient 0 0 0 0 0 0 zero_lt_one zero_lt_one zero_lt_one zero_lt_one
    (normA4Time s)).rescale (fun _ ↦ normA4Scale s) contMDiff_const (fun _ ↦ normA4Scale_pos s)

/-- Unfolding lemma for `normalizedRicciFlowA4Quotient`. -/
theorem normalizedRicciFlowA4Quotient_def (s : ℝ) :
    normalizedRicciFlowA4Quotient s =
      (ricciFlowA4Quotient 0 0 0 0 0 0 zero_lt_one zero_lt_one zero_lt_one zero_lt_one
        (normA4Time s)).rescale (fun _ ↦ normA4Scale s) contMDiff_const
        (fun _ ↦ normA4Scale_pos s) :=
  rfl

private theorem normA4Base_pos {s : ℝ} (hs : s ∈ Set.Ioi (-(4 / 11 : ℝ))) :
    0 < normA4Base s := by
  simp only [Set.mem_Ioi] at hs
  dsimp only [normA4Base]
  linarith

private theorem normA4Time_mem {s : ℝ} (hs : s ∈ Set.Ioi (-(4 / 11 : ℝ))) :
    normA4Time s ∈ Set.Ioi (-(1 / 3 : ℝ)) := by
  have hb : 0 < normA4Base s := normA4Base_pos hs
  have hp : 0 < normA4Base s ^ ((12 : ℝ) / 11) := Real.rpow_pos_of_pos hb _
  simp only [Set.mem_Ioi, normA4Time]
  linarith

private theorem isSmoothRicciFlowOn_ricciFlowA4_Ioi :
    TauCeti.Manifold.IsSmoothRicciFlowOn
      (ricciFlowA4 0 0 0 0 0 0 zero_lt_one zero_lt_one zero_lt_one zero_lt_one)
      (Set.Ioi (-(1 / 3 : ℝ))) := by
  have hδ : (1 : ℝ) * 1 / (3 * 1) = 1 / 3 := by norm_num
  have hsub : Set.Ioi (-(1 / 3 : ℝ)) ⊆ Set.Ioi (-((1 : ℝ) * 1 / (3 * 1))) := by
    intro τ hτ; simpa [hδ] using hτ
  let base : ℝ → ℝ := fun τ ↦ 1 + 3 * (1 : ℝ) / ((1 : ℝ) * 1) * τ
  have hbase_smooth : ContDiffOn ℝ ∞ base (Set.Ioi (-((1 : ℝ) * 1 / (3 * 1)))) :=
    contDiffOn_const.add (contDiffOn_const.mul contDiff_id.contDiffOn)
  have hbase_pos : ∀ τ ∈ Set.Ioi (-((1 : ℝ) * 1 / (3 * 1))), base τ ≠ 0 := fun τ hτ ↦
    (solA4_base_pos zero_lt_one zero_lt_one zero_lt_one hτ).ne'
  rw [ricciFlowA4_def]
  refine (isSmoothRicciFlowOn_lieLeftInvariantMetric_iff (I := I4Solv) (G := GroupA4)
    isOpen_Ioi hsub
    (fun t ht ↦ isInnerProductForm_diagForm4 _
      (solA4_pos zero_lt_one zero_lt_one zero_lt_one zero_lt_one ht).1
      (solA4_pos zero_lt_one zero_lt_one zero_lt_one zero_lt_one ht).2.1
      (solA4_pos zero_lt_one zero_lt_one zero_lt_one zero_lt_one ht).2.2.1
      (solA4_pos zero_lt_one zero_lt_one zero_lt_one zero_lt_one ht).2.2.2)
    (fun u v ↦ contDiffOn_diagForm4 _
      (contDiffOn_const.mul (hbase_smooth.rpow contDiffOn_const hbase_pos))
      (contDiffOn_const.mul (hbase_smooth.rpow contDiffOn_const hbase_pos))
      contDiffOn_const
      (contDiffOn_const.mul (hbase_smooth.rpow contDiffOn_const hbase_pos)) u v)
    (fun t ht ↦ lieMetricFamilyOn_of_mem _ _ _ _ ht)).mpr ?_
  refine (isMetricFlowOn_A4_iff 0 0 0 0 0 0
    (solA4_A 1 1 1) (solA4_B 1 1 1) (fun _ ↦ 1) (solA4_D 1 1 1)
    (Set.Ioi (-(1 / 3 : ℝ))) (fun τ hτ ↦
      solA4_pos zero_lt_one zero_lt_one zero_lt_one zero_lt_one (hsub hτ))).mpr
    fun τ hτ ↦ ?_
  have hb := solA4_base_pos zero_lt_one zero_lt_one zero_lt_one (hsub hτ)
  have hb_ne := hb.ne'
  have hbase_deriv : HasDerivAt base 3 τ := by
    simpa [base] using ((hasDerivAt_id' τ).const_mul 3).const_add 1
  have hrpow1 : HasDerivAt (fun s ↦ base s ^ ((1 : ℝ) / 3))
      (3 * ((1 : ℝ) / 3) * base τ ^ ((1 : ℝ) / 3 - 1)) τ :=
    hbase_deriv.rpow_const (p := (1 : ℝ) / 3) (Or.inl hb_ne)
  have hrpow2 : HasDerivAt (fun s ↦ base s ^ (-(1 : ℝ) / 3))
      (3 * (-(1 : ℝ) / 3) * base τ ^ (-(1 : ℝ) / 3 - 1)) τ :=
    hbase_deriv.rpow_const (p := -(1 : ℝ) / 3) (Or.inl hb_ne)
  have hbp_ne : base τ ^ ((1 : ℝ) / 3) ≠ 0 := (Real.rpow_pos_of_pos hb _).ne'
  have hp1 : base τ ^ ((1 : ℝ) / 3 - 1) * base τ ^ ((1 : ℝ) / 3) = base τ ^ (-(1 : ℝ) / 3) := by
    rw [← Real.rpow_add hb]; congr 1; norm_num
  have hp2 : base τ ^ (-(1 : ℝ) / 3 - 1) * base τ ^ ((1 : ℝ) / 3) * base τ ^ ((1 : ℝ) / 3) =
      (base τ ^ (-(1 : ℝ) / 3)) ^ 2 := by
    rw [← Real.rpow_add hb, ← Real.rpow_add hb, sq, ← Real.rpow_add hb]; congr 1; norm_num
  have hA_eq : solA4_A 1 1 1 = fun s ↦ 1 * base s ^ ((1 : ℝ) / 3) := rfl
  have hB_eq : solA4_B 1 1 1 = fun s ↦ 1 * base s ^ (-(1 : ℝ) / 3) := rfl
  have hD_eq : solA4_D 1 1 1 = fun s ↦ 1 * base s ^ ((1 : ℝ) / 3) := rfl
  refine ⟨?_, ?_, hasDerivAt_const τ 1, ?_⟩
  · rw [hA_eq]; refine (hrpow1.const_mul 1).congr_deriv ?_
    change 1 * (3 * ((1 : ℝ) / 3) * base τ ^ ((1 : ℝ) / 3 - 1)) =
      (1 * base τ ^ (-(1 : ℝ) / 3)) / (1 * base τ ^ ((1 : ℝ) / 3))
    rw [← hp1]; field_simp [hbp_ne]
  · rw [hB_eq]; refine (hrpow2.const_mul 1).congr_deriv ?_
    change 1 * (3 * (-(1 : ℝ) / 3) * base τ ^ (-(1 : ℝ) / 3 - 1)) =
      -((1 * base τ ^ (-(1 : ℝ) / 3)) ^ 2 /
        ((1 * base τ ^ ((1 : ℝ) / 3)) * (1 * base τ ^ ((1 : ℝ) / 3))))
    rw [mul_pow, ← hp2]; field_simp [hbp_ne]
  · rw [hD_eq]; refine (hrpow1.const_mul 1).congr_deriv ?_
    change 1 * (3 * ((1 : ℝ) / 3) * base τ ^ ((1 : ℝ) / 3 - 1)) =
      (1 * base τ ^ (-(1 : ℝ) / 3)) / (1 * base τ ^ ((1 : ℝ) / 3))
    rw [← hp1]; field_simp [hbp_ne]

private theorem isSmoothRicciFlowOn_ricciFlowA4Quotient_Ioi :
    TauCeti.Manifold.IsSmoothRicciFlowOn
      (ricciFlowA4Quotient 0 0 0 0 0 0 zero_lt_one zero_lt_one zero_lt_one zero_lt_one)
      (Set.Ioi (-(1 / 3 : ℝ))) :=
  isSmoothRicciFlowOn_quotient
    (g := ricciFlowA4 0 0 0 0 0 0 zero_lt_one zero_lt_one zero_lt_one zero_lt_one)
    (fun t ↦
      ricciFlowA4_smul_invariant 0 0 0 0 0 0 zero_lt_one zero_lt_one zero_lt_one zero_lt_one t)
    isSmoothRicciFlowOn_ricciFlowA4_Ioi

private theorem metricRicciCLM_lieLeftInvariantMetric_A4
    (b : LinearMap.BilinForm ℝ (GroupLieAlgebra I4Solv GroupA4)) (hb : IsInnerProductForm b)
    (x : GroupA4) (a c : GroupLieAlgebra I4Solv GroupA4) :
    TauCeti.Manifold.metricRicciCLM (lieLeftInvariantMetric (I := I4Solv) b hb) x
        (mulInvariantVectorField a x) (mulInvariantVectorField c x) =
      LieAlgebra.ricciOfForm b hb a c := by
  have := finiteDimensional_groupLieAlgebra (I := I4Solv) (G := GroupA4)
  let g := lieLeftInvariantMetric (I := I4Solv) b hb
  let _ : RiemannianBundle (fun y : GroupA4 ↦ TangentSpace I4Solv y) := ⟨g.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle I4Solv ∞ (E3 × ℝ)
      (fun y : GroupA4 ↦ TangentSpace I4Solv y) :=
    Bundle.instIsContMDiffRiemannianBundle g
  rw [TauCeti.Manifold.metricRicciCLM_eq_ricciTensorCLM g (fun _ _ _ ↦ rfl) x,
    TauCeti.Manifold.ricciTensorCLM_apply]
  have hL : ∀ (y : GroupA4) (u v : TangentSpace I4Solv (1 : GroupA4)),
      ⟪mulInvariantVectorField u y, mulInvariantVectorField v y⟫ = ⟪u, v⟫ :=
    fun y u v ↦ by
      change g.inner y (mulInvariantVectorField u y)
        (mulInvariantVectorField v y) = g.inner (1 : GroupA4) u v
      simp [g]
  have hric := (CovariantDerivative.isLeviCivitaConnection_leviCivitaConnection I4Solv)
    |>.ricciTensor_mulInvariantVectorField_eq_metricRicci hL a c x
  dsimp only at hric; rw [hric]
  let _ := LieAlgebra.normedLieRingTangentSpaceOne (I := I4Solv) (G := GroupA4)
  let _ := LieAlgebra.innerProductLieAlgebraTangentSpaceOne (I := I4Solv) (G := GroupA4)
  have _ := LieAlgebra.finiteDimensionalTangentSpaceOne (I := I4Solv) (G := GroupA4)
  let eIso : LieAlgebra.WithMetricForm (GroupLieAlgebra I4Solv GroupA4) b hb ≃ₗᵢ[ℝ]
      TangentSpace I4Solv (1 : GroupA4) :=
    (LieAlgebra.withMetricFormEquiv b hb).toLinearEquiv.isometryOfInner fun u v ↦ by
      change g.inner (1 : GroupA4) (LieAlgebra.ofWithMetricForm b hb u)
        (LieAlgebra.ofWithMetricForm b hb v) = _
      rw [lieLeftInvariantMetric_inner_one]; rfl
  exact LieAlgebra.map_metricRicci eIso (fun _ _ ↦ rfl)
    (LieAlgebra.toWithMetricForm b hb a) (LieAlgebra.toWithMetricForm b hb c)

private theorem metricScalarCurvature_ricciFlowA4Quotient {t : ℝ}
    (ht : t ∈ Set.Ioi (-(1 / 3 : ℝ))) (x : CompactManifoldA4) :
    TauCeti.Manifold.metricScalarCurvature
        (ricciFlowA4Quotient 0 0 0 0 0 0 zero_lt_one zero_lt_one zero_lt_one zero_lt_one t) x =
      -(1 / (2 * (1 + 3 * t))) := by
  have hδ : (1 : ℝ) * 1 / (3 * 1) = 1 / 3 := by norm_num
  have ht' : t ∈ Set.Ioi (-((1 : ℝ) * 1 / (3 * 1))) := by simpa [hδ] using ht
  have hb_pos : 0 < 1 + 3 * t := by
    simpa using solA4_base_pos zero_lt_one zero_lt_one zero_lt_one ht'
  have hpos := solA4_pos zero_lt_one zero_lt_one zero_lt_one zero_lt_one ht'
  obtain ⟨y, rfl⟩ := Quotient.mk_surjective x
  let gq := ricciFlowA4Quotient 0 0 0 0 0 0 zero_lt_one zero_lt_one zero_lt_one zero_lt_one t
  have hgq_scal : TauCeti.Manifold.metricScalarCurvature gq (Quotient.mk _ y) =
      gq.scalarCurvature (Quotient.mk _ y) := by
    let _ : RiemannianBundle (fun z : CompactManifoldA4 ↦ TangentSpace I4Solv z) :=
      ⟨gq.toRiemannianMetric⟩
    let _ : IsContMDiffRiemannianBundle I4Solv ∞ (E3 × ℝ)
        (fun z : CompactManifoldA4 ↦ TangentSpace I4Solv z) :=
      Bundle.instIsContMDiffRiemannianBundle gq
    rw [TauCeti.Manifold.metricScalarCurvature_eq_scalarCurvature gq (fun _ _ _ ↦ rfl),
      ← Bundle.ContMDiffRiemannianMetric.scalarCurvature_eq_scalarCurvature_leviCivitaConnection
        gq rfl]
  change TauCeti.Manifold.metricScalarCurvature gq (Quotient.mk _ y) = _
  rw [hgq_scal]
  dsimp only [gq]
  rw [ricciFlowA4Quotient_def, Bundle.ContMDiffRiemannianMetric.scalarCurvature_quotient]
  let A := solA4_A 1 1 1 t
  let B := solA4_B 1 1 1 t
  let C := (1 : ℝ)
  let D := solA4_D 1 1 1 t
  let w : Fin 4 → ℝ := ![A, B, C, D]
  have hw : ∀ i : Fin 4, 0 < w i := fun i ↦ by
    fin_cases i
    · exact hpos.1
    · exact hpos.2.1
    · exact zero_lt_one
    · exact hpos.2.2.2
  let b := diagForm4 (frameA4 0 0 0 0 0 0) A B C D
  let hb := isInnerProductForm_diagForm4 (frameA4 0 0 0 0 0 0)
    hpos.1 hpos.2.1 zero_lt_one hpos.2.2.2
  let g := lieLeftInvariantMetric (I := I4Solv) b hb
  have hg_eq : ricciFlowA4 0 0 0 0 0 0 zero_lt_one zero_lt_one zero_lt_one zero_lt_one t = g := by
    rw [ricciFlowA4_def, lieMetricFamilyOn_of_mem _ _ _ _ ht']
  rw [hg_eq, Bundle.ContMDiffRiemannianMetric.scalarCurvature_def]
  let _ : RiemannianBundle (fun z : GroupA4 ↦ TangentSpace I4Solv z) := ⟨g.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle I4Solv ∞ (E3 × ℝ)
      (fun z : GroupA4 ↦ TangentSpace I4Solv z) :=
    Bundle.instIsContMDiffRiemannianBundle g
  let α := frameA4 0 0 0 0 0 0
  let u : Fin 4 → TangentSpace I4Solv y :=
    fun i ↦ (Real.sqrt (w i))⁻¹ • mulInvariantVectorField (α i) y
  have hu_orth : Orthonormal ℝ u := orthonormal_iff_ite.mpr fun i j ↦ by
    change g.inner y (u i) (u j) = if i = j then 1 else 0
    simp only [u, map_smul, smul_apply, smul_eq_mul]
    dsimp only [g, b]
    rw [lieLeftInvariantMetric_inner_mulInvariantVectorField, diagForm4_def,
      diagBasisBilin_apply_basis]
    split_ifs with hij
    · subst hij
      have hwi : ![A, B, C, D] i = w i := rfl
      rw [hwi, ← mul_assoc, ← mul_inv, Real.mul_self_sqrt (hw i).le, inv_mul_cancel₀ (hw i).ne']
    · ring
  have hu_span : ⊤ ≤ Submodule.span ℝ (Set.range u) := fun v _ ↦ by
    obtain ⟨a, rfl⟩ := TauCeti.exists_mulInvariantVectorField_eq v
    have hlin : ∀ z : GroupLieAlgebra I4Solv GroupA4,
        mulInvariantVectorField z y =
          ∑ i : Fin 4, α.repr z i • mulInvariantVectorField (α i) y := fun z ↦ by
      conv_lhs => rw [← α.sum_repr z]
      have hadd : ∀ s : Finset (Fin 4),
          mulInvariantVectorField (∑ i ∈ s, α.repr z i • α i) y =
            ∑ i ∈ s, α.repr z i • mulInvariantVectorField (α i) y := fun s ↦ by
        induction s using Finset.induction_on with
        | empty =>
          simp only [Finset.sum_empty]
          change (mfderiv I4Solv I4Solv (y * ·) (1 : GroupA4)) 0 = 0
          rw [map_zero]
        | insert k s hk ih =>
          rw [Finset.sum_insert hk, mulInvariantVectorField_add,
            mulInvariantVectorField_smul, Pi.add_apply, Pi.smul_apply, ih,
            Finset.sum_insert hk]
      exact hadd Finset.univ
    have hm : mulInvariantVectorField a y =
        ∑ i : Fin 4, (α.repr a i * Real.sqrt (w i)) • u i := by
      rw [hlin a]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hsqrt_ne : Real.sqrt (w i) ≠ 0 := Real.sqrt_ne_zero'.mpr (hw i)
      dsimp only [u]
      rw [smul_smul, mul_assoc, mul_inv_cancel₀ hsqrt_ne, mul_one]
    rw [hm]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  let bg : OrthonormalBasis (Fin 4) ℝ (TangentSpace I4Solv y) :=
    OrthonormalBasis.mk hu_orth hu_span
  rw [(CovariantDerivative.leviCivitaConnection I4Solv GroupA4).scalarCurvature_eq_sum y bg]
  have hbg (i : Fin 4) : bg i = u i := by simp [bg, OrthonormalBasis.coe_mk]
  have hterm (i : Fin 4) :
      (CovariantDerivative.leviCivitaConnection I4Solv GroupA4).ricciTensor y (bg i) (bg i) =
        (w i)⁻¹ * LieAlgebra.ricciOfForm b hb (α i) (α i) := by
    rw [hbg i, ← TauCeti.Manifold.ricciTensorCLM_apply,
      ← TauCeti.Manifold.metricRicciCLM_eq_ricciTensorCLM g (fun _ _ _ ↦ rfl) y]
    simp only [u, map_smul, smul_apply, smul_eq_mul]
    dsimp only [g]
    rw [metricRicciCLM_lieLeftInvariantMetric_A4, ← mul_assoc, ← mul_inv,
      Real.mul_self_sqrt (hw i).le]
  simp_rw [hterm, Fin.sum_univ_four]
  have hw0 : w 0 = A := rfl
  have hw1 : w 1 = B := rfl
  have hw2 : w 2 = C := rfl
  have hw3 : w 3 = D := rfl
  have hr0 : LieAlgebra.ricciOfForm b hb (α 0) (α 0) = -B / (2 * D) := by
    simpa [α, b, hb] using
      ricciOfForm_diagForm4_A4 0 0 0 0 0 0 hpos.1 hpos.2.1 zero_lt_one hpos.2.2.2 0 0
  have hr1 : LieAlgebra.ricciOfForm b hb (α 1) (α 1) = B ^ 2 / (2 * A * D) := by
    simpa [α, b, hb] using
      ricciOfForm_diagForm4_A4 0 0 0 0 0 0 hpos.1 hpos.2.1 zero_lt_one hpos.2.2.2 1 1
  have hr2 : LieAlgebra.ricciOfForm b hb (α 2) (α 2) = 0 := by
    simpa [α, b, hb] using
      ricciOfForm_diagForm4_A4 0 0 0 0 0 0 hpos.1 hpos.2.1 zero_lt_one hpos.2.2.2 2 2
  have hr3 : LieAlgebra.ricciOfForm b hb (α 3) (α 3) = -B / (2 * A) := by
    simpa [α, b, hb] using
      ricciOfForm_diagForm4_A4 0 0 0 0 0 0 hpos.1 hpos.2.1 zero_lt_one hpos.2.2.2 3 3
  rw [hw0, hw1, hw2, hw3, hr0, hr1, hr2, hr3]
  have hsum : A⁻¹ * (-B / (2 * D)) + B⁻¹ * (B ^ 2 / (2 * A * D)) + C⁻¹ * 0 +
      D⁻¹ * (-B / (2 * A)) = -(B / (2 * (A * D))) := by
    field_simp [hpos.1.ne', hpos.2.1.ne', hpos.2.2.2.ne']
    ring
  rw [hsum]
  have hr_eq : B / (A * D) = (1 + 3 * t)⁻¹ := by
    dsimp only [A, B, D]
    rw [solA4_A_def, solA4_B_def, solA4_D_def]
    simp only [one_mul, mul_one, div_one]
    rw [← Real.rpow_add hb_pos, ← Real.rpow_sub hb_pos]
    norm_num [Real.rpow_neg_one]
  rw [show -(B / (2 * (A * D))) = -(1 / 2) * (B / (A * D)) by ring, hr_eq]
  field_simp

private theorem isSmoothNormalizedRicciFlowOn_rescaled_reparam
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
    [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
    (hdim : Module.finrank ℝ E = 4)
    {gUnnorm : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    (hrf : TauCeti.Manifold.IsSmoothRicciFlowOn gUnnorm (Set.Ioi (-(1 / 3 : ℝ))))
    (havg_unnorm : ∀ t ∈ Set.Ioi (-(1 / 3 : ℝ)),
      avgScalarCurvature (I := I) (M := M) (gUnnorm t) = -(1 / (2 * (1 + 3 * t)))) :
    IsSmoothNormalizedRicciFlowOn (I := I)
      (fun s ↦ (gUnnorm (normA4Time s)).rescale (fun _ ↦ normA4Scale s) contMDiff_const
        (fun _ ↦ normA4Scale_pos s))
      (Set.Ioi (-(4 / 11 : ℝ))) := by
  let U : Set ℝ := Set.Ioi (-(4 / 11 : ℝ))
  let gNorm : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x) := fun s ↦
    (gUnnorm (normA4Time s)).rescale (fun _ ↦ normA4Scale s) contMDiff_const
      (fun _ ↦ normA4Scale_pos s)
  have hbase_sm : ContDiffOn ℝ ∞ normA4Base U :=
    contDiffOn_const.add (contDiffOn_const.mul contDiff_id.contDiffOn)
  have hbase_ne : ∀ s ∈ U, normA4Base s ≠ 0 := fun s hs ↦ (normA4Base_pos hs).ne'
  have htime_sm : ContDiffOn ℝ ∞ normA4Time U :=
    ((hbase_sm.rpow (contDiffOn_const (c :=
      (12 : ℝ) / 11)) hbase_ne).sub contDiffOn_const).div_const
      3
  have hscale_sm : ContDiffOn ℝ ∞ normA4Scale U := by
    refine (hbase_sm.rpow (contDiffOn_const (c := -(1 : ℝ) / 11)) hbase_ne).congr fun s hs ↦ ?_
    simp [normA4Scale, normA4Base_pos hs]
  refine ⟨?_, ?_⟩
  · rintro ⟨s₀, x₀⟩ ⟨hs₀, _⟩
    let E_bilin := E →L[ℝ] E →L[ℝ] ℝ
    let V_bilin : M → Type _ :=
      fun y ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ
    let triv := trivializationAt E_bilin V_bilin x₀
    have hx₀ : x₀ ∈ triv.baseSet := mem_baseSet_trivializationAt _ _ x₀
    rw [triv.contMDiffWithinAt_iff (IB := I) (n := ∞) (triv.mem_source.mpr hx₀)]
    refine ⟨contMDiffWithinAt_snd, ?_⟩
    have hmap : ContMDiffWithinAt (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) ∞
        (fun q : ℝ × M ↦ (normA4Time q.1, q.2)) (U ×ˢ Set.univ) (s₀, x₀) :=
      ((htime_sm.contMDiffOn.comp (contMDiff_fst (I := 𝓘(ℝ)) (J := I)).contMDiffOn
        fun (q : ℝ × M) (hq : q ∈ U ×ˢ Set.univ) ↦ hq.1)
        (s₀, x₀) ⟨hs₀, mem_univ _⟩).prodMk contMDiffWithinAt_snd
    have hg_comp : ContMDiffWithinAt (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E_bilin)) ∞
        (fun q : ℝ × M ↦
          TotalSpace.mk' E_bilin (E := V_bilin) q.2 ((gUnnorm (normA4Time q.1)).inner q.2))
        (U ×ˢ Set.univ) (s₀, x₀) :=
      (hrf.smooth (normA4Time s₀, x₀) ⟨normA4Time_mem hs₀, mem_univ _⟩).comp (s₀, x₀) hmap
        fun (q : ℝ × M) (hq : q ∈ U ×ˢ Set.univ) ↦
          ⟨normA4Time_mem hq.1, mem_univ _⟩
    have hg_triv := (contMDiffWithinAt_totalSpace_iff.mp hg_comp).2
    have hsc_within : ContMDiffWithinAt (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
        (fun q : ℝ × M ↦ normA4Scale q.1) (U ×ˢ Set.univ) (s₀, x₀) :=
      (hscale_sm.contMDiffOn.comp (contMDiff_fst (I := 𝓘(ℝ)) (J := I)).contMDiffOn
        fun (q : ℝ × M) (hq : q ∈ U ×ˢ Set.univ) ↦ hq.1)
        (s₀, x₀) ⟨hs₀, mem_univ _⟩
    have hprod := hsc_within.smul hg_triv
    have hopen_nbhd : (U ×ˢ triv.baseSet : Set (ℝ × M)) ∈
        𝓝[U ×ˢ Set.univ] (s₀, x₀) :=
      nhdsWithin_le_nhds ((isOpen_Ioi.prod triv.open_baseSet).mem_nhds ⟨hs₀, hx₀⟩)
    have hev : (fun q : ℝ × M ↦
          (triv ⟨q.2, (gNorm q.1).inner q.2⟩).2) =ᶠ[𝓝[U ×ˢ Set.univ] (s₀, x₀)]
        fun q : ℝ × M ↦
          normA4Scale q.1 • (triv ⟨q.2, (gUnnorm (normA4Time q.1)).inner q.2⟩).2 := by
      filter_upwards [hopen_nbhd] with q ⟨_, hq_triv⟩
      have heq_inner : (gNorm q.1).inner q.2 =
          normA4Scale q.1 • (gUnnorm (normA4Time q.1)).inner q.2 := by
        ext v w; exact ContMDiffRiemannianMetric.rescale_inner _ _ _ _ q.2 v w
      rw [heq_inner]
      exact (triv.linear ℝ hq_triv).map_smul _ _
    have hat : (triv ⟨x₀, (gNorm s₀).inner x₀⟩).2 =
        normA4Scale s₀ • (triv ⟨x₀, (gUnnorm (normA4Time s₀)).inner x₀⟩).2 := by
      have heq_inner : (gNorm s₀).inner x₀ =
          normA4Scale s₀ • (gUnnorm (normA4Time s₀)).inner x₀ := by
        ext v w; exact ContMDiffRiemannianMetric.rescale_inner _ _ _ _ x₀ v w
      rw [heq_inner]
      exact (triv.linear ℝ hx₀).map_smul _ _
    exact hprod.congr_of_eventuallyEq hev hat
  · intro s hs x v w
    have hb_pos : 0 < normA4Base s := normA4Base_pos hs
    have hb_ne := hb_pos.ne'
    have hbase_d : HasDerivAt normA4Base (11 / 4 : ℝ) s := by
      have hd := ((hasDerivAt_id' s).const_mul (11 / 4 : ℝ)).const_add 1
      rw [mul_one] at hd
      exact hd.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    have ht_d : HasDerivAt normA4Time (normA4Base s ^ ((1 : ℝ) / 11)) s := by
      have hrp :=
        (hbase_d.rpow_const (p := (12 : ℝ) / 11) (Or.inl hb_ne)).sub_const 1 |>.div_const 3
      refine hrp.congr_deriv ?_
      change (11 / 4 : ℝ) * ((12 : ℝ) / 11) * normA4Base s ^ ((12 : ℝ) / 11 - 1) / 3 =
        normA4Base s ^ ((1 : ℝ) / 11)
      have hexp : (12 : ℝ) / 11 - 1 = (1 : ℝ) / 11 := by norm_num
      rw [hexp]; ring
    have hc_ev : normA4Scale =ᶠ[𝓝 s] fun τ ↦ normA4Base τ ^ (-(1 : ℝ) / 11) := by
      filter_upwards [isOpen_Ioi.mem_nhds hs] with τ hτ
      simp [normA4Scale, normA4Base_pos hτ]
    have hc_d : HasDerivAt normA4Scale (-(1 / 4 : ℝ) * normA4Base s ^ (-(12 : ℝ) / 11)) s := by
      have hrp := hbase_d.rpow_const (p := -(1 : ℝ) / 11) (Or.inl hb_ne)
      refine (hrp.congr_of_eventuallyEq hc_ev).congr_deriv ?_
      have hexp : -(1 : ℝ) / 11 - 1 = -(12 : ℝ) / 11 := by norm_num
      rw [hexp]; ring
    have hg_raw := hrf.flow (normA4Time s) (normA4Time_mem hs) x v w
    dsimp only at hg_raw
    rw [← TauCeti.Manifold.ricciTensor_toNondegenerateMetric_eq_withMetric,
      ← TauCeti.Manifold.metricRicciCLM_eq_toNondegenerateMetric] at hg_raw
    have hmul_d : HasDerivAt (fun τ ↦ (gNorm τ).inner x v w)
        (-(1 / 4 : ℝ) * normA4Base s ^ (-(12 : ℝ) / 11) * (gUnnorm (normA4Time s)).inner x v w +
          normA4Scale s * (-2 * TauCeti.Manifold.metricRicciCLM (gUnnorm (normA4Time s)) x v w *
            normA4Base s ^ ((1 : ℝ) / 11))) s :=
      (hc_d.mul (hg_raw.comp s ht_d)).congr_of_eventuallyEq
        (Eventually.of_forall fun τ ↦
          ContMDiffRiemannianMetric.rescale_inner _ _ _ _ x v w)
    refine hmul_d.congr_deriv ?_
    have hric_sc : TauCeti.Manifold.metricRicciCLM (gNorm s) x v w =
        TauCeti.Manifold.metricRicciCLM (gUnnorm (normA4Time s)) x v w :=
      congrArg (fun L : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ ↦ L v w)
        (_root_.Manifold.metricRicciCLM_rescale_const (gUnnorm (normA4Time s))
          (normA4Scale_pos s) x)
    have havg : avgScalarCurvature (I := I) (M := M) (gNorm s) =
        -(1 / (2 * normA4Base s)) := by
      dsimp only [gNorm]
      rw [avgScalarCurvature_def, ← _root_.Manifold.metricAverageScalarCurvature_def,
        _root_.Manifold.metricAverageScalarCurvature_rescale_const,
        _root_.Manifold.metricAverageScalarCurvature_def, ← avgScalarCurvature_def,
        havg_unnorm (normA4Time s) (normA4Time_mem hs)]
      have h13t : 1 + 3 * normA4Time s = normA4Base s ^ ((12 : ℝ) / 11) := by
        dsimp only [normA4Time]; ring
      have hsc : normA4Scale s = normA4Base s ^ (-(1 : ℝ) / 11) := by
        simp [normA4Scale, hb_pos]
      rw [h13t, hsc, ← Real.rpow_neg hb_pos.le]
      have hexp : -(-(1 : ℝ) / 11) = (1 : ℝ) / 11 := by ring
      rw [hexp,
        show normA4Base s ^ ((1 : ℝ) / 11) * -(1 / (2 * normA4Base s ^ ((12 : ℝ) / 11))) =
          -(1 / 2) * (normA4Base s ^ ((1 : ℝ) / 11) / normA4Base s ^ ((12 : ℝ) / 11)) by ring,
        ← Real.rpow_sub hb_pos]
      norm_num [Real.rpow_neg_one]; ring
    have hsc_val : normA4Scale s = normA4Base s ^ (-(1 : ℝ) / 11) := by
      simp [normA4Scale, hb_pos]
    have hinner_val : (gNorm s).inner x v w =
        normA4Base s ^ (-(1 : ℝ) / 11) * (gUnnorm (normA4Time s)).inner x v w := by
      dsimp only [gNorm]
      rw [ContMDiffRiemannianMetric.rescale_inner, hsc_val]
    have hcancel : normA4Scale s * normA4Base s ^ ((1 : ℝ) / 11) = 1 := by
      rw [hsc_val, ← Real.rpow_add hb_pos, show -(1 : ℝ) / 11 + (1 : ℝ) / 11 = 0 by norm_num,
        Real.rpow_zero]
    have hpow_neg12 : normA4Base s ^ (-(12 : ℝ) / 11) =
        (normA4Base s)⁻¹ * normA4Base s ^ (-(1 : ℝ) / 11) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hb_pos]
      congr 1; norm_num
    rw [hric_sc, havg, hinner_val, hdim]
    calc
      -(1 / 4 : ℝ) * normA4Base s ^ (-(12 : ℝ) / 11) * (gUnnorm (normA4Time s)).inner x v w +
          normA4Scale s * (-2 * TauCeti.Manifold.metricRicciCLM (gUnnorm (normA4Time s)) x v w *
            normA4Base s ^ ((1 : ℝ) / 11))
        = -2 * TauCeti.Manifold.metricRicciCLM (gUnnorm (normA4Time s)) x v w +
            -(1 / 4 : ℝ) * ((normA4Base s)⁻¹ * normA4Base s ^ (-(1 : ℝ) / 11)) *
              (gUnnorm (normA4Time s)).inner x v w := by
          rw [mul_comm (-2 * TauCeti.Manifold.metricRicciCLM (gUnnorm (normA4Time s)) x v w),
            ← mul_assoc (normA4Scale s), hcancel, one_mul, hpow_neg12]; ring
      _ = -2 * TauCeti.Manifold.metricRicciCLM (gUnnorm (normA4Time s)) x v w +
            2 * -(1 / (2 * normA4Base s)) / ((4 : ℕ) : ℝ) *
              (normA4Base s ^ (-(1 : ℝ) / 11) * (gUnnorm (normA4Time s)).inner x v w) := by
          norm_num; field_simp [hb_ne]

/-- Unconditional **non-degenerate closed-manifold witness** for
`IsSmoothNormalizedRicciFlowOn`: `normalizedRicciFlowA4Quotient` solves the normalized Ricci flow
`∂_s g̃ = -2 Ric + (2 r / n) g̃` on `Set.Ioi (-(4 / 11 : ℝ))` over the closed non-abelian
4-manifold `CompactManifoldA4` (`main.tex:107`). -/
theorem isSmoothNormalizedRicciFlowOn_normalizedRicciFlowA4Quotient :
    IsSmoothNormalizedRicciFlowOn (I := I4Solv)
      normalizedRicciFlowA4Quotient (Set.Ioi (-(4 / 11 : ℝ))) :=
  isSmoothNormalizedRicciFlowOn_rescaled_reparam
    (by
      have hf3 : Module.finrank ℝ E3 = 3 := finrank_euclideanSpace_fin
      have hf1 : Module.finrank ℝ ℝ = 1 := Module.finrank_self ℝ
      rw [Module.finrank_prod, hf3, hf1])
    isSmoothRicciFlowOn_ricciFlowA4Quotient_Ioi
    fun t ht ↦ by
      rw [avgScalarCurvature_def]
      have hscal_congr :
          (fun x : CompactManifoldA4 ↦ TauCeti.Manifold.metricScalarCurvature
            (ricciFlowA4Quotient 0 0 0 0 0 0 zero_lt_one zero_lt_one zero_lt_one zero_lt_one t)
            x) = fun _ ↦ -(1 / (2 * (1 + 3 * t))) :=
        funext fun x ↦ metricScalarCurvature_ricciFlowA4Quotient ht x
      rw [hscal_congr, MeasureTheory.integral_const, smul_eq_mul,
        ← TauCeti.Manifold.metricTotalVolume_def,
        mul_div_cancel_left₀ _ (TauCeti.Manifold.metricTotalVolume_pos (I := I4Solv)
          (M := CompactManifoldA4) _).ne']

/-- End-to-end instantiation of `IsSmoothNormalizedRicciFlowOn.metricTotalVolume_eq` on the
closed non-abelian 4-manifold `CompactManifoldA4`, showing preserved positive volume and non-flat
Ricci curvature (`metricRicciCLM ≠ 0` at `s = 0`). -/
theorem normalizedRicciFlowA4Quotient_metricTotalVolume_eq (t s : ℝ)
    (ht : t ∈ Set.Ioi (-(4 / 11 : ℝ))) (hs : s ∈ Set.Ioi (-(4 / 11 : ℝ))) :
    TauCeti.Manifold.metricTotalVolume I4Solv CompactManifoldA4
        (normalizedRicciFlowA4Quotient t) =
      TauCeti.Manifold.metricTotalVolume I4Solv CompactManifoldA4
        (normalizedRicciFlowA4Quotient s) ∧
      0 < TauCeti.Manifold.metricTotalVolume I4Solv CompactManifoldA4
        (normalizedRicciFlowA4Quotient t) ∧
      ∃ x : CompactManifoldA4, ∃ v : TangentSpace I4Solv x,
        TauCeti.Manifold.metricRicciCLM (normalizedRicciFlowA4Quotient 0) x v v ≠ 0 := by
  refine ⟨isSmoothNormalizedRicciFlowOn_normalizedRicciFlowA4Quotient.metricTotalVolume_eq
      isOpen_Ioi (convex_Ioi _) ht hs,
    TauCeti.Manifold.metricTotalVolume_pos (I := I4Solv) (M := CompactManifoldA4) _, ?_⟩
  let q : GroupA4 → CompactManifoldA4 := Quotient.mk (MulAction.orbitRel LatticeA4 GroupA4)
  let x₀ : CompactManifoldA4 := q (1 : GroupA4)
  let v₀ : TangentSpace I4Solv x₀ := mfderiv I4Solv I4Solv q (1 : GroupA4) (basisA4 0)
  refine ⟨x₀, v₀, ?_⟩
  have hbase0 : normA4Base 0 = 1 := by simp [normA4Base]
  have htime0 : normA4Time 0 = 0 := by simp [normA4Time, hbase0]
  have hric_sc :
      TauCeti.Manifold.metricRicciCLM (normalizedRicciFlowA4Quotient 0) x₀ v₀ v₀ =
        TauCeti.Manifold.metricRicciCLM
          (ricciFlowA4Quotient 0 0 0 0 0 0 zero_lt_one zero_lt_one zero_lt_one zero_lt_one 0)
          x₀ v₀ v₀ := by
    rw [normalizedRicciFlowA4Quotient_def, htime0]
    exact congrArg (fun L : TangentSpace I4Solv x₀ →L[ℝ] TangentSpace I4Solv x₀ →L[ℝ] ℝ ↦
        L v₀ v₀)
      (_root_.Manifold.metricRicciCLM_rescale_const _ (normA4Scale_pos 0) x₀)
  let gup := ricciFlowA4 0 0 0 0 0 0 zero_lt_one zero_lt_one zero_lt_one zero_lt_one 0
  let hgup :=
    ricciFlowA4_smul_invariant 0 0 0 0 0 0 zero_lt_one zero_lt_one zero_lt_one zero_lt_one 0
  have hloc : IsLocalDiffeomorph I4Solv I4Solv ((∞ : ℕ∞ω) + 1) q := by
    simpa using (TauCeti.isLocalDiffeomorph_quotientMk (I := I4Solv) (n := ∞)
      (G := LatticeA4) (M := GroupA4))
  have hdesc_eq : gup.quotient hgup =
      gup.descend hloc Quotient.mk_surjective (gup.inner_eq_of_quotientMk_eq hgup) := by
    ext z v w
    obtain ⟨y, rfl⟩ := Quotient.mk_surjective z
    have hinv := (TauCeti.isLocalDiffeomorph_quotientMk (I := I4Solv) (n := ∞)
      (G := LatticeA4) (M := GroupA4)).isInvertible_mfderiv (by simp) y
    obtain ⟨v, rfl⟩ : ∃ u, mfderiv I4Solv I4Solv q y u = v := ⟨_, hinv.self_apply_inverse v⟩
    obtain ⟨w, rfl⟩ : ∃ u, mfderiv I4Solv I4Solv q y u = w := ⟨_, hinv.self_apply_inverse w⟩
    rw [gup.quotient_inner_mfderiv hgup, gup.descend_inner_mfderiv]
  have hric_desc :
      TauCeti.Manifold.metricRicciCLM
          (ricciFlowA4Quotient 0 0 0 0 0 0 zero_lt_one zero_lt_one zero_lt_one zero_lt_one 0)
          x₀ v₀ v₀ =
        TauCeti.Manifold.metricRicciCLM gup (1 : GroupA4) (basisA4 0) (basisA4 0) := by
    rw [ricciFlowA4Quotient_def]
    change TauCeti.Manifold.metricRicciCLM (gup.quotient hgup) x₀ v₀ v₀ = _
    rw [hdesc_eq]
    let gd := gup.descend hloc Quotient.mk_surjective (gup.inner_eq_of_quotientMk_eq hgup)
    let _ : RiemannianBundle (fun z : GroupA4 ↦ TangentSpace I4Solv z) := ⟨gup.toRiemannianMetric⟩
    let _ : IsContMDiffRiemannianBundle I4Solv ∞ (E3 × ℝ)
        (fun z : GroupA4 ↦ TangentSpace I4Solv z) := Bundle.instIsContMDiffRiemannianBundle gup
    let _ : RiemannianBundle (fun z : CompactManifoldA4 ↦ TangentSpace I4Solv z) :=
      ⟨gd.toRiemannianMetric⟩
    let _ : IsContMDiffRiemannianBundle I4Solv ∞ (E3 × ℝ)
        (fun z : CompactManifoldA4 ↦ TangentSpace I4Solv z) :=
      Bundle.instIsContMDiffRiemannianBundle gd
    rw [TauCeti.Manifold.metricRicciCLM_eq_ricciTensorCLM gup (fun _ _ _ ↦ rfl),
      TauCeti.Manifold.metricRicciCLM_eq_ricciTensorCLM gd (fun _ _ _ ↦ rfl),
      TauCeti.Manifold.ricciTensorCLM_apply, TauCeti.Manifold.ricciTensorCLM_apply]
    exact (gup.isLocalRiemannianIsometry_descend hloc Quotient.mk_surjective
      (gup.inner_eq_of_quotientMk_eq hgup)).ricciTensor_mfderiv
      (1 : GroupA4) (basisA4 0) (basisA4 0)
  have hric_val :
      TauCeti.Manifold.metricRicciCLM gup (1 : GroupA4) (basisA4 0) (basisA4 0) = -(1 / 2 : ℝ) := by
    have hδ : (0 : ℝ) ∈ Set.Ioi (-((1 : ℝ) * 1 / (3 * 1))) := by norm_num
    have hg0 : gup = lieLeftInvariantMetric (I := I4Solv)
        (diagForm4 (frameA4 0 0 0 0 0 0) 1 1 1 1)
        (isInnerProductForm_diagForm4 (frameA4 0 0 0 0 0 0)
          zero_lt_one zero_lt_one zero_lt_one zero_lt_one) := by
      dsimp only [gup]
      rw [ricciFlowA4_def, lieMetricFamilyOn_of_mem _ _ _ _ hδ]
      have hA0 : solA4_A 1 1 1 0 = 1 := by rw [solA4_A_def]; norm_num
      have hB0 : solA4_B 1 1 1 0 = 1 := by rw [solA4_B_def]; norm_num
      have hD0 : solA4_D 1 1 1 0 = 1 := by rw [solA4_D_def]; norm_num
      congr 1
      simp only [hA0, hB0, hD0]
    have hframe0 : frameA4 0 0 0 0 0 0 = basisA4 := by
      have hm1 : matLambdaA4 0 0 0 0 0 0 = 1 := by
        ext i j; fin_cases i <;> fin_cases j <;> simp
      change frameTransform basisA4 (matLambdaA4 0 0 0 0 0 0) _ = basisA4
      simp [hm1]
    rw [hg0]
    have h1m : (fun x : GroupA4 ↦ (1 : GroupA4) * x) = id := funext one_mul
    have hmul1 : mulInvariantVectorField (frameA4 0 0 0 0 0 0 0) (1 : GroupA4) = basisA4 0 := by
      rw [hframe0]
      change mfderiv I4Solv I4Solv (fun x : GroupA4 ↦ (1 : GroupA4) * x) 1 (basisA4 0) = basisA4 0
      rw [h1m, mfderiv_id]; rfl
    have hcalc := metricRicciCLM_lieLeftInvariantMetric_A4
      (diagForm4 (frameA4 0 0 0 0 0 0) 1 1 1 1)
      (isInnerProductForm_diagForm4 (frameA4 0 0 0 0 0 0)
        zero_lt_one zero_lt_one zero_lt_one zero_lt_one)
      (1 : GroupA4) (frameA4 0 0 0 0 0 0 0) (frameA4 0 0 0 0 0 0 0)
    rw [hmul1] at hcalc
    rw [hcalc, ricciOfForm_diagForm4_A4 0 0 0 0 0 0 zero_lt_one zero_lt_one zero_lt_one zero_lt_one
      0 0]
    norm_num
  rw [hric_sc, hric_desc, hric_val]
  norm_num

end NormalizedWitness

end Papers.arxiv_1501_00793

end
