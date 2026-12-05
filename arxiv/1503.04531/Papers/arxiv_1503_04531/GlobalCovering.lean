module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. A. Lykov, V. A. Malyshev, "Liouville
   ergodicity of linear multi-particle hamiltonian system with one marked particle velocity
   flips", arXiv:1503.04531, https://arxiv.org/abs/1503.04531. Public domain dedication under CC
   Public Domain (https://creativecommons.org/licenses/publicdomain/), provided without
   warranties. Modifications: formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_1503_04531.ContractionAndClosure
public import Papers.arxiv_1503_04531.Defs
public import Papers.arxiv_1503_04531.LiouvilleMeasure
public import Papers.arxiv_1503_04531.LocalCovering
public import TauCeti.Geometry.Manifold.Measure

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.Analysis.Analytic.IsolatedZeros
import TauCeti.Analysis.InnerProductSpace.NormDet
import TauCeti.Analysis.Normed.Algebra.Basic
import TauCeti.Geometry.Euclidean.Volume.Sphere
import TauCeti.Geometry.Manifold.Instances.Sphere
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Function.AreaFormula.Integral
import TauCeti.MeasureTheory.Measure.Haar.Differentiable

/-!
# Sharp Global Covering Theorem and Analytic Null-Set Equivalence

This module proves:
- time-reversal symmetry `timeRevCLM` and energy isometry properties of `jumpEval` / `jumpInv`;
- the sharp global covering theorem (Theorem 1, `main.tex:274-280, 1011-1056`) via
  local Banach contraction and exact time reversal, together with its counterexample at
  $\psi = 0$;
- Lebesgue nullity of real-analytic zero loci (`volume_zeroSet_eq_zero_of_analyticOnNhd`) and
  equivalence between unit-sphere volume nullity and manifold chartwise nullity
  (`toSphere_eq_zero_iff_isNullSet`).
-/

public section

open Filter Function Manifold MeasureTheory Measure Metric Module Set Topology
open scoped ContDiff ENNReal InnerProductSpace Manifold Matrix NNReal

namespace Papers.arxiv_1503_04531

noncomputable section

section CoveringHelpers

variable {N : ℕ}

/-- Linearity of `jumpEval V · m τ` with respect to subtraction in the initial state. -/
lemma jumpEval_sub [NeZero N] (V : Matrix (Fin N) (Fin N) ℝ) (u w : PhaseSpace N) :
    ∀ (m : ℕ) (τ : Fin m → ℝ),
      jumpEval V (u - w) m τ = jumpEval V u m τ - jumpEval V w m τ
  | 0, _ => by rw [jumpEval_zero, jumpEval_zero, jumpEval_zero]
  | m + 1, τ => by
    rw [jumpEval_succ, jumpEval_succ, jumpEval_succ, jumpEval_sub V u w m (Fin.init τ), map_sub]

private lemma jumpEval_cons_local [NeZero N] (V : Matrix (Fin N) (Fin N) ℝ) (φ : PhaseSpace N)
    (t₀ : ℝ) : ∀ (m : ℕ) (s : Fin m → ℝ),
      jumpEval V φ (m + 1) (Fin.cons t₀ s) = jumpEval V (jumpMap V t₀ φ) m s
  | 0, _ => by rw [jumpEval_succ, jumpEval_zero, jumpEval_zero]; rfl
  | m + 1, s => by
    have hinit : Fin.init (Fin.cons (α := fun _ ↦ ℝ) t₀ s) =
        Fin.cons (α := fun _ ↦ ℝ) t₀ (Fin.init s) := by ext i; cases i using Fin.cases <;> rfl
    rw [jumpEval_succ, show Fin.cons (α := fun _ ↦ ℝ) t₀ s (Fin.last (m + 1)) = s (Fin.last m) by
      simp, hinit, jumpEval_cons_local V φ t₀ m (Fin.init s), ← jumpEval_succ]

private lemma jumpEval_add_local [NeZero N] (V : Matrix (Fin N) (Fin N) ℝ) (ψ : PhaseSpace N)
    (m₁ : ℕ) : ∀ (m₂ : ℕ) (τ : Fin (m₁ + m₂) → ℝ),
      jumpEval V ψ (m₁ + m₂) τ =
        jumpEval V (jumpEval V ψ m₁ (fun i ↦ τ (Fin.castAdd m₂ i))) m₂
          (fun j ↦ τ (Fin.natAdd m₁ j))
  | 0, _ => by rw [jumpEval_zero]; rfl
  | m₂ + 1, τ => by
    have hstep : jumpEval V ψ (m₁ + (m₂ + 1)) τ =
        jumpMap V (τ (Fin.last (m₁ + m₂))) (jumpEval V ψ (m₁ + m₂) (Fin.init τ)) :=
      jumpEval_succ V ψ (m₁ + m₂) τ
    rw [hstep, jumpEval_succ, jumpEval_add_local V ψ m₁ m₂ (Fin.init τ)]; rfl

/-- Concatenation law for `jumpEval` along `Fin.append`. -/
lemma jumpEval_append [NeZero N] (V : Matrix (Fin N) (Fin N) ℝ) (ψ : PhaseSpace N)
    (m₁ m₂ : ℕ) (τ₁ : Fin m₁ → ℝ) (τ₂ : Fin m₂ → ℝ) :
    jumpEval V ψ (m₁ + m₂) (Fin.append τ₁ τ₂) = jumpEval V (jumpEval V ψ m₁ τ₁) m₂ τ₂ := by
  rw [jumpEval_add_local,
    show (fun i : Fin m₁ ↦ Fin.append τ₁ τ₂ (Fin.castAdd m₂ i)) = τ₁ from
      funext (Fin.append_left τ₁ τ₂),
    show (fun j : Fin m₂ ↦ Fin.append τ₁ τ₂ (Fin.natAdd m₁ j)) = τ₂ from
      funext (Fin.append_right τ₁ τ₂)]

/-- Conservation of Hamiltonian energy along the inverse iterated jump operator `jumpInv`. -/
lemma hamiltonian_jumpInv [NeZero N] (V : Matrix (Fin N) (Fin N) ℝ) (hV : V.IsHermitian)
    (φ : PhaseSpace N) : ∀ (m : ℕ) (τ : Fin m → ℝ),
      hamiltonian V (jumpInv V m τ φ) = hamiltonian V φ
  | 0, _ => by rw [jumpInv_zero]
  | m + 1, τ => by
    rw [jumpInv_succ, hamiltonian_jumpInv V hV _ m (Fin.init τ), hamiltonian_hamFlow V hV,
      hamiltonian_velFlip]

/-- The iterated jump map `jumpEval V · m τ` is an isometry for the normalized energy norm
induced by `energyToSphereCLE`. -/
lemma energyToSphereCLE_dist_jumpEval [NeZero N] {V : Matrix (Fin N) (Fin N) ℝ} (hV : V.PosDef)
    {h : ℝ} (hh : 0 < h) (u w : PhaseSpace N) (m : ℕ) (τ : Fin m → ℝ) :
    ‖energyToSphereCLE hV hh (jumpEval V u m τ - jumpEval V w m τ)‖ =
      ‖energyToSphereCLE hV hh (u - w)‖ := by
  have hsq : ‖energyToSphereCLE hV hh (jumpEval V u m τ - jumpEval V w m τ)‖ ^ 2 =
      ‖energyToSphereCLE hV hh (u - w)‖ ^ 2 := by
    rw [energyToSphereCLE_apply, energyToSphereCLE_apply,
      norm_sq_energyToSphereCLM hV hh, norm_sq_energyToSphereCLM hV hh,
      ← jumpEval_sub, hamiltonian_jumpEval V hV.isHermitian]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private def timeRevCLM (N : ℕ) : PhaseSpace N →L[ℝ] PhaseSpace N :=
  LinearMap.toContinuousLinearMap
    { toFun := fun ψ ↦ mkPhase (qPart ψ) (-pPart ψ)
      map_add' := fun u w ↦ by ext x; cases x <;> simp; ring
      map_smul' := fun c ψ ↦ by ext x; cases x <;> simp }

private lemma timeRevCLM_apply (ψ : PhaseSpace N) :
    timeRevCLM N ψ = mkPhase (qPart ψ) (-pPart ψ) := by rfl

private lemma timeRevCLM_timeRevCLM (ψ : PhaseSpace N) :
    timeRevCLM N (timeRevCLM N ψ) = ψ := by
  simp [timeRevCLM_apply, mkPhase_qPart_pPart]

private lemma timeRevCLM_velFlip [NeZero N] (ψ : PhaseSpace N) :
    timeRevCLM N (velFlip ψ) = velFlip (timeRevCLM N ψ) := by
  ext x
  cases x with
  | inl j =>
    rw [← qPart_apply, ← qPart_apply, timeRevCLM_apply, qPart_mkPhase, qPart_velFlip,
      qPart_velFlip, timeRevCLM_apply, qPart_mkPhase]
  | inr j =>
    rw [← pPart_apply, ← pPart_apply, timeRevCLM_apply, pPart_mkPhase, PiLp.neg_apply,
      pPart_velFlip_apply, pPart_velFlip_apply, timeRevCLM_apply, pPart_mkPhase, PiLp.neg_apply]
    split_ifs <;> simp

private lemma hamiltonian_timeRevCLM (V : Matrix (Fin N) (Fin N) ℝ) (ψ : PhaseSpace N) :
    hamiltonian V (timeRevCLM N ψ) = hamiltonian V ψ := by
  simp [hamiltonian_def, timeRevCLM_apply]

private lemma timeRevCLM_hamMatrix (V : Matrix (Fin N) (Fin N) ℝ) (ψ : PhaseSpace N) :
    timeRevCLM N (Matrix.toEuclideanCLM (𝕜 := ℝ) (hamMatrix V) ψ) =
      -Matrix.toEuclideanCLM (𝕜 := ℝ) (hamMatrix V) (timeRevCLM N ψ) := by
  rw [hamMatrix_toEuclideanCLM_apply, timeRevCLM_apply, qPart_mkPhase, pPart_mkPhase,
    hamMatrix_toEuclideanCLM_apply, timeRevCLM_apply, qPart_mkPhase, pPart_mkPhase,
    ← mkPhase_neg]
  simp only [neg_neg]

private lemma timeRevCLM_hamFlow (V : Matrix (Fin N) (Fin N) ℝ) (t : ℝ) (ψ : PhaseSpace N) :
    timeRevCLM N (hamFlow V t ψ) = hamFlow V (-t) (timeRevCLM N ψ) := by
  let : NormedAlgebra ℚ (PhaseSpace N →L[ℝ] PhaseSpace N) := TauCeti.normedAlgebraRatOfReal
  let A : PhaseSpace N →L[ℝ] PhaseSpace N := Matrix.toEuclideanCLM (𝕜 := ℝ) (hamMatrix V)
  let T : PhaseSpace N →L[ℝ] PhaseSpace N := timeRevCLM N
  have h1 : T.comp (t • A) = ((-t) • A).comp T := by
    refine ContinuousLinearMap.ext fun u ↦ ?_
    change T (t • A u) = (-t) • A (T u)
    rw [map_smul, neg_smul, timeRevCLM_hamMatrix, smul_neg]
  have hpow : ∀ n : ℕ, T.comp ((t • A) ^ n) = (((-t) • A) ^ n).comp T := fun n ↦ by
    induction n with
    | zero => ext u; simp
    | succ n ih =>
      calc T.comp ((t • A) ^ (n + 1))
          = (T.comp (t • A)).comp ((t • A) ^ n) := by
              ext u; simp [pow_succ', ContinuousLinearMap.mul_def]
        _ = (((-t) • A).comp T).comp ((t • A) ^ n) := by rw [h1]
        _ = ((-t) • A).comp (T.comp ((t • A) ^ n)) := rfl
        _ = ((-t) • A).comp ((((-t) • A) ^ n).comp T) := by rw [ih]
        _ = (((-t) • A) ^ (n + 1)).comp T := by
              ext u; simp [pow_succ', ContinuousLinearMap.mul_def]
  have hexp1 : hamFlow V t = NormedSpace.exp (t • A) := hamFlow_def V t
  have hexp2 : hamFlow V (-t) = NormedSpace.exp ((-t) • A) := hamFlow_def V (-t)
  rw [hexp1, hexp2]
  have hsum := NormedSpace.exp_eq_tsum (𝕂 := ℝ) (𝔸 := PhaseSpace N →L[ℝ] PhaseSpace N)
  have hs1 : Summable fun n : ℕ ↦ (n.factorial : ℝ)⁻¹ • (t • A) ^ n := by
    simpa [NormedSpace.expSeries_apply_eq] using
      (NormedSpace.expSeries_summable (𝕂 := ℝ) (t • A) : Summable _)
  have hs2 : Summable fun n : ℕ ↦ (n.factorial : ℝ)⁻¹ • ((-t) • A) ^ n := by
    simpa [NormedSpace.expSeries_apply_eq] using
      (NormedSpace.expSeries_summable (𝕂 := ℝ) ((-t) • A) : Summable _)
  have hlhs : T (NormedSpace.exp (t • A) ψ) =
      ∑' n : ℕ, (n.factorial : ℝ)⁻¹ • T (((t • A) ^ n) ψ) := by
    have hlhs1 : (∑' n : ℕ, (n.factorial : ℝ)⁻¹ • (t • A) ^ n) ψ =
        ∑' n : ℕ, (n.factorial : ℝ)⁻¹ • ((t • A) ^ n) ψ := by
      simpa [ContinuousLinearMap.apply_apply] using
        (ContinuousLinearMap.apply ℝ (PhaseSpace N) ψ).map_tsum hs1
    have hs_ev : Summable fun n : ℕ ↦ (n.factorial : ℝ)⁻¹ • ((t • A) ^ n) ψ := by
      simpa [ContinuousLinearMap.apply_apply] using
        (ContinuousLinearMap.apply ℝ (PhaseSpace N) ψ).summable hs1
    rw [congrFun hsum (t • A), hlhs1, T.map_tsum hs_ev]
    refine tsum_congr fun n ↦ ?_
    simp
  have hrhs : NormedSpace.exp ((-t) • A) (T ψ) =
      ∑' n : ℕ, (n.factorial : ℝ)⁻¹ • (((-t) • A) ^ n) (T ψ) := by
    have hrhs1 : (∑' n : ℕ, (n.factorial : ℝ)⁻¹ • ((-t) • A) ^ n) (T ψ) =
        ∑' n : ℕ, (n.factorial : ℝ)⁻¹ • (((-t) • A) ^ n) (T ψ) := by
      simpa [ContinuousLinearMap.apply_apply] using
        (ContinuousLinearMap.apply ℝ (PhaseSpace N) (T ψ)).map_tsum hs2
    rw [congrFun hsum ((-t) • A), hrhs1]
  change T (NormedSpace.exp (t • A) ψ) = NormedSpace.exp ((-t) • A) (T ψ)
  rw [hlhs, hrhs]
  refine tsum_congr fun n ↦ ?_
  congr 1
  exact congrArg (· ψ) (hpow n)

private lemma jumpEval_timeRev_velFlip_eq_self [NeZero N] (V : Matrix (Fin N) (Fin N) ℝ)
    (φ : PhaseSpace N) : ∀ (m : ℕ) (s : Fin m → ℝ),
      jumpEval V (timeRevCLM N (velFlip (jumpEval V (velFlip (timeRevCLM N φ)) m s)))
        m (s ∘ Fin.rev) = φ
  | 0, _ => by rw [jumpEval_zero, jumpEval_zero, velFlip_velFlip, timeRevCLM_timeRevCLM]
  | m + 1, s => by
    have hcons : Fin.cons (s 0) (Fin.tail s) = s := Fin.cons_self_tail s
    have hrev : s ∘ Fin.rev = Fin.snoc (Fin.tail s ∘ Fin.rev) (s 0) := by
      ext i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simp
      · simp [Fin.tail, Fin.rev_castSucc]
    have hinner : jumpMap V (s 0) (velFlip (timeRevCLM N φ)) =
        velFlip (timeRevCLM N (hamFlow V (-(s 0)) (velFlip φ))) := by
      rw [jumpMap_apply, timeRevCLM_hamFlow, neg_neg, timeRevCLM_velFlip]
    calc jumpEval V (timeRevCLM N (velFlip (jumpEval V (velFlip (timeRevCLM N φ)) (m + 1) s)))
          (m + 1) (s ∘ Fin.rev)
        = jumpEval V (timeRevCLM N (velFlip (jumpEval V (velFlip (timeRevCLM N
            (hamFlow V (-(s 0)) (velFlip φ)))) m (Fin.tail s)))) (m + 1)
            (Fin.snoc (Fin.tail s ∘ Fin.rev) (s 0)) := by
          nth_rw 1 [← hcons]
          rw [jumpEval_cons_local, hinner, hrev]
      _ = jumpMap V (s 0) (hamFlow V (-(s 0)) (velFlip φ)) := by
          rw [jumpEval_succ, Fin.snoc_last, Fin.init_snoc,
            jumpEval_timeRev_velFlip_eq_self V (hamFlow V (-(s 0)) (velFlip φ)) m (Fin.tail s)]
      _ = φ := by
          rw [jumpMap_apply]
          have hc := congrArg (· (velFlip φ)) (hamFlow_comp_neg V (s 0))
          rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hc
          rw [hc, velFlip_velFlip]

private lemma closure_image_posOrthant_eq_closure_reachableSet [NeZero N]
    (V : Matrix (Fin N) (Fin N) ℝ) (m : ℕ) (ψ : PhaseSpace N) :
    closure (jumpEval V ψ m '' posOrthant m) = closure (reachableSet V m ψ) := by
  refine Set.Subset.antisymm (closure_mono (posOrthant_image_subset_reachableSet V m ψ)) ?_
  refine closure_minimal ?_ isClosed_closure
  intro x hx
  rw [mem_reachableSet_iff] at hx
  obtain ⟨τ, hτ, rfl⟩ := hx
  have htend : Tendsto (fun n : ℕ ↦ jumpEval V ψ m (fun i ↦ τ i + 1 / (n + 1 : ℝ)))
      atTop (𝓝 (jumpEval V ψ m τ)) :=
    ((continuous_jumpEval V ψ m).continuousAt.tendsto).comp
      (tendsto_pi_nhds.mpr fun i ↦ by
        simpa using (tendsto_const_nhds (x := τ i)).add
          (tendsto_one_div_add_atTop_nhds_zero_nat :
            Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0)))
  refine mem_closure_of_tendsto htend (Eventually.of_forall fun n ↦ ⟨_, ?_, rfl⟩)
  rw [mem_posOrthant_iff]
  intro i
  have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  linarith [hτ i]

private lemma contDiff_jumpEval_uncurry [NeZero N] (V : Matrix (Fin N) (Fin N) ℝ) :
    ∀ k : ℕ, ContDiff ℝ ∞ (fun p : PhaseSpace N × (Fin k → ℝ) ↦ jumpEval V p.1 k p.2)
  | 0 => by
    simpa [jumpEval_zero] using contDiff_fst
  | m + 1 => by
    have heq : (fun p : PhaseSpace N × (Fin (m + 1) → ℝ) ↦ jumpEval V p.1 (m + 1) p.2) =
        (fun q : ℝ × PhaseSpace N ↦ jumpMap V q.1 q.2) ∘
          (fun p : PhaseSpace N × (Fin (m + 1) → ℝ) ↦
            (p.2 (Fin.last m), jumpEval V p.1 m (Fin.init p.2))) := by
      funext p
      exact jumpEval_succ V p.1 m p.2
    rw [heq]
    refine (analyticOnNhd_jumpMap V).contDiff.comp ?_
    refine ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (m + 1) ↦ ℝ)
      (Fin.last m)).contDiff.comp contDiff_snd).prodMk ?_
    refine (contDiff_jumpEval_uncurry V m).comp (contDiff_fst.prodMk ?_)
    exact (contDiff_pi.mpr fun i ↦
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (m + 1) ↦ ℝ)
        (Fin.castSucc i)).contDiff).comp contDiff_snd

private lemma eq_of_orthogonalProjection_eq_on_unit_sphere {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {v₀ a b : E} (hv₀ : ‖v₀‖ = 1) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (ha_pos : 0 < ⟪a, v₀⟫_ℝ) (hb_pos : 0 < ⟪b, v₀⟫_ℝ)
    (hproj : (ℝ ∙ v₀)ᗮ.orthogonalProjectionOnto a =
      (ℝ ∙ v₀)ᗮ.orthogonalProjectionOnto b) : a = b := by
  have hdecomp : ∀ x : E,
      x = ((ℝ ∙ v₀)ᗮ.orthogonalProjectionOnto x : E) + ⟪x, v₀⟫_ℝ • v₀ := fun x ↦ by
    have hmem : x - ((ℝ ∙ v₀)ᗮ.orthogonalProjectionOnto x : E) ∈ (ℝ ∙ v₀) := by
      have heq : ((ℝ ∙ v₀)ᗮ.orthogonalProjectionOnto x : E) = x - (ℝ ∙ v₀).starProjection x :=
        congrArg Subtype.val (Submodule.orthogonalProjectionOnto_orthogonal x)
      rw [heq, sub_sub_cancel, Submodule.starProjection_apply]
      exact ((ℝ ∙ v₀).orthogonalProjectionOnto x).2
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
    have hproj_orth : ⟪((ℝ ∙ v₀)ᗮ.orthogonalProjectionOnto x : E), v₀⟫_ℝ = 0 := by
      rw [real_inner_comm]
      exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp
        ((ℝ ∙ v₀)ᗮ.orthogonalProjectionOnto x).2
    have hc_val : c = ⟪x, v₀⟫_ℝ := by
      have hinner := congrArg (⟪·, v₀⟫_ℝ) hc
      rw [inner_smul_left, starRingEnd_apply, star_trivial, real_inner_self_eq_norm_sq, hv₀,
        one_pow, mul_one, inner_sub_left, hproj_orth, sub_zero] at hinner
      exact hinner
    rw [← hc_val]
    exact eq_add_of_sub_eq' hc.symm
  have hnorm_sq : ∀ x : E,
      ‖x‖ ^ 2 = ‖(ℝ ∙ v₀)ᗮ.orthogonalProjectionOnto x‖ ^ 2 + ⟪x, v₀⟫_ℝ ^ 2 := fun x ↦ by
    have hproj_orth : ⟪((ℝ ∙ v₀)ᗮ.orthogonalProjectionOnto x : E), v₀⟫_ℝ = 0 := by
      rw [real_inner_comm]
      exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp
        ((ℝ ∙ v₀)ᗮ.orthogonalProjectionOnto x).2
    have h1 : ⟪((ℝ ∙ v₀)ᗮ.orthogonalProjectionOnto x : E), ⟪x, v₀⟫_ℝ • v₀⟫_ℝ = 0 := by
      rw [inner_smul_right, hproj_orth, mul_zero]
    have h2 : ⟪⟪x, v₀⟫_ℝ • v₀, ((ℝ ∙ v₀)ᗮ.orthogonalProjectionOnto x : E)⟫_ℝ = 0 := by
      rw [real_inner_comm]; exact h1
    nth_rw 1 [hdecomp x]
    rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right, h1, h2,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs, hv₀,
      mul_one, sq_abs]
    simp
  have hsq : ⟪a, v₀⟫_ℝ ^ 2 = ⟪b, v₀⟫_ℝ ^ 2 := by
    have ha' := hnorm_sq a
    have hb' := hnorm_sq b
    rw [ha, one_pow] at ha'
    rw [hb, one_pow, ← hproj] at hb'
    linarith
  have hip : ⟪a, v₀⟫_ℝ = ⟪b, v₀⟫_ℝ := (sq_eq_sq₀ ha_pos.le hb_pos.le).mp hsq
  rw [hdecomp a, hdecomp b, hproj, hip]

private lemma exists_ball_covering_near_point [NeZero N] {V : SymMatrix N} (hV : V ∈ Vplus N)
    {h : ℝ} (hh : 0 < h) (φ₀ : energySurface V.1 h) :
    ∃ (r_φ : ℝ) (U : Set (energySurface V.1 h)),
      0 < r_φ ∧ IsOpen U ∧ U.Nonempty ∧
        ∀ φ : energySurface V.1 h, ‖φ.1 - φ₀.1‖ < r_φ →
          U ⊆ Subtype.val ⁻¹' (jumpEval V.1 φ.1 (2 * N - 1) '' posOrthant (2 * N - 1)) := by
  have hN : 1 ≤ N := Nat.pos_of_ne_zero (NeZero.ne N)
  let k : ℕ := 2 * N - 1
  have hk1 : 1 ≤ k := by omega
  have hVpos : V.1.PosDef := posDef_of_mem_Vplus hV
  obtain ⟨τ₀, hτ₀_pos, hτ₀_inj⟩ :=
    exists_posOrthant_injective_fderiv_jumpEval hV hh φ₀.2 hk1 le_rfl
  let T : PhaseSpace N ≃L[ℝ] PhaseSpace N := energyToSphereCLE hVpos hh
  let v₀ : PhaseSpace N := T (jumpEval V.1 φ₀.1 k τ₀)
  have hv₀_norm : ‖v₀‖ = 1 := by
    have hmem : jumpEval V.1 φ₀.1 k τ₀ ∈ energySurface V.1 h := by
      rw [mem_energySurface_iff, hamiltonian_jumpEval V.1 hVpos.isHermitian]
      exact (mem_energySurface_iff V.1 h φ₀.1).mp φ₀.2
    rw [mem_energySurface_iff_energyToSphereCLM_mem_sphere hVpos hh,
      ← energyToSphereCLE_apply hVpos hh] at hmem
    exact mem_sphere_zero_iff_norm.mp hmem
  have hv₀_ne : v₀ ≠ 0 := norm_ne_zero_iff.mp (hv₀_norm.trans_ne one_ne_zero)
  let W : Submodule ℝ (PhaseSpace N) := (ℝ ∙ v₀)ᗮ
  let proj : PhaseSpace N →L[ℝ] W := W.orthogonalProjectionOnto
  let g : PhaseSpace N → (Fin k → ℝ) → W := fun φ τ ↦ proj (T (jumpEval V.1 φ k τ))
  have hg_cont : ContDiff ℝ ∞ (fun p : PhaseSpace N × (Fin k → ℝ) ↦ g p.1 p.2) :=
    proj.contDiff.comp (T.contDiff.comp (contDiff_jumpEval_uncurry V.1 k))
  let D₀ : (Fin k → ℝ) →L[ℝ] W := fderiv ℝ (g φ₀.1) τ₀
  have hD₀_eq :
      D₀ = proj.comp (T.toContinuousLinearMap.comp (fderiv ℝ (jumpEval V.1 φ₀.1 k) τ₀)) := by
    have hd_j : DifferentiableAt ℝ (jumpEval V.1 φ₀.1 k) τ₀ :=
      ((contDiff_jumpEval V.1 φ₀.1 k).differentiable (by simp)).differentiableAt
    exact (proj.hasFDerivAt.comp τ₀ (T.hasFDerivAt.comp τ₀ hd_j.hasFDerivAt)).fderiv
  have hD₀_inj : Function.Injective D₀ := by
    rw [injective_iff_map_eq_zero]
    intro u hu
    let w : PhaseSpace N := T (fderiv ℝ (jumpEval V.1 φ₀.1 k) τ₀ u)
    have hnorm1 : ∀ τ : Fin k → ℝ,
        ⟪T (jumpEval V.1 φ₀.1 k τ), T (jumpEval V.1 φ₀.1 k τ)⟫_ℝ = 1 := fun τ ↦ by
      have hmem : jumpEval V.1 φ₀.1 k τ ∈ energySurface V.1 h := by
        rw [mem_energySurface_iff, hamiltonian_jumpEval V.1 hVpos.isHermitian]
        exact (mem_energySurface_iff V.1 h φ₀.1).mp φ₀.2
      rw [mem_energySurface_iff_energyToSphereCLM_mem_sphere hVpos hh,
        ← energyToSphereCLE_apply hVpos hh, mem_sphere_zero_iff_norm] at hmem
      rw [real_inner_self_eq_norm_sq, hmem, one_pow]
    have hTj : HasFDerivAt (fun τ ↦ T (jumpEval V.1 φ₀.1 k τ))
        (T.toContinuousLinearMap.comp (fderiv ℝ (jumpEval V.1 φ₀.1 k) τ₀)) τ₀ :=
      T.hasFDerivAt.comp τ₀
        (((contDiff_jumpEval V.1 φ₀.1 k).differentiable (by simp)).differentiableAt).hasFDerivAt
    have hconst_deriv : HasFDerivAt (fun _ : Fin k → ℝ ↦ (1 : ℝ)) 0 τ₀ :=
      hasFDerivAt_const (𝕜 := ℝ) (1 : ℝ) τ₀
    have hinner_eq :=
      ((hTj.inner ℝ hTj).congr_of_eventuallyEq
        (Eventually.of_forall fun τ ↦ (hnorm1 τ).symm)).unique hconst_deriv
    have hw_orth : w ∈ W := by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
      have h0 := congrArg (· u) hinner_eq
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        fderivInnerCLM_apply, _root_.zero_apply] at h0
      change ⟪v₀, w⟫_ℝ + ⟪w, v₀⟫_ℝ = 0 at h0
      linarith [real_inner_comm w v₀]
    have hproj_w : proj w = ⟨w, hw_orth⟩ := by
      rw [Subtype.ext_iff, ← Submodule.starProjection_apply]
      exact Submodule.starProjection_eq_self_iff.mpr hw_orth
    have hw0 : w = 0 := by
      have h1 : (proj w : PhaseSpace N) = 0 := by
        have := congrArg Subtype.val hu
        simpa [D₀, hD₀_eq, w] using this
      rw [hproj_w] at h1
      exact h1
    exact hτ₀_inj ((T.injective (hw0.trans (map_zero T).symm)).trans (map_zero _).symm)
  have hfinrank : Module.finrank ℝ (Fin k → ℝ) = Module.finrank ℝ W := by
    have horth := (ℝ ∙ v₀).finrank_add_finrank_orthogonal
    rw [finrank_span_singleton hv₀_ne, finrank_phaseSpace_fact.out] at horth
    rw [Module.finrank_fin_fun]
    dsimp only [k, W]
    omega
  let L_equiv : (Fin k → ℝ) ≃L[ℝ] W :=
    (LinearEquiv.ofInjectiveOfFinrankEq D₀.toLinearMap hD₀_inj hfinrank).toContinuousLinearEquiv
  let L : W →L[ℝ] (Fin k → ℝ) := L_equiv.symm
  have hLD₀ : L.comp D₀ = ContinuousLinearMap.id ℝ (Fin k → ℝ) :=
    ContinuousLinearMap.ext fun u ↦ L_equiv.symm_apply_apply u
  let DF : PhaseSpace N × (Fin k → ℝ) → (Fin k → ℝ) →L[ℝ] (Fin k → ℝ) := fun p ↦
    ContinuousLinearMap.id ℝ (Fin k → ℝ) -
      L.comp ((fderiv ℝ (fun q : PhaseSpace N × (Fin k → ℝ) ↦ g q.1 q.2) p).comp
        (ContinuousLinearMap.inr ℝ (PhaseSpace N) (Fin k → ℝ)))
  have hDF_eq : ∀ φ τ, fderiv ℝ (fun τ' ↦ τ' - L (g φ τ' - 0)) τ = DF (φ, τ) := fun φ τ ↦ by
    have hd_g : HasFDerivAt (fun τ' ↦ g φ τ')
        ((fderiv ℝ (fun q : PhaseSpace N × (Fin k → ℝ) ↦ g q.1 q.2) (φ, τ)).comp
          (ContinuousLinearMap.inr ℝ (PhaseSpace N) (Fin k → ℝ))) τ := by
      have hd_unc :=
        ((hg_cont.differentiable (by simp)).differentiableAt (x := (φ, τ))).hasFDerivAt
      exact hd_unc.comp τ (hasFDerivAt_prodMk_right φ τ)
    have hd_sub := (hasFDerivAt_id τ).sub (L.hasFDerivAt.comp τ hd_g)
    have heq : (fun τ' ↦ τ' - L (g φ τ' - 0)) = id - ⇑L ∘ g φ := by ext τ'; simp
    rw [heq, hd_sub.fderiv]
  have hDF_zero : DF (φ₀.1, τ₀) = 0 := by
    have hd_g : fderiv ℝ (g φ₀.1) τ₀ =
        (fderiv ℝ (fun q : PhaseSpace N × (Fin k → ℝ) ↦ g q.1 q.2) (φ₀.1, τ₀)).comp
          (ContinuousLinearMap.inr ℝ (PhaseSpace N) (Fin k → ℝ)) :=
      (((hg_cont.differentiable (by simp)).differentiableAt (x := (φ₀.1, τ₀))).hasFDerivAt.comp
        τ₀ (hasFDerivAt_prodMk_right φ₀.1 τ₀)).fderiv
    dsimp only [DF]
    rw [← hd_g]
    change ContinuousLinearMap.id ℝ (Fin k → ℝ) - L.comp D₀ = 0
    rw [hLD₀, sub_self]
  have hDF_cont : Continuous DF := by
    refine continuous_const.sub
      ((ContinuousLinearMap.compL ℝ (Fin k → ℝ) W (Fin k → ℝ) L).continuous.comp ?_)
    exact ((ContinuousLinearMap.compL ℝ (Fin k → ℝ) (PhaseSpace N × (Fin k → ℝ)) W).flip
      (ContinuousLinearMap.inr ℝ (PhaseSpace N) (Fin k → ℝ))).continuous.comp
      (hg_cont.continuous_fderiv (by simp))
  have hDF_nhds : ∀ᶠ p in 𝓝 (φ₀.1, τ₀), ‖DF p‖ < 1 / 2 :=
    (hDF_cont.norm.tendsto (φ₀.1, τ₀)).eventually
      (isOpen_Iio.mem_nhds (by rw [hDF_zero, norm_zero]; norm_num))
  have hpos_nhds : ∀ᶠ p : PhaseSpace N × (Fin k → ℝ) in 𝓝 (φ₀.1, τ₀),
      0 < ⟪T (jumpEval V.1 p.1 k p.2), v₀⟫_ℝ := by
    have hcont : Continuous fun p : PhaseSpace N × (Fin k → ℝ) ↦
        ⟪T (jumpEval V.1 p.1 k p.2), v₀⟫_ℝ :=
      (T.continuous.comp (contDiff_jumpEval_uncurry V.1 k).continuous).inner continuous_const
    have hval : ⟪T (jumpEval V.1 φ₀.1 k τ₀), v₀⟫_ℝ = 1 := by
      dsimp only [v₀]; rw [real_inner_self_eq_norm_sq, hv₀_norm, one_pow]
    exact (hcont.tendsto _).eventually (isOpen_Ioi.mem_nhds (by rw [hval]; norm_num))
  have hcomb : ∀ᶠ p in 𝓝 (φ₀.1, τ₀),
      p.2 ∈ posOrthant k ∧ ‖DF p‖ < 1 / 2 ∧ 0 < ⟪T (jumpEval V.1 p.1 k p.2), v₀⟫_ℝ :=
    ((continuous_snd.tendsto _).eventually
      ((isOpen_posOrthant k).mem_nhds hτ₀_pos)).and (hDF_nhds.and hpos_nhds)
  rw [nhds_prod_eq, Filter.eventually_prod_iff] at hcomb
  obtain ⟨P, hP, Q, hQ, hPQ⟩ := hcomb
  obtain ⟨r₁, hr₁, hP_ball⟩ := Metric.mem_nhds_iff.mp hP
  obtain ⟨r_τ, hr_τ, hQ_ball⟩ := Metric.mem_nhds_iff.mp hQ
  let δ_τ : ℝ := r_τ / 2
  have hδ_τ : 0 < δ_τ := by positivity
  have hclosed_Q : Metric.closedBall τ₀ δ_τ ⊆ {y | Q y} := fun τ hτ ↦
    hQ_ball (lt_of_le_of_lt (mem_closedBall.mp hτ) (half_lt_self hr_τ))
  have hg₀_zero : g φ₀.1 τ₀ = 0 := by
    ext x
    have h0 : proj v₀ = 0 := Subtype.ext <| by
      have heq : (proj v₀ : PhaseSpace N) = v₀ - (ℝ ∙ v₀).starProjection v₀ :=
        congrArg Subtype.val (Submodule.orthogonalProjectionOnto_orthogonal v₀)
      have hstar : (ℝ ∙ v₀).starProjection v₀ = v₀ :=
        Submodule.starProjection_eq_self_iff.mpr (Submodule.mem_span_singleton_self v₀)
      rw [heq, hstar, sub_self]; rfl
    change (proj v₀ : PhaseSpace N) x = 0
    rw [h0]
    rfl
  have hcont_g0 : Continuous fun φ : PhaseSpace N ↦ L (g φ τ₀) :=
    L.continuous.comp (proj.continuous.comp (T.continuous.comp
      ((contDiff_jumpEval_uncurry V.1 k).continuous.comp (continuous_id.prodMk continuous_const))))
  have hg_nhds : ∀ᶠ φ in 𝓝 φ₀.1, ‖L (g φ τ₀)‖ < δ_τ / 4 :=
    (hcont_g0.norm.tendsto φ₀.1).eventually
      (isOpen_Iio.mem_nhds
        (by rw [hg₀_zero, map_zero, norm_zero]; exact div_pos hδ_τ (by norm_num)))
  obtain ⟨r₂, hr₂, hr₂_mem⟩ := Metric.mem_nhds_iff.mp hg_nhds
  let r_φ : ℝ := min r₁ r₂
  have hr_φ : 0 < r_φ := lt_min hr₁ hr₂
  let C_L : ℝ := max ‖L‖ 1
  have hC_L : 0 < C_L := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let r_u : ℝ := min 1 ((δ_τ / 4) / C_L)
  have hr_u : 0 < r_u := lt_min zero_lt_one (div_pos (by positivity) hC_L)
  let U : Set (energySurface V.1 h) := {u | ‖T u.1 - v₀‖ < r_u}
  have hU_open : IsOpen U := isOpen_lt
    ((T.continuous.comp continuous_subtype_val).sub continuous_const).norm continuous_const
  have hw₀_mem : jumpEval V.1 φ₀.1 k τ₀ ∈ energySurface V.1 h := by
    rw [mem_energySurface_iff, hamiltonian_jumpEval V.1 hVpos.isHermitian]
    exact (mem_energySurface_iff V.1 h φ₀.1).mp φ₀.2
  have hU_ne : U.Nonempty := ⟨⟨jumpEval V.1 φ₀.1 k τ₀, hw₀_mem⟩, by
    simpa [U, v₀] using hr_u⟩
  refine ⟨r_φ, U, hr_φ, hU_open, hU_ne, fun φ hφ u hu ↦ ?_⟩
  let y : W := proj (T u.1)
  have hy_norm : ‖y‖ < r_u := by
    have hproj_v₀ : proj v₀ = 0 := Subtype.ext <| by
      have heq : (proj v₀ : PhaseSpace N) = v₀ - (ℝ ∙ v₀).starProjection v₀ :=
        congrArg Subtype.val (Submodule.orthogonalProjectionOnto_orthogonal v₀)
      have hstar : (ℝ ∙ v₀).starProjection v₀ = v₀ :=
        Submodule.starProjection_eq_self_iff.mpr (Submodule.mem_span_singleton_self v₀)
      rw [heq, hstar, sub_self]; rfl
    have hy_eq : y = proj (T u.1 - v₀) := by rw [map_sub, hproj_v₀, sub_zero]
    rw [hy_eq]
    calc ‖proj (T u.1 - v₀)‖ ≤ ‖proj‖ * ‖T u.1 - v₀‖ := proj.le_opNorm _
      _ ≤ 1 * ‖T u.1 - v₀‖ :=
          mul_le_mul_of_nonneg_right (Submodule.orthogonalProjectionOnto_norm_le (K := W))
            (norm_nonneg _)
      _ < r_u := by linarith [show ‖T u.1 - v₀‖ < r_u from hu]
  have hLy : ‖L y‖ < δ_τ / 4 := by
    calc ‖L y‖ ≤ ‖L‖ * ‖y‖ := L.le_opNorm y
      _ ≤ C_L * ‖y‖ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
      _ < C_L * r_u := mul_lt_mul_of_pos_left hy_norm hC_L
      _ ≤ C_L * ((δ_τ / 4) / C_L) := mul_le_mul_of_nonneg_left (min_le_right _ _) hC_L.le
      _ = δ_τ / 4 := mul_div_cancel₀ _ hC_L.ne'
  let Ψ : (Fin k → ℝ) → (Fin k → ℝ) := fun τ ↦ τ - L (g φ.1 τ - y)
  have hφ_P : P φ.1 := hP_ball (lt_of_lt_of_le hφ (min_le_left _ _))
  have hφ_g0 : ‖L (g φ.1 τ₀)‖ < δ_τ / 4 := hr₂_mem (lt_of_lt_of_le hφ (min_le_right _ _))
  have hΨ_lip : LipschitzOnWith (1 / 2 : ℝ≥0) Ψ (Metric.closedBall τ₀ δ_τ) := by
    refine (convex_closedBall τ₀ δ_τ).lipschitzOnWith_of_nnNorm_fderiv_le (𝕜 := ℝ) (fun τ _ ↦ ?_)
      (fun τ hτ ↦ ?_)
    · have hcont_g : ContDiff ℝ ∞ (g φ.1) :=
        hg_cont.comp (contDiff_const.prodMk contDiff_id)
      exact (differentiable_id.sub (L.differentiable.comp
        ((hcont_g.differentiable (by simp)).sub_const y))).differentiableAt
    · have heq_fn : Ψ = fun τ' ↦ (τ' - L (g φ.1 τ' - 0)) + L y := by
        ext τ' i; simp only [Ψ, sub_zero, map_sub, Pi.add_apply, Pi.sub_apply]; ring
      have hderiv_eq : fderiv ℝ Ψ τ = DF (φ.1, τ) := by
        rw [heq_fn, fderiv_add_const, hDF_eq φ.1 τ]
      rw [hderiv_eq]
      exact NNReal.coe_le_coe.mp (le_of_lt (hPQ hφ_P (hclosed_Q hτ)).2.1)
  have hΨ_maps : MapsTo Ψ (Metric.closedBall τ₀ δ_τ) (Metric.closedBall τ₀ δ_τ) := by
    intro τ hτ
    rw [mem_closedBall, dist_eq_norm] at hτ ⊢
    have h1 : ‖Ψ τ - Ψ τ₀‖ ≤ (1 / 2 : ℝ) * ‖τ - τ₀‖ := by
      simpa [LipschitzOnWith, edist_dist, dist_eq_norm] using
        hΨ_lip.dist_le_mul τ hτ τ₀ (mem_closedBall_self hδ_τ.le)
    have h2 : ‖Ψ τ₀ - τ₀‖ < δ_τ / 2 := by
      have hsub : Ψ τ₀ - τ₀ = -(L (g φ.1 τ₀)) + L y := by
        simp only [Ψ, map_sub]; abel
      rw [hsub]
      calc ‖-(L (g φ.1 τ₀)) + L y‖ ≤ ‖L (g φ.1 τ₀)‖ + ‖L y‖ := by
            simpa [norm_neg] using norm_add_le (-(L (g φ.1 τ₀))) (L y)
        _ < δ_τ / 4 + δ_τ / 4 := add_lt_add hφ_g0 hLy
        _ = δ_τ / 2 := by ring
    calc ‖Ψ τ - τ₀‖ = ‖(Ψ τ - Ψ τ₀) + (Ψ τ₀ - τ₀)‖ := by congr 1; abel
      _ ≤ ‖Ψ τ - Ψ τ₀‖ + ‖Ψ τ₀ - τ₀‖ := norm_add_le _ _
      _ ≤ (1 / 2 : ℝ) * δ_τ + δ_τ / 2 := add_le_add (h1.trans (by nlinarith)) h2.le
      _ = δ_τ := by ring
  have hcontract : ContractingWith (1 / 2 : ℝ≥0) (hΨ_maps.restrict Ψ _ _) :=
    ⟨by norm_num, fun x y ↦ hΨ_lip x.2 y.2⟩
  obtain ⟨τ, hτ_ball, hτ_fix, _⟩ := hcontract.exists_fixedPoint'
    (isClosed_closedBall.isComplete) hΨ_maps (mem_closedBall_self hδ_τ.le)
    (edist_ne_top τ₀ (Ψ τ₀))
  have hτ_pos : τ ∈ posOrthant k := (hPQ hφ_P (hclosed_Q hτ_ball)).1
  have hτ_pos_ip : 0 < ⟪T (jumpEval V.1 φ.1 k τ), v₀⟫_ℝ :=
    (hPQ hφ_P (hclosed_Q hτ_ball)).2.2
  have hg_eq : g φ.1 τ = y := by
    have hfix : τ - L (g φ.1 τ - y) = τ := hτ_fix
    have hL0 : L (g φ.1 τ - y) = 0 := by
      have h := congrArg (τ - ·) hfix
      simpa using h
    exact sub_eq_zero.mp (L_equiv.symm.injective (hL0.trans (map_zero _).symm))
  have hu_sphere : ‖T u.1‖ = 1 := by
    have hmem := (mem_energySurface_iff_energyToSphereCLM_mem_sphere hVpos hh u.1).mp u.2
    rw [← energyToSphereCLE_apply hVpos hh, mem_sphere_zero_iff_norm] at hmem
    exact hmem
  have hTu_pos : 0 < ⟪T u.1, v₀⟫_ℝ := by
    have hdist_lt : ‖T u.1 - v₀‖ ^ 2 < 1 := by
      have hlt : ‖T u.1 - v₀‖ < 1 := lt_of_lt_of_le hu (min_le_left _ _)
      nlinarith [norm_nonneg (T u.1 - v₀)]
    have hsq : ‖T u.1 - v₀‖ ^ 2 = 2 - 2 * ⟪T u.1, v₀⟫_ℝ := by
      rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hu_sphere, hv₀_norm,
        real_inner_comm v₀ (T u.1)]
      ring
    linarith
  have hJ_sphere : ‖T (jumpEval V.1 φ.1 k τ)‖ = 1 := by
    have hmem : jumpEval V.1 φ.1 k τ ∈ energySurface V.1 h := by
      rw [mem_energySurface_iff, hamiltonian_jumpEval V.1 hVpos.isHermitian]
      exact (mem_energySurface_iff V.1 h φ.1).mp φ.2
    rw [mem_energySurface_iff_energyToSphereCLM_mem_sphere hVpos hh,
      ← energyToSphereCLE_apply hVpos hh, mem_sphere_zero_iff_norm] at hmem
    exact hmem
  have hTeq : T (jumpEval V.1 φ.1 k τ) = T u.1 :=
    eq_of_orthogonalProjection_eq_on_unit_sphere hv₀_norm hJ_sphere hu_sphere hτ_pos_ip hTu_pos
      hg_eq
  exact ⟨τ, hτ_pos, T.injective hTeq⟩

end CoveringHelpers

section SharpGlobalCovering

variable {N : ℕ}

/-- **Sharp Global Covering Theorem** (Theorem 1, `main.tex:274-280, 1011-1056`),
strictly positive orthant form: for $V \in \mathbf{V}^+ \cap \mathbf{V}_{ind}'$ and $h > 0$,
there exists $m \ge \max(2N - 1, 1)$ such that $J_m^\psi(\Omega_m) = \mathcal{M}_h$ for every
$\psi \in \mathcal{M}_h$. -/
theorem exists_jumpCount_image_posOrthant_eq_energySurface [NeZero N] {V : SymMatrix N}
    (hV : V ∈ Vplus N ∩ VindSharp N) {h : ℝ} (hh : 0 < h) :
    ∃ m : ℕ, 2 * N - 1 ≤ m ∧ 1 ≤ m ∧
      ∀ ψ ∈ energySurface (V : Matrix (Fin N) (Fin N) ℝ) h,
        jumpEval (V : Matrix (Fin N) (Fin N) ℝ) ψ m '' posOrthant m =
          energySurface (V : Matrix (Fin N) (Fin N) ℝ) h := by
  have hN : 1 ≤ N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hVpos : V.1.PosDef := posDef_of_mem_Vplus hV.1
  obtain ⟨m₁, hm₁, hcl⟩ := closure_reachableSet_eq_energySurface hV hh
  let φ₀ : energySurface V.1 h := ⟨g1 h, g1_mem_energySurface V.1 hh.le⟩
  obtain ⟨r_φ, U, hr_φ, hU_open, ⟨u₀, hu₀⟩, hU_cov⟩ :=
    exists_ball_covering_near_point hV.1 hh φ₀
  let k : ℕ := 2 * N - 1
  refine ⟨m₁ + k + m₁, by omega, by omega, fun ψ hψ ↦ Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨τ, _, rfl⟩
    rw [mem_energySurface_iff, hamiltonian_jumpEval V.1 hVpos.isHermitian]
    exact (mem_energySurface_iff V.1 h ψ).mp hψ
  · intro ψ' hψ'
    have hφ₀_cl : φ₀.1 ∈ closure (jumpEval V.1 ψ m₁ '' posOrthant m₁) := by
      rw [closure_image_posOrthant_eq_closure_reachableSet, hcl ψ hψ]
      exact φ₀.2
    rw [Metric.mem_closure_iff] at hφ₀_cl
    obtain ⟨_, ⟨s₁, hs₁, rfl⟩, hdist₁⟩ := hφ₀_cl r_φ hr_φ
    have hφ₁_mem : jumpEval V.1 ψ m₁ s₁ ∈ energySurface V.1 h := by
      rw [mem_energySurface_iff, hamiltonian_jumpEval V.1 hVpos.isHermitian]
      exact (mem_energySurface_iff V.1 h ψ).mp hψ
    let φ₁s : energySurface V.1 h := ⟨jumpEval V.1 ψ m₁ s₁, hφ₁_mem⟩
    have hdist₁' : ‖φ₁s.1 - φ₀.1‖ < r_φ := by
      simpa [φ₁s, dist_comm, dist_eq_norm] using hdist₁
    let ψ_rev : PhaseSpace N := velFlip (timeRevCLM N ψ')
    have hψ_rev_mem : ψ_rev ∈ energySurface V.1 h := by
      rw [mem_energySurface_iff, hamiltonian_velFlip, hamiltonian_timeRevCLM]
      exact (mem_energySurface_iff V.1 h ψ').mp hψ'
    let invMap : energySurface V.1 h → energySurface V.1 h := fun x ↦
      ⟨timeRevCLM N (velFlip x.1), by
        rw [mem_energySurface_iff, hamiltonian_timeRevCLM, hamiltonian_velFlip]
        exact (mem_energySurface_iff V.1 h x.1).mp x.2⟩
    have hinv_cont : Continuous invMap :=
      ((timeRevCLM N).continuous.comp (velFlip.continuous.comp continuous_subtype_val)).subtype_mk _
    have hinv_inv : ∀ x : energySurface V.1 h, invMap (invMap x) = x := fun x ↦
      Subtype.ext (by
        change timeRevCLM N (velFlip (timeRevCLM N (velFlip x.1))) = x.1
        rw [timeRevCLM_velFlip, timeRevCLM_timeRevCLM, velFlip_velFlip])
    let w_rev : energySurface V.1 h := invMap u₀
    have hw_rev_cl : w_rev.1 ∈ closure (jumpEval V.1 ψ_rev m₁ '' posOrthant m₁) := by
      rw [closure_image_posOrthant_eq_closure_reachableSet, hcl ψ_rev hψ_rev_mem]
      exact w_rev.2
    let V_open : Set (energySurface V.1 h) := invMap ⁻¹' U
    have hV_open : IsOpen V_open := hU_open.preimage hinv_cont
    have hw_rev_V : w_rev ∈ V_open := by
      change invMap (invMap u₀) ∈ U
      rwa [hinv_inv]
    obtain ⟨W_amb, hW_open, hW_eq⟩ := isOpen_induced_iff.mp hV_open
    have hw_rev_W : w_rev.1 ∈ W_amb := by
      have hsub : w_rev ∈ Subtype.val ⁻¹' W_amb := hW_eq.symm ▸ hw_rev_V
      exact hsub
    obtain ⟨δ, hδ, hδ_sub⟩ := Metric.isOpen_iff.mp hW_open w_rev.1 hw_rev_W
    obtain ⟨_, ⟨s₂, hs₂, hw_eq⟩, hw_dist⟩ := Metric.mem_closure_iff.mp hw_rev_cl δ hδ
    have hw_mem : jumpEval V.1 ψ_rev m₁ s₂ ∈ energySurface V.1 h := by
      rw [mem_energySurface_iff, hamiltonian_jumpEval V.1 hVpos.isHermitian]
      exact (mem_energySurface_iff V.1 h ψ_rev).mp hψ_rev_mem
    let ws : energySurface V.1 h := ⟨jumpEval V.1 ψ_rev m₁ s₂, hw_mem⟩
    have hws_V : ws ∈ V_open := by
      rw [← hW_eq]
      exact hδ_sub (by simpa [ws, hw_eq, dist_comm] using hw_dist)
    let us : energySurface V.1 h := invMap ws
    have hus_U : us ∈ U := hws_V
    obtain ⟨τ, hτ_pos, hτ_eq⟩ := hU_cov φ₁s hdist₁' hus_U
    refine ⟨Fin.append (Fin.append s₁ τ) (s₂ ∘ Fin.rev), ?_, ?_⟩
    · rw [mem_posOrthant_iff] at hs₁ hs₂ hτ_pos ⊢
      refine Fin.addCases (Fin.addCases (fun i ↦ by simpa using hs₁ i)
        (fun j ↦ by simpa using hτ_pos j)) (fun j ↦ by simpa using hs₂ (Fin.rev j))
    · rw [jumpEval_append, jumpEval_append]
      change jumpEval V.1 (jumpEval V.1 φ₁s.1 k τ) m₁ (s₂ ∘ Fin.rev) = ψ'
      rw [hτ_eq]
      exact jumpEval_timeRev_velFlip_eq_self V.1 ψ' m₁ s₂

/-- **Sharp Global Covering Theorem** (Theorem 1, `main.tex:274-280`),
nonnegative orthant form: for $V \in \mathbf{V}^+ \cap \mathbf{V}_{ind}'$ and $h > 0$, there
exists $m \ge \max(2N - 1, 1)$ such that $\mathcal{J}_m(\psi) = \mathcal{M}_h$ for every
$\psi \in \mathcal{M}_h$. -/
theorem exists_jumpCount_reachableSet_eq_energySurface [NeZero N] {V : SymMatrix N}
    (hV : V ∈ Vplus N ∩ VindSharp N) {h : ℝ} (hh : 0 < h) :
    ∃ m : ℕ, 2 * N - 1 ≤ m ∧ 1 ≤ m ∧
      ∀ ψ ∈ energySurface (V : Matrix (Fin N) (Fin N) ℝ) h,
        reachableSet (V : Matrix (Fin N) (Fin N) ℝ) m ψ =
          energySurface (V : Matrix (Fin N) (Fin N) ℝ) h := by
  have hVpos : V.1.PosDef := posDef_of_mem_Vplus hV.1
  obtain ⟨m, hm1, hm2, hcov⟩ := exists_jumpCount_image_posOrthant_eq_energySurface hV hh
  refine ⟨m, hm1, hm2, fun ψ hψ ↦ Set.Subset.antisymm
    (reachableSet_subset_energySurface _ hVpos.isHermitian _ hψ) ?_⟩
  rw [← hcov ψ hψ]
  exact posOrthant_image_subset_reachableSet _ _ _

/-- **Counterexample to literal Theorem 1** (`main.tex:274-280`):
the literal claim fails at $\psi = 0$ for every $m \in \mathbb{N}$ and $h > 0$. -/
theorem not_literal_th_cover [NeZero N] (V : SymMatrix N) {h : ℝ} (hh : 0 < h) (m : ℕ) :
    reachableSet (V : Matrix (Fin N) (Fin N) ℝ) m 0 ≠
      energySurface (V : Matrix (Fin N) (Fin N) ℝ) h := by
  intro heq
  have hg_mem : g1 h ∈ energySurface (V : Matrix (Fin N) (Fin N) ℝ) h :=
    g1_mem_energySurface V.1 hh.le
  rw [← heq, mem_reachableSet_iff] at hg_mem
  obtain ⟨τ, _, hτ⟩ := hg_mem
  have h0_all : ∀ k (s : Fin k → ℝ), jumpEval (V : Matrix (Fin N) (Fin N) ℝ) 0 k s = 0 := fun k ↦ by
    induction k with
    | zero => intro _; simp
    | succ k ih => intro s; rw [jumpEval_succ, ih, map_zero]
  rw [h0_all m τ] at hτ
  have h0_mem : (0 : PhaseSpace N) ∈ energySurface (V : Matrix (Fin N) (Fin N) ℝ) h := by
    rw [hτ]
    exact g1_mem_energySurface V.1 hh.le
  rw [mem_energySurface_iff, hamiltonian_def] at h0_mem
  simp only [pPart_zero, qPart_zero, map_zero, inner_zero_left, mul_zero, add_zero] at h0_mem
  linarith

/-- Non-vacuous counterexample: there exists $V \in \mathbf{V}^+ \cap \mathbf{V}_{ind}'$
violating literal Theorem 1 at $\psi = 0$ for all $m \in \mathbb{N}$. -/
theorem exists_Vplus_inter_VindSharp_not_literal_th_cover [NeZero N] {h : ℝ} (hh : 0 < h) :
    ∃ V ∈ Vplus N ∩ VindSharp N, ∀ m : ℕ,
      reachableSet (V : Matrix (Fin N) (Fin N) ℝ) m 0 ≠
        energySurface (V : Matrix (Fin N) (Fin N) ℝ) h := by
  let I₁ : SymMatrix N := ⟨1, Matrix.isHermitian_one⟩
  have h1 : I₁ ∈ posDefSet N := by rw [mem_posDefSet_iff]; exact Matrix.PosDef.one
  obtain ⟨V, hV, _⟩ := Metric.mem_closure_iff.mp
    (posDefSet_subset_closure_Vplus_inter_VindSharp h1) 1 zero_lt_one
  exact ⟨V, hV, fun m ↦ not_literal_th_cover V hh m⟩

end SharpGlobalCovering

section AnalyticNullSetsAndSphere

private lemma volume_zeroSet_eq_zero_of_analyticOnNhd_real {f : ℝ → ℝ}
    (hf : AnalyticOnNhd ℝ f Set.univ) {t₀ : ℝ} (hf0 : f t₀ ≠ 0) :
    (volume : Measure ℝ) {t : ℝ | f t = 0} = 0 := by
  rcases hf.eqOn_zero_or_eventually_ne_zero_of_preconnected isPreconnected_univ with h0 | hcod
  · exact absurd (h0 (mem_univ t₀)) hf0
  · have hcov : {t : ℝ | f t = 0} = ⋃ n : ℕ, ({t : ℝ | f t = 0} ∩ Icc (-(n : ℝ)) n) := by
      ext t
      simp only [mem_iUnion, mem_inter_iff, mem_Icc, mem_ofPred_eq]
      refine ⟨fun ht ↦ ?_, fun ⟨_, ht, _⟩ ↦ ht⟩
      obtain ⟨n, hn⟩ := exists_nat_ge |t|
      exact ⟨n, ht, neg_le_of_abs_le hn, le_of_abs_le hn⟩
    rw [hcov]
    refine measure_iUnion_null fun n ↦ ?_
    have hcod_Icc : ∀ᶠ t in codiscreteWithin (Icc (-(n : ℝ)) n), f t ≠ 0 :=
      (codiscreteWithin_mono (subset_univ _)) hcod
    rw [isCompact_Icc.codiscreteWithin_eq, Filter.eventually_inf_principal,
      Filter.eventually_cofinite] at hcod_Icc
    have hfin : ({t : ℝ | f t = 0} ∩ Icc (-(n : ℝ)) n).Finite := by
      refine hcod_Icc.subset fun t ⟨ht1, ht2⟩ hnot ↦ hnot ht2 ht1
    exact hfin.measure_zero _

/-- Zero locus of a non-identically-zero globally real-analytic function on $\mathbb{R}^m$ has
Lebesgue measure zero. -/
theorem volume_zeroSet_eq_zero_of_analyticOnNhd :
    ∀ {m : ℕ} {g : (Fin m → ℝ) → ℝ}, AnalyticOnNhd ℝ g Set.univ → (∃ τ₀, g τ₀ ≠ 0) →
      (volume : Measure (Fin m → ℝ)) {τ : Fin m → ℝ | g τ = 0} = 0
  | 0, g, _, ⟨τ₀, hτ₀⟩ => by
    have hemp : {τ : Fin 0 → ℝ | g τ = 0} = ∅ := by
      ext τ
      simp [Subsingleton.elim τ τ₀, hτ₀]
    rw [hemp, measure_empty]
  | m + 1, g, hg, ⟨τ₀, hτ₀⟩ => by
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0
    have he_mp : MeasurePreserving e (volume : Measure (Fin (m + 1) → ℝ))
        ((volume : Measure ℝ).prod (volume : Measure (Fin m → ℝ))) :=
      MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0
    let S : Set (ℝ × (Fin m → ℝ)) := {p : ℝ × (Fin m → ℝ) | g (Fin.cons p.1 p.2) = 0}
    have hS_pre : {τ : Fin (m + 1) → ℝ | g τ = 0} = e ⁻¹' S := by
      ext τ
      simp only [mem_preimage, mem_ofPred_eq, S]
      have heq : Fin.cons (e τ).1 (e τ).2 = τ := by
        rw [← MeasurableEquiv.piFinSuccAbove_zero_symm_apply_eq_cons, e.symm_apply_apply]
      rw [heq]
    have hS_meas : MeasurableSet S :=
      (isClosed_singleton.preimage
        ((continuousOn_univ.mp hg.continuousOn).comp
          (continuous_pi fun i ↦ Fin.cases continuous_fst
            (fun j ↦ (continuous_apply j).comp continuous_snd) i))).measurableSet
    rw [hS_pre, he_mp.measure_preimage hS_meas.nullMeasurableSet, Measure.prod_apply_symm hS_meas]
    let g₀ : (Fin m → ℝ) → ℝ := fun τ' ↦ g (Fin.cons (τ₀ 0) τ')
    let ι₀ : (Fin m → ℝ) →L[ℝ] (Fin (m + 1) → ℝ) :=
      LinearMap.toContinuousLinearMap
        { toFun := fun x : Fin m → ℝ ↦ Fin.cons (0 : ℝ) x
          map_add' := fun a b ↦ by ext i; cases i using Fin.cases <;> simp
          map_smul' := fun c a ↦ by ext i; cases i using Fin.cases <;> simp }
    have hg₀_ana : AnalyticOnNhd ℝ g₀ Set.univ := by
      have heq : g₀ = fun τ' ↦ g (τ₀ 0 • Pi.single 0 1 + ι₀ τ') := funext fun τ' ↦ by
        dsimp only [g₀]; congr 1; ext i; cases i using Fin.cases <;> simp [ι₀]
      rw [heq]
      exact hg.comp (analyticOnNhd_const.add (ι₀.analyticOnNhd Set.univ)) (mapsTo_univ _ _)
    have hg₀_ne : g₀ (Fin.tail τ₀) ≠ 0 := by
      have heq : Fin.cons (τ₀ 0) (Fin.tail τ₀) = τ₀ := Fin.cons_self_tail τ₀
      simpa [g₀, heq] using hτ₀
    have hZ0 : (volume : Measure (Fin m → ℝ)) {τ' : Fin m → ℝ | g₀ τ' = 0} = 0 :=
      volume_zeroSet_eq_zero_of_analyticOnNhd hg₀_ana ⟨Fin.tail τ₀, hg₀_ne⟩
    refine lintegral_eq_zero_of_ae_eq_zero ?_
    filter_upwards [compl_mem_ae_iff.mpr hZ0] with τ' hτ'
    have hslice_ana : AnalyticOnNhd ℝ (fun t : ℝ ↦ g (Fin.cons t τ')) Set.univ := by
      let u₀ : (ℝ) →L[ℝ] (Fin (m + 1) → ℝ) :=
        ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (Pi.single 0 1)
      have heq : (fun t : ℝ ↦ g (Fin.cons t τ')) = fun t ↦ g (u₀ t + ι₀ τ') := funext fun t ↦ by
        congr 1; ext i; cases i using Fin.cases <;> simp [u₀, ι₀]
      rw [heq]
      exact hg.comp ((u₀.analyticOnNhd Set.univ).add analyticOnNhd_const) (mapsTo_univ _ _)
    have hslice_ne : (fun t : ℝ ↦ g (Fin.cons t τ')) (τ₀ 0) ≠ 0 := hτ'
    exact volume_zeroSet_eq_zero_of_analyticOnNhd_real hslice_ana hslice_ne

variable {N : ℕ}

attribute [local instance] finrank_phaseSpace_fact

/-- Equivalence between chart Lebesgue nullity in a maximal-atlas chart of $S^{2N-1}(1)$ and
`TauCeti.IsNullSet`. -/
lemma volume_chart_image_eq_zero_iff_isNullSet [NeZero N]
    {e : OpenPartialHomeomorph (Metric.sphere (0 : PhaseSpace N) 1)
      (EuclideanSpace ℝ (Fin (2 * N - 1)))}
    (he : e ∈ IsManifold.maximalAtlas (𝓡 (2 * N - 1)) ∞ (Metric.sphere (0 : PhaseSpace N) 1))
    {S : Set (Metric.sphere (0 : PhaseSpace N) 1)} (hSe : S ⊆ e.source) :
    (volume : Measure (EuclideanSpace ℝ (Fin (2 * N - 1)))) (e '' S) = 0 ↔
      TauCeti.IsNullSet (𝓡 (2 * N - 1)) S := by
  let n : ℕ := 2 * N - 1
  let E := EuclideanSpace ℝ (Fin n)
  let M := Metric.sphere (0 : PhaseSpace N) 1
  constructor
  · intro hvol0
    rw [TauCeti.isNullSet_iff]
    intro x μ hμ
    let U_x : Set E := e '' (e.source ∩ (extChartAt (𝓡 n) x).source)
    have htrans : ContDiffOn ℝ ∞ (extChartAt (𝓡 n) x ∘ e.symm) U_x := by
      rw [← contMDiffOn_iff_contDiffOn]
      have h1 : ContMDiffOn (𝓡 n) 𝓘(ℝ, E) ∞ (extChartAt (𝓡 n) x) (extChartAt (𝓡 n) x).source := by
        rw [extChartAt_source]
        exact contMDiffOn_extChartAt
      have h2 : ContMDiffOn 𝓘(ℝ, E) (𝓡 n) ∞ (e.extend (𝓡 n)).symm e.target :=
        (contMDiffOn_extend_symm he).mono fun y hy ↦ ⟨y, hy, rfl⟩
      have he_eq : ((e.extend (𝓡 n)).symm : E → M) = e.symm := rfl
      have h2' : ContMDiffOn 𝓘(ℝ, E) (𝓡 n) ∞ (e.symm : E → M) e.target := he_eq ▸ h2
      have hU_sub : U_x ⊆ e.target :=
        (image_mono inter_subset_left).trans (e.image_source_eq_target.le)
      refine h1.comp (h2'.mono hU_sub) fun y hy ↦ ?_
      obtain ⟨z, ⟨hz1, hz2⟩, rfl⟩ := hy
      simpa [e.left_inv hz1] using hz2
    have hvol_x :
        (volume : Measure E) (extChartAt (𝓡 n) x '' (S ∩ (extChartAt (𝓡 n) x).source)) = 0 := by
      have himg : extChartAt (𝓡 n) x '' (S ∩ (extChartAt (𝓡 n) x).source) =
          (extChartAt (𝓡 n) x ∘ e.symm) '' (e '' (S ∩ (extChartAt (𝓡 n) x).source)) := by
        rw [image_image]
        refine image_congr fun z hz ↦ ?_
        simp [e.left_inv (hSe hz.1)]
      rw [himg]
      refine DifferentiableOn.addHaar_image_eq_zero volume volume le_rfl ?_ ?_
      · exact (htrans.differentiableOn (by simp)).mono
          (image_mono (inter_subset_inter_left _ hSe))
      · exact measure_mono_null (image_mono inter_subset_left) hvol0
    rw [← show (id '' (extChartAt (𝓡 n) x '' (S ∩ (extChartAt (𝓡 n) x).source))) =
        extChartAt (𝓡 n) x '' (S ∩ (extChartAt (𝓡 n) x).source) by simp]
    exact differentiableOn_id.addHaar_image_eq_zero volume μ le_rfl hvol_x
  · intro hnull
    obtain ⟨C, hC_cnt, hC_cov⟩ :=
      TopologicalSpace.isOpen_iUnion_countable (fun x : M ↦ (extChartAt (𝓡 n) x).source)
        (fun x ↦ isOpen_extChartAt_source x)
    have hcov_univ : (⋃ x ∈ C, (extChartAt (𝓡 n) x).source) = Set.univ := by
      rw [hC_cov]
      exact eq_univ_iff_forall.mpr fun z ↦ mem_iUnion.mpr ⟨z, mem_extChartAt_source z⟩
    have hS_eq : S = ⋃ x ∈ C, (S ∩ (extChartAt (𝓡 n) x).source) := by
      rw [← inter_iUnion₂, hcov_univ, inter_univ]
    rw [hS_eq, image_iUnion₂]
    have := hC_cnt.to_subtype
    rw [biUnion_eq_iUnion]
    refine measure_iUnion_null fun ⟨x, hx⟩ ↦ ?_
    have hx_vol :
        (volume : Measure E) (extChartAt (𝓡 n) x '' (S ∩ (extChartAt (𝓡 n) x).source)) = 0 :=
      hnull.chartwise x volume
    let V_x : Set E := (extChartAt (𝓡 n) x) '' (e.source ∩ (extChartAt (𝓡 n) x).source)
    have htrans : ContDiffOn ℝ ∞ (e.extend (𝓡 n) ∘ (extChartAt (𝓡 n) x).symm) V_x := by
      rw [← contMDiffOn_iff_contDiffOn]
      have h1 : ContMDiffOn (𝓡 n) 𝓘(ℝ, E) ∞ (e.extend (𝓡 n)) e.source :=
        e.contMDiffOn_extend he
      have h2 : ContMDiffOn 𝓘(ℝ, E) (𝓡 n) ∞ (extChartAt (𝓡 n) x).symm
          (extChartAt (𝓡 n) x).target := contMDiffOn_extChartAt_symm x
      have hV_sub : V_x ⊆ (extChartAt (𝓡 n) x).target :=
        (image_mono inter_subset_right).trans ((extChartAt (𝓡 n) x).image_source_eq_target.le)
      refine h1.comp (h2.mono hV_sub) fun y hy ↦ ?_
      obtain ⟨z, ⟨hz1, hz2⟩, rfl⟩ := hy
      have hz' : (extChartAt (𝓡 n) x).symm (extChartAt (𝓡 n) x z) ∈ e.source := by
        rwa [(extChartAt (𝓡 n) x).left_inv hz2]
      exact hz'
    have himg : e '' (S ∩ (extChartAt (𝓡 n) x).source) =
        (e.extend (𝓡 n) ∘ (extChartAt (𝓡 n) x).symm) ''
          (extChartAt (𝓡 n) x '' (S ∩ (extChartAt (𝓡 n) x).source)) := by
      rw [image_image]
      refine image_congr fun z hz ↦ ?_
      dsimp only [Function.comp_apply]
      rw [OpenPartialHomeomorph.extend_coe]
      exact congrArg e ((extChartAt (𝓡 n) x).left_inv hz.2).symm
    rw [himg]
    refine DifferentiableOn.addHaar_image_eq_zero volume volume le_rfl ?_ hx_vol
    exact (htrans.differentiableOn (by simp)).mono
      (image_mono (inter_subset_inter_left _ hSe))

/-- On the unit sphere $S^{2N-1}(1) \subset L$, a measurable set has zero surface volume iff it is
chartwise null in the sense of `TauCeti.IsNullSet`. -/
theorem toSphere_eq_zero_iff_isNullSet [NeZero N] {S : Set (Metric.sphere (0 : PhaseSpace N) 1)}
    (hS : MeasurableSet S) :
    (volume : Measure (PhaseSpace N)).toSphere S = 0 ↔
      TauCeti.IsNullSet (𝓡 (2 * N - 1)) S := by
  let n : ℕ := 2 * N - 1
  let E := EuclideanSpace ℝ (Fin n)
  let M := Metric.sphere (0 : PhaseSpace N) 1
  have hfin : Module.finrank ℝ (PhaseSpace N) - 1 = n := by
    rw [finrank_phaseSpace_fact.out]; omega
  have hchart_equiv : ∀ (v : M) (A : Set M), MeasurableSet A → A ⊆ ({v}ᶜ : Set M) →
      ((volume : Measure (PhaseSpace N)).toSphere A = 0 ↔
        (volume : Measure E) (stereographic' n v '' A) = 0) := fun v A hA hAv ↦ by
    let φ := stereographic' n v
    let ψ : E → PhaseSpace N := ((↑) : M → PhaseSpace N) ∘ φ.symm
    let B : Set E := φ '' A
    have hB_meas : MeasurableSet B := by
      have heq : B = φ.symm ⁻¹' A := by
        ext y
        simp only [B, mem_image, mem_preimage]
        refine ⟨by
          rintro ⟨z, hz, rfl⟩
          rwa [φ.left_inv (stereographic'_source (n := n) v ▸ hAv hz)], fun hy ↦ ?_⟩
        exact ⟨φ.symm y, hy, φ.right_inv (stereographic'_target (n := n) v ▸ mem_univ y)⟩
      rw [heq]
      have hcont_symm : Continuous φ.symm :=
        continuousOn_univ.mp (stereographic'_target (n := n) v ▸ φ.continuousOn_symm)
      exact hA.preimage hcont_symm.measurable
    have himg : ψ '' B = Subtype.val '' A := by
      ext z
      simp only [ψ, B, mem_image, comp_apply]
      constructor
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        exact ⟨x, hx, by rw [φ.left_inv (stereographic'_source (n := n) v ▸ hAv hx)]⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨φ x, ⟨x, hx, rfl⟩, by rw [φ.left_inv (stereographic'_source (n := n) v ▸ hAv hx)]⟩
    have hvol_sph : (volume : Measure (PhaseSpace N)).toSphere A =
        μHE[n] (Subtype.val '' A) := by
      rw [TauCeti.toSphere_volume_eq_comap_euclideanHausdorffMeasure, hfin,
        (MeasurableEmbedding.subtype_coe isClosed_sphere.measurableSet).comap_apply]
    have hd : ∀ y ∈ B, DifferentiableAt ℝ ψ y := fun y _ ↦
      ((TauCeti.contDiff_coe_comp_stereographic'_symm (n := n) v (k := ∞)).differentiable
        (by simp)).differentiableAt
    have hinj : ∀ y ∈ B, Function.Injective (fderiv ℝ ψ y) := fun y _ ↦
      TauCeti.injective_fderiv_coe_comp_stereographic'_symm v y
    have hinjOn : InjOn ψ B := fun y₁ _ y₂ _ h12 ↦ by
      have hcoe : φ.symm y₁ = φ.symm y₂ := Subtype.ext h12
      calc y₁ = φ (φ.symm y₁) := (φ.right_inv (stereographic'_target (n := n) v ▸ mem_univ y₁)).symm
        _ = φ (φ.symm y₂) := congrArg φ hcoe
        _ = y₂ := φ.right_inv (stereographic'_target (n := n) v ▸ mem_univ y₂)
    have harea := TauCeti.lintegral_image_eq_lintegral_normDet_fderiv_mul hB_meas hd hinj hinjOn
      (fun _ ↦ (1 : ℝ≥0∞))
    rw [himg, show Module.finrank ℝ E = n from by simp [E], setLIntegral_one] at harea
    simp only [mul_one] at harea
    rw [hvol_sph, harea]
    have hmeas_det : Measurable fun y : E ↦ ENNReal.ofReal (fderiv ℝ ψ y).normDet :=
      ((ContinuousLinearMap.continuous_normDet).measurable.comp
        (measurable_fderiv ℝ ψ)).ennreal_ofReal
    rw [setLIntegral_eq_zero_iff' hB_meas hmeas_det.aemeasurable, ae_iff]
    have heq_set : {x | ¬ (x ∈ B → ENNReal.ofReal (fderiv ℝ ψ x).normDet = 0)} = B := by
      ext y
      simp only [mem_ofPred_eq, not_imp, ENNReal.ofReal_eq_zero, not_le]
      refine ⟨fun ⟨hy, _⟩ ↦ hy, fun hy ↦ ⟨hy, ?_⟩⟩
      refine lt_of_le_of_ne (LinearMap.normDet_nonneg _) (Ne.symm fun hz ↦ ?_)
      exact (LinearMap.normDet_eq_zero_iff_ker_ne_bot.mp hz)
        (LinearMap.ker_eq_bot.mpr (hinj y hy))
    rw [heq_set]
  let v₀ : M := ⟨gUnit, mem_sphere_zero_iff_norm.mpr norm_gUnit⟩
  constructor
  · intro hS0
    have hA1 : (volume : Measure E) (stereographic' n (-v₀) '' (S ∩ {(-v₀)}ᶜ)) = 0 :=
      (hchart_equiv (-v₀) (S ∩ {(-v₀)}ᶜ) (hS.inter isOpen_compl_singleton.measurableSet)
        inter_subset_right).mp (measure_mono_null inter_subset_left hS0)
    have hA2 : (volume : Measure E) (stereographic' n v₀ '' (S ∩ {v₀}ᶜ)) = 0 :=
      (hchart_equiv v₀ (S ∩ {v₀}ᶜ) (hS.inter isOpen_compl_singleton.measurableSet)
        inter_subset_right).mp (measure_mono_null inter_subset_left hS0)
    have hn1 := (volume_chart_image_eq_zero_iff_isNullSet
      (TauCeti.stereographic'_mem_maximalAtlas (n := n) (k := ∞) (-v₀))
      (stereographic'_source (n := n) (-v₀) ▸ inter_subset_right)).mp hA1
    have hn2 := (volume_chart_image_eq_zero_iff_isNullSet
      (TauCeti.stereographic'_mem_maximalAtlas (n := n) (k := ∞) v₀)
      (stereographic'_source (n := n) v₀ ▸ inter_subset_right)).mp hA2
    have hcov : S = (S ∩ {v₀}ᶜ) ∪ (S ∩ {-v₀}ᶜ) := by
      have htop := TauCeti.compl_singleton_sup_compl_singleton_neg_eq_top v₀
      have huniv : ({v₀}ᶜ ∪ {-v₀}ᶜ : Set M) = Set.univ := congrArg SetLike.coe htop
      rw [← inter_union_distrib_left, huniv, inter_univ]
    rw [hcov]
    exact hn2.union hn1
  · intro hnull
    have hA1 : (volume : Measure E) (stereographic' n (-v₀) '' (S ∩ {(-v₀)}ᶜ)) = 0 :=
      (volume_chart_image_eq_zero_iff_isNullSet
        (TauCeti.stereographic'_mem_maximalAtlas (n := n) (k := ∞) (-v₀))
        (stereographic'_source (n := n) (-v₀) ▸ inter_subset_right)).mpr
        (hnull.mono inter_subset_left)
    have hA2 : (volume : Measure E) (stereographic' n v₀ '' (S ∩ {v₀}ᶜ)) = 0 :=
      (volume_chart_image_eq_zero_iff_isNullSet
        (TauCeti.stereographic'_mem_maximalAtlas (n := n) (k := ∞) v₀)
        (stereographic'_source (n := n) v₀ ▸ inter_subset_right)).mpr
        (hnull.mono inter_subset_left)
    have hm1 : (volume : Measure (PhaseSpace N)).toSphere (S ∩ {(-v₀)}ᶜ) = 0 :=
      (hchart_equiv (-v₀) (S ∩ {(-v₀)}ᶜ) (hS.inter isOpen_compl_singleton.measurableSet)
        inter_subset_right).mpr hA1
    have hm2 : (volume : Measure (PhaseSpace N)).toSphere (S ∩ {v₀}ᶜ) = 0 :=
      (hchart_equiv v₀ (S ∩ {v₀}ᶜ) (hS.inter isOpen_compl_singleton.measurableSet)
        inter_subset_right).mpr hA2
    have hcov : S = (S ∩ {v₀}ᶜ) ∪ (S ∩ {-v₀}ᶜ) := by
      have htop := TauCeti.compl_singleton_sup_compl_singleton_neg_eq_top v₀
      have huniv : ({v₀}ᶜ ∪ {-v₀}ᶜ : Set M) = Set.univ := congrArg SetLike.coe htop
      rw [← inter_union_distrib_left, huniv, inter_univ]
    rw [hcov]
    exact measure_union_null hm2 hm1

end AnalyticNullSetsAndSphere

end

end Papers.arxiv_1503_04531
