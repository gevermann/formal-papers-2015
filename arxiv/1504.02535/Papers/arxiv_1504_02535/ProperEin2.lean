module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Absos Ali Shaikh, Indranil Roy, Haradhan
   Kundu, "On super generalized recurrent manifolds", arXiv:1504.02535 (v1),
   https://arxiv.org/abs/1504.02535. Original paper copyright (c) 2015 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_1504_02535.Semisymmetry

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.IsManifold.ExtChartAt
import TauCeti.Geometry.Manifold.MFDeriv.Curve
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LocalFrame
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.LocalFrame
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Grönwall Zero-Set Theorem and Proposition 3.1 (`S-GK_n` iff `Φ = 0` or Proper `Ein(2)`)

Formalization of the Grönwall clopen zero-set theorem (`gronwall_eq_zero_of_isTensorRecurrentWith`),
`covDerivField_ricciSqField_of_isRicciGeneralizedRecurrentWith`, and Proposition 3.1
(`main.tex:315–318`), under standard Lean axioms.
-/

public section

namespace Papers.arxiv_1504_02535

open Bundle CovariantDerivative FiberBundle LinearMap.BilinForm Manifold TauCeti TauCeti.Manifold
open scoped BigOperators ContDiff Manifold Topology

noncomputable section

universe uE uH uM

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type uM} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

local notation "ev₀" => evalCovTensor0
local notation "KN" => kulkarniNomizuTensor0
local notation "TP" => oneFormTensorProd
local notation "TS" => TangentSpace I
local notation "TF0" => TensorField0 I M
local notation "SmF1" => SmoothForm I M ℝ 1
local notation "SmT" => IsSmoothTensorField0
local notation "Met" => ContMDiffNondegenerateMetric (I := I) (M := M)
local notation "CMD" => ContMDiff I 𝓘(ℝ, ℝ) ∞
local notation "secEx" => FiberBundle.exists_contMDiff_section_eq I E ∞
local notation "RicF" => ricciField
local notation "MetF" => metricField
local notation "RiemF" => riemannField
local notation "RSqF" => ricciSqField
local notation "cov₀" => covTensor0
local notation "cdF" => covDerivField
local notation "sCurv" => scalarCurv

private theorem vec1_0 {α : Type*} (a : α) : ![a] 0 = a := rfl
private theorem vec2_0 {α : Type*} (a b : α) : ![a, b] 0 = a := rfl
private theorem vec2_1 {α : Type*} (a b : α) : ![a, b] 1 = b := rfl
private theorem upd2_0 {α : Type*} (a b z : α) : Function.update ![a, b] 0 z = ![z, b] :=
  funext fun i ↦ by fin_cases i <;> rfl
private theorem upd2_1 {α : Type*} (a b z : α) : Function.update ![a, b] 1 z = ![a, z] :=
  funext fun i ↦ by fin_cases i <;> rfl
private theorem sf_add {p : ℕ} (α β : SmoothForm I M ℝ p) (x : M) (v : Fin p → TS x) :
    (α + β).1 x v = α.1 x v + β.1 x v := rfl
private theorem sf_sub {p : ℕ} (α β : SmoothForm I M ℝ p) (x : M) (v : Fin p → TS x) :
    (α - β).1 x v = α.1 x v - β.1 x v := rfl
private theorem sf_smul {p : ℕ} (c : ℝ) (α : SmoothForm I M ℝ p) (x : M) (v : Fin p → TS x) :
    (c • α).1 x v = c * α.1 x v := rfl
private theorem sf_zero {p : ℕ} (x : M) (v : Fin p → TS x) :
    (0 : SmoothForm I M ℝ p).1 x v = 0 := rfl
private theorem evAdd {k : ℕ} {x : M} (S T : CovTensor0 I M k x) (v : Fin k → TS x) :
    ev₀ (S + T) v = ev₀ S v + ev₀ T v := evalCovTensor0_add S T v
private theorem evSub {k : ℕ} {x : M} (S T : CovTensor0 I M k x) (v : Fin k → TS x) :
    ev₀ (S - T) v = ev₀ S v - ev₀ T v := evalCovTensor0_sub S T v
private theorem evSmul {k : ℕ} {x : M} (c : ℝ) (S : CovTensor0 I M k x) (v : Fin k → TS x) :
    ev₀ (c • S) v = c * ev₀ S v := evalCovTensor0_smul c S v
private theorem evZero (k : ℕ) (x : M) (v : Fin k → TS x) :
    ev₀ (0 : CovTensor0 I M k x) v = 0 := evalCovTensor0_zero k x v
private theorem evTP (π₁ : SmF1) {k : ℕ} (T : TF0 k) (x : M) (v : Fin (k + 1) → TS x) :
    ev₀ (TP π₁ T x) v = π₁.1 x ![v (Fin.last k)] * ev₀ (T x) (Fin.init v) :=
  evalCovTensor0_oneFormTensorProd π₁ T x v
private theorem smoothForm_one_ext {α β : SmF1}
    (h : ∀ (x : M) (X : TS x), α.1 x ![X] = β.1 x ![X]) : α = β := by
  ext x v; rw [show v = ![v 0] from by ext i; fin_cases i; rfl, h x (v 0)]
private theorem smMet [FiniteDimensional ℝ E] [T2Space M] (g : Met) : SmT (MetF g) :=
  isSmoothTensorField0_metricField g
private theorem smRic [FiniteDimensional ℝ E] [T2Space M] (g : Met) : SmT (RicF g) :=
  isSmoothTensorField0_ricciField g
private theorem smRiem [FiniteDimensional ℝ E] [T2Space M] (g : Met) : SmT (RiemF g) :=
  isSmoothTensorField0_riemannField g
private theorem smRSq [FiniteDimensional ℝ E] [T2Space M] (g : Met) : SmT (RSqF g) :=
  isSmoothTensorField0_ricciSqField g
private theorem cmdK [FiniteDimensional ℝ E] [T2Space M] (g : Met) : CMD (sCurv g) :=
  contMDiff_scalarCurv g

/-! ### 2. Grönwall Clopen Zero-Set Lemma and Proposition 3.1 -/

section GronwallAndProp36

private theorem evalCovTensor0_update_finsetSum {ι : Type*} {k : ℕ} {x : M}
    (S : CovTensor0 I M k x) (v : Fin k → TS x) (j : Fin k) (s : Finset ι) (f : ι → TS x) :
    ev₀ S (Function.update v j (∑ r ∈ s, f r)) =
      ∑ r ∈ s, ev₀ S (Function.update v j (f r)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have h := evalCovTensor0_update_smul S v j 0 0; rwa [zero_smul, zero_mul] at h
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, evalCovTensor0_update_add, ih, Finset.sum_insert ha]
private theorem evalCovTensor0_eq_zero_of_basis {d k : ℕ} {x : M} {S : CovTensor0 I M k x}
    (b : Module.Basis (Fin d) ℝ (TS x)) (h : ∀ α : Fin k → Fin d, ev₀ S (fun j ↦ b (α j)) = 0) :
    S = 0 := by
  refine covTensor0_ext fun v ↦ ?_; rw [evZero]
  have hpart (m : ℕ) (hm : m ≤ k) (u : Fin k → TS x)
      (hu : ∀ j : Fin k, m ≤ j.1 → ∃ i : Fin d, u j = b i) : ev₀ S u = 0 := by
    induction m generalizing u with
    | zero =>
      choose α hα using fun j : Fin k ↦ hu j (Nat.zero_le _)
      rw [show u = fun j ↦ b (α j) from funext hα]; exact h α
    | succ m ih =>
      let jm : Fin k := ⟨m, hm⟩
      rw [show u = Function.update u jm (u jm) from (Function.update_eq_self jm u).symm,
        ← b.sum_repr (u jm), evalCovTensor0_update_finsetSum]
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      rw [evalCovTensor0_update_smul, ih (Nat.le_of_succ_le hm) _ fun j hj ↦ ?_, mul_zero]
      by_cases hjm : j = jm; · subst hjm; exact ⟨r, by simp⟩
      · rw [Function.update_of_ne hjm]
        exact hu j (by have : j.1 ≠ m := fun e ↦ hjm (Fin.ext e); omega)
  exact hpart k le_rfl v fun j hj ↦ absurd hj (Nat.not_le_of_lt j.isLt)

variable [FiniteDimensional ℝ E] [T2Space M]

/-- Any smooth recurrent `(0, k)`-tensor field (`∇T = η ⊗ T`) on a connected boundaryless manifold
that vanishes at one point vanishes identically everywhere. -/
theorem gronwall_eq_zero_of_isTensorRecurrentWith [PreconnectedSpace M] [I.Boundaryless]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) {k : ℕ} {T : TensorField0 I M k}
    (hT : IsSmoothTensorField0 T) {η : SmoothForm I M ℝ 1} (hrec : IsTensorRecurrentWith g T η)
    {x₀ : M} (hx₀ : T x₀ = 0) : T = 0 := by
  let S : Set M := {x : M | T x = 0}
  have hS_closed : IsClosed S := by
    let idx := {V : Fin k → (y : M) → TS y //
      ∀ j, ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (fun y ↦ TotalSpace.mk' E y (V j y))}
    rw [show S = ⋂ V : idx, {x : M | ev₀ (T x) (fun j ↦ V.1 j x) = 0} from by
      ext x; simp only [S, Set.mem_ofPred_eq, Set.mem_iInter]
      refine ⟨fun hx V ↦ by rw [hx, evZero], fun hx ↦ covTensor0_ext fun v ↦ ?_⟩
      choose V hV hVx using fun j : Fin k ↦ secEx (v j)
      rw [show v = fun j ↦ V j x from funext fun j ↦ (hVx j).symm, evZero]; exact hx ⟨V, hV⟩]
    exact isClosed_iInter fun V ↦ isClosed_eq
      ((isSmoothTensorField0_iff_eval T).mp hT V.1 V.2).continuous continuous_const
  have hS_open : IsOpen S := by
    rw [isOpen_iff_mem_nhds]; intro y₀ hy₀
    let e := trivializationAt E (TS : M → Type _) y₀
    let b₀ := Module.finBasis ℝ E; let z₀ : E := extChartAt I y₀ y₀
    obtain ⟨r, hr, hr_sub⟩ := Metric.isOpen_iff.mp
      (isOpen_extChartAt_target (I := I) y₀) z₀ (mem_extChartAt_target y₀)
    refine mem_nhds_iff.mpr ⟨(extChartAt I y₀).source ∩ (extChartAt I y₀) ⁻¹' Metric.ball z₀ r,
      fun y₁ hy₁ ↦ ?_, (continuousOn_extChartAt y₀).isOpen_inter_preimage
        (isOpen_extChartAt_source y₀) Metric.isOpen_ball, ⟨mem_extChartAt_source y₀,
          Metric.mem_ball_self hr⟩⟩
    let c : ℝ → E := fun t ↦ (1 - t) • z₀ + t • extChartAt I y₀ y₁
    have hc_cd : ContDiff ℝ ∞ c :=
      ((contDiff_const.sub contDiff_id).smul contDiff_const).add (contDiff_id.smul contDiff_const)
    let J : Set ℝ := c ⁻¹' Metric.ball z₀ r
    have hJ_open : IsOpen J := Metric.isOpen_ball.preimage hc_cd.continuous
    have hIcc_J : Set.Icc (0 : ℝ) 1 ⊆ J := fun t ht ↦ (convex_ball z₀ r)
      (Metric.mem_ball_self hr) hy₁.2 (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
    let γ : ℝ → M := fun t ↦ (extChartAt I y₀).symm (c t)
    have hγ_base (t) (ht : t ∈ J) : γ t ∈ e.baseSet :=
      TangentBundle.extChartAt_symm_mem_trivializationAt_baseSet (hr_sub ht)
    have hγ_cmd : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ J :=
      (contMDiffOn_extChartAt_symm y₀).comp hc_cd.contMDiff.contMDiffOn fun _ ht ↦ hr_sub ht
    have hγ0 : γ 0 = y₀ := by
      dsimp only [γ]; rw [show c 0 = extChartAt I y₀ y₀ by simp [c, z₀],
        (extChartAt I y₀).left_inv (mem_extChartAt_source y₀)]
    have hγ1 : γ 1 = y₁ := by
      dsimp only [γ]
      rw [show c 1 = extChartAt I y₀ y₁ by simp [c], (extChartAt I y₀).left_inv hy₁.1]
    let d := Module.finrank ℝ E; let αTy := Fin k → Fin d; let lf := e.localFrame b₀
    let cv := curveVelocity I γ; let conn := g.leviCivitaConnection
    let u (t : ℝ) (α : αTy) : ℝ := ev₀ (T (γ t)) (fun j ↦ lf (α j) (γ t))
    let coeff (t : ℝ) (i p : Fin d) : ℝ :=
      e.localFrameCoeff I b₀ p (γ t) (conn (lf i) (γ t) (cv t))
    let u' (t : ℝ) (α : αTy) : ℝ := η.1 (γ t) ![cv t] * u t α +
      ∑ j : Fin k, ∑ p : Fin d, coeff t (α j) p * u t (Function.update α j p)
    have hderiv_comp (t₀) (ht₀ : t₀ ∈ J) (α : αTy) : HasDerivAt (fun s ↦ u s α) (u' t₀ α) t₀ := by
      obtain ⟨F, hF, hFeq⟩ :=
        e.exists_contMDiff_eventuallyEq_localFrame (I := I) b₀ (hγ_base t₀ ht₀)
      have hγ_at := hγ_cmd.contMDiffAt (hJ_open.mem_nhds ht₀)
      let φ : M → ℝ := fun y ↦ ev₀ (T y) (fun j ↦ F (α j) y)
      have hφ_cmd : CMD φ := (isSmoothTensorField0_iff_eval T).mp hT _ fun j ↦ hF (α j)
      have hd_u : HasDerivAt (fun s ↦ u s α) (mvfderiv I φ (γ t₀) (cv t₀)) t₀ :=
        (TauCeti.Manifold.hasDerivAt_comp_curve ((hφ_cmd (γ t₀)).mdifferentiableAt (by simp))
          (TauCeti.Manifold.hasMFDerivAt_curveVelocity
            (hγ_at.mdifferentiableAt (by simp)))).congr_of_eventuallyEq <| by
          filter_upwards [hγ_at.continuousAt.preimage_mem_nhds (Filter.eventually_all.mpr hFeq)]
            with s hs
          simp only [u, φ, Function.comp_apply]; congr 1; ext j; exact (hs (α j)).symm
      have hleib := evalCovTensor0_covTensor0_apply g hT (fun j ↦ hF (α j)) (γ t₀) (cv t₀)
      have hcov_eq : ev₀ (cov₀ g k T (γ t₀) (cv t₀)) (fun j ↦ F (α j) (γ t₀)) =
          η.1 (γ t₀) ![cv t₀] * u t₀ α := by
        rw [isTensorRecurrentWith_def] at hrec
        have hr := congrArg (fun R ↦ ev₀ (R (γ t₀))
          (Fin.snoc (fun j ↦ F (α j) (γ t₀)) (cv t₀))) hrec
        rw [evCD, evTP, Fin.snoc_last, Fin.init_snoc] at hr
        rw [hr]; congr 1; simp only [u]; congr 1; ext j; exact (hFeq (α j)).self_of_nhds
      have hsum_eq : (∑ j : Fin k, ev₀ (T (γ t₀)) (Function.update (fun r ↦ F (α r) (γ t₀)) j
            (conn (F (α j)) (γ t₀) (cv t₀)))) =
          ∑ j : Fin k, ∑ p : Fin d, coeff t₀ (α j) p * u t₀ (Function.update α j p) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hconn : conn (F (α j)) (γ t₀) (cv t₀) =
            ∑ p : Fin d, coeff t₀ (α j) p • lf p (γ t₀) := by
          rw [conn.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
            ((hF (α j) (γ t₀)).mdifferentiableAt (by simp))
            (((e.contMDiffOn_localFrame_baseSet ∞ b₀ (α j)).contMDiffAt
              (e.open_baseSet.mem_nhds (hγ_base t₀ ht₀))).mdifferentiableAt (by simp))
            Filter.univ_mem (hFeq (α j))]
          simpa only [FiberBundle.extend_apply_self] using e.eq_sum_localFrameCoeff_smul
            (I := I) (b := b₀) (s := FiberBundle.extend E (conn (lf (α j)) (γ t₀) (cv t₀)))
            (hγ_base t₀ ht₀)
        rw [show (fun r : Fin k ↦ F (α r) (γ t₀)) = fun r ↦ lf (α r) (γ t₀) from
          funext fun r ↦ (hFeq (α r)).self_of_nhds, hconn, evalCovTensor0_update_finsetSum]
        refine Finset.sum_congr rfl fun p _ ↦ ?_; rw [evalCovTensor0_update_smul]; congr 1
        simp only [u]; congr 1; ext r; by_cases hr : r = j <;> simp [hr]
      exact (show mvfderiv I φ (γ t₀) (cv t₀) = u' t₀ α from by
        dsimp only [φ] at hd_u ⊢; linarith [hleib, hcov_eq, hsum_eq]) ▸ hd_u
    have hvel_cmd : ContMDiffOn 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, E)) ∞
        (fun t ↦ TotalSpace.mk' E (γ t) (cv t)) J :=
      (hγ_cmd.contMDiffOn_curveVelocityLiftWithin (m := ∞) (by simp)
        hJ_open.uniqueMDiffOn).congr fun t ht ↦ by
        rw [curveVelocityLiftWithin_apply, curveVelocityWithin_of_mem_nhds (hJ_open.mem_nhds ht)]
    have hη_cont : ContinuousOn (fun t ↦ η.1 (γ t) ![cv t]) J := by
      have hσ : ContMDiffOn 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
          (fun t ↦ TotalSpace.mk' (E →L[ℝ] ℝ) (E := fun z ↦ TS z →L[ℝ] Bundle.Trivial M ℝ z)
            (γ t) (SmoothForm.degreeOneEquiv η (γ t))) J :=
        (SmoothForm.degreeOneEquiv η).contMDiff.comp_contMDiffOn hγ_cmd
      exact (continuous_snd.comp_continuousOn
        ((Bundle.Trivial.trivialization M ℝ).continuousOn.comp
          (hσ.clm_bundle_apply (E₂ := Bundle.Trivial M ℝ) hvel_cmd).continuousOn
          fun _ _ ↦ Set.mem_univ _)).congr fun t _ ↦
        (SmoothForm.degreeOneEquiv_apply_apply_vec η (γ t) (cv t)).symm
    have hcoeff_cont (i p : Fin d) : ContinuousOn (fun t ↦ coeff t i p) J := by
      have happ := (((CovariantDerivative.contMDiffCovariantDerivativeOn_of_isOpen conn
        e.open_baseSet).contMDiff (e.contMDiffOn_localFrame_baseSet ∞ b₀ i)).comp hγ_cmd
          fun t ht ↦ hγ_base t ht).clm_bundle_apply hvel_cmd
      refine ((LinearMap.continuous_of_finiteDimensional (b₀.coord p)).comp_continuousOn
        (continuous_snd.comp_continuousOn (e.continuousOn.comp happ.continuousOn fun t ht ↦
          e.mem_source.mpr (hγ_base t ht)))).congr fun t ht ↦ ?_
      simpa only [FiberBundle.extend_apply_self, Function.comp_apply, b₀.coord_apply] using
        e.localFrameCoeff_eq_coeff (I := I) (b := b₀)
          (s := FiberBundle.extend E (conn (lf i) (γ t) (cv t))) (hγ_base t ht) (i := p)
    let boundFn (t : ℝ) : ℝ :=
      |η.1 (γ t) ![cv t]| + (k : ℝ) * ∑ i : Fin d, ∑ p : Fin d, |coeff t i p|
    have hbound_cont : ContinuousOn boundFn J :=
      hη_cont.abs.add (continuousOn_const.mul (continuousOn_finsetSum Finset.univ fun i _ ↦
        continuousOn_finsetSum Finset.univ fun p _ ↦ (hcoeff_cont i p).abs))
    obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn (hbound_cont.mono hIcc_J)
    have hgron : ∀ t ∈ Set.Ico (0 : ℝ) 1, ‖u' t‖ ≤ K * ‖u t‖ := fun t ht ↦ by
      have hKpos : 0 ≤ K := (add_nonneg (abs_nonneg _) (mul_nonneg (Nat.cast_nonneg k)
        (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))).trans
        ((le_abs_self _).trans (Real.norm_eq_abs _ ▸ hK t ⟨ht.1, ht.2.le⟩))
      rw [pi_norm_le_iff_of_nonneg (mul_nonneg hKpos (norm_nonneg (u t)))]; intro α
      rw [Real.norm_eq_abs]
      have hnp (p : αTy) : |u t p| ≤ ‖u t‖ :=
        (Real.norm_eq_abs _).symm ▸ norm_le_pi_norm (u t) p
      have hsum_le : ∑ j : Fin k, ∑ p : Fin d,
          |coeff t (α j) p * u t (Function.update α j p)| ≤
          ((k : ℝ) * ∑ i : Fin d, ∑ p : Fin d, |coeff t i p|) * ‖u t‖ := by
        have h1 (j : Fin k) : ∑ p : Fin d, |coeff t (α j) p * u t (Function.update α j p)| ≤
            (∑ i : Fin d, ∑ p : Fin d, |coeff t i p|) * ‖u t‖ :=
          (Finset.sum_le_sum fun p _ ↦ (abs_mul _ _).trans_le
            (mul_le_mul_of_nonneg_left (hnp _) (abs_nonneg _))).trans <| by
            rw [← Finset.sum_mul]
            exact mul_le_mul_of_nonneg_right (Finset.single_le_sum
              (f := fun i : Fin d ↦ ∑ p : Fin d, |coeff t i p|)
              (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ (α j)))
              (norm_nonneg _)
        exact (Finset.sum_le_sum fun j _ ↦ h1 j).trans_eq <| by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_assoc]
      have h1 : |η.1 (γ t) ![cv t] * u t α| ≤ |η.1 (γ t) ![cv t]| * ‖u t‖ :=
        (abs_mul _ _).trans_le (mul_le_mul_of_nonneg_left (hnp α) (abs_nonneg _))
      have h2 := ((Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun j _ ↦ Finset.abs_sum_le_sum_abs _ _)).trans hsum_le
      have hb : boundFn t * ‖u t‖ ≤ K * ‖u t‖ := mul_le_mul_of_nonneg_right
        ((le_abs_self _).trans (Real.norm_eq_abs _ ▸ hK t ⟨ht.1, ht.2.le⟩)) (norm_nonneg _)
      dsimp only [u']; dsimp only [boundFn] at hb
      exact (abs_add_le _ _).trans (by linarith [h1, h2, hb])
    have hu1 : u 1 = 0 := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
      (continuousOn_pi.mpr fun α t ht ↦
        (hderiv_comp t (hIcc_J ht) α).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hasDerivAt_pi.mpr fun α ↦
        hderiv_comp t (hIcc_J ⟨ht.1, ht.2.le⟩) α).hasDerivWithinAt)
      (funext fun α ↦ by dsimp only [u]; rw [hγ0, show T y₀ = 0 from hy₀, evZero]; rfl)
      hgron 1 ⟨zero_le_one, le_rfl⟩
    have hy₁_base : y₁ ∈ e.baseSet := hγ1 ▸ hγ_base 1 (hIcc_J ⟨zero_le_one, le_rfl⟩)
    refine evalCovTensor0_eq_zero_of_basis (e.basisAt b₀ hy₁_base) fun α ↦ ?_
    have hα := congrFun hu1 α; dsimp only [u, lf] at hα
    rw [hγ1] at hα; simp_rw [e.localFrame_apply_of_mem_baseSet b₀ hy₁_base] at hα; exact hα
  have hS_univ : S = Set.univ :=
    (isClopen_iff.mp ⟨hS_closed, hS_open⟩).resolve_left (Set.Nonempty.ne_empty ⟨x₀, hx₀⟩)
  exact funext fun x ↦ show x ∈ S from hS_univ ▸ Set.mem_univ x

private theorem covDerivField_ricciField_trace (g : Met) {piBar phiBar : SmF1}
    (h : IsRicciGeneralizedRecurrentWith g piBar phiBar) :
    scalarDiffForm (sCurv g) (cmdK g) =
      smulOneForm (sCurv g) (cmdK g) piBar + (Module.finrank ℝ E : ℝ) • phiBar := by
  refine smoothForm_one_ext fun x Z ↦ ?_
  rw [scalarDiffForm_apply, show mvfderiv I (sCurv g) x Z = mvfderiv I (traceTensor02 g (RicF g))
      x Z from by rw [traceTensor02_ricciField], mvfderiv_traceTensor02_eq g (smRic g) x Z]
  have hbil : bilinFormOfTensor02 (cov₀ g 2 (RicF g) x Z) = (piBar.1 x ![Z]) •
      bilinFormOfTensor02 (RicF g x) + (phiBar.1 x ![Z]) • bilinFormOfTensor02 (MetF g x) := by
    ext X Y; simp only [bilinFormOfTensor02_apply, eval_covRicci_of_rec g h x Z,
      LinearMap.BilinForm.add_apply, LinearMap.smul_apply, smul_eq_mul]
  rw [hbil, metricTrace_add, metricTrace_smul, metricTrace_smul, ← traceTensor02_apply,
    traceTensor02_ricciField, ← traceTensor02_apply, traceTensor02_metricField]
  simp only [sf_add, sf_smul, smulOneForm_apply]; ring
theorem mvfderiv_scalarCurv_of_rec (g : Met) {piBar phiBar : SmF1}
    (h : IsRicciGeneralizedRecurrentWith g piBar phiBar) (x : M) (Z : TS x) :
    mvfderiv I (sCurv g) x Z =
      sCurv g x * piBar.1 x ![Z] + (Module.finrank ℝ E : ℝ) * phiBar.1 x ![Z] := by
  simpa only [scalarDiffForm_apply, sf_add, sf_smul, smulOneForm_apply] using
    congrArg (fun (α : SmF1) ↦ α.1 x ![Z]) (covDerivField_ricciField_trace g h)
private theorem contMDiff_metricEndo_apply (g : Met) {A : TF0 2} (hA : SmT A)
    {s : (x : M) → TangentSpace I x} (hs : CMDiff ∞ (T% s)) :
    CMDiff ∞ (T% (fun x ↦ metricEndo g A x (s x))) := by
  let Φ : (x : M) → TS x →L[ℝ] ℝ := fun x ↦ g x (metricEndo g A x (s x))
  have hΦ : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ (fun x ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
      (E := fun y : M ↦ TS y →L[ℝ] ℝ) x (Φ x)) :=
    (TauCeti.Manifold.contMDiff_hom_iff (V := TS) (W := Bundle.Trivial M ℝ) Φ).2 fun w hw x ↦ by
      have hev : (fun y ↦ Φ y (w y)) = fun y ↦ ev₀ (A y) (fun r ↦ ![s, w] r y) := funext fun y ↦
        (show (fun r : Fin 2 ↦ ![s, w] r y) = ![s y, w y] from by ext r; fin_cases r <;> rfl) ▸
          apply_metricEndo_apply g A y (s y) (w y)
      simpa only [Bundle.contMDiffAt_section_iff, Trivial.fiberBundle_trivializationAt',
        Trivial.trivialization_apply, hev] using (isSmoothTensorField0_iff_eval A).mp hA ![s, w]
          (fun i ↦ by fin_cases i <;> dsimp <;> [exact hs; exact hw]) x
  exact (g.contMDiff_sharp le_rfl hΦ).congr fun x ↦ congrArg (TotalSpace.mk' E x)
    ((g.eq_sharp_iff x (metricEndo g A x (s x)) (Φ x)).2 (fun _ ↦ rfl))
theorem contMDiff_pair_eval {A : TF0 2} (hA : SmT A) {U W : (y : M) → TangentSpace I y}
    (hU : CMDiff ∞ (T% U)) (hW : CMDiff ∞ (T% W)) : CMD (fun y ↦ ev₀ (A y) ![U y, W y]) :=
  (show (fun y ↦ ev₀ (A y) (fun r : Fin 2 ↦ ![U, W] r y)) = fun y ↦ ev₀ (A y) ![U y, W y] from
    funext fun y ↦ by congr 1; ext r; fin_cases r <;> rfl) ▸
    (isSmoothTensorField0_iff_eval A).mp hA ![U, W] (fun r ↦ by fin_cases r <;> assumption)
private theorem pair_mdiffAt {A : TF0 2} (hA : SmT A) {U W : (y : M) → TangentSpace I y}
    (hU : CMDiff ∞ (T% U)) (hW : CMDiff ∞ (T% W)) (x : M) :
    MDiffAt (fun y ↦ ev₀ (A y) ![U y, W y]) x :=
  (contMDiff_pair_eval hA hU hW x).mdifferentiableAt (by simp)
omit [T2Space M] in
theorem covTensor0_pair_eval (g : Met) {A : TF0 2} (hA : SmT A)
    {U W : (y : M) → TangentSpace I y} (hU : CMDiff ∞ (T% U)) (hW : CMDiff ∞ (T% W))
    (x : M) (Z : TS x) :
    mvfderiv I (fun y ↦ ev₀ (A y) ![U y, W y]) x Z = ev₀ (cov₀ g 2 A x Z) ![U x, W x] +
      ev₀ (A x) ![g.leviCivitaConnection U x Z, W x] +
      ev₀ (A x) ![U x, g.leviCivitaConnection W x Z] := by
  have he := evalCovTensor0_covTensor0_apply g hA (V := ![U, W])
    (fun r ↦ by fin_cases r <;> assumption) x Z
  rw [show (fun y ↦ ev₀ (A y) (fun r ↦ ![U, W] r y)) = fun y ↦ ev₀ (A y) ![U y, W y] from
      funext fun y ↦ by congr 1; ext r; fin_cases r <;> rfl,
    show (fun r ↦ ![U, W] r x) = ![U x, W x] from by ext r; fin_cases r <;> rfl,
    Fin.sum_univ_two] at he; simp only [vec2_0, vec2_1, upd2_0, upd2_1] at he; linarith
omit [FiniteDimensional ℝ E] [T2Space M] in
private theorem scalarDiffForm_div_const {f : M → ℝ} (hf : CMD f) (c : ℝ) :
    scalarDiffForm (fun x ↦ f x / c) (hf.div_const c) = c⁻¹ • scalarDiffForm f hf := by
  refine smoothForm_one_ext fun x Z ↦ ?_
  rw [scalarDiffForm_apply, sf_smul, scalarDiffForm_apply, show (fun y ↦ f y / c) =
      (fun _ : M ↦ c⁻¹) * f from funext fun y ↦ by simp [div_eq_mul_inv, mul_comm],
    mvfderiv_mul mdifferentiableAt_const ((hf x).mdifferentiableAt (by simp)), mvfderiv_const,
    _root_.add_apply, _root_.smul_apply, _root_.smul_apply, _root_.zero_apply, smul_zero,
    add_zero, smul_eq_mul]
theorem mvfderiv_scalarCurv_div (g : Met) (c : ℝ) (x : M) (Z : TS x) :
    mvfderiv I (fun y ↦ sCurv g y / c) x Z = c⁻¹ * mvfderiv I (sCurv g) x Z := by
  simpa only [scalarDiffForm_apply, sf_smul] using
    congrArg (fun (α : SmF1) ↦ α.1 x ![Z]) (scalarDiffForm_div_const (cmdK g) c)

/-- On a Ricci generalized recurrent manifold (`∇S = π̄ ⊗ S + Φ̄ ⊗ g`), the second-level Ricci
tensor satisfies `∇S² = 2 π̄ ⊗ S² + 2 Φ̄ ⊗ S`. -/
theorem covDerivField_ricciSqField_of_isRicciGeneralizedRecurrentWith
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) {piBar phiBar : SmoothForm I M ℝ 1}
    (h : IsRicciGeneralizedRecurrentWith g piBar phiBar) :
    covDerivField g (ricciSqField g) = oneFormTensorProd ((2 : ℝ) • piBar) (ricciSqField g) +
      oneFormTensorProd ((2 : ℝ) • phiBar) (ricciField g) := by
  refine tensorField0_ext fun x v ↦ ?_; let Z := v (Fin.last 2); let u := v 0; let w := v 1
  have hv_init : Fin.init v = ![u, w] := by ext i; fin_cases i <;> rfl
  rw [evCD, hv_init, Pi.add_apply, evAdd, evTP, evTP, hv_init]
  obtain ⟨U, hU, hUx⟩ := secEx u; obtain ⟨W, hW, hWx⟩ := secEx w
  let conn := g.leviCivitaConnection
  let SU : (y : M) → TS y := fun y ↦ metricEndo g (RicF g) y (U y)
  have hSU : CMDiff ∞ (T% SU) := contMDiff_metricEndo_apply g (smRic g) hU
  have hmc := g.isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible
  have hSU_deriv : conn SU x Z =
      piBar.1 x ![Z] • SU x + phiBar.1 x ![Z] • U x + metricEndo g (RicF g) x (conn U x Z) := by
    refine metric_ext_left g fun yv ↦ ?_; obtain ⟨V, hV, hVx⟩ := secEx yv
    have hd_eq : mvfderiv I (fun y ↦ g y (SU y) (V y)) x Z =
        mvfderiv I (fun y ↦ ev₀ (RicF g y) ![U y, V y]) x Z := by
      congr 2; ext y; exact apply_metricEndo_apply g (RicF g) y (U y) (V y)
    rw [hmc.mvfderiv_eq ((hSU x).mdifferentiableAt (by simp))
        ((hV x).mdifferentiableAt (by simp)) Z, covTensor0_pair_eval g (smRic g) hU hV x Z,
      apply_metricEndo_apply g (RicF g) x (U x) _, eval_covRicci_of_rec g h x Z ![U x, V x],
      evalCovTensor0_metricField, vec2_0, vec2_1] at hd_eq
    rw [← hVx, map_add, map_add, map_smul, map_smul, _root_.add_apply, _root_.add_apply,
      _root_.smul_apply, _root_.smul_apply, smul_eq_mul, smul_eq_mul,
      apply_metricEndo_apply g (RicF g) x (U x) (V x),
      apply_metricEndo_apply g (RicF g) x (conn U x Z) (V x)]; linarith
  have hd2 := covTensor0_pair_eval g (smRSq g) hU hW x Z
  have hd1 := covTensor0_pair_eval g (smRic g) hSU hW x Z
  have hS2_ev (A B : TS x) : ev₀ (RSqF g x) ![A, B] =
      ev₀ (RicF g x) ![metricEndo g (RicF g) x A, B] := by
    rw [ricciSqField_def, evalCovTensor0_secondLevelTensor]; rfl
  rw [show (fun y ↦ ev₀ (RSqF g y) ![U y, W y]) = fun y ↦ ev₀ (RicF g y) ![SU y, W y] from
      funext fun y ↦ by rw [ricciSqField_def, evalCovTensor0_secondLevelTensor]; rfl,
    hS2_ev (conn U x Z), hS2_ev (U x), hUx, hWx] at hd2
  have hlin1 : ev₀ (RicF g x) ![conn SU x Z, W x] =
      piBar.1 x ![Z] * ev₀ (RicF g x) ![SU x, W x] + phiBar.1 x ![Z] * ev₀ (RicF g x) ![U x, W x]
        + ev₀ (RicF g x) ![metricEndo g (RicF g) x (conn U x Z), W x] := by
    rw [hSU_deriv]; have ha := (bilinFormOfTensor02 (RicF g x)).map_add₂
    have hs := (bilinFormOfTensor02 (RicF g x)).map_smul₂
    simp only [bilinFormOfTensor02_apply, smul_eq_mul] at ha hs
    rw [ha _ _ (W x), ha _ _ (W x), hs _ (SU x) (W x), hs _ (U x) (W x)]
  rw [hlin1, eval_covRicci_of_rec g h x Z ![SU x, W x], evalCovTensor0_metricField, vec2_0,
    vec2_1, apply_metricEndo_apply g (RicF g) x (U x) (W x), hUx, hWx,
    show SU x = metricEndo g (RicF g) x u from by dsimp only [SU]; rw [hUx]] at hd1
  simp only [sf_smul, hS2_ev u w]; linarith


section
omit [IsManifold I ∞ M] [FiniteDimensional ℝ E] [T2Space M]
private noncomputable def det3Bilin (a b c a' b' c' a'' b'' c'' : ℝ) : ℝ :=
  a * (b' * c'' - b'' * c') - a' * (b * c'' - b'' * c) + a'' * (b * c' - b' * c)
private theorem det3Bilin_add0 (a₁ a₂ b₁ b₂ c₁ c₂ a' b' c' a'' b'' c'' : ℝ) :
    det3Bilin (a₁ + a₂) (b₁ + b₂) (c₁ + c₂) a' b' c' a'' b'' c'' = det3Bilin a₁ b₁ c₁ a' b' c'
      a'' b'' c'' + det3Bilin a₂ b₂ c₂ a' b' c' a'' b'' c'' := by simp only [det3Bilin]; ring
private theorem det3Bilin_add1 (a b c a₁ a₂ b₁ b₂ c₁ c₂ a'' b'' c'' : ℝ) :
    det3Bilin a b c (a₁ + a₂) (b₁ + b₂) (c₁ + c₂) a'' b'' c'' = det3Bilin a b c a₁ b₁ c₁
      a'' b'' c'' + det3Bilin a b c a₂ b₂ c₂ a'' b'' c'' := by simp only [det3Bilin]; ring
private theorem det3Bilin_add2 (a b c a' b' c' a₁ a₂ b₁ b₂ c₁ c₂ : ℝ) :
    det3Bilin a b c a' b' c' (a₁ + a₂) (b₁ + b₂) (c₁ + c₂) = det3Bilin a b c a' b' c' a₁ b₁ c₁
      + det3Bilin a b c a' b' c' a₂ b₂ c₂ := by simp only [det3Bilin]; ring
private theorem det3Bilin_smul0 (k a b c a' b' c' a'' b'' c'' : ℝ) :
    det3Bilin (k * a) (k * b) (k * c) a' b' c' a'' b'' c'' =
      k * det3Bilin a b c a' b' c' a'' b'' c'' := by simp only [det3Bilin]; ring
private theorem det3Bilin_smul1 (k a b c a' b' c' a'' b'' c'' : ℝ) :
    det3Bilin a b c (k * a') (k * b') (k * c') a'' b'' c'' =
      k * det3Bilin a b c a' b' c' a'' b'' c'' := by simp only [det3Bilin]; ring
private theorem det3Bilin_smul2 (k a b c a' b' c' a'' b'' c'' : ℝ) :
    det3Bilin a b c a' b' c' (k * a'') (k * b'') (k * c'') =
      k * det3Bilin a b c a' b' c' a'' b'' c'' := by simp only [det3Bilin]; ring
private theorem det3Bilin_row_eq_col (d₀ d₁ d₂ d₀' d₁' d₂' d₀'' d₁'' d₂'' a₀ a₁ a₂ a₀' a₁' a₂'
    a₀'' a₁'' a₂'' : ℝ) :
    det3Bilin d₀ d₁ d₂ a₀' a₁' a₂' a₀'' a₁'' a₂'' + det3Bilin a₀ a₁ a₂ d₀' d₁' d₂' a₀'' a₁''
      a₂'' + det3Bilin a₀ a₁ a₂ a₀' a₁' a₂' d₀'' d₁'' d₂'' = det3Bilin d₀ a₁ a₂ d₀' a₁' a₂' d₀''
      a₁'' a₂'' + det3Bilin a₀ d₁ a₂ a₀' d₁' a₂' a₀'' d₁'' a₂'' + det3Bilin a₀ a₁ d₂ a₀' a₁' d₂'
      a₀'' a₁'' d₂'' := by simp only [det3Bilin]; ring
private theorem det3Bilin_col0_lin (k m a b c a' b' c' a'' b'' c'' : ℝ) :
    det3Bilin (k * a + m * b) b c (k * a' + m * b') b' c' (k * a'' + m * b'') b'' c'' =
      k * det3Bilin a b c a' b' c' a'' b'' c'' := by simp only [det3Bilin]; ring
private theorem det3Bilin_col1_lin (k m a b c a' b' c' a'' b'' c'' : ℝ) :
    det3Bilin a (k * b + m * c) c a' (k * b' + m * c') c' a'' (k * b'' + m * c'') c'' =
      k * det3Bilin a b c a' b' c' a'' b'' c'' := by simp only [det3Bilin]; ring
private theorem det3Bilin_col2_zero (a b a' b' a'' b'' : ℝ) :
    det3Bilin a b 0 a' b' 0 a'' b'' 0 = 0 := by simp only [det3Bilin]; ring
end
private abbrev det3On {x : M} (B₀ B₁ B₂ : CovTensor0 I M 2 x) (v : Fin 6 → TS x) : ℝ :=
  det3Bilin (ev₀ B₀ ![v 0, v 1]) (ev₀ B₁ ![v 0, v 1]) (ev₀ B₂ ![v 0, v 1])
    (ev₀ B₀ ![v 2, v 3]) (ev₀ B₁ ![v 2, v 3]) (ev₀ B₂ ![v 2, v 3])
    (ev₀ B₀ ![v 4, v 5]) (ev₀ B₁ ![v 4, v 5]) (ev₀ B₂ ![v 4, v 5])
/-- Three-fold wedge `(0, 6)`-tensor `A₀ ∧ A₁ ∧ A₂` via `3 × 3` determinant on slot pairs. -/
private def wedge3Tensor02 (A₀ A₁ A₂ : TF0 2) : TF0 6 :=
  fun x ↦ mkCovTensor0OfSlotwiseLinear (det3On (A₀ x) (A₁ x) (A₂ x))
    (fun v i a b ↦ by
      have p0 (A : CovTensor0 I M 2 x) (u w y : TS x) : ev₀ A ![u + w, y] = ev₀ A ![u, y] +
        ev₀ A ![w, y] := by simpa [upd2_0] using evalCovTensor0_update_add A ![0, y] 0 u w
      have p1 (A : CovTensor0 I M 2 x) (y u w : TS x) : ev₀ A ![y, u + w] = ev₀ A ![y, u] +
        ev₀ A ![y, w] := by simpa [upd2_1] using evalCovTensor0_update_add A ![y, 0] 1 u w
      fin_cases i <;> simp [det3On, p0, p1, det3Bilin_add0, det3Bilin_add1, det3Bilin_add2])
    (fun v i c a ↦ by
      have s0 (A : CovTensor0 I M 2 x) (k : ℝ) (u y : TS x) : ev₀ A ![k • u, y] =
          k * ev₀ A ![u, y] := by simpa [upd2_0] using evalCovTensor0_update_smul A ![0, y] 0 k u
      have s1 (A : CovTensor0 I M 2 x) (k : ℝ) (y u : TS x) : ev₀ A ![y, k • u] =
          k * ev₀ A ![y, u] := by simpa [upd2_1] using evalCovTensor0_update_smul A ![y, 0] 1 k u
      fin_cases i <;> simp [det3On, s0, s1, det3Bilin_smul0, det3Bilin_smul1, det3Bilin_smul2])
omit [T2Space M] in
private theorem evalCovTensor0_wedge3Tensor02 (A₀ A₁ A₂ : TF0 2) (x : M) (v : Fin 6 → TS x) :
    ev₀ (wedge3Tensor02 A₀ A₁ A₂ x) v = det3On (A₀ x) (A₁ x) (A₂ x) v := by
  simp only [wedge3Tensor02, evalCovTensor0_mkCovTensor0OfSlotwiseLinear]
private theorem isSmoothTensorField0_wedge3Tensor02 {A₀ A₁ A₂ : TF0 2}
    (h₀ : SmT A₀) (h₁ : SmT A₁) (h₂ : SmT A₂) : SmT (wedge3Tensor02 A₀ A₁ A₂) := by
  rw [isSmoothTensorField0_iff_eval]; intro V hV
  simp only [evalCovTensor0_wedge3Tensor02, det3On, det3Bilin]
  have hp {A : TF0 2} (hA : SmT A) (p q : Fin 6) := contMDiff_pair_eval hA (hV p) (hV q)
  exact ((hp h₀ 0 1).mul (((hp h₁ 2 3).mul (hp h₂ 4 5)).sub ((hp h₁ 4 5).mul (hp h₂ 2 3)))).sub
    ((hp h₀ 2 3).mul (((hp h₁ 0 1).mul (hp h₂ 4 5)).sub ((hp h₁ 4 5).mul (hp h₂ 0 1)))) |>.add
    ((hp h₀ 4 5).mul (((hp h₁ 0 1).mul (hp h₂ 2 3)).sub ((hp h₁ 2 3).mul (hp h₂ 0 1))))
omit [IsManifold I ∞ M] [FiniteDimensional ℝ E] [T2Space M] in
private theorem mvfderiv_mul_det2 {u v w v' w' : M → ℝ} {x : M} {Z : TS x} (hu : MDiffAt u x)
    (hv : MDiffAt v x) (hw : MDiffAt w x) (hv' : MDiffAt v' x) (hw' : MDiffAt w' x) :
    mvfderiv I (u * (v * w - v' * w')) x Z = mvfderiv I u x Z * (v x * w x - v' x * w' x) +
      u x * (mvfderiv I v x Z * w x + v x * mvfderiv I w x Z -
        mvfderiv I v' x Z * w' x - v' x * mvfderiv I w' x Z) := by
  rw [mvfderiv_mul hu ((hv.mul hw).sub (hv'.mul hw')), mvfderiv_sub (hv.mul hw) (hv'.mul hw'),
    mvfderiv_mul hv hw, mvfderiv_mul hv' hw']
  simp only [_root_.add_apply, _root_.sub_apply, _root_.smul_apply, Pi.mul_apply, Pi.sub_apply,
    smul_eq_mul]; ring
private theorem evalCovTensor0_covTensor0_wedge3Tensor02 (g : Met) {A₀ A₁ A₂ : TF0 2}
    (h₀ : SmT A₀) (h₁ : SmT A₁) (h₂ : SmT A₂) (x : M) (Z : TS x) (v : Fin 6 → TS x) :
    ev₀ (cov₀ g 6 (wedge3Tensor02 A₀ A₁ A₂) x Z) v = det3On (cov₀ g 2 A₀ x Z) (A₁ x) (A₂ x) v +
      det3On (A₀ x) (cov₀ g 2 A₁ x Z) (A₂ x) v + det3On (A₀ x) (A₁ x) (cov₀ g 2 A₂ x Z) v := by
  choose V hV hVx using fun j : Fin 6 ↦ secEx (v j)
  rw [show v = fun j ↦ V j x from funext fun j ↦ (hVx j).symm,
    evalCovTensor0_covTensor0_apply g (isSmoothTensorField0_wedge3Tensor02 h₀ h₁ h₂) hV x Z]
  let fp (A : TF0 2) (p q : Fin 6) (y : M) : ℝ := ev₀ (A y) ![V p y, V q y]
  have md {A : TF0 2} (hA : SmT A) (p q : Fin 6) := pair_mdiffAt hA (hV p) (hV q) x
  have covp {A : TF0 2} (hA : SmT A) (p q : Fin 6) := covTensor0_pair_eval g hA (hV p) (hV q) x Z
  have hm (p0 q0 p1 q1 p2 q2 : Fin 6) := (md h₀ p0 q0).mul
    (((md h₁ p1 q1).mul (md h₂ p2 q2)).sub ((md h₁ p2 q2).mul (md h₂ p1 q1)))
  have hfun : (fun y ↦ ev₀ (wedge3Tensor02 A₀ A₁ A₂ y) (fun j ↦ V j y)) =
      fp A₀ 0 1 * (fp A₁ 2 3 * fp A₂ 4 5 - fp A₁ 4 5 * fp A₂ 2 3) - fp A₀ 2 3 * (fp A₁ 0 1 *
      fp A₂ 4 5 - fp A₁ 4 5 * fp A₂ 0 1) + fp A₀ 4 5 * (fp A₁ 0 1 * fp A₂ 2 3 - fp A₁ 2 3 *
      fp A₂ 0 1) := funext fun y ↦ by
    simp only [evalCovTensor0_wedge3Tensor02, det3On, det3Bilin, Pi.add_apply, Pi.sub_apply,
      Pi.mul_apply, fp]
  have hder : mvfderiv I (fun y ↦ ev₀ (wedge3Tensor02 A₀ A₁ A₂ y) (fun j ↦ V j y)) x Z =
      det3Bilin (mvfderiv I (fp A₀ 0 1) x Z) (mvfderiv I (fp A₁ 0 1) x Z)
          (mvfderiv I (fp A₂ 0 1) x Z) (fp A₀ 2 3 x) (fp A₁ 2 3 x) (fp A₂ 2 3 x)
          (fp A₀ 4 5 x) (fp A₁ 4 5 x) (fp A₂ 4 5 x) +
        det3Bilin (fp A₀ 0 1 x) (fp A₁ 0 1 x) (fp A₂ 0 1 x) (mvfderiv I (fp A₀ 2 3) x Z)
          (mvfderiv I (fp A₁ 2 3) x Z) (mvfderiv I (fp A₂ 2 3) x Z)
          (fp A₀ 4 5 x) (fp A₁ 4 5 x) (fp A₂ 4 5 x) +
        det3Bilin (fp A₀ 0 1 x) (fp A₁ 0 1 x) (fp A₂ 0 1 x) (fp A₀ 2 3 x) (fp A₁ 2 3 x)
          (fp A₂ 2 3 x) (mvfderiv I (fp A₀ 4 5) x Z) (mvfderiv I (fp A₁ 4 5) x Z)
          (mvfderiv I (fp A₂ 4 5) x Z) := by
    rw [hfun, mvfderiv_add ((hm 0 1 2 3 4 5).sub (hm 2 3 0 1 4 5)) (hm 4 5 0 1 2 3),
      mvfderiv_sub (hm 0 1 2 3 4 5) (hm 2 3 0 1 4 5)]
    simp only [_root_.add_apply, _root_.sub_apply,
      mvfderiv_mul_det2 (md h₀ 0 1) (md h₁ 2 3) (md h₂ 4 5) (md h₁ 4 5) (md h₂ 2 3),
      mvfderiv_mul_det2 (md h₀ 2 3) (md h₁ 0 1) (md h₂ 4 5) (md h₁ 4 5) (md h₂ 0 1),
      mvfderiv_mul_det2 (md h₀ 4 5) (md h₁ 0 1) (md h₂ 2 3) (md h₁ 2 3) (md h₂ 0 1),
      det3Bilin]; ring
  rw [hder, covp h₀ 0 1, covp h₁ 0 1, covp h₂ 0 1, covp h₀ 2 3, covp h₁ 2 3, covp h₂ 2 3,
    covp h₀ 4 5, covp h₁ 4 5, covp h₂ 4 5, det3Bilin_add0, det3Bilin_add0, det3Bilin_add1,
    det3Bilin_add1, det3Bilin_add2, det3Bilin_add2, Fin.sum_univ_six]
  simp only [evalCovTensor0_wedge3Tensor02, det3On, Function.update_apply, Fin.reduceEq, ite_true,
    ite_false, fp]; rw [← det3Bilin_row_eq_col]; ring
omit [T2Space M] in
private theorem wedge3Tensor02_eq_zero_of_linDep {A₀ A₁ A₂ : TF0 2} {x : M} (c₀ c₁ c₂ : ℝ)
    (hc₀ : c₀ ≠ 0) (hdep : c₀ • A₀ x + c₁ • A₁ x + c₂ • A₂ x = 0) :
    wedge3Tensor02 A₀ A₁ A₂ x = 0 := covTensor0_ext fun v ↦ by
  rw [evZero, evalCovTensor0_wedge3Tensor02, det3On, det3Bilin]
  have hp (u : Fin 2 → TS x) :
      ev₀ (A₀ x) u = (-c₁ / c₀) * ev₀ (A₁ x) u + (-c₂ / c₀) * ev₀ (A₂ x) u := by
    have hv := congrArg (fun S ↦ ev₀ S u) hdep
    simp only [evAdd, evSmul, evZero] at hv; field_simp; linarith
  rw [hp ![v 0, v 1], hp ![v 2, v 3], hp ![v 4, v 5]]; ring
private theorem ricciSqField_of_einstein (g : Met) {f : M → ℝ} (hf : RicF g = f • MetF g) :
    RSqF g = f • RicF g := tensorField0_ext fun x v ↦ by
  rw [show v = ![v 0, v 1] from by ext i; fin_cases i <;> rfl, ricciSqField_def,
    evalCovTensor0_secondLevelTensor, Pi.smul_apply', evSmul]
  have hr := congrArg (fun T ↦ ev₀ (T x) ![metricEndo g (RicF g) x (v 0), v 1]) hf
  simp only [Pi.smul_apply', evSmul, evalCovTensor0_metricField, vec2_0, vec2_1] at hr ⊢
  rw [hr, apply_metricEndo_apply]
private theorem traceFreeRicci_isTensorRecurrentWith (g : Met) (hdim : Module.finrank ℝ E ≠ 0)
    {piBar phiBar : SmF1} (hrec : IsRicciGeneralizedRecurrentWith g piBar phiBar) :
    IsTensorRecurrentWith g (RicF g - (fun x ↦ sCurv g x / (Module.finrank ℝ E : ℝ)) • MetF g)
      piBar := by
  let n : ℝ := Module.finrank ℝ E; let f : M → ℝ := fun x ↦ sCurv g x / n
  have hf : CMD f := (cmdK g).div_const n
  have hdf : scalarDiffForm f hf = smulOneForm f hf piBar + phiBar := by
    refine smoothForm_one_ext fun x Z ↦ ?_
    have htr := congrArg (fun (α : SmF1) ↦ α.1 x ![Z]) (covDerivField_ricciField_trace g hrec)
    have hd := congrArg (fun (α : SmF1) ↦ α.1 x ![Z]) (scalarDiffForm_div_const (cmdK g) n)
    simp only [sf_add, sf_smul, smulOneForm_apply] at htr hd ⊢
    have hn0 : n ≠ 0 := Nat.cast_ne_zero.mpr hdim
    change (scalarDiffForm (fun y ↦ sCurv g y / n) hf).1 x ![Z] = _
    rw [hd, show (scalarDiffForm (sCurv g) (cmdK g)).1 x ![Z] =
      sCurv g x * piBar.1 x ![Z] + n * phiBar.1 x ![Z] from htr]; dsimp only [f]; field_simp
  rw [isRicciGeneralizedRecurrentWith_def, isTensorGeneralizedRecurrentWith_def] at hrec
  rw [isTensorRecurrentWith_def, covDerivField_sub g (smRic g) ((smMet g).smul hf),
    covDerivField_smul g hf (smMet g), covDerivField_metricField, smul_zero, add_zero, hrec, hdf,
    oneFormTensorProd_add_left, oneFormTensorProd_smulOneForm_left, oneFormTensorProd_sub_right,
    oneFormTensorProd_smul_right f hf piBar (MetF g), oneFormTensorProd_smulOneForm_left]; abel
private theorem wedge3Ricci_isTensorRecurrentWith (g : Met) {piBar phiBar : SmF1}
    (hrec : IsRicciGeneralizedRecurrentWith g piBar phiBar) :
    IsTensorRecurrentWith g (wedge3Tensor02 (RSqF g) (RicF g) (MetF g)) ((3 : ℝ) • piBar) := by
  rw [isTensorRecurrentWith_def]; refine tensorField0_ext fun x w ↦ ?_
  rw [evCD, evTP, evalCovTensor0_covTensor0_wedge3Tensor02 g (smRSq g) (smRic g) (smMet g)]
  have hS2_ev (u : Fin 2 → TS x) : ev₀ (cov₀ g 2 (RSqF g) x (w (Fin.last 6))) u =
      (2 * piBar.1 x ![w (Fin.last 6)]) * ev₀ (RSqF g x) u +
        (2 * phiBar.1 x ![w (Fin.last 6)]) * ev₀ (RicF g x) u := by
    have hr := congrArg (fun T ↦ ev₀ (T x) (Fin.snoc u (w (Fin.last 6))))
      (covDerivField_ricciSqField_of_isRicciGeneralizedRecurrentWith g hrec)
    simpa only [evCD, Fin.snoc_last, Fin.init_snoc, Pi.add_apply, evAdd, evTP, sf_smul] using hr
  have hg_ev (u) : ev₀ (cov₀ g 2 (MetF g) x (w (Fin.last 6))) u = 0 := by
    rw [covTensor0_metricField, evZero]
  simp only [det3On, hS2_ev, eval_covRicci_of_rec g hrec x (w (Fin.last 6)), hg_ev,
    evalCovTensor0_wedge3Tensor02, sf_smul, det3Bilin_col0_lin, det3Bilin_col1_lin,
    det3Bilin_col2_zero]; ring
private theorem properEin2_of_wedge3_eq_zero (g : Met) (hdim : Module.finrank ℝ E ≠ 0)
    (hE0 : ∀ x : M, RicF g x - (sCurv g x / (Module.finrank ℝ E : ℝ)) • MetF g x ≠ 0)
    (hW_zero : wedge3Tensor02 (RSqF g) (RicF g) (MetF g) = 0) : IsProperEin2 g := by
  let n : ℝ := Module.finrank ℝ E; have hn0 : n ≠ 0 := Nat.cast_ne_zero.mpr hdim
  have hSg_indep (x : M) (c₁ c₂ : ℝ) (hc : c₁ • RicF g x + c₂ • MetF g x = 0) :
      c₁ = 0 ∧ c₂ = 0 := by
    have htr := congrArg (fun B ↦ (g x).toBilinForm.metricTrace (g.nondegenerate x)
      (bilinFormOfTensor02 B)) hc
    rw [show bilinFormOfTensor02 (c₁ • RicF g x + c₂ • MetF g x) = c₁ •
        bilinFormOfTensor02 (RicF g x) + c₂ • bilinFormOfTensor02 (MetF g x) from by ext; simp,
      show bilinFormOfTensor02 (0 : CovTensor0 I M 2 x) = 0 from by ext; simp, metricTrace_add,
      metricTrace_smul, metricTrace_smul, metricTrace_zero, ← traceTensor02_apply,
      traceTensor02_ricciField, ← traceTensor02_apply, traceTensor02_metricField] at htr
    by_cases hc₁ : c₁ = 0
    · subst hc₁; dsimp only at htr; rw [zero_mul, zero_add] at htr
      exact ⟨rfl, (mul_eq_zero.mp (show c₂ * n = 0 from htr)).resolve_right hn0⟩
    · exfalso; refine hE0 x (covTensor0_ext fun u ↦ ?_); rw [evZero, evSub, evSmul]
      have hcu := congrArg (fun B ↦ ev₀ B u) hc; simp only [evAdd, evSmul, evZero] at hcu
      have htr' : c₁ * sCurv g x + c₂ * n = 0 := htr
      rw [show sCurv g x / n = -c₂ / c₁ from by field_simp; linarith]; field_simp; linarith [hcu]
  have hpair_ex (x : M) : ∃ p₀ p₁ : Fin 2 → TS x,
      ev₀ (RicF g x) p₀ * ev₀ (MetF g x) p₁ - ev₀ (RicF g x) p₁ * ev₀ (MetF g x) p₀ ≠ 0 := by
    have hex {A : CovTensor0 I M 2 x} (hA : A ≠ 0) : ∃ p, ev₀ A p ≠ 0 := by
      by_contra hcon; push Not at hcon
      exact hA (covTensor0_ext fun p ↦ by rw [evZero]; exact hcon p)
    obtain ⟨p₀, hp₀⟩ :=
      hex (A := MetF g x) fun hz ↦ one_ne_zero (hSg_indep x 0 1 (by simp [hz])).2
    let lam := ev₀ (RicF g x) p₀ / ev₀ (MetF g x) p₀
    obtain ⟨p₁, hp₁⟩ := hex (A := RicF g x - lam • MetF g x) fun hz ↦ one_ne_zero
      (hSg_indep x 1 (-lam) (by rw [one_smul, neg_smul, ← sub_eq_add_neg]; exact hz)).1
    refine ⟨p₀, p₁, fun hΔ ↦ hp₁ ?_⟩; simp only [evSub, evSmul, lam]; field_simp; linarith
  have hcoeff_pt (x : M) : ∃ a₂ a₃ : ℝ, RSqF g x + a₂ • RicF g x + a₃ • MetF g x = 0 := by
    obtain ⟨p₀, p₁, hΔ⟩ := hpair_ex x
    let Δ := ev₀ (RicF g x) p₀ * ev₀ (MetF g x) p₁ - ev₀ (RicF g x) p₁ * ev₀ (MetF g x) p₀
    let a₂ := -(ev₀ (RSqF g x) p₀ * ev₀ (MetF g x) p₁ - ev₀ (RSqF g x) p₁ * ev₀ (MetF g x) p₀) / Δ
    let a₃ := -(ev₀ (RicF g x) p₀ * ev₀ (RSqF g x) p₁ - ev₀ (RicF g x) p₁ * ev₀ (RSqF g x) p₀) / Δ
    refine ⟨a₂, a₃, covTensor0_ext fun p₂ ↦ ?_⟩; rw [evZero, evAdd, evAdd, evSmul, evSmul]
    let v₆ : Fin 6 → TS x := ![p₀ 0, p₀ 1, p₁ 0, p₁ 1, p₂ 0, p₂ 1]
    have hWx := congrArg (fun T ↦ ev₀ (T x) v₆) hW_zero
    simp only [evalCovTensor0_wedge3Tensor02, det3On, det3Bilin, Pi.zero_apply, evZero] at hWx
    rw [show ![v₆ 0, v₆ 1] = p₀ from by ext i; fin_cases i <;> rfl,
      show ![v₆ 2, v₆ 3] = p₁ from by ext i; fin_cases i <;> rfl,
      show ![v₆ 4, v₆ 5] = p₂ from by ext i; fin_cases i <;> rfl] at hWx
    change ev₀ (RSqF g x) p₂ + a₂ * ev₀ (RicF g x) p₂ + a₃ * ev₀ (MetF g x) p₂ = 0
    dsimp only [a₂, a₃]; have hΔ' : Δ ≠ 0 := hΔ; field_simp; linarith [hWx]
  choose a₂ a₃ ha_eq using hcoeff_pt
  have ha_cmd : CMD a₂ ∧ CMD a₃ := by
    suffices ∀ x₀ : M, ContMDiffAt I 𝓘(ℝ, ℝ) ∞ a₂ x₀ ∧ ContMDiffAt I 𝓘(ℝ, ℝ) ∞ a₃ x₀ from
      ⟨fun x ↦ (this x).1, fun x ↦ (this x).2⟩
    intro x₀; obtain ⟨p₀, p₁, hΔ₀⟩ := hpair_ex x₀
    obtain ⟨U₀, hU₀, hU₀x⟩ := secEx (p₀ 0); obtain ⟨V₀, hV₀, hV₀x⟩ := secEx (p₀ 1)
    obtain ⟨U₁, hU₁, hU₁x⟩ := secEx (p₁ 0); obtain ⟨V₁, hV₁, hV₁x⟩ := secEx (p₁ 1)
    let ev (A : TF0 2) (U V : (y : M) → TS y) (y : M) := ev₀ (A y) ![U y, V y]
    let det2 (A B : TF0 2) (y : M) := ev A U₀ V₀ y * ev B U₁ V₁ y - ev A U₁ V₁ y * ev B U₀ V₀ y
    have hdet_cmd {A B : TF0 2} (hA : SmT A) (hB : SmT B) : CMD (det2 A B) :=
      ((contMDiff_pair_eval hA hU₀ hV₀).mul (contMDiff_pair_eval hB hU₁ hV₁)).sub
        ((contMDiff_pair_eval hA hU₁ hV₁).mul (contMDiff_pair_eval hB hU₀ hV₀))
    have hΔ_at0 : det2 (RicF g) (MetF g) x₀ ≠ 0 := by
      dsimp only [det2, ev]
      rwa [show ![U₀ x₀, V₀ x₀] = p₀ from by ext i; fin_cases i <;> [exact hU₀x; exact hV₀x],
        show ![U₁ x₀, V₁ x₀] = p₁ from by ext i; fin_cases i <;> [exact hU₁x; exact hV₁x]]
    have hΔ_cmd := hdet_cmd (smRic g) (smMet g)
    have ha_ev : ∀ᶠ y in 𝓝 x₀, a₂ y = -det2 (RSqF g) (MetF g) y / det2 (RicF g) (MetF g) y ∧
        a₃ y = -det2 (RicF g) (RSqF g) y / det2 (RicF g) (MetF g) y :=
      (hΔ_cmd.continuous.continuousAt.eventually_ne hΔ_at0).mono fun y hy ↦ by
        have e0 := congrArg (fun B ↦ ev₀ B ![U₀ y, V₀ y]) (ha_eq y)
        have e1 := congrArg (fun B ↦ ev₀ B ![U₁ y, V₁ y]) (ha_eq y)
        simp only [evAdd, evSmul, evZero] at e0 e1; dsimp only [det2, ev] at hy ⊢
        refine ⟨(eq_div_iff hy).mpr ?_, (eq_div_iff hy).mpr ?_⟩
        · linear_combination ev (MetF g) U₁ V₁ y * e0 - ev (MetF g) U₀ V₀ y * e1
        · linear_combination ev (RicF g) U₀ V₀ y * e1 - ev (RicF g) U₁ V₁ y * e0
    exact ⟨(((hdet_cmd (smRSq g) (smMet g)).neg x₀).div₀ (hΔ_cmd x₀)
        hΔ_at0).congr_of_eventuallyEq (ha_ev.mono fun _ h ↦ h.1),
      (((hdet_cmd (smRic g) (smRSq g)).neg x₀).div₀ (hΔ_cmd x₀)
        hΔ_at0).congr_of_eventuallyEq (ha_ev.mono fun _ h ↦ h.2)⟩
  rw [isProperEin2_def]; refine ⟨fun _ ↦ 1, a₂, a₃, ?_⟩; rw [isProperEin2With_def, isEin2With_def]
  refine ⟨⟨contMDiff_const, ha_cmd.1, ha_cmd.2,
    tensorField0_ext fun x v ↦ ?_⟩, fun _ ↦ one_ne_zero⟩
  simpa only [Pi.add_apply, Pi.smul_apply', evAdd, evSmul, one_smul, Pi.zero_apply, evZero] using
    congrArg (fun B ↦ ev₀ B v) (ha_eq x)

/-- Proposition 3.1 (`main.tex:315–318`): a connected boundaryless `SGK_n`
manifold is Ricci generalized recurrent (`S-GK_n`) if and only if `Φ = 0` or `M` satisfies a
proper `Ein(2)` condition. -/
theorem isRicciGeneralizedRecurrent_iff_of_isSGKWith [PreconnectedSpace M] [I.Boundaryless]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {π₁ Φ₁ Ψ₁ Θ₁ : SmoothForm I M ℝ 1} (h : IsSGKWith g π₁ Φ₁ Ψ₁ Θ₁) :
    (∃ piBar phiBar : SmoothForm I M ℝ 1, IsRicciGeneralizedRecurrentWith g piBar phiBar) ↔
      Φ₁ = 0 ∨ IsProperEin2 g := by
  constructor
  · rintro ⟨piBar, phiBar, hrec⟩; by_cases hdim : Module.finrank ℝ E = 0
    · refine Or.inl (smoothForm_one_ext fun x X ↦ ?_)
      let _ : Subsingleton E := Module.finrank_zero_iff.mp hdim
      let _ : Subsingleton (TS x) := ((trivializationAt E (TS : M → Type _) x).linearEquivAt
        ℝ x (FiberBundle.mem_baseSet_trivializationAt' x)).injective.subsingleton
      rw [← SmoothForm.degreeOneEquiv_apply_apply_vec, Subsingleton.elim X 0, map_zero]; rfl
    · let f : M → ℝ := fun x ↦ sCurv g x / (Module.finrank ℝ E : ℝ)
      have hf : CMD f := (cmdK g).div_const _
      by_cases hE0 : ∃ x₁ : M, (RicF g - f • MetF g) x₁ = 0
      · obtain ⟨x₁, hx₁⟩ := hE0
        have hEin : RicF g = f • MetF g := sub_eq_zero.mp
          (gronwall_eq_zero_of_isTensorRecurrentWith g ((smRic g).sub ((smMet g).smul hf))
            (traceFreeRicci_isTensorRecurrentWith g hdim hrec) hx₁)
        refine Or.inr ?_; rw [isProperEin2_def]; refine ⟨fun _ ↦ 1, -f, fun _ ↦ 0, ?_⟩
        rw [isProperEin2With_def, isEin2With_def]
        refine ⟨⟨contMDiff_const, hf.neg, contMDiff_const, ?_⟩, fun _ ↦ one_ne_zero⟩
        rw [ricciSqField_of_einstein g hEin]; refine tensorField0_ext fun _ _ ↦ ?_
        simp only [Pi.add_apply, Pi.smul_apply', evAdd, evSmul, Pi.neg_apply, Pi.zero_apply,
          evZero]; ring
      · push Not at hE0; by_cases hΦ0 : Φ₁ = 0; · exact Or.inl hΦ0
        obtain ⟨x₀, X₀, hX₀⟩ : ∃ (x₀ : M) (X₀ : TS x₀), Φ₁.1 x₀ ![X₀] ≠ 0 := by
          by_contra hcon; push Not at hcon; exact hΦ0 (smoothForm_one_ext hcon)
        have hW_x₀ : wedge3Tensor02 (RSqF g) (RicF g) (MetF g) x₀ = 0 := by
          let c₁ := (π₁.1 x₀ ![X₀] + 2 * sCurv g x₀ * Φ₁.1 x₀ ![X₀] +
            ((Module.finrank ℝ E : ℝ) - 2) * Ψ₁.1 x₀ ![X₀]) - piBar.1 x₀ ![X₀]
          let c₂ := (sCurv g x₀ * Ψ₁.1 x₀ ![X₀] +
            2 * ((Module.finrank ℝ E : ℝ) - 1) * Θ₁.1 x₀ ![X₀]) - phiBar.1 x₀ ![X₀]
          refine wedge3Tensor02_eq_zero_of_linDep (-2 * Φ₁.1 x₀ ![X₀]) c₁ c₂
            (mul_ne_zero (by norm_num) hX₀) (covTensor0_ext fun u ↦ ?_)
          have h1 := eval_covRicci_of_isSGK g h x₀ X₀ u
          have h2 := eval_covRicci_of_rec g hrec x₀ X₀ u
          simp only [evAdd, evSmul, evZero, c₁, c₂]; linarith
        exact Or.inr (properEin2_of_wedge3_eq_zero g hdim hE0
          (gronwall_eq_zero_of_isTensorRecurrentWith g
            (isSmoothTensorField0_wedge3Tensor02 (smRSq g) (smRic g) (smMet g))
            (wedge3Ricci_isTensorRecurrentWith g hrec) hW_x₀))
  · rintro (rfl | hEin)
    · refine ⟨π₁ + ((Module.finrank ℝ E : ℝ) - 2) • Ψ₁,
        smulOneForm (sCurv g) (cmdK g) Ψ₁ + (2 * ((Module.finrank ℝ E : ℝ) - 1)) • Θ₁, ?_⟩
      rw [isRicciGeneralizedRecurrentWith_def, isTensorGeneralizedRecurrentWith_def,
        covDerivField_ricciField_of_isSGKWith g h]
      refine tensorField0_ext fun _ _ ↦ ?_
      simp only [Pi.add_apply, evAdd, evTP, sf_add, sf_smul, sf_zero, smulOneForm_apply]; ring
    · rw [isProperEin2_def] at hEin; rcases hEin with ⟨a₁, a₂, a₃, hEinW⟩
      rw [isProperEin2With_def, isEin2With_def] at hEinW
      rcases hEinW with ⟨⟨ha₁, ha₂, ha₃, heq⟩, ha₁nz⟩
      let b₂ : M → ℝ := fun x ↦ -a₂ x / a₁ x; let b₃ : M → ℝ := fun x ↦ -a₃ x / a₁ x
      have hb₂ : CMD b₂ := ha₂.neg.div₀ ha₁ ha₁nz; have hb₃ : CMD b₃ := ha₃.neg.div₀ ha₁ ha₁nz
      refine ⟨π₁ + smulOneForm (fun x ↦ 2 * sCurv g x - 2 * b₂ x)
            ((contMDiff_const.mul (cmdK g)).sub (contMDiff_const.mul hb₂)) Φ₁ +
          ((Module.finrank ℝ E : ℝ) - 2) • Ψ₁,
        smulOneForm (sCurv g) (cmdK g) Ψ₁ + (2 * ((Module.finrank ℝ E : ℝ) - 1)) • Θ₁ +
          smulOneForm (fun x ↦ -(2 * b₃ x)) (contMDiff_const.mul hb₃).neg Φ₁, ?_⟩
      rw [isRicciGeneralizedRecurrentWith_def, isTensorGeneralizedRecurrentWith_def,
        covDerivField_ricciField_of_isSGKWith g h]
      refine tensorField0_ext fun x v ↦ ?_
      have hs2 := congrArg (fun T ↦ ev₀ (T x) (Fin.init v)) heq
      simp only [Pi.add_apply, Pi.smul_apply', evAdd, evSmul, Pi.zero_apply, evZero] at hs2
      have hb_sq : ev₀ (RSqF g x) (Fin.init v) =
          b₂ x * ev₀ (RicF g x) (Fin.init v) + b₃ x * ev₀ (MetF g x) (Fin.init v) := by
        have hnz := ha₁nz x; dsimp only [b₂, b₃]; field_simp; linarith
      simp only [Pi.add_apply, evAdd, evTP, sf_add, sf_smul, smulOneForm_apply, hb_sq]; ring

end GronwallAndProp36

end

end Papers.arxiv_1504_02535
