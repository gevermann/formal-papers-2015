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


public import Papers.arxiv_1504_02535.PrelimIdentities
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.SecondCovariantDerivative

import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

/-!
# Second Covariant Derivative Commutation, Eq. `(3.5)`, and Theorem 3.5

Formalization of Section 3.5 (`main.tex:285–313`) of `arXiv:1504.02535v1`, including the Ricci
commutation identity (`tensor04Act_riemannField_eq_secondCovariantDerivative_sub`), the repaired
Eq. `(3.5)` (`eq35_repaired`), and Theorem 3.5
(`isSemisymmetric_of_isSGKWith_of_isClosed_of_isCodirectional`), under standard Lean axioms.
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

/-! ### 1. Second Covariant Derivative Commutation, Eq. `(3.5)`, and Theorem 3.5 -/

section Semisymmetry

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
private theorem isCodirectional_symm {α β : SmF1} (h : IsCodirectional α β) :
    IsCodirectional β α := by rw [isCodirectional_iff] at h ⊢; intro x X Y; linarith [h x X Y]
private theorem oneFormWedge_add_right (α β γ : SmF1) :
    oneFormWedge α (β + γ) = oneFormWedge α β + oneFormWedge α γ := by
  ext x v; rw [show v = ![v 0, v 1] from by ext i; fin_cases i <;> rfl]
  simp only [oneFormWedge_apply, sf_add]; ring
private theorem oneFormWedge_const_smul_right (c : ℝ) (α β : SmF1) :
    oneFormWedge α (c • β) = c • oneFormWedge α β := by
  ext x v; rw [show v = ![v 0, v 1] from by ext i; fin_cases i <;> rfl]
  simp only [oneFormWedge_apply, sf_smul]; ring

section SecondDeriv

variable [FiniteDimensional ℝ E]

theorem evCD (g : Met) {k : ℕ} (T : TF0 k) (x : M) (v : Fin (k + 1) → TS x) :
    ev₀ (cdF g T x) v = ev₀ (cov₀ g k T x (v (Fin.last k))) (Fin.init v) :=
  evalCovTensor0_covDerivField g T x v
theorem evCovAdd (g : Met) {k : ℕ} {S T : TF0 k} (hS : SmT S) (hT : SmT T)
    (x : M) (Z : TS x) (v : Fin k → TS x) :
    ev₀ (cov₀ g k (S + T) x Z) v = ev₀ (cov₀ g k S x Z) v + ev₀ (cov₀ g k T x Z) v := by
  rw [isSmoothTensorField0_def] at hS hT
  rw [(cov₀ g k).isCovariantDerivativeOn.add ((hS x).mdifferentiableAt (by simp))
    ((hT x).mdifferentiableAt (by simp)) (Set.mem_univ x), _root_.add_apply, evAdd]
theorem evCovSub (g : Met) {k : ℕ} {S T : TF0 k} (hS : SmT S) (hT : SmT T)
    (x : M) (Z : TS x) (v : Fin k → TS x) :
    ev₀ (cov₀ g k (S - T) x Z) v = ev₀ (cov₀ g k S x Z) v - ev₀ (cov₀ g k T x Z) v := by
  rw [isSmoothTensorField0_def] at hS hT
  rw [(cov₀ g k).isCovariantDerivativeOn.sub ((hS x).mdifferentiableAt (by simp))
    ((hT x).mdifferentiableAt (by simp)) (Set.mem_univ x), _root_.sub_apply, evSub]
theorem evCovNeg (g : Met) {k : ℕ} {T : TF0 k} (hT : SmT T)
    (x : M) (Z : TS x) (v : Fin k → TS x) :
    ev₀ (cov₀ g k (-T) x Z) v = -ev₀ (cov₀ g k T x Z) v := by
  rw [isSmoothTensorField0_def] at hT
  rw [(cov₀ g k).isCovariantDerivativeOn.neg ((hT x).mdifferentiableAt (by simp))
    (Set.mem_univ x), _root_.neg_apply, evalCovTensor0_neg]
theorem evCovConstSmul (g : Met) (c : ℝ) {k : ℕ} {T : TF0 k} (hT : SmT T)
    (x : M) (Z : TS x) (v : Fin k → TS x) :
    ev₀ (cov₀ g k (c • T) x Z) v = c * ev₀ (cov₀ g k T x Z) v := by
  rw [isSmoothTensorField0_def] at hT
  rw [(cov₀ g k).isCovariantDerivativeOn.smul_const c ((hT x).mdifferentiableAt (by simp))
    (Set.mem_univ x), _root_.smul_apply, evSmul]
theorem evCovSmul (g : Met) {f : M → ℝ} (hf : CMD f) {k : ℕ} {T : TF0 k} (hT : SmT T)
    (x : M) (Z : TS x) (v : Fin k → TS x) :
    ev₀ (cov₀ g k (f • T) x Z) v =
      mvfderiv I f x Z * ev₀ (T x) v + f x * ev₀ (cov₀ g k T x Z) v := by
  rw [isSmoothTensorField0_def] at hT
  rw [(cov₀ g k).covariantDerivative_smul_section_apply ((hf x).mdifferentiableAt (by simp))
    ((hT x).mdifferentiableAt (by simp)) Z, evAdd, evSmul, evSmul]; ring

variable [T2Space M]

private theorem smMet (g : Met) : SmT (MetF g) := isSmoothTensorField0_metricField g
private theorem smRic (g : Met) : SmT (RicF g) := isSmoothTensorField0_ricciField g
private theorem smRiem (g : Met) : SmT (RiemF g) := isSmoothTensorField0_riemannField g
private theorem smRSq (g : Met) : SmT (RSqF g) := isSmoothTensorField0_ricciSqField g
private theorem cmdK (g : Met) : CMD (sCurv g) := contMDiff_scalarCurv g

/-- Evaluation of the second Levi-Civita covariant derivative of a smooth `(0, k)`-tensor field
equals evaluation of `∇(∇T)` with the second differentiation slot placed last. -/
theorem evalCovTensor0_secondCovariantDerivative
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) {k : ℕ}
    {T : TensorField0 I M k} (hT : IsSmoothTensorField0 T)
    (x : M) (u w : TangentSpace I x) (v : Fin k → TangentSpace I x) :
    evalCovTensor0 ((covTensor0 g k).secondCovariantDerivative g.leviCivitaConnection T x u w)
        v =
      evalCovTensor0 (covTensor0 g (k + 1) (covDerivField g T) x u) (Fin.snoc v w) := by
  obtain ⟨Y, hY, rfl⟩ := secEx w; choose V hV hVx using fun i : Fin k ↦ secEx (v i)
  rw [show v = fun i ↦ V i x from funext fun i ↦ (hVx i).symm]
  have hTcmd := (isSmoothTensorField0_def T).mp hT
  rw [CovariantDerivative.secondCovariantDerivative_apply (cov₀ g k)
      g.leviCivitaConnection hTcmd x hY u, evSub, evalCovTensor0_covTensor0_apply g
      ((isSmoothTensorField0_def _).mpr ((cov₀ g k).contMDiff_apply hY hTcmd)) hV x u]
  let W : Fin (k + 1) → (y : M) → TS y := Fin.snoc V Y
  have h2 := evalCovTensor0_covTensor0_apply g (hT.covDerivField g)
    (Fin.lastCases (by simpa [W] using hY) fun i ↦ by simpa [W] using hV i :
      ∀ j, CMDiff ∞ (T% (W j))) x u
  have hWsnoc (y) : (fun j ↦ W j y) = Fin.snoc (fun i ↦ V i y) (Y y) :=
    funext fun j ↦ Fin.lastCases (by simp [W]) (fun i ↦ by simp [W]) j
  let vx : Fin (k + 1) → TS x := Fin.snoc (α := fun _ ↦ TS x) (fun r ↦ V r x) (Y x)
  rw [hWsnoc x, show (fun y ↦ ev₀ (cdF g T y) (fun j ↦ W j y)) = fun y ↦
      ev₀ (cov₀ g k T y (Y y)) (fun i ↦ V i y) from funext fun y ↦ by
        rw [hWsnoc y, evCD, Fin.snoc_last, Fin.init_snoc], Fin.sum_univ_castSucc,
    show Fin.snoc (fun i ↦ V i x) (Y x) = vx from rfl] at h2
  have hterm (i : Fin k) : ev₀ (cdF g T x) (Function.update vx i.castSucc
      (g.leviCivitaConnection (W i.castSucc) x u)) = ev₀ (cov₀ g k T x (Y x))
      (Function.update (fun r ↦ V r x) i (g.leviCivitaConnection (V i) x u)) := by
    have hWi : W i.castSucc = V i := by dsimp only [W]; simp
    rw [evCD, show Function.update vx i.castSucc (g.leviCivitaConnection (W i.castSucc) x u)
        (Fin.last k) = Y x from by simp [vx, Function.update_of_ne (Fin.castSucc_ne_last i).symm],
      show Fin.init (Function.update vx i.castSucc (g.leviCivitaConnection (W i.castSucc) x u)) =
        Function.update (fun r ↦ V r x) i (g.leviCivitaConnection (V i) x u) from by
        ext r; by_cases hr : r = i <;> simp [vx, Fin.init, hWi, hr]]
  have hlast : ev₀ (cdF g T x) (Function.update vx (Fin.last k)
      (g.leviCivitaConnection (W (Fin.last k)) x u)) =
      ev₀ (cov₀ g k T x (g.leviCivitaConnection Y x u)) (fun r ↦ V r x) := by
    rw [evCD, show W (Fin.last k) = Y from (by dsimp only [W]; simp), Function.update_self,
      show Fin.init (Function.update vx (Fin.last k) (g.leviCivitaConnection Y x u)) =
        fun r ↦ V r x from by ext r; simp [vx, Fin.init]]
  change _ = ev₀ (cov₀ g (k + 1) (cdF g T) x u) vx
  rw [Finset.sum_congr rfl fun i _ ↦ hterm i, hlast] at h2; linarith

/-- Ricci commutation identity `(R(u, w) · T)(v) = (∇_u (∇T))(v, w) - (∇_w (∇T))(v, u)`
for any smooth `(0, k)`-tensor field `T`. -/
theorem tensor04Act_riemannField_eq_secondCovariantDerivative_sub
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) {k : ℕ}
    {T : TensorField0 I M k} (hT : IsSmoothTensorField0 T)
    (x : M) (v : Fin k → TangentSpace I x) (u w : TangentSpace I x) :
    evalCovTensor0 (tensor04Act g (riemannField g) T x) (Fin.snoc (Fin.snoc v u) w) =
      evalCovTensor0 (covTensor0 g (k + 1) (covDerivField g T) x u) (Fin.snoc v w) -
        evalCovTensor0 (covTensor0 g (k + 1) (covDerivField g T) x w) (Fin.snoc v u) := by
  have hev := congrArg (fun S ↦ ev₀ S v)
    (CovariantDerivative.secondCovariantDerivative_sub_swap_of_isTorsionFree (cov₀ g k)
      g.leviCivitaConnection ((CovariantDerivative.isTorsionFree_iff_torsion_eq_zero
      g.leviCivitaConnection).2 g.isLeviCivitaConnection_leviCivitaConnection.torsion)
      ((isSmoothTensorField0_def T).mp hT) x u w)
  rw [evSub, evalCovTensor0_secondCovariantDerivative g hT x u w v,
    evalCovTensor0_secondCovariantDerivative g hT x w u v,
    CovariantDerivative.curvatureTensor_congr (cov₀ g k) (fun _ _ _ ↦ by rw [covTensor0_def]) x,
    evalCovTensor0_curvatureTensor_apply] at hev
  rw [hev, evalCovTensor0_tensor04Act]; congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hcast (j : Fin k) : (Fin.snoc (Fin.snoc v u) w : Fin (k + 2) → TS x)
      (Fin.castAdd 2 j) = v j := (Fin.snoc_castSucc ..).trans (Fin.snoc_castSucc ..)
  simp_rw [hcast]
  rw [show (Fin.snoc (Fin.snoc v u) w : Fin (k + 2) → TS x) (Fin.natAdd k (0 : Fin 2)) = u from
      (Fin.snoc_castSucc (α := fun _ ↦ TS x) w (Fin.snoc v u) (Fin.last k)).trans
        (Fin.snoc_last _ _),
    show (Fin.snoc (Fin.snoc v u) w : Fin (k + 2) → TS x) (Fin.natAdd k (1 : Fin 2)) = w from
      Fin.snoc_last _ _, tensor04Endo_riemannField]

private theorem covTensor0_oneFormTensorProd (g : Met) (η : SmF1) {k : ℕ} {A : TF0 k}
    (hA : SmT A) (x : M) (u : TS x) (z : Fin (k + 1) → TS x) :
    ev₀ (cov₀ g (k + 1) (TP η A) x u) z =
      ev₀ (cov₀ g 1 (oneFormToTensor0 η) x u) ![z (Fin.last k)] * ev₀ (A x) (Fin.init z) +
        η.1 x ![z (Fin.last k)] * ev₀ (cov₀ g k A x u) (Fin.init z) := by
  choose V hV hVx using fun j : Fin (k + 1) ↦ secEx (z j)
  rw [show z = fun j ↦ V j x from funext fun j ↦ (hVx j).symm,
    evalCovTensor0_covTensor0_apply g (hA.oneFormTensorProd η) hV x u]
  let Vn := V (Fin.last k); let f1 : M → ℝ := fun y ↦ ev₀ (oneFormToTensor0 η y) ![Vn y]
  let f2 : M → ℝ := fun y ↦ ev₀ (A y) (fun i : Fin k ↦ V i.castSucc y)
  have hf1 : CMD f1 := (show (fun y ↦ ev₀ (oneFormToTensor0 η y) (fun i : Fin 1 ↦ ![Vn] i y)) =
    f1 from funext fun y ↦ by simp only [f1]; congr 1; ext i; fin_cases i; rfl) ▸
      (isSmoothTensorField0_iff_eval (oneFormToTensor0 η)).mp
        (isSmoothTensorField0_oneFormToTensor0 η) ![Vn] fun i ↦ by fin_cases i; exact hV _
  have hf2 : CMD f2 :=
    (isSmoothTensorField0_iff_eval A).mp hA (fun i ↦ V i.castSucc) fun i ↦ hV i.castSucc
  have hfun : (fun y ↦ ev₀ (TP η A y) (fun j ↦ V j y)) = f1 * f2 := funext fun y ↦ by
    rw [Pi.mul_apply, evTP]; simp only [f1, f2, evalCovTensor0_oneFormToTensor0, vec1_0]; rfl
  rw [hfun, mvfderiv_mul ((hf1 x).mdifferentiableAt (by simp))
    ((hf2 x).mdifferentiableAt (by simp)), _root_.add_apply, _root_.smul_apply, _root_.smul_apply,
    smul_eq_mul, smul_eq_mul]
  have h1cov := evalCovTensor0_covTensor0_apply g (isSmoothTensorField0_oneFormToTensor0 η)
    (V := ![Vn]) (fun i ↦ by fin_cases i; exact hV (Fin.last k)) x u
  simp only [show ∀ y, (fun i : Fin 1 ↦ ![Vn] i y) = ![Vn y] from fun y ↦ by
      ext i; fin_cases i; rfl, Fin.sum_univ_one, evalCovTensor0_oneFormToTensor0, vec1_0,
    Function.update_self] at h1cov
  have h2cov := evalCovTensor0_covTensor0_apply g hA (V := fun i : Fin k ↦ V i.castSucc)
    (fun i ↦ hV i.castSucc) x u
  have ht1 (i : Fin k) : ev₀ (TP η A x) (Function.update (fun r ↦ V r x) i.castSucc
      (g.leviCivitaConnection (V i.castSucc) x u)) = η.1 x ![Vn x] * ev₀ (A x)
      (Function.update (fun r : Fin k ↦ V r.castSucc x) i
        (g.leviCivitaConnection (V i.castSucc) x u)) := by
    rw [evTP, Function.update_of_ne (Fin.castSucc_ne_last i).symm]
    congr 2; ext r; by_cases hr : r = i <;> simp [Fin.init, hr]
  have ht2 : ev₀ (TP η A x) (Function.update (fun r ↦ V r x) (Fin.last k)
      (g.leviCivitaConnection Vn x u)) =
      η.1 x ![g.leviCivitaConnection Vn x u] * ev₀ (A x) (fun r : Fin k ↦ V r.castSucc x) := by
    rw [evTP, Function.update_self]; congr 2; ext r; simp [Fin.init]
  rw [Fin.sum_univ_castSucc, Finset.sum_congr rfl fun i _ ↦ ht1 i, ← Finset.mul_sum, ht2,
    show Fin.init (fun j ↦ V j x) = fun i : Fin k ↦ V i.castSucc x from by ext i; rfl,
    h1cov, h2cov]
  simp only [f1, f2, evalCovTensor0_oneFormToTensor0, vec1_0]; ring
private theorem covTensor0_oneFormTensorProd_comm (g : Met) (η : SmF1) {k : ℕ} {A : TF0 k}
    (hA : SmT A) (x : M) (v : Fin k → TS x) (X Y : TS x) :
    ev₀ (cov₀ g (k + 1) (TP η A) x X) (Fin.snoc v Y) -
      ev₀ (cov₀ g (k + 1) (TP η A) x Y) (Fin.snoc v X) =
      (mextDerivₗ I 1 η).1 x ![X, Y] * ev₀ (A x) v + η.1 x ![Y] * ev₀ (cov₀ g k A x X) v -
        η.1 x ![X] * ev₀ (cov₀ g k A x Y) v := by
  rw [covTensor0_oneFormTensorProd g η hA x X (Fin.snoc v Y),
    covTensor0_oneFormTensorProd g η hA x Y (Fin.snoc v X),
    mextDeriv_oneForm_eq_covTensor0 g η x X Y]; simp only [Fin.snoc_last, Fin.init_snoc]; ring
theorem eval_covRicci_of_isSGK (g : Met) {π₁ Φ₁ Ψ₁ Θ₁ : SmF1}
    (h : IsSGKWith g π₁ Φ₁ Ψ₁ Θ₁) (x : M) (X : TS x) (u : Fin 2 → TS x) :
    ev₀ (cov₀ g 2 (RicF g) x X) u = (-2 * Φ₁.1 x ![X]) * ev₀ (RSqF g x) u +
      (π₁.1 x ![X] + 2 * sCurv g x * Φ₁.1 x ![X] + ((Module.finrank ℝ E : ℝ) - 2) *
        Ψ₁.1 x ![X]) * ev₀ (RicF g x) u + (sCurv g x * Ψ₁.1 x ![X] + 2 *
        ((Module.finrank ℝ E : ℝ) - 1) * Θ₁.1 x ![X]) * ev₀ (MetF g x) u := by
  simpa only [evCD, Fin.snoc_last, Fin.init_snoc, Pi.add_apply, evAdd, evTP, sf_add, sf_smul,
    smulOneForm_apply] using congrArg (fun T ↦ ev₀ (T x) (Fin.snoc u X))
      (covDerivField_ricciField_of_isSGKWith g h)
theorem eval_covRicci_of_rec (g : Met) {piBar phiBar : SmF1}
    (h : IsRicciGeneralizedRecurrentWith g piBar phiBar) (x : M) (X : TS x) (u : Fin 2 → TS x) :
    ev₀ (cov₀ g 2 (RicF g) x X) u =
      piBar.1 x ![X] * ev₀ (RicF g x) u + phiBar.1 x ![X] * ev₀ (MetF g x) u := by
  rw [isRicciGeneralizedRecurrentWith_def, isTensorGeneralizedRecurrentWith_def] at h
  simpa only [evCD, Fin.snoc_last, Fin.init_snoc, Pi.add_apply, evAdd, evTP] using
    congrArg (fun T ↦ ev₀ (T x) (Fin.snoc u X)) h
theorem eval_covRiem_of_isSGK (g : Met) {π₁ Φ₁ Ψ₁ Θ₁ : SmF1} (h : IsSGKWith g π₁ Φ₁ Ψ₁ Θ₁)
    (x : M) (Z : TS x) (v : Fin 4 → TS x) :
    ev₀ (cov₀ g 4 (RiemF g) x Z) v = π₁.1 x ![Z] * ev₀ (RiemF g x) v +
      Φ₁.1 x ![Z] * ev₀ (KN (RicF g) (RicF g) x) v +
      Ψ₁.1 x ![Z] * ev₀ (KN (MetF g) (RicF g) x) v +
      Θ₁.1 x ![Z] * ev₀ (KN (MetF g) (MetF g) x) v := by
  rw [isSGKWith_def, isTensorSGKWith_def] at h
  simpa only [evCD, Fin.snoc_last, Fin.init_snoc, Pi.add_apply, evAdd, evTP] using
    congrArg (fun T ↦ ev₀ (T x) (Fin.snoc v Z)) h
private theorem covTensor0_kulkarniNomizu_ricciSq_self (g : Met) {π₁ Φ₁ Ψ₁ Θ₁ : SmF1}
    (h : IsSGKWith g π₁ Φ₁ Ψ₁ Θ₁) (x : M) (X : TS x) (v : Fin 4 → TS x) :
    let n : ℝ := Module.finrank ℝ E
    ev₀ (cov₀ g 4 (KN (RicF g) (RicF g)) x X) v =
      (-4 * Φ₁.1 x ![X]) * ev₀ (KN (RSqF g) (RicF g) x) v + (2 * (π₁.1 x ![X] +
        2 * sCurv g x * Φ₁.1 x ![X] + (n - 2) * Ψ₁.1 x ![X])) * ev₀ (KN (RicF g) (RicF g) x) v +
        (2 * (sCurv g x * Ψ₁.1 x ![X] + 2 * (n - 1) * Θ₁.1 x ![X])) *
          ev₀ (KN (MetF g) (RicF g) x) v := by
  rw [covTensor0_kulkarniNomizuTensor0 g (smRic g) (smRic g) x X v]
  simp only [kulkarniNomizu_apply, bilinFormOfTensor02_apply,
    evalCovTensor0_kulkarniNomizuTensor0, eval_covRicci_of_isSGK g h x X]; ring
private theorem covTensor0_kulkarniNomizu_metric_ricci (g : Met) {π₁ Φ₁ Ψ₁ Θ₁ : SmF1}
    (h : IsSGKWith g π₁ Φ₁ Ψ₁ Θ₁) (x : M) (X : TS x) (v : Fin 4 → TS x) :
    let n : ℝ := Module.finrank ℝ E
    ev₀ (cov₀ g 4 (KN (MetF g) (RicF g)) x X) v =
      (-2 * Φ₁.1 x ![X]) * ev₀ (KN (MetF g) (RSqF g) x) v + (π₁.1 x ![X] +
        2 * sCurv g x * Φ₁.1 x ![X] + (n - 2) * Ψ₁.1 x ![X]) * ev₀ (KN (MetF g) (RicF g) x) v +
        (sCurv g x * Ψ₁.1 x ![X] + 2 * (n - 1) * Θ₁.1 x ![X]) *
          ev₀ (KN (MetF g) (MetF g) x) v := by
  rw [covTensor0_kulkarniNomizuTensor0 g (smMet g) (smRic g) x X v, covTensor0_metricField]
  simp only [kulkarniNomizu_apply, bilinFormOfTensor02_apply, evZero,
    evalCovTensor0_kulkarniNomizuTensor0, eval_covRicci_of_isSGK g h x X]; ring
theorem covTensor0_kulkarniNomizu_metric_metric (g : Met) (x : M) (X : TS x)
    (v : Fin 4 → TS x) : ev₀ (cov₀ g 4 (KN (MetF g) (MetF g)) x X) v = 0 := by
  have hk := congrArg (fun T ↦ ev₀ (T x) (Fin.snoc v X))
    (covDerivField_kulkarniNomizuTensor0_metricField g (smMet g))
  rwa [evCD, Fin.snoc_last, Fin.init_snoc, covDerivField_metricField,
    kulkarniNomizuHigher_zero_right, Pi.zero_apply, evZero] at hk

/-- Vector-component expansion of `R · R` on an `SGK_n` manifold (`main.tex:302–306`). -/
theorem riemann_tensor04Act_riemannField_of_isSGKWith
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {π₁ Φ₁ Ψ₁ Θ₁ : SmoothForm I M ℝ 1} (h : IsSGKWith g π₁ Φ₁ Ψ₁ Θ₁)
    (x : M) (v : Fin 4 → TangentSpace I x) (X Y : TangentSpace I x) :
    let n : ℝ := Module.finrank ℝ E
    evalCovTensor0 (tensor04Act g (riemannField g) (riemannField g) x)
        (Fin.snoc (Fin.snoc v X) Y) =
      (mextDerivₗ I 1 π₁).1 x ![X, Y] * evalCovTensor0 (riemannField g x) v +
        2 * (Φ₁.1 x ![Y] * Ψ₁.1 x ![X] - Φ₁.1 x ![X] * Ψ₁.1 x ![Y]) *
          evalCovTensor0 (kulkarniNomizuTensor0 (metricField g) (ricciSqField g) x) v +
        ((mextDerivₗ I 1 Φ₁).1 x ![X, Y] +
          Φ₁.1 x ![Y] * (π₁.1 x ![X] + 2 * (n - 2) * Ψ₁.1 x ![X]) -
          Φ₁.1 x ![X] * (π₁.1 x ![Y] + 2 * (n - 2) * Ψ₁.1 x ![Y])) *
          evalCovTensor0 (kulkarniNomizuTensor0 (ricciField g) (ricciField g) x) v +
        ((mextDerivₗ I 1 Ψ₁).1 x ![X, Y] -
          4 * (n - 1) * (Θ₁.1 x ![Y] * Φ₁.1 x ![X] - Θ₁.1 x ![X] * Φ₁.1 x ![Y])) *
          evalCovTensor0 (kulkarniNomizuTensor0 (metricField g) (ricciField g) x) v +
        ((mextDerivₗ I 1 Θ₁).1 x ![X, Y] -
          Θ₁.1 x ![Y] * (π₁.1 x ![X] + 2 * (n - 1) * Ψ₁.1 x ![X]) +
          Θ₁.1 x ![X] * (π₁.1 x ![Y] + 2 * (n - 1) * Ψ₁.1 x ![Y])) *
          evalCovTensor0 (kulkarniNomizuTensor0 (metricField g) (metricField g) x) v := by
  have hSS := (smRic g).kulkarniNomizuTensor0 (smRic g)
  have hMS := (smMet g).kulkarniNomizuTensor0 (smRic g)
  have hMM := (smMet g).kulkarniNomizuTensor0 (smMet g)
  have hsgk_eq : cdF g (RiemF g) = TP π₁ (RiemF g) + TP Φ₁ (KN (RicF g) (RicF g)) +
      TP Ψ₁ (KN (MetF g) (RicF g)) + TP Θ₁ (KN (MetF g) (MetF g)) :=
    (isTensorSGKWith_def g _ _ _ _ _).mp ((isSGKWith_def g π₁ Φ₁ Ψ₁ Θ₁).mp h)
  rw [tensor04Act_riemannField_eq_secondCovariantDerivative_sub g (smRiem g) x v X Y, hsgk_eq]
  simp_rw [evCovAdd g (((smRiem g).oneFormTensorProd π₁ |>.add
      (hSS.oneFormTensorProd Φ₁)).add (hMS.oneFormTensorProd Ψ₁)) (hMM.oneFormTensorProd Θ₁),
    evCovAdd g ((smRiem g).oneFormTensorProd π₁ |>.add (hSS.oneFormTensorProd Φ₁))
      (hMS.oneFormTensorProd Ψ₁),
    evCovAdd g ((smRiem g).oneFormTensorProd π₁) (hSS.oneFormTensorProd Φ₁)]
  have c1 := covTensor0_oneFormTensorProd_comm g π₁ (smRiem g) x v X Y
  have c2 := covTensor0_oneFormTensorProd_comm g Φ₁ hSS x v X Y
  have c3 := covTensor0_oneFormTensorProd_comm g Ψ₁ hMS x v X Y
  have c4 := covTensor0_oneFormTensorProd_comm g Θ₁ hMM x v X Y
  rw [eval_covRiem_of_isSGK g h x X v, eval_covRiem_of_isSGK g h x Y v] at c1
  rw [covTensor0_kulkarniNomizu_ricciSq_self g h x X v,
    covTensor0_kulkarniNomizu_ricciSq_self g h x Y v] at c2
  rw [covTensor0_kulkarniNomizu_metric_ricci g h x X v,
    covTensor0_kulkarniNomizu_metric_ricci g h x Y v] at c3
  rw [covTensor0_kulkarniNomizu_metric_metric g x X v,
    covTensor0_kulkarniNomizu_metric_metric g x Y v] at c4
  linear_combination c1 + c2 + c3 + c4

/-- Repaired Eq. `(3.5)` (`main.tex:310–311`): exterior-product form of `R · R`
on an `SGK_n` manifold, with `+ 2(n - 2) Ψ` in the `S ∧ S` coefficient and
`+ 2 Θ ∧ (Π + 2(n - 1) Ψ)` in the `g ∧ g` coefficient. -/
theorem eq35_repaired (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {π₁ Φ₁ Ψ₁ Θ₁ : SmoothForm I M ℝ 1} (h : IsSGKWith g π₁ Φ₁ Ψ₁ Θ₁)
    (x : M) (v : Fin 4 → TangentSpace I x) (X Y : TangentSpace I x) :
    let n : ℝ := Module.finrank ℝ E
    let π_s := π₁ + (2 * (n - 2)) • Ψ₁
    let π_g := π₁ + (2 * (n - 1)) • Ψ₁
    evalCovTensor0 (tensor04Act g (riemannField g) (riemannField g) x)
        (Fin.snoc (Fin.snoc v X) Y) =
      (mextDerivₗ I 1 π₁).1 x ![X, Y] * evalCovTensor0 (riemannField g x) v -
        4 * (oneFormWedge Φ₁ Ψ₁).1 x ![X, Y] *
          evalCovTensor0 (kulkarniNomizuTensor0 (metricField g) (ricciSqField g) x) v +
        ((mextDerivₗ I 1 Φ₁).1 x ![X, Y] - 2 * (oneFormWedge Φ₁ π_s).1 x ![X, Y]) *
          evalCovTensor0 (kulkarniNomizuTensor0 (ricciField g) (ricciField g) x) v +
        ((mextDerivₗ I 1 Ψ₁).1 x ![X, Y] - 8 * (n - 1) * (oneFormWedge Φ₁ Θ₁).1 x ![X, Y]) *
          evalCovTensor0 (kulkarniNomizuTensor0 (metricField g) (ricciField g) x) v +
        ((mextDerivₗ I 1 Θ₁).1 x ![X, Y] + 2 * (oneFormWedge Θ₁ π_g).1 x ![X, Y]) *
          evalCovTensor0 (kulkarniNomizuTensor0 (metricField g) (metricField g) x) v := by
  rw [riemann_tensor04Act_riemannField_of_isSGKWith g h x v X Y]
  simp only [oneFormWedge_apply, sf_add, sf_smul]; ring

/-- Theorem 3.5 (`main.tex:287–289`): an `SGK_n` manifold whose associated `1`-forms `Π, Φ, Ψ, Θ`
are all closed and pairwise codirectional is semisymmetric (`R · R = 0`). -/
theorem isSemisymmetric_of_isSGKWith_of_isClosed_of_isCodirectional
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {π₁ Φ₁ Ψ₁ Θ₁ : SmoothForm I M ℝ 1} (h : IsSGKWith g π₁ Φ₁ Ψ₁ Θ₁)
    (hcπ : SmoothForm.IsClosed π₁) (hcΦ : SmoothForm.IsClosed Φ₁)
    (hcΨ : SmoothForm.IsClosed Ψ₁) (hcΘ : SmoothForm.IsClosed Θ₁)
    (hπΦ : IsCodirectional π₁ Φ₁) (_hπΨ : IsCodirectional π₁ Ψ₁)
    (hπΘ : IsCodirectional π₁ Θ₁) (hΦΨ : IsCodirectional Φ₁ Ψ₁)
    (hΦΘ : IsCodirectional Φ₁ Θ₁) (hΨΘ : IsCodirectional Ψ₁ Θ₁) :
    IsSemisymmetric g := by
  rw [isSemisymmetric_def, isTensorSemisymmetric_def]; refine tensorField0_ext fun x w ↦ ?_
  have hw : w = Fin.snoc (Fin.snoc (fun i : Fin 4 ↦ w i.castSucc.castSucc) (w 4)) (w 5) :=
    funext fun i ↦ by fin_cases i <;> rfl
  rw [hw, eq35_repaired g h x _ (w 4) (w 5),
    (SmoothForm.isClosed_iff_mextDerivₗ_eq_zero π₁).mp hcπ,
    (SmoothForm.isClosed_iff_mextDerivₗ_eq_zero Φ₁).mp hcΦ,
    (SmoothForm.isClosed_iff_mextDerivₗ_eq_zero Ψ₁).mp hcΨ,
    (SmoothForm.isClosed_iff_mextDerivₗ_eq_zero Θ₁).mp hcΘ, (isCodirectional_def Φ₁ Ψ₁).mp hΦΨ,
    (isCodirectional_def Φ₁ Θ₁).mp hΦΘ, oneFormWedge_add_right, oneFormWedge_const_smul_right,
    (isCodirectional_def _ _).mp (isCodirectional_symm hπΦ), (isCodirectional_def Φ₁ Ψ₁).mp hΦΨ,
    oneFormWedge_add_right, oneFormWedge_const_smul_right,
    (isCodirectional_def _ _).mp (isCodirectional_symm hπΘ),
    (isCodirectional_def _ _).mp (isCodirectional_symm hΨΘ)]
  simp only [Pi.zero_apply, evZero, sf_add, sf_smul, sf_zero]; ring

end SecondDeriv

end Semisymmetry

end

end Papers.arxiv_1504_02535
