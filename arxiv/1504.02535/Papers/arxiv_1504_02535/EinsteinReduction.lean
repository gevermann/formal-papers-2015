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


public import Papers.arxiv_1504_02535.BianchiIdentities
public import TauCeti.Geometry.Manifold.Riemannian.Prod.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Curvature

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Derivative.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.LocallySymmetric
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Prod
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Ricci
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.SecondCovariantDerivative
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Sphere.Connected

/-!
# Einstein `SGK_n` Reduction (Theorem 3.3), Counterexample Witnesses, and Theorem 3.4

Formalization of Theorems 3.3 and 3.4 (`main.tex:268–284`) of `arXiv:1504.02535v1` under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), together with the `(S² × S³) × ℝ` and
`S³` counterexample witnesses for Theorem 3.1 and Theorem 3.3.
-/

public section

namespace Papers.arxiv_1504_02535

open Bundle CovariantDerivative FiberBundle LinearMap.BilinForm Manifold TauCeti
  TauCeti.Manifold
open scoped BigOperators ContDiff Manifold Topology

noncomputable section

universe uE uH uM

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type uM} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private lemma vec2_0 {α} (a b : α) : ![a, b] 0 = a := rfl
private lemma vec2_1 {α} (a b : α) : ![a, b] 1 = b := rfl
private lemma vec4_0 {α} (a b c d : α) : ![a, b, c, d] 0 = a := rfl
private lemma vec4_1 {α} (a b c d : α) : ![a, b, c, d] 1 = b := rfl
private lemma vec4_2 {α} (a b c d : α) : ![a, b, c, d] 2 = c := rfl
private lemma vec4_3 {α} (a b c d : α) : ![a, b, c, d] 3 = d := rfl
private lemma upd4_0 {α} (a b c d z : α) : Function.update ![a, b, c, d] 0 z = ![z, b, c, d] :=
  by ext i; fin_cases i <;> rfl
private lemma upd4_1 {α} (a b c d z : α) : Function.update ![a, b, c, d] 1 z = ![a, z, c, d] :=
  by ext i; fin_cases i <;> rfl
private lemma upd4_2 {α} (a b c d z : α) : Function.update ![a, b, c, d] 2 z = ![a, b, z, d] :=
  by ext i; fin_cases i <;> rfl
private lemma upd4_3 {α} (a b c d z : α) : Function.update ![a, b, c, d] 3 z = ![a, b, c, z] :=
  by ext i; fin_cases i <;> rfl
private lemma smoothForm_one_ext {α β : SmoothForm I M ℝ 1}
    (h : ∀ (x : M) (X : TangentSpace I x), α.1 x ![X] = β.1 x ![X]) : α = β := by
  ext x v; rw [show v = ![v 0] from by ext i; fin_cases i; rfl, h x (v 0)]
private lemma evalCovTensor0_metricField_pair [FiniteDimensional ℝ E]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M) (u v : TangentSpace I x) :
    evalCovTensor0 (metricField g x) ![u, v] = g x u v := by
  simp [evalCovTensor0_metricField]

/-! ### 3. Theorem 3.3: Einstein `SGK_n` Reduction via Olszak–Olszak -/

section Theorem33

variable [FiniteDimensional ℝ E] [T2Space M]

omit [FiniteDimensional ℝ E] [T2Space M] in
private lemma oneForm_smul_vec (φ : SmoothForm I M ℝ 1) (x : M) (r : ℝ)
    (u : TangentSpace I x) : φ.1 x ![r • u] = r * φ.1 x ![u] := by
  rw [← SmoothForm.degreeOneEquiv_apply_apply_vec, map_smul, smul_eq_mul,
    SmoothForm.degreeOneEquiv_apply_apply_vec]

private lemma evalCovTensor0_concircularCurvature_swap01
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M)
    (u₁ u₂ u₃ u₄ : TangentSpace I x) :
    evalCovTensor0 (concircularCurvature g x) ![u₁, u₂, u₃, u₄] =
      -evalCovTensor0 (concircularCurvature g x) ![u₂, u₁, u₃, u₄] := by
  rw [concircularCurvature_def]; simp only [Pi.sub_apply, Pi.smul_apply', evalCovTensor0_sub,
    evalCovTensor0_smul, evalCovTensor0_kulkarniNomizuTensor0, evalCovTensor0_metricField_pair,
    vec4_0, vec4_1, vec4_2, vec4_3, evalCovTensor0_riemannField_swap01 g x u₁ u₂ u₃ u₄]; ring

private lemma concircularCurvature_eq_riemannField_of_zero
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (hκ : ∀ y : M, scalarCurv g y = 0) :
    concircularCurvature g = riemannField g := tensorField0_ext fun y v ↦ by
  rw [concircularCurvature_def]; simp only [Pi.sub_apply, Pi.smul_apply', evalCovTensor0_sub,
    evalCovTensor0_smul, hκ y, zero_div, zero_mul, sub_zero]

private lemma einstein_lambda_alg {n kap pi phi psi th : ℝ} (hn0 : n ≠ 0) (hn1 : n - 1 ≠ 0)
    (h : 0 = kap * pi + 2 * (kap ^ 2 - kap ^ 2 / n) * phi +
      2 * (n - 1) * (kap * psi + n * th)) :
    (kap / n) ^ 2 * phi + (kap / n) * psi + th = -(kap / (2 * n * (n - 1))) * pi := by
  rw [← sub_eq_zero]; apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero two_ne_zero hn0) hn1)
  rw [mul_zero]; calc
    (2 * n * (n - 1)) * ((kap / n) ^ 2 * phi + (kap / n) * psi + th -
        -(kap / (2 * n * (n - 1))) * pi)
      = kap * pi + 2 * (kap ^ 2 - kap ^ 2 / n) * phi + 2 * (n - 1) * (kap * psi + n * th) := by
        field_simp [hn0, hn1]; ring
    _ = 0 := h.symm

private lemma evalCovTensor0_covTensor0_curvatureTensor_apply
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) {k : ℕ} (x : M)
    (X Y : TangentSpace I x) (T : CovTensor0 I M k x) (v : Fin k → TangentSpace I x) :
    evalCovTensor0 ((covTensor0 g k).curvatureTensor x X Y T) v = -∑ i : Fin k, evalCovTensor0 T
      (Function.update v i (g.leviCivitaConnection.curvatureTensor x X Y (v i))) := by
  rw [CovariantDerivative.curvatureTensor_congr (covTensor0 g k)
    (fun σ _ y ↦ by rw [covTensor0_def]) x]
  exact evalCovTensor0_curvatureTensor_apply g.leviCivitaConnection x X Y T v

private lemma sgk_einstein_master [PreconnectedSpace M]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (hdim : 3 ≤ Module.finrank ℝ E) (he : IsEinsteinManifold g)
    {π₁ Φ₁ Ψ₁ Θ₁ : SmoothForm I M ℝ 1} (hsgk : IsSGKWith g π₁ Φ₁ Ψ₁ Θ₁) (x₀ : M) :
    let n : ℝ := Module.finrank ℝ E
    let κ₀ := scalarCurv g x₀
    let Λ := smulOneForm (fun _ ↦ (κ₀ / n) ^ 2) contMDiff_const Φ₁ +
      smulOneForm (fun _ ↦ κ₀ / n) contMDiff_const Ψ₁ + Θ₁
    (∀ y : M, scalarCurv g y = κ₀) ∧ Λ = -(κ₀ / (2 * n * (n - 1))) • π₁ ∧
      covDerivField g (riemannField g) = oneFormTensorProd π₁ (concircularCurvature g) ∧
      ∀ x : M, κ₀ = 0 ∨ π₁.1 x = 0 ∨ concircularCurvature g x = 0 := by
  intro n κ₀ Λ
  have hn3 : (3 : ℝ) ≤ n := by dsimp only [n]; exact_mod_cast hdim
  have hn0 : n ≠ 0 := by linarith
  have hn1 : n - 1 ≠ 0 := by linarith
  have hκ : ∀ y : M, scalarCurv g y = κ₀ := fun y ↦ schur_lemma_einstein g hdim he y x₀
  have hS_const : ricciField g = (κ₀ / n) • metricField g := tensorField0_ext fun y v ↦ by
    simpa only [Pi.smul_apply', Pi.smul_apply, evalCovTensor0_smul, hκ y, n] using
      congrArg (fun T ↦ evalCovTensor0 (T y) v) ((isEinsteinManifold_def g).mp he)
  have hS_ev (y : M) (u w) : evalCovTensor0 (ricciField g y) ![u, w] = (κ₀ / n) * g y u w := by
    rw [hS_const]; simp only [Pi.smul_apply, evalCovTensor0_smul, evalCovTensor0_metricField_pair]
  have hSop (y : M) (u : TangentSpace I y) :
      g.ricciOp g.leviCivitaConnection y u = (κ₀ / n) • u := metric_ext_left g fun w ↦ by
    have he : g.leviCivitaConnection.ricciTensor y u w = (κ₀ / n) * g y u w := by
      simpa only [vec2_0, vec2_1] using (evalCovTensor0_ricciField g y ![u, w]).symm.trans
        (hS_ev y u w)
    rw [g.apply_ricciOp_apply, he, map_smul, smul_apply, smul_eq_mul]
  have hS2_const : ricciSqField g = ((κ₀ / n) ^ 2) • metricField g := tensorField0_ext fun y v ↦ by
    have he := (evalCovTensor0_ricciField g y ![v 0, v 1]).symm.trans (hS_ev y (v 0) (v 1))
    simp only [vec2_0, vec2_1] at he
    rw [evalCovTensor0_ricciSqField, hSop y (v 0), map_smul, LinearMap.smul_apply, smul_eq_mul, he,
      Pi.smul_apply, evalCovTensor0_smul, evalCovTensor0_metricField]; ring
  have hκ2 (y : M) : ricciSqTrace g y = κ₀ ^ 2 / n := by
    have htr := congrFun (traceTensor02_ricciSqField g) y
    rw [hS2_const, traceTensor02_const_smul, traceTensor02_metricField] at htr
    simp only [Pi.smul_apply, smul_eq_mul, n] at htr ⊢; rw [← htr]; field_simp [hn0]
  have hc_def : concircularCurvature g = riemannField g -
      (κ₀ / (2 * n * (n - 1))) • kulkarniNomizuTensor0 (metricField g) (metricField g) :=
    tensorField0_ext fun y v ↦ by
      rw [concircularCurvature_def]; simp only [Pi.sub_apply, Pi.smul_apply', Pi.smul_apply,
        evalCovTensor0_sub, evalCovTensor0_smul, hκ y, n]
  have hnablaR_Λ : covDerivField g (riemannField g) = oneFormTensorProd π₁ (riemannField g) +
      oneFormTensorProd Λ (kulkarniNomizuTensor0 (metricField g) (metricField g)) :=
    tensorField0_ext fun y v ↦ by
      have hs := congrArg (fun T ↦ evalCovTensor0 (T y) v)
        ((isTensorSGKWith_def g _ _ _ _ _).mp ((isSGKWith_def g _ _ _ _).mp hsgk))
      rw [hs, hS_const]; simp only [Pi.add_apply, Pi.smul_apply, evalCovTensor0_add,
        evalCovTensor0_oneFormTensorProd, evalCovTensor0_kulkarniNomizuTensor0,
        evalCovTensor0_smul, SmoothForm.add_toRoughForm, ContinuousAlternatingMap.add_apply,
        smulOneForm_apply, Λ]; ring
  have hΛ : Λ = -(κ₀ / (2 * n * (n - 1))) • π₁ := smoothForm_one_ext fun y Z ↦ by
    have hsd := congrArg (fun (φ : SmoothForm I M ℝ 1) ↦ φ.1 y ![Z])
      (scalarDiffForm_scalarCurv_of_isSGKWith g hsgk)
    have hds : mvfderiv I (scalarCurv g) y Z = 0 := by
      rw [show scalarCurv g = fun _ ↦ κ₀ from funext hκ, mvfderiv_const]; rfl
    rw [scalarDiffForm_apply, hds] at hsd
    dsimp only [Λ]; simp only [SmoothForm.add_toRoughForm, SmoothForm.smul_toRoughForm,
      Pi.add_apply, Pi.smul_apply, ContinuousAlternatingMap.add_apply,
      ContinuousAlternatingMap.smul_apply, smulOneForm_apply, smul_eq_mul, hκ y, hκ2 y] at hsd ⊢
    exact einstein_lambda_alg hn0 hn1 hsd
  have hnablaR_W : covDerivField g (riemannField g) =
      oneFormTensorProd π₁ (concircularCurvature g) := tensorField0_ext fun y v ↦ by
    rw [hnablaR_Λ, hΛ, hc_def]; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
      evalCovTensor0_add, evalCovTensor0_sub, evalCovTensor0_oneFormTensorProd,
      evalCovTensor0_smul, SmoothForm.smul_toRoughForm, ContinuousAlternatingMap.smul_apply,
      smul_eq_mul]; ring
  refine ⟨hκ, hΛ, hnablaR_W, fun x ↦ ?_⟩
  by_cases hc0 : κ₀ = 0; · exact Or.inl hc0
  by_cases hpi : π₁.1 x = 0; · exact Or.inr (Or.inl hpi)
  right; right; let W := concircularCurvature g; let c := κ₀ / (2 * n * (n - 1))
  have hc_ne : c ≠ 0 := div_ne_zero hc0 (by positivity)
  have hW : IsSmoothTensorField0 W := isSmoothTensorField0_concircularCurvature g
  have hnablaW : covDerivField g W = oneFormTensorProd π₁ W := by
    have hm := isSmoothTensorField0_metricField g
    have hgg : covDerivField g (kulkarniNomizuTensor0 (metricField g) (metricField g)) = 0 := by
      rw [covDerivField_kulkarniNomizuTensor0_metricField g hm, covDerivField_metricField,
        kulkarniNomizuHigher_zero_right]
    dsimp only [W]; rw [← hnablaR_W, hc_def, covDerivField_sub g (isSmoothTensorField0_riemannField
      g) ((hm.kulkarniNomizuTensor0 hm).const_smul _), covDerivField_const_smul g _
      (hm.kulkarniNomizuTensor0 hm), hgg, smul_zero, sub_zero]
  have hcovW (y : M) (U : TangentSpace I y) : covTensor0 g 4 W y U = π₁.1 y ![U] • W y :=
    covTensor0_ext fun v ↦ by
      simpa only [evalCovTensor0_covDerivField, evalCovTensor0_oneFormTensorProd, Fin.snoc_last,
        Fin.init_snoc, evalCovTensor0_smul] using
        congrArg (fun T ↦ evalCovTensor0 (T y) (Fin.snoc v U)) hnablaW
  let V := g.sharp x (SmoothForm.degreeOneEquiv π₁ x)
  have hgp (u : TangentSpace I x) : g x V u = π₁.1 x ![u] := by
    rw [g.apply_sharp_apply]; exact SmoothForm.degreeOneEquiv_coe_apply π₁ x u
  have hWV (a b d : TangentSpace I x) : evalCovTensor0 (W x) ![V, a, b, d] = 0 := by
    have hfc := sgk_first_contraction g hsgk x b d a
    have hΘ (u : TangentSpace I x) : Θ₁.1 x ![u] =
        -c * π₁.1 x ![u] - (κ₀ / n) ^ 2 * Φ₁.1 x ![u] - (κ₀ / n) * Ψ₁.1 x ![u] := by
      have h1 := congrArg (fun (φ : SmoothForm I M ℝ 1) ↦ φ.1 x ![u]) hΛ
      simp only [Λ, SmoothForm.add_toRoughForm, SmoothForm.smul_toRoughForm, Pi.add_apply,
        Pi.smul_apply, ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
        smulOneForm_apply, smul_eq_mul] at h1; linarith
    have hA (u : TangentSpace I x) :
        (κ₀ * Ψ₁.1 x ![u] - (κ₀ / n) * Ψ₁.1 x ![u] + 2 * (n - 2) * Θ₁.1 x ![u]) +
          (π₁.1 x ![u] + 2 * κ₀ * Φ₁.1 x ![u] - 2 * (κ₀ / n) * Φ₁.1 x ![u] +
            (n - 3) * Ψ₁.1 x ![u]) * (κ₀ / n) - 2 * Φ₁.1 x ![u] * (κ₀ / n) ^ 2 =
          2 * c * π₁.1 x ![u] := by rw [hΘ u]; dsimp only [c]; field_simp [hn0, hn1]; ring
    dsimp only at hfc; rw [hκ x, hSop x d, hSop x b, hS2_const] at hfc
    simp only [hS_ev, Pi.smul_apply, evalCovTensor0_smul, evalCovTensor0_metricField_pair,
      oneForm_smul_vec] at hfc
    have hR_V : evalCovTensor0 (riemannField g x) ![V, a, b, d] =
        2 * c * (π₁.1 x ![d] * g x b a - π₁.1 x ![b] * g x d a) := by
      linear_combination -hfc + g x b a * hA d - g x d a * hA b
    dsimp only [W]; rw [hc_def]; simp only [Pi.sub_apply, Pi.smul_apply, evalCovTensor0_sub,
      evalCovTensor0_smul, evalCovTensor0_kulkarniNomizuTensor0, evalCovTensor0_metricField_pair,
      vec4_0, vec4_1, vec4_2, vec4_3, hR_V, hgp d, hgp b, g.apply_comm x a b, g.apply_comm x a d]
    dsimp only [c]; ring
  have hcurvV (X Y : TangentSpace I x) : g.leviCivitaConnection.curvatureTensor x X Y V =
      (2 * c * π₁.1 x ![Y]) • X + (-(2 * c * π₁.1 x ![X])) • Y := metric_ext_left g fun Z ↦ by
    have hev := hWV Z X Y; dsimp only [W] at hev; rw [hc_def] at hev
    simp only [Pi.sub_apply, Pi.smul_apply, evalCovTensor0_sub, evalCovTensor0_smul,
      evalCovTensor0_kulkarniNomizuTensor0, evalCovTensor0_metricField_pair, vec4_0, vec4_1,
      vec4_2, vec4_3, hgp X, hgp Y, g.apply_comm x Z X, g.apply_comm x Z Y] at hev
    rw [show g x (g.leviCivitaConnection.curvatureTensor x X Y V) Z =
        evalCovTensor0 (riemannField g x) ![V, Z, X, Y] from by
      rw [evalCovTensor0_riemannField_swap_pairs, evalCovTensor0_riemannField]; rfl,
      map_add, map_smul, map_smul, _root_.add_apply, smul_apply, smul_apply, smul_eq_mul,
      smul_eq_mul]; linarith
  have h2nd_smul (X Y : TangentSpace I x) : ∃ r : ℝ,
      (covTensor0 g 4).secondCovariantDerivative g.leviCivitaConnection W x X Y = r • W x := by
    obtain ⟨VY, hVY, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ Y
    let fY : M → ℝ := fun y ↦ π₁.1 y ![VY y]
    have hfY : ContMDiff I 𝓘(ℝ, ℝ) ∞ fY := ((isSmoothTensorField0_iff_eval
      (oneFormToTensor0 π₁)).mp (isSmoothTensorField0_oneFormToTensor0 π₁) ![VY]
      (fun i ↦ by fin_cases i; exact hVY)).congr fun y ↦ by
        rw [evalCovTensor0_oneFormToTensor0]; rfl
    have hW' := (isSmoothTensorField0_def W).mp hW
    refine ⟨fY x * π₁.1 x ![X] + mvfderiv I fY x X - π₁.1 x ![g.leviCivitaConnection VY x X], ?_⟩
    rw [CovariantDerivative.secondCovariantDerivative_apply (covTensor0 g 4)
        g.leviCivitaConnection hW' x hVY X,
      show (fun y ↦ covTensor0 g 4 W y (VY y)) = fY • W from funext fun y ↦ hcovW y (VY y),
      (covTensor0 g 4).covariantDerivative_smul_section_apply
        ((hfY x).mdifferentiableAt (by simp)) ((hW' x).mdifferentiableAt (by simp)) X, hcovW x X,
      hcovW x (g.leviCivitaConnection VY x X), smul_smul, ← add_smul, ← sub_smul]
  have hwalker (X Y v₂ v₃ v₄ : TangentSpace I x) :
      π₁.1 x ![Y] * evalCovTensor0 (W x) ![X, v₂, v₃, v₄] -
        π₁.1 x ![X] * evalCovTensor0 (W x) ![Y, v₂, v₃, v₄] = 0 := by
    have ht := (CovariantDerivative.isTorsionFree_iff_torsion_eq_zero _).mpr
      g.isLeviCivitaConnection_leviCivitaConnection.torsion
    have hr := CovariantDerivative.secondCovariantDerivative_sub_swap_of_isTorsionFree
      (covTensor0 g 4) g.leviCivitaConnection ht ((isSmoothTensorField0_def W).mp hW) x X Y
    obtain ⟨r₁, hr₁⟩ := h2nd_smul X Y; obtain ⟨r₂, hr₂⟩ := h2nd_smul Y X
    have hev := congrArg (fun T ↦ evalCovTensor0 T ![V, v₂, v₃, v₄]) hr; rw [hr₁, hr₂] at hev
    simp only [evalCovTensor0_sub, evalCovTensor0_smul, hWV, mul_zero, sub_self] at hev
    rw [evalCovTensor0_covTensor0_curvatureTensor_apply, Fin.sum_univ_four,
      upd4_0, upd4_1, upd4_2, upd4_3] at hev
    simp only [vec4_0, vec4_1, vec4_2, vec4_3, hWV, add_zero] at hev
    rw [hcurvV X Y, ← upd4_0 0 v₂ v₃ v₄ (_ • X + _ • Y), evalCovTensor0_update_add,
      evalCovTensor0_update_smul, evalCovTensor0_update_smul, upd4_0, upd4_0] at hev
    exact (mul_eq_zero.mp (by linarith :
      2 * c * (π₁.1 x ![Y] * evalCovTensor0 (W x) ![X, v₂, v₃, v₄] -
        π₁.1 x ![X] * evalCovTensor0 (W x) ![Y, v₂, v₃, v₄]) = 0)).resolve_left
      (mul_ne_zero (by norm_num) hc_ne)
  obtain ⟨Y₀, hY₀⟩ : ∃ Y₀ : TangentSpace I x, π₁.1 x ![Y₀] ≠ 0 := by
    by_contra hnone; push Not at hnone
    exact hpi (by ext v; rw [show v = ![v 0] from (by ext i; fin_cases i; rfl), hnone (v 0)]; rfl)
  let U : TangentSpace I x := (π₁.1 x ![Y₀])⁻¹ • Y₀
  have hU : π₁.1 x ![U] = 1 := by rw [oneForm_smul_vec, inv_mul_cancel₀ hY₀]
  have hker (X v₂ v₃ v₄) (hX : π₁.1 x ![X] = 0) : evalCovTensor0 (W x) ![X, v₂, v₃, v₄] = 0 := by
    have hw := hwalker X U v₂ v₃ v₄; rw [hU, hX] at hw; linarith
  refine covTensor0_ext fun v ↦ ?_; rw [evalCovTensor0_zero]
  let A := v 0 - π₁.1 x ![v 0] • U; let B := v 1 - π₁.1 x ![v 1] • U
  have hπK (w) : π₁.1 x ![w - π₁.1 x ![w] • U] = 0 := by
    rw [← SmoothForm.degreeOneEquiv_apply_apply_vec, map_sub, map_smul, smul_eq_mul,
      SmoothForm.degreeOneEquiv_apply_apply_vec, SmoothForm.degreeOneEquiv_apply_apply_vec, hU,
      mul_one, sub_self]
  have hUU : evalCovTensor0 (W x) ![U, U, v 2, v 3] = 0 := by
    have hs := evalCovTensor0_concircularCurvature_swap01 g x U U (v 2) (v 3); linarith
  have hUB : evalCovTensor0 (W x) ![U, B, v 2, v 3] = 0 := by
    rw [evalCovTensor0_concircularCurvature_swap01, hker B U (v 2) (v 3) (hπK (v 1)), neg_zero]
  have hv_eq : v = ![π₁.1 x ![v 0] • U + A, π₁.1 x ![v 1] • U + B, v 2, v 3] := by
    ext i; fin_cases i <;> simp [A, B]
  have hlin0 (p q r s a) : evalCovTensor0 (W x) ![a • p + q, r, s, v 3] =
      a * evalCovTensor0 (W x) ![p, r, s, v 3] + evalCovTensor0 (W x) ![q, r, s, v 3] := by
    rw [← upd4_0 0 r s (v 3) (a • p + q), evalCovTensor0_update_add, evalCovTensor0_update_smul,
      upd4_0, upd4_0]
  have hlin1 (p q r b) : evalCovTensor0 (W x) ![p, b • q + r, v 2, v 3] =
      b * evalCovTensor0 (W x) ![p, q, v 2, v 3] + evalCovTensor0 (W x) ![p, r, v 2, v 3] := by
    rw [← upd4_1 p 0 (v 2) (v 3) (b • q + r), evalCovTensor0_update_add,
      evalCovTensor0_update_smul, upd4_1, upd4_1]
  rw [hv_eq, hlin0, hlin1, hUU, hUB, hker A _ (v 2) (v 3) (hπK (v 0))]; ring

/-- Unconditional reduction of Einstein `SGK_n` manifolds (`n ≥ 3`) to recurrent manifolds
`K_n` (Theorem 3.3, `main.tex:268–275`). -/
theorem isRecurrentWith_of_isSGKWith_of_isEinsteinManifold [PreconnectedSpace M]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (hdim : 3 ≤ Module.finrank ℝ E) (he : IsEinsteinManifold g)
    {π₁ Φ₁ Ψ₁ Θ₁ : SmoothForm I M ℝ 1} (hsgk : IsSGKWith g π₁ Φ₁ Ψ₁ Θ₁) :
    ∃ π₁' : SmoothForm I M ℝ 1, IsRecurrentWith g π₁' := by
  by_cases hM : Nonempty M
  · obtain ⟨hκ, _, hnablaR, hdich⟩ := sgk_einstein_master g hdim he hsgk (Classical.arbitrary M)
    by_cases hκ0 : scalarCurv g (Classical.arbitrary M) = 0
    · refine ⟨π₁, (isRecurrentWith_def g π₁).mpr ((isTensorRecurrentWith_def g _ _).mpr ?_)⟩
      rw [hnablaR, concircularCurvature_eq_riemannField_of_zero g fun y ↦ by rw [hκ y, hκ0]]
    · refine ⟨0, (isRecurrentWith_def g 0).mpr ((isTensorRecurrentWith_def g _ _).mpr ?_)⟩
      rw [hnablaR, oneFormTensorProd_zero_left]; refine tensorField0_ext fun x v ↦ ?_
      rw [Pi.zero_apply, evalCovTensor0_zero, evalCovTensor0_oneFormTensorProd]
      rcases hdich x with h0 | hpi | hW
      · exact False.elim (hκ0 h0)
      · rw [hpi]; change (0 : ℝ) * _ = 0; ring
      · rw [hW, evalCovTensor0_zero, mul_zero]
  · exact ⟨0, (isRecurrentWith_def g 0).mpr ((isTensorRecurrentWith_def g _ _).mpr
      (tensorField0_ext fun x _ ↦ False.elim (hM ⟨x⟩)))⟩

/-- Sharp Einstein `SGK_n` reduction (Theorem 3.3, `main.tex:268–275`): whenever `∇R ≠ 0` on
a connected Einstein `SGK_n` manifold (`n ≥ 3`), the manifold is `R`-recurrent with `Π`,
`κ = 0`, and `(κ / n)² Φ + (κ / n) Ψ + Θ = 0`. -/
theorem sgk_einstein_relation_of_covDerivField_ne_zero [PreconnectedSpace M]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (hdim : 3 ≤ Module.finrank ℝ E) (he : IsEinsteinManifold g)
    {π₁ Φ₁ Ψ₁ Θ₁ : SmoothForm I M ℝ 1} (hsgk : IsSGKWith g π₁ Φ₁ Ψ₁ Θ₁)
    (hnls : covDerivField g (riemannField g) ≠ 0) :
    IsRecurrentWith g π₁ ∧ scalarCurv g = 0 ∧
      smulOneForm (fun x ↦ (scalarCurv g x / (Module.finrank ℝ E : ℝ)) ^ 2)
          (((contMDiff_scalarCurv g).div_const _).pow 2) Φ₁ +
        smulOneForm (fun x ↦ scalarCurv g x / (Module.finrank ℝ E : ℝ))
          ((contMDiff_scalarCurv g).div_const _) Ψ₁ + Θ₁ = 0 := by
  have hx : ∃ x : M, covDerivField g (riemannField g) x ≠ 0 := by
    by_contra hnone; push Not at hnone; exact hnls (funext hnone)
  rcases hx with ⟨x₀, hx₀⟩; obtain ⟨hκ, hΛ, hnablaR, hdich⟩ := sgk_einstein_master g hdim he hsgk x₀
  have hκ0 : scalarCurv g x₀ = 0 := by
    rcases hdich x₀ with h0 | hpi | hW
    · exact h0
    · exfalso; apply hx₀; rw [hnablaR]; exact covTensor0_ext fun v ↦ by
        rw [evalCovTensor0_oneFormTensorProd, hpi, ContinuousAlternatingMap.coe_zero,
          Pi.zero_apply, zero_mul, evalCovTensor0_zero]
    · exfalso; apply hx₀; rw [hnablaR]; exact covTensor0_ext fun v ↦ by
        rw [evalCovTensor0_oneFormTensorProd, hW, evalCovTensor0_zero, mul_zero,
          evalCovTensor0_zero]
  refine ⟨(isRecurrentWith_def g π₁).mpr ((isTensorRecurrentWith_def g _ _).mpr ?_),
    funext fun y ↦ by rw [hκ y, hκ0]; rfl, smoothForm_one_ext fun y X ↦ ?_⟩
  · rw [hnablaR, concircularCurvature_eq_riemannField_of_zero g fun y ↦ by rw [hκ y, hκ0]]
  · have hy := congrArg (fun (φ : SmoothForm I M ℝ 1) ↦ φ.1 y ![X]) hΛ
    simp only [SmoothForm.add_toRoughForm, SmoothForm.smul_toRoughForm, Pi.add_apply,
      Pi.smul_apply, ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
      smulOneForm_apply, hκ y, hκ0, zero_div, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_mul, neg_zero, smul_eq_mul, zero_add] at hy ⊢; exact hy

/-- Einstein `SGK_n` reduction (Theorem 3.3, `main.tex:268–275`) under everywhere-nonzero
concircular curvature `W ≠ 0`: `(M, g)` is `R`-recurrent with `Π` and
`(κ / n)² Φ + (κ / n) Ψ + Θ = 0`. -/
theorem sgk_einstein_relation_of_concircularCurvature_ne_zero [PreconnectedSpace M]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (hdim : 3 ≤ Module.finrank ℝ E) (he : IsEinsteinManifold g)
    {π₁ Φ₁ Ψ₁ Θ₁ : SmoothForm I M ℝ 1} (hsgk : IsSGKWith g π₁ Φ₁ Ψ₁ Θ₁)
    (hW : ∀ x : M, concircularCurvature g x ≠ 0) :
    IsRecurrentWith g π₁ ∧
      smulOneForm (fun x ↦ (scalarCurv g x / (Module.finrank ℝ E : ℝ)) ^ 2)
          (((contMDiff_scalarCurv g).div_const _).pow 2) Φ₁ +
        smulOneForm (fun x ↦ scalarCurv g x / (Module.finrank ℝ E : ℝ))
          ((contMDiff_scalarCurv g).div_const _) Ψ₁ + Θ₁ = 0 := by
  by_cases hM : Nonempty M
  · let x₀ : M := Classical.arbitrary M
    obtain ⟨hκ, hΛ, hnablaR, hdich⟩ := sgk_einstein_master g hdim he hsgk x₀
    have hpi_or : scalarCurv g x₀ = 0 ∨ π₁ = 0 := by
      by_cases hκ0 : scalarCurv g x₀ = 0; · exact Or.inl hκ0
      refine Or.inr (smoothForm_one_ext fun x _ ↦ ?_)
      rcases hdich x with h0 | hpi | hWx
      · exact False.elim (hκ0 h0)
      · rw [hpi]; rfl
      · exact False.elim (hW x hWx)
    refine ⟨(isRecurrentWith_def g π₁).mpr ((isTensorRecurrentWith_def g _ _).mpr ?_),
      smoothForm_one_ext fun y X ↦ ?_⟩
    · rcases hpi_or with hκ0 | rfl
      · rw [hnablaR, concircularCurvature_eq_riemannField_of_zero g fun y ↦ by rw [hκ y, hκ0]]
      · rw [hnablaR, oneFormTensorProd_zero_left, oneFormTensorProd_zero_left]
    · have hy := congrArg (fun (φ : SmoothForm I M ℝ 1) ↦ φ.1 y ![X]) hΛ
      simp only [SmoothForm.add_toRoughForm, SmoothForm.smul_toRoughForm, Pi.add_apply,
        Pi.smul_apply, ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
        smulOneForm_apply, hκ y, smul_eq_mul] at hy ⊢
      rcases hpi_or with hκ0 | rfl
      · simp only [hκ0, zero_div, zero_pow two_ne_zero, zero_mul, neg_zero, zero_add] at hy ⊢
        exact hy
      · have h0 : (0 : SmoothForm I M ℝ 1).1 y ![X] = 0 := rfl
        simp only [h0, mul_zero] at hy; exact hy
  · exact ⟨(isRecurrentWith_def g π₁).mpr ((isTensorRecurrentWith_def g _ _).mpr
      (tensorField0_ext fun x _ ↦ False.elim (hM ⟨x⟩))),
      smoothForm_one_ext fun x _ ↦ False.elim (hM ⟨x⟩)⟩

end Theorem33

/-! ### Errata #1 and #2 Witnesses: `(S² × S³) × ℝ` and `S³` -/

section ErrataCounterexamples

open scoped TauCeti

/-- Unit `3`-sphere `S³ ⊂ ℝ⁴` used in the 6D product `(S² × S³) × ℝ` and the Einstein `S³`
counterexamples. -/
abbrev Sphere3 : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
/-- Unit `2`-sphere `S² ⊂ ℝ³` used in the 6D product `(S² × S³) × ℝ`. -/
abbrev Sphere2 : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

local instance instFactFinrank2 :
    Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
local instance instFactFinrank3 :
    Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩

section RiemannianBundleHelpers

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M' : Type*} [TopologicalSpace M'] [T2Space M'] [ChartedSpace H' M'] [IsManifold I' ∞ M']
  [RiemannianBundle (fun x : M' ↦ TangentSpace I' x)]
  [IsContMDiffRiemannianBundle I' ∞ E' (fun x : M' ↦ TangentSpace I' x)]

omit [T2Space M'] in
private lemma leviCivita_ofRiemannianBundle_eq (Y : (y : M') → TangentSpace I' y)
    (hY : ContMDiff I' I'.tangent ∞ (T% Y)) (y : M') :
    (ContMDiffNondegenerateMetric.ofRiemannianBundle I' M').leviCivitaConnection Y y =
      leviCivitaConnection I' M' Y y := by
  ext v; exact (ContMDiffNondegenerateMetric.ofRiemannianBundle I' M'
      ).isLeviCivitaConnection_leviCivitaConnection.uniqueness
    (ContMDiffNondegenerateMetric.isLeviCivitaConnection_ofRiemannianBundle_leviCivitaConnection
      I' M') ((hY y).mdifferentiableAt (by simp)) v

private lemma curvatureTensor_ofRiemannianBundle (x : M') :
    (ContMDiffNondegenerateMetric.ofRiemannianBundle I' M').leviCivitaConnection.curvatureTensor
      x = (leviCivitaConnection I' M').curvatureTensor x :=
  curvatureTensor_congr _ (fun Y hY y ↦ leviCivita_ofRiemannianBundle_eq Y hY y) x

private lemma ricciTensor_ofRiemannianBundle (x : M') (u v : TangentSpace I' x) :
    (ContMDiffNondegenerateMetric.ofRiemannianBundle I' M').leviCivitaConnection.ricciTensor x
      u v = (leviCivitaConnection I' M').ricciTensor x u v := by
  rw [ricciTensor_apply, ricciTensor_apply, curvatureTensor_ofRiemannianBundle]

private lemma hasParallelCurvature_of_ofRiemannianBundle
    (hpar : (leviCivitaConnection I' M').HasParallelCurvature) :
    let g := ContMDiffNondegenerateMetric.ofRiemannianBundle I' M'
    covDerivField g (riemannField g) = 0 := by
  intro g; refine tensorField0_ext fun x v ↦ ?_
  rw [Pi.zero_apply, evalCovTensor0_zero, show v = Fin.snoc (Fin.init v) (v (Fin.last 4)) from
      (Fin.snoc_init_self v).symm, evalCovTensor0_covDerivField, Fin.snoc_last, Fin.init_snoc,
    show Fin.init v = ![v 0, v 1, v 2, v 3] from (by ext i; fin_cases i <;> rfl),
    evalCovTensor0_covTensor0_riemannField_eq_derivCurvatureTensor]
  obtain ⟨X₁, hX₁, hX₁x⟩ := FiberBundle.exists_contMDiff_section_eq I' E' ∞ (v 0)
  obtain ⟨X₂, hX₂, hX₂x⟩ := FiberBundle.exists_contMDiff_section_eq I' E' ∞ (v 1)
  obtain ⟨X₃, hX₃, hX₃x⟩ := FiberBundle.exists_contMDiff_section_eq I' E' ∞ (v 2)
  rw [← hX₁x, ← hX₂x, ← hX₃x, derivCurvatureTensor_apply g.leviCivitaConnection
    g.leviCivitaConnection x (v (Fin.last 4)) hX₁ hX₂ hX₃]
  have hcop : g.leviCivitaConnection.curvatureOperator X₁ X₂ X₃ =
      (leviCivitaConnection I' M').curvatureOperator X₁ X₂ X₃ := funext fun y ↦ by
    rw [← curvatureTensor_apply _ y hX₁ hX₂ hX₃, curvatureTensor_ofRiemannianBundle y,
      curvatureTensor_apply _ y hX₁ hX₂ hX₃]
  have hz := congrArg (fun L ↦ L (v (Fin.last 4)) (X₁ x) (X₂ x) (X₃ x))
    ((hasParallelCurvature_iff _).mp hpar x)
  rw [derivCurvatureTensor_apply (leviCivitaConnection I' M') (leviCivitaConnection I' M') x
    (v (Fin.last 4)) hX₁ hX₂ hX₃] at hz; simp only [LinearMap.zero_apply] at hz
  rw [hcop, leviCivita_ofRiemannianBundle_eq _ ((leviCivitaConnection I' M'
      ).contMDiff_curvatureOperator hX₁ hX₂ hX₃) x, curvatureTensor_ofRiemannianBundle x,
    leviCivita_ofRiemannianBundle_eq X₁ hX₁ x, leviCivita_ofRiemannianBundle_eq X₂ hX₂ x,
    leviCivita_ofRiemannianBundle_eq X₃ hX₃ x, hz, map_zero, _root_.zero_apply]

end RiemannianBundleHelpers

private lemma hasParallelCurvature_prod
    {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    {H₁ : Type*} [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁}
    {M₁ : Type*} [TopologicalSpace M₁] [T2Space M₁] [ChartedSpace H₁ M₁] [IsManifold I₁ ∞ M₁]
    [RiemannianBundle (fun x : M₁ ↦ TangentSpace I₁ x)]
    [IsContMDiffRiemannianBundle I₁ ∞ E₁ (fun x : M₁ ↦ TangentSpace I₁ x)]
    {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    {H₂ : Type*} [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂}
    {M₂ : Type*} [TopologicalSpace M₂] [T2Space M₂] [ChartedSpace H₂ M₂] [IsManifold I₂ ∞ M₂]
    [RiemannianBundle (fun y : M₂ ↦ TangentSpace I₂ y)]
    [IsContMDiffRiemannianBundle I₂ ∞ E₂ (fun y : M₂ ↦ TangentSpace I₂ y)]
    (h₁ : (leviCivitaConnection I₁ M₁).HasParallelCurvature)
    (h₂ : (leviCivitaConnection I₂ M₂).HasParallelCurvature) :
    (leviCivitaConnection (I₁.prod I₂) (M₁ × M₂)).HasParallelCurvature := by
  have : IsManifold I₁ (minSmoothness ℝ 2) M₁ := .of_le (n := ∞) (by simp)
  have : IsManifold I₂ (minSmoothness ℝ 2) M₂ := .of_le (n := ∞) (by simp)
  rw [hasParallelCurvature_iff]; intro p; ext v u w s; simp only [LinearMap.zero_apply]
  let e := tangentSpaceProdEquiv (I := I₁) (J := I₂) p
  obtain ⟨X₁, hX₁, hX₁p⟩ := exists_contMDiff_section_eq I₁ E₁ ∞ (e v).1
  obtain ⟨X₂, hX₂, hX₂p⟩ := exists_contMDiff_section_eq I₂ E₂ ∞ (e v).2
  obtain ⟨Y₁, hY₁, hY₁p⟩ := exists_contMDiff_section_eq I₁ E₁ ∞ (e u).1
  obtain ⟨Y₂, hY₂, hY₂p⟩ := exists_contMDiff_section_eq I₂ E₂ ∞ (e u).2
  obtain ⟨Z₁, hZ₁, hZ₁p⟩ := exists_contMDiff_section_eq I₁ E₁ ∞ (e w).1
  obtain ⟨Z₂, hZ₂, hZ₂p⟩ := exists_contMDiff_section_eq I₂ E₂ ∞ (e w).2
  obtain ⟨W₁, hW₁, hW₁p⟩ := exists_contMDiff_section_eq I₁ E₁ ∞ (e s).1
  obtain ⟨W₂, hW₂, hW₂p⟩ := exists_contMDiff_section_eq I₂ E₂ ∞ (e s).2
  have hv {A₁ : (x : M₁) → TangentSpace I₁ x} {A₂ : (y : M₂) → TangentSpace I₂ y}
      {t : TangentSpace (I₁.prod I₂) p} (h1 : A₁ p.1 = (e t).1) (h2 : A₂ p.2 = (e t).2) :
      prodVectorField A₁ A₂ p = t :=
    e.injective (by rw [tangentSpaceProdEquiv_prodVectorField, h1, h2])
  have hdp {A₁ : (x : M₁) → TangentSpace I₁ x} {A₂ : (y : M₂) → TangentSpace I₂ y}
      (h1 : CMDiff ∞ (T% A₁)) (h2 : CMDiff ∞ (T% A₂)) :
      (fun q ↦ leviCivitaConnection (I₁.prod I₂) (M₁ × M₂) (prodVectorField A₁ A₂) q
        (prodVectorField X₁ X₂ q)) = prodVectorField (fun x ↦ leviCivitaConnection I₁ M₁ A₁ x
        (X₁ x)) (fun y ↦ leviCivitaConnection I₂ M₂ A₂ y (X₂ y)) := funext fun q ↦
    leviCivitaConnection_prodVectorField ((h1 q.1).mdifferentiableAt (by simp))
      ((h2 q.2).mdifferentiableAt (by simp))
  have hco {A₁ B₁ C₁ : (x : M₁) → TangentSpace I₁ x} {A₂ B₂ C₂ : (y : M₂) → TangentSpace I₂ y}
      (ha₁ : CMDiff ∞ (T% A₁)) (hb₁ : CMDiff ∞ (T% B₁)) (hc₁ : CMDiff ∞ (T% C₁))
      (ha₂ : CMDiff ∞ (T% A₂)) (hb₂ : CMDiff ∞ (T% B₂)) (hc₂ : CMDiff ∞ (T% C₂)) :
      e ((leviCivitaConnection (I₁.prod I₂) (M₁ × M₂)).curvatureOperator (prodVectorField A₁ A₂)
        (prodVectorField B₁ B₂) (prodVectorField C₁ C₂) p) = ((leviCivitaConnection I₁ M₁
        ).curvatureOperator A₁ B₁ C₁ p.1, (leviCivitaConnection I₂ M₂).curvatureOperator A₂ B₂
        C₂ p.2) := by
    rw [curvatureOperator_leviCivitaConnection_prodVectorField ha₁ hb₁ hc₁ ha₂ hb₂ hc₂,
      tangentSpaceProdEquiv_prodVectorField]
  have ha := congrArg (fun L ↦ L (X₁ p.1) (Y₁ p.1) (Z₁ p.1) (W₁ p.1))
    ((hasParallelCurvature_iff _).mp h₁ p.1)
  have hb := congrArg (fun L ↦ L (X₂ p.2) (Y₂ p.2) (Z₂ p.2) (W₂ p.2))
    ((hasParallelCurvature_iff _).mp h₂ p.2)
  rw [derivCurvatureTensor_apply_eq_curvatureOperator _ _ p.1 hX₁ hY₁ hZ₁ hW₁] at ha
  rw [derivCurvatureTensor_apply_eq_curvatureOperator _ _ p.2 hX₂ hY₂ hZ₂ hW₂] at hb
  simp only [LinearMap.zero_apply] at ha hb
  have hc1 := (leviCivitaConnection I₁ M₁).contMDiff_curvatureOperator hY₁ hZ₁ hW₁
  have hc2 := (leviCivitaConnection I₂ M₂).contMDiff_curvatureOperator hY₂ hZ₂ hW₂
  apply e.injective; rw [map_zero, ← hv hX₁p hX₂p, ← hv hY₁p hY₂p, ← hv hZ₁p hZ₂p,
    ← hv hW₁p hW₂p, derivCurvatureTensor_apply_eq_curvatureOperator _ _ p
      (contMDiff_prodVectorField hX₁ hX₂) (contMDiff_prodVectorField hY₁ hY₂)
      (contMDiff_prodVectorField hZ₁ hZ₂) (contMDiff_prodVectorField hW₁ hW₂),
    curvatureOperator_leviCivitaConnection_prodVectorField hY₁ hZ₁ hW₁ hY₂ hZ₂ hW₂,
    leviCivitaConnection_prodVectorField ((hc1 p.1).mdifferentiableAt (by simp))
      ((hc2 p.2).mdifferentiableAt (by simp)), hdp hY₁ hY₂, hdp hZ₁ hZ₂, hdp hW₁ hW₂]
  simp only [map_sub]; dsimp only [e]; rw [tangentSpaceProdEquiv_prodVectorField,
    hco (CovariantDerivative.contMDiff_apply _ hX₁ hY₁) hZ₁ hW₁
      (CovariantDerivative.contMDiff_apply _ hX₂ hY₂) hZ₂ hW₂,
    hco hY₁ (CovariantDerivative.contMDiff_apply _ hX₁ hZ₁) hW₁
      hY₂ (CovariantDerivative.contMDiff_apply _ hX₂ hZ₂) hW₂,
    hco hY₁ hZ₁ (CovariantDerivative.contMDiff_apply _ hX₁ hW₁)
      hY₂ hZ₂ (CovariantDerivative.contMDiff_apply _ hX₂ hW₂)]; exact Prod.ext ha hb

/-- Underlying 6-dimensional Riemannian product manifold `S² × (S³ × ℝ)` for the Erratum #1
counterexample to Theorem 3.1. -/
abbrev SixDimCounterexampleM : Type := Sphere2 × (Sphere3 × ℝ)

/-- Canonical smooth Riemannian product metric on `S² × (S³ × ℝ)`. -/
def sixDimCounterexampleMetric :
    ContMDiffNondegenerateMetric (I := (𝓡 2).prod ((𝓡 3).prod 𝓘(ℝ, ℝ)))
      (M := SixDimCounterexampleM) :=
  ContMDiffNondegenerateMetric.ofRiemannianBundle ((𝓡 2).prod ((𝓡 3).prod 𝓘(ℝ, ℝ)))
    SixDimCounterexampleM

theorem sixDimCounterexampleMetric_def :
    sixDimCounterexampleMetric =
      ContMDiffNondegenerateMetric.ofRiemannianBundle ((𝓡 2).prod ((𝓡 3).prod 𝓘(ℝ, ℝ)))
        SixDimCounterexampleM := by rfl

@[simp]
theorem sixDimCounterexampleMetric_apply (p : SixDimCounterexampleM)
    (u w : TangentSpace ((𝓡 2).prod ((𝓡 3).prod 𝓘(ℝ, ℝ))) p) :
    sixDimCounterexampleMetric p u w = inner ℝ u w :=
  ContMDiffNondegenerateMetric.ofRiemannianBundle_apply _ _ p u w

/-- The 6D Riemannian product `S² × (S³ × ℝ)` is locally symmetric (`∇R = 0`). -/
theorem covDerivField_riemannField_sixDimCounterexampleMetric :
    covDerivField sixDimCounterexampleMetric (riemannField sixDimCounterexampleMetric) = 0 := by
  have hS2 : (leviCivitaConnection (𝓡 2) Sphere2).HasParallelCurvature :=
    hasConstantSectionalCurvature_sphere.hasParallelCurvature
      (isLeviCivitaConnection_leviCivitaConnection (𝓡 2)).torsion
  have hS3 : (leviCivitaConnection (𝓡 3) Sphere3).HasParallelCurvature :=
    hasConstantSectionalCurvature_sphere.hasParallelCurvature
      (isLeviCivitaConnection_leviCivitaConnection (𝓡 3)).torsion
  have hR : (leviCivitaConnection 𝓘(ℝ, ℝ) ℝ).HasParallelCurvature :=
    hasParallelCurvature_of_curvatureTensor_eq_zero _ fun t ↦
      curvatureTensor_eq_zero_of_finrank_le_one _ t (by simp)
  exact hasParallelCurvature_of_ofRiemannianBundle
    (hasParallelCurvature_prod hS2 (hasParallelCurvature_prod hS3 hR))

/-- `S² × (S³ × ℝ)` satisfies Eq. `(3.1)` (`IsSGKWith`) with associated `1`-forms
`(0, 0, 0, 0)`. -/
theorem isSGKWith_zero_sixDimCounterexampleMetric :
    IsSGKWith sixDimCounterexampleMetric 0 0 0 0 := by
  rw [isSGKWith_def, isTensorSGKWith_def, covDerivField_riemannField_sixDimCounterexampleMetric]
  simp only [oneFormTensorProd_zero_left, add_zero]

private def vecS2 (p : SixDimCounterexampleM) (u : TangentSpace (𝓡 2) p.1) :
    TangentSpace ((𝓡 2).prod ((𝓡 3).prod 𝓘(ℝ, ℝ))) p := (tangentSpaceProdEquiv p).symm (u, 0)
private def vecS3 (p : SixDimCounterexampleM) (u : TangentSpace (𝓡 3) p.2.1) :
    TangentSpace ((𝓡 2).prod ((𝓡 3).prod 𝓘(ℝ, ℝ))) p :=
  (tangentSpaceProdEquiv p).symm (0, (tangentSpaceProdEquiv p.2).symm (u, 0))
private def vecR (p : SixDimCounterexampleM) (r : TangentSpace 𝓘(ℝ, ℝ) p.2.2) :
    TangentSpace ((𝓡 2).prod ((𝓡 3).prod 𝓘(ℝ, ℝ))) p :=
  (tangentSpaceProdEquiv p).symm (0, (tangentSpaceProdEquiv p.2).symm (0, r))

private lemma metric_sixDim_apply (p : SixDimCounterexampleM)
    (u w : TangentSpace ((𝓡 2).prod ((𝓡 3).prod 𝓘(ℝ, ℝ))) p) :
    sixDimCounterexampleMetric p u w =
      inner ℝ (tangentSpaceProdEquiv p u).1 (tangentSpaceProdEquiv p w).1 +
      inner ℝ (tangentSpaceProdEquiv p.2 (tangentSpaceProdEquiv p u).2).1
        (tangentSpaceProdEquiv p.2 (tangentSpaceProdEquiv p w).2).1 +
      inner ℝ (tangentSpaceProdEquiv p.2 (tangentSpaceProdEquiv p u).2).2
        (tangentSpaceProdEquiv p.2 (tangentSpaceProdEquiv p w).2).2 := by
  rw [sixDimCounterexampleMetric_apply, inner_tangentSpace_prod, inner_tangentSpace_prod]
  ring

private lemma ricci_sixDim_apply (p : SixDimCounterexampleM)
    (u w : TangentSpace ((𝓡 2).prod ((𝓡 3).prod 𝓘(ℝ, ℝ))) p) :
    evalCovTensor0 (ricciField sixDimCounterexampleMetric p) ![u, w] =
      inner ℝ (tangentSpaceProdEquiv p u).1 (tangentSpaceProdEquiv p w).1 +
      2 * inner ℝ (tangentSpaceProdEquiv p.2 (tangentSpaceProdEquiv p u).2).1
        (tangentSpaceProdEquiv p.2 (tangentSpaceProdEquiv p w).2).1 := by
  rw [evalCovTensor0_ricciField, vec2_0, vec2_1, sixDimCounterexampleMetric_def,
    ricciTensor_ofRiemannianBundle, ricciTensor_leviCivitaConnection_prod,
    ricciTensor_leviCivitaConnection_prod, TauCeti.ricciTensor_sphere, TauCeti.ricciTensor_sphere,
    ricciTensor_eq_zero_of_finrank_le_one _ p.2.2 (by simp), LinearMap.zero_apply,
    LinearMap.zero_apply, add_zero]; norm_num

private lemma curvatureTensor_sixDim_eq (p : SixDimCounterexampleM) :
    sixDimCounterexampleMetric.leviCivitaConnection.curvatureTensor p =
      (leviCivitaConnection ((𝓡 2).prod ((𝓡 3).prod 𝓘(ℝ, ℝ))) SixDimCounterexampleM).curvatureTensor
        p := by
  have hc1 : sixDimCounterexampleMetric.leviCivitaConnection.curvatureTensor p =
      (ContMDiffNondegenerateMetric.ofRiemannianBundle ((𝓡 2).prod ((𝓡 3).prod 𝓘(ℝ, ℝ)))
        SixDimCounterexampleM).leviCivitaConnection.curvatureTensor p := by
    rw [sixDimCounterexampleMetric_def]
  exact hc1.trans (curvatureTensor_ofRiemannianBundle
    (I' := (𝓡 2).prod ((𝓡 3).prod 𝓘(ℝ, ℝ))) (M' := SixDimCounterexampleM) p)

private lemma r6_eval (p : SixDimCounterexampleM)
    (u₁ u₂ u₃ u₄ : TangentSpace ((𝓡 2).prod ((𝓡 3).prod 𝓘(ℝ, ℝ))) p) :
    evalCovTensor0 (riemannField sixDimCounterexampleMetric p) ![u₁, u₂, u₃, u₄] =
      inner ℝ ((leviCivitaConnection (𝓡 2) Sphere2).curvatureTensor p.1 (tangentSpaceProdEquiv p
        u₁).1 (tangentSpaceProdEquiv p u₂).1 (tangentSpaceProdEquiv p u₃).1)
        (tangentSpaceProdEquiv p u₄).1 +
      inner ℝ ((leviCivitaConnection ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Sphere3 × ℝ)).curvatureTensor p.2
        (tangentSpaceProdEquiv p u₁).2 (tangentSpaceProdEquiv p u₂).2
        (tangentSpaceProdEquiv p u₃).2) (tangentSpaceProdEquiv p u₄).2 := by
  simp only [evalCovTensor0_riemannField, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  rw [sixDimCounterexampleMetric_apply, curvatureTensor_sixDim_eq p, inner_tangentSpace_prod]
  have ht := tangentSpaceProdEquiv_curvatureTensor_leviCivitaConnection_prod
    (I := 𝓡 2) (J := (𝓡 3).prod 𝓘(ℝ, ℝ)) (M := Sphere2) (N := Sphere3 × ℝ) p u₁ u₂ u₃
  exact congrArg₂ (· + ·)
    (congrArg (inner ℝ · ((tangentSpaceProdEquiv p) u₄).1) (congrArg Prod.fst ht))
    (congrArg (inner ℝ · ((tangentSpaceProdEquiv p) u₄).2) (congrArg Prod.snd ht))

/-- **Erratum #1 witness (`main.tex:227–229`)**: on the connected 6D Riemannian manifold
`S² × (S³ × ℝ)`, `(0, 0, 0, 0)` is the **unique** `4`-tuple of smooth `1`-forms satisfying
`IsSGKWith`. -/
theorem unique_associated_forms_sixDimCounterexampleMetric
    (π₁ Φ₁ Ψ₁ Θ₁ : SmoothForm ((𝓡 2).prod ((𝓡 3).prod 𝓘(ℝ, ℝ))) SixDimCounterexampleM ℝ 1)
    (h : IsSGKWith sixDimCounterexampleMetric π₁ Φ₁ Ψ₁ Θ₁) :
    (π₁, Φ₁, Ψ₁, Θ₁) = (0, 0, 0, 0) := by
  rw [isSGKWith_def, isTensorSGKWith_def,
    covDerivField_riemannField_sixDimCounterexampleMetric] at h
  have hz (p : SixDimCounterexampleM)
      (Z : TangentSpace ((𝓡 2).prod ((𝓡 3).prod 𝓘(ℝ, ℝ))) p) :
      π₁.1 p ![Z] = 0 ∧ Φ₁.1 p ![Z] = 0 ∧ Ψ₁.1 p ![Z] = 0 ∧ Θ₁.1 p ![Z] = 0 := by
    let b₁ := stdOrthonormalBasis ℝ (TangentSpace (𝓡 2) p.1)
    let b₂ := stdOrthonormalBasis ℝ (TangentSpace (𝓡 3) p.2.1)
    have hd1 : Module.finrank ℝ (TangentSpace (𝓡 2) p.1) = 2 := by
      rw [TauCeti.finrank_tangentSpace, finrank_euclideanSpace_fin]
    have hd2 : Module.finrank ℝ (TangentSpace (𝓡 3) p.2.1) = 3 := by
      rw [TauCeti.finrank_tangentSpace, finrank_euclideanSpace_fin]
    let E₁ := b₁ ⟨0, by rw [hd1]; omega⟩; let E₂ := b₁ ⟨1, by rw [hd1]; omega⟩
    let E₃ := b₂ ⟨0, by rw [hd2]; omega⟩; let E₄ := b₂ ⟨1, by rw [hd2]; omega⟩
    have hE1 : inner ℝ E₁ E₁ = 1 := by
      simp only [E₁, real_inner_self_eq_norm_sq, b₁.orthonormal.1, one_pow]
    have hE2 : inner ℝ E₂ E₂ = 1 := by
      simp only [E₂, real_inner_self_eq_norm_sq, b₁.orthonormal.1, one_pow]
    have hE3 : inner ℝ E₃ E₃ = 1 := by
      simp only [E₃, real_inner_self_eq_norm_sq, b₂.orthonormal.1, one_pow]
    have hE4 : inner ℝ E₄ E₄ = 1 := by
      simp only [E₄, real_inner_self_eq_norm_sq, b₂.orthonormal.1, one_pow]
    have h01_1 : inner ℝ E₁ E₂ = 0 := b₁.orthonormal.2 (by simp [Fin.ext_iff])
    have h01_2 : inner ℝ E₃ E₄ = 0 := b₂.orthonormal.2 (by simp [Fin.ext_iff])
    have mkP (a b) {r s₁ s₂ s₁₂ g₁ g₂ g₁₂ : ℝ}
        (hR : evalCovTensor0 (riemannField sixDimCounterexampleMetric p) ![a, b, b, a] = r)
        (hS1 : evalCovTensor0 (ricciField sixDimCounterexampleMetric p) ![a, a] = s₁)
        (hS2 : evalCovTensor0 (ricciField sixDimCounterexampleMetric p) ![b, b] = s₂)
        (hS12 : evalCovTensor0 (ricciField sixDimCounterexampleMetric p) ![a, b] = s₁₂)
        (hg1 : sixDimCounterexampleMetric p a a = g₁)
        (hg2 : sixDimCounterexampleMetric p b b = g₂)
        (hg12 : sixDimCounterexampleMetric p a b = g₁₂) : π₁.1 p ![Z] * r + Φ₁.1 p ![Z] *
          (2 * (s₁ * s₂ - s₁₂ ^ 2)) + Ψ₁.1 p ![Z] * (g₁ * s₂ + g₂ * s₁ - 2 * g₁₂ * s₁₂) +
          Θ₁.1 p ![Z] * (2 * (g₁ * g₂ - g₁₂ ^ 2)) = 0 := by
      have hev := congrArg (fun T ↦ evalCovTensor0 (T p) ![a, b, b, a, Z]) h.symm
      have hl : ![a, b, b, a, Z] (Fin.last 4) = Z := rfl
      have hi : Fin.init ![a, b, b, a, Z] = ![a, b, b, a] := by ext i; fin_cases i <;> rfl
      simp only [Pi.zero_apply, evalCovTensor0_zero, Pi.add_apply, evalCovTensor0_add,
        evalCovTensor0_oneFormTensorProd, hl, hi, evalCovTensor0_kulkarniNomizuTensor0,
        evalCovTensor0_metricField_pair, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, evalCovTensor0_ricciField_swap sixDimCounterexampleMetric p b a,
        sixDimCounterexampleMetric.apply_comm p b a, hR, hS1, hS2, hS12, hg1, hg2, hg12] at hev
      linarith
    have hR2 (u w) : evalCovTensor0 (riemannField sixDimCounterexampleMetric p) ![vecS2 p u,
        vecS2 p w, vecS2 p w, vecS2 p u] =
        inner ℝ w w * inner ℝ u u - inner ℝ u w * inner ℝ u w := by
      rw [r6_eval]; simp only [vecS2, ContinuousLinearEquiv.apply_symm_apply, inner_zero_right,
        add_zero, TauCeti.curvatureTensor_sphere, inner_sub_left, real_inner_smul_left]
      rw [real_inner_comm w u]
    have hR3 (u w) : evalCovTensor0 (riemannField sixDimCounterexampleMetric p) ![vecS3 p u,
        vecS3 p w, vecS3 p w, vecS3 p u] =
        inner ℝ w w * inner ℝ u u - inner ℝ u w * inner ℝ u w := by
      rw [r6_eval]; simp only [vecS3, ContinuousLinearEquiv.apply_symm_apply, inner_zero_right,
        zero_add, add_zero, inner_tangentSpace_prod,
        tangentSpaceProdEquiv_curvatureTensor_leviCivitaConnection_prod,
        TauCeti.curvatureTensor_sphere, inner_sub_left, real_inner_smul_left]
      rw [real_inner_comm w u]
    have hRo (u) {b} (hb : (tangentSpaceProdEquiv p b).1 = 0) : evalCovTensor0 (riemannField
        sixDimCounterexampleMetric p) ![vecS2 p u, b, b, vecS2 p u] = 0 := by
      rw [r6_eval]; simp only [vecS2, ContinuousLinearEquiv.apply_symm_apply, hb, map_zero,
        LinearMap.zero_apply, inner_zero_left, inner_zero_right, add_zero]
    have hS0 {a b} (h1 : (tangentSpaceProdEquiv p a).1 = 0 ∨ (tangentSpaceProdEquiv p b).1 = 0)
        (h2 : (tangentSpaceProdEquiv p.2 (tangentSpaceProdEquiv p a).2).1 = 0 ∨
          (tangentSpaceProdEquiv p.2 (tangentSpaceProdEquiv p b).2).1 = 0) :
        evalCovTensor0 (ricciField sixDimCounterexampleMetric p) ![a, b] = 0 := by
      rw [ricci_sixDim_apply]; rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
        simp only [h1, h2, inner_zero_left, inner_zero_right, mul_zero, add_zero]
    have hm0 {a b} (h1 : (tangentSpaceProdEquiv p a).1 = 0 ∨ (tangentSpaceProdEquiv p b).1 = 0)
        (h2 : (tangentSpaceProdEquiv p.2 (tangentSpaceProdEquiv p a).2).1 = 0 ∨
          (tangentSpaceProdEquiv p.2 (tangentSpaceProdEquiv p b).2).1 = 0)
        (h3 : (tangentSpaceProdEquiv p.2 (tangentSpaceProdEquiv p a).2).2 = 0 ∨
          (tangentSpaceProdEquiv p.2 (tangentSpaceProdEquiv p b).2).2 = 0) :
        sixDimCounterexampleMetric p a b = 0 := by
      rw [metric_sixDim_apply]
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3 <;>
        simp only [h1, h2, h3, inner_zero_left, inner_zero_right, add_zero]
    have hS22 (u w) : evalCovTensor0 (ricciField sixDimCounterexampleMetric p)
        ![vecS2 p u, vecS2 p w] = inner ℝ u w := by
      rw [ricci_sixDim_apply]
      simp only [vecS2, ContinuousLinearEquiv.apply_symm_apply, map_zero, Prod.fst_zero,
        inner_zero_left, mul_zero, add_zero]
    have hS33 (u w) : evalCovTensor0 (ricciField sixDimCounterexampleMetric p)
        ![vecS3 p u, vecS3 p w] = 2 * inner ℝ u w := by
      rw [ricci_sixDim_apply]
      simp only [vecS3, ContinuousLinearEquiv.apply_symm_apply, inner_zero_left, zero_add]
    have hm22 (u w) : sixDimCounterexampleMetric p (vecS2 p u) (vecS2 p w) = inner ℝ u w := by
      rw [metric_sixDim_apply]
      simp only [vecS2, ContinuousLinearEquiv.apply_symm_apply, map_zero, Prod.fst_zero,
        Prod.snd_zero, inner_zero_left, add_zero]
    have hm33 (u w) : sixDimCounterexampleMetric p (vecS3 p u) (vecS3 p w) = inner ℝ u w := by
      rw [metric_sixDim_apply]
      simp only [vecS3, ContinuousLinearEquiv.apply_symm_apply, inner_zero_left, zero_add,
        add_zero]
    have eq12 := mkP (vecS2 p E₁) (vecS2 p E₂) (by rw [hR2, hE1, hE2, h01_1]) (by rw [hS22, hE1])
      (by rw [hS22, hE2]) (by rw [hS22, h01_1]) (by rw [hm22, hE1]) (by rw [hm22, hE2])
      (by rw [hm22, h01_1])
    have eq34 := mkP (vecS3 p E₃) (vecS3 p E₄) (by rw [hR3, hE3, hE4, h01_2])
      (by rw [hS33, hE3, mul_one]) (by rw [hS33, hE4, mul_one]) (by rw [hS33, h01_2, mul_zero])
      (by rw [hm33, hE3]) (by rw [hm33, hE4]) (by rw [hm33, h01_2])
    have eq13 := mkP (vecS2 p E₁) (vecS3 p E₃)
      (hRo E₁ (by simp only [vecS3, ContinuousLinearEquiv.apply_symm_apply])) (by rw [hS22, hE1])
      (by rw [hS33, hE3, mul_one])
      (hS0 (.inr (by simp only [vecS3, ContinuousLinearEquiv.apply_symm_apply]))
        (.inl (by simp only [vecS2, ContinuousLinearEquiv.apply_symm_apply, map_zero]; rfl)))
      (by rw [hm22, hE1]) (by rw [hm33, hE3])
      (hm0 (.inr (by simp only [vecS3, ContinuousLinearEquiv.apply_symm_apply]))
        (.inl (by simp only [vecS2, ContinuousLinearEquiv.apply_symm_apply, map_zero]; rfl))
        (.inl (by simp only [vecS2, ContinuousLinearEquiv.apply_symm_apply, map_zero]; rfl)))
    have eq16 := mkP (vecS2 p E₁) (vecR p 1) (g₂ := 1)
      (hRo E₁ (by simp only [vecR, ContinuousLinearEquiv.apply_symm_apply])) (by rw [hS22, hE1])
      (hS0 (.inl (by simp only [vecR, ContinuousLinearEquiv.apply_symm_apply]))
        (.inl (by simp only [vecR, ContinuousLinearEquiv.apply_symm_apply])))
      (hS0 (.inr (by simp only [vecR, ContinuousLinearEquiv.apply_symm_apply]))
        (.inl (by simp only [vecS2, ContinuousLinearEquiv.apply_symm_apply, map_zero]; rfl)))
      (by rw [hm22, hE1])
      (by
        rw [metric_sixDim_apply]
        simp only [vecR, ContinuousLinearEquiv.apply_symm_apply, inner_zero_left, zero_add]
        change inner ℝ (1 : ℝ) (1 : ℝ) = 1; norm_num)
      (hm0 (.inr (by simp only [vecR, ContinuousLinearEquiv.apply_symm_apply]))
        (.inl (by simp only [vecS2, ContinuousLinearEquiv.apply_symm_apply, map_zero]; rfl))
        (.inl (by simp only [vecS2, ContinuousLinearEquiv.apply_symm_apply, map_zero]; rfl)))
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  refine Prod.ext (smoothForm_one_ext fun p Z ↦ (hz p Z).1) (Prod.ext (smoothForm_one_ext
    fun p Z ↦ (hz p Z).2.1) (Prod.ext (smoothForm_one_ext fun p Z ↦ (hz p Z).2.2.1)
      (smoothForm_one_ext fun p Z ↦ (hz p Z).2.2.2)))

/-- Canonical smooth round metric on `S³` for the Erratum #2 counterexample to Theorem 3.3. -/
def sphere3Metric : ContMDiffNondegenerateMetric (I := 𝓡 3) (M := Sphere3) :=
  ContMDiffNondegenerateMetric.ofRiemannianBundle (𝓡 3) Sphere3

theorem sphere3Metric_def :
    sphere3Metric = ContMDiffNondegenerateMetric.ofRiemannianBundle (𝓡 3) Sphere3 := by rfl

@[simp]
theorem sphere3Metric_apply (p : Sphere3) (u w : TangentSpace (𝓡 3) p) :
    sphere3Metric p u w = inner ℝ u w :=
  ContMDiffNondegenerateMetric.ofRiemannianBundle_apply _ _ p u w

/-- `S³` is connected. -/
theorem connectedSpace_sphere3 : ConnectedSpace Sphere3 :=
  TauCeti.connectedSpace_euclideanSphere (m := 4) (by omega)

/-- `S³` is locally symmetric (`∇R = 0`). -/
theorem covDerivField_riemannField_sphere3Metric :
    covDerivField sphere3Metric (riemannField sphere3Metric) = 0 :=
  hasParallelCurvature_of_ofRiemannianBundle
    (hasConstantSectionalCurvature_sphere.hasParallelCurvature
      (isLeviCivitaConnection_leviCivitaConnection (𝓡 3)).torsion)

private lemma evalCovTensor0_ricciField_sphere3Metric (p : Sphere3) (u w) :
    evalCovTensor0 (ricciField sphere3Metric p) ![u, w] = 2 * sphere3Metric p u w := by
  rw [evalCovTensor0_ricciField, vec2_0, vec2_1, sphere3Metric_apply, sphere3Metric_def,
    ricciTensor_ofRiemannianBundle, TauCeti.ricciTensor_sphere]; norm_num

/-- The scalar curvature of unit `S³` is identically `6`. -/
theorem scalarCurv_sphere3Metric (p : Sphere3) : scalarCurv sphere3Metric p = 6 := by
  have htr : scalarCurv sphere3Metric p = 2 * traceTensor02 sphere3Metric (metricField
      sphere3Metric) p := by
    rw [← traceTensor02_ricciField, traceTensor02_apply, traceTensor02_apply,
      LinearMap.BilinForm.metricTrace_eq_sum_dualBasis _ (sphere3Metric.nondegenerate p) _
        (Module.finBasis ℝ _), LinearMap.BilinForm.metricTrace_eq_sum_dualBasis _
        (sphere3Metric.nondegenerate p) _ (Module.finBasis ℝ _)]
    simp only [bilinFormOfTensor02_apply, evalCovTensor0_ricciField_sphere3Metric,
      evalCovTensor0_metricField_pair, ← Finset.mul_sum]
  rw [traceTensor02_metricField, finrank_euclideanSpace_fin] at htr
  norm_num at htr; rwa [← scalarCurv_apply] at htr

/-- Unit `S³` is an Einstein manifold. -/
theorem isEinsteinManifold_sphere3Metric : IsEinsteinManifold sphere3Metric := by
  rw [isEinsteinManifold_def]; refine tensorField0_ext fun p v ↦ ?_
  rw [show v = ![v 0, v 1] from (by ext i; fin_cases i <;> rfl)]
  simp only [evalCovTensor0_ricciField_sphere3Metric, Pi.smul_apply', evalCovTensor0_smul,
    evalCovTensor0_metricField_pair, scalarCurv_sphere3Metric p, finrank_euclideanSpace_fin]
  norm_num

/-- **Erratum #2 witness (`main.tex:268–275`)**: on the connected 3D locally symmetric Einstein
manifold `S³`, there exist smooth associated `1`-forms satisfying `IsSGKWith` for which
`(κ / n)² Φ + (κ / n) Ψ + Θ ≠ 0`. -/
theorem exists_isSGKWith_nonzero_einsteinRelation_sphere3Metric :
    ∃ π₁ Φ₁ Ψ₁ Θ₁ : SmoothForm (𝓡 3) Sphere3 ℝ 1,
      IsSGKWith sphere3Metric π₁ Φ₁ Ψ₁ Θ₁ ∧
        smulOneForm (fun x ↦ (scalarCurv sphere3Metric x /
            (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ)) ^ 2)
            (((contMDiff_scalarCurv sphere3Metric).div_const _).pow 2) Φ₁ +
          smulOneForm (fun x ↦ scalarCurv sphere3Metric x /
              (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ))
            ((contMDiff_scalarCurv sphere3Metric).div_const _) Ψ₁ + Θ₁ ≠ 0 := by
  have : Nonempty Sphere3 := (NormedSpace.sphere_nonempty.mpr zero_le_one).to_subtype
  obtain ⟨η₀, hη₀⟩ := exists_smoothForm_ne_zero (I := 𝓡 3) (M := Sphere3) (by simp)
  have hR_gg (p : Sphere3) (v : Fin 4 → TangentSpace (𝓡 3) p) :
      evalCovTensor0 (riemannField sphere3Metric p) v = 2⁻¹ * evalCovTensor0
        (kulkarniNomizuTensor0 (metricField sphere3Metric) (metricField sphere3Metric) p) v := by
    simp only [evalCovTensor0_riemannField, evalCovTensor0_kulkarniNomizuTensor0,
      evalCovTensor0_metricField_pair, sphere3Metric_def,
      ContMDiffNondegenerateMetric.ofRiemannianBundle_apply, curvatureTensor_ofRiemannianBundle,
      TauCeti.curvatureTensor_sphere, inner_sub_left, real_inner_smul_left]; ring
  refine ⟨η₀, 0, 0, (-2⁻¹ : ℝ) • η₀, ?_, ?_⟩
  · rw [isSGKWith_def, isTensorSGKWith_def, covDerivField_riemannField_sphere3Metric,
      oneFormTensorProd_zero_left, oneFormTensorProd_zero_left]
    refine tensorField0_ext fun p v ↦ ?_
    simp only [Pi.zero_apply, Pi.add_apply, evalCovTensor0_zero, evalCovTensor0_add,
      evalCovTensor0_oneFormTensorProd, SmoothForm.smul_toRoughForm, Pi.smul_apply,
      ContinuousAlternatingMap.smul_apply, smul_eq_mul, hR_gg p (Fin.init v)]; ring
  · intro heq; apply hη₀; refine smoothForm_one_ext fun p X ↦ ?_
    have h0 (q : Sphere3) (Y) : (0 : SmoothForm (𝓡 3) Sphere3 ℝ 1).1 q ![Y] = 0 := rfl
    have hp := congrArg (fun (φ : SmoothForm (𝓡 3) Sphere3 ℝ 1) ↦ φ.1 p ![X]) heq
    simp only [SmoothForm.add_toRoughForm, SmoothForm.smul_toRoughForm, Pi.add_apply,
      Pi.smul_apply, ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
      smulOneForm_apply, smul_eq_mul, h0] at hp; change _ = (0 : ℝ); linarith

end ErrataCounterexamples

/-! ### 4. Theorem 3.4 (`main.tex:277–281`): Quasi-Einstein `SGK_n` to `QGK_n`-Like and `QGK_n` -/

section Theorem34

variable [FiniteDimensional ℝ E] [T2Space M]

/-- First part of Theorem 3.4 (`main.tex:277–279`): a quasi-Einstein `SGK_n` manifold
(`S = α g + β η ⊗ η`) becomes `QGK_n`-like with `(Π, α² Φ + α Ψ + Θ, 2 α β Φ + β Ψ, η)`. -/
theorem isQGKLikeWith_of_isSGKWith_of_isQuasiEinsteinWith
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) {α β : M → ℝ}
    {η π₁ Φ₁ Ψ₁ Θ₁ : SmoothForm I M ℝ 1} (hq : IsQuasiEinsteinWith g α β η)
    (hsgk : IsSGKWith g π₁ Φ₁ Ψ₁ Θ₁) :
    let hq' := (isQuasiEinsteinWith_def g α β η).mp hq
    IsQGKLikeWith g π₁
      (smulOneForm (fun x ↦ α x ^ 2) (hq'.1.pow 2) Φ₁ + smulOneForm α hq'.1 Ψ₁ + Θ₁)
      (smulOneForm (fun x ↦ 2 * α x * β x) ((contMDiff_const.mul hq'.1).mul hq'.2.1) Φ₁ +
        smulOneForm β hq'.2.1 Ψ₁) η := by
  intro hq'; rcases hq' with ⟨hα, hβ, hS⟩; rw [isQGKLikeWith_def, isTensorQGKLikeWith_def]
  refine tensorField0_ext fun x v ↦ ?_
  have hs := congrArg (fun T ↦ evalCovTensor0 (T x) v)
    ((isTensorSGKWith_def g _ _ _ _ _).mp ((isSGKWith_def g _ _ _ _).mp hsgk))
  have hSx (u w : TangentSpace I x) : evalCovTensor0 (ricciField g x) ![u, w] =
      α x * g x u w + β x * (η.1 x ![u] * η.1 x ![w]) := by
    rw [hS]; simp only [Pi.add_apply, Pi.smul_apply', evalCovTensor0_add, evalCovTensor0_smul,
      evalCovTensor0_metricField_pair, evalCovTensor0_oneFormTensorBilin, vec2_0, vec2_1]
  rw [hs]; simp only [Pi.add_apply, evalCovTensor0_add, evalCovTensor0_oneFormTensorProd,
    evalCovTensor0_kulkarniNomizuTensor0, evalCovTensor0_metricField_pair,
    evalCovTensor0_oneFormTensorBilin, vec2_0, vec2_1, hSx, smulOneForm_apply,
    SmoothForm.add_toRoughForm, ContinuousAlternatingMap.add_apply]; ring

/-- Second part of Theorem 3.4 (`main.tex:278–281`): if furthermore
`α² Φ + α Ψ + Θ = γ (2 α β Φ + β Ψ)` with `γ ∈ C^∞(M)` strictly positive everywhere, then the
manifold is `QGK_n` with `(Π, γ (2 α β Φ + β Ψ), (1 / √γ) η)`. -/
theorem isQGKWith_of_isSGKWith_of_isQuasiEinsteinWith
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) {α β γ : M → ℝ}
    {η π₁ Φ₁ Ψ₁ Θ₁ : SmoothForm I M ℝ 1} (hq : IsQuasiEinsteinWith g α β η)
    (hsgk : IsSGKWith g π₁ Φ₁ Ψ₁ Θ₁) (hγ : ContMDiff I 𝓘(ℝ, ℝ) ∞ γ)
    (hγ_pos : ∀ x : M, 0 < γ x)
    (hrel : let hq' := (isQuasiEinsteinWith_def g α β η).mp hq
      smulOneForm (fun x ↦ α x ^ 2) (hq'.1.pow 2) Φ₁ + smulOneForm α hq'.1 Ψ₁ + Θ₁ =
        smulOneForm γ hγ
          (smulOneForm (fun x ↦ 2 * α x * β x) ((contMDiff_const.mul hq'.1).mul hq'.2.1) Φ₁ +
            smulOneForm β hq'.2.1 Ψ₁)) :
    let hq' := (isQuasiEinsteinWith_def g α β η).mp hq
    let ω₀ := smulOneForm (fun x ↦ 2 * α x * β x) ((contMDiff_const.mul hq'.1).mul hq'.2.1) Φ₁ +
      smulOneForm β hq'.2.1 Ψ₁
    IsQGKWith g π₁ (smulOneForm γ hγ ω₀)
      (smulOneForm (fun x ↦ (Real.sqrt (γ x))⁻¹)
        (ContMDiff.inv₀
          (fun x ↦ (Real.contDiffAt_sqrt (hγ_pos x).ne').comp_contMDiffAt (hγ x))
          fun x ↦ (Real.sqrt_pos.mpr (hγ_pos x)).ne') η) := by
  have hlike := (isTensorQGKLikeWith_def g _ _ _ _ _).mp ((isQGKLikeWith_def g _ _ _ _).mp
    (isQGKLikeWith_of_isSGKWith_of_isQuasiEinsteinWith g hq hsgk))
  rw [isQGKWith_def, isTensorQGKWith_def]; dsimp only at hrel ⊢; rw [hlike, hrel]
  refine tensorField0_ext fun x v ↦ ?_
  have hsq : (Real.sqrt (γ x))⁻¹ * (Real.sqrt (γ x))⁻¹ = (γ x)⁻¹ := by
    rw [← sq, inv_pow, Real.sq_sqrt (hγ_pos x).le]
  simp only [Pi.add_apply, evalCovTensor0_add, evalCovTensor0_oneFormTensorProd,
    evalCovTensor0_kulkarniNomizuTensor0, evalCovTensor0_oneFormTensorBilin, vec2_0, vec2_1,
    smulOneForm_apply, SmoothForm.add_toRoughForm, ContinuousAlternatingMap.add_apply]
  simp_rw [show ∀ a b : ℝ, (Real.sqrt (γ x))⁻¹ * a * ((Real.sqrt (γ x))⁻¹ * b) =
    (γ x)⁻¹ * (a * b) from fun a b ↦ by rw [← hsq]; ring]; field_simp [(hγ_pos x).ne']; ring

end Theorem34

end

end Papers.arxiv_1504_02535
