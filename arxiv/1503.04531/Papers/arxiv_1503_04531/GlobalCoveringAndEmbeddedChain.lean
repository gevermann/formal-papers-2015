module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. A. Lykov, V. A. Malyshev, "Liouville
   ergodicity of linear multi-particle hamiltonian system with one marked particle velocity
   flips", arXiv:1503.04531, https://arxiv.org/abs/1503.04531. Public domain dedication under CC
   Public Domain (https://creativecommons.org/licenses/publicdomain/), provided without
   warranties. Modifications: formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_1503_04531.Defs
public import Papers.arxiv_1503_04531.LocalCovering
public import Papers.arxiv_1503_04531.MarkovDoeblin

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.Probability.Kernel.RadonNikodym
import Papers.arxiv_1503_04531.ContractionAndClosure
import Papers.arxiv_1503_04531.GlobalCovering
import Papers.arxiv_1503_04531.LiouvilleMeasure
import TauCeti.Geometry.Manifold.Instances.Sphere
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.Measure
import TauCeti.Geometry.Manifold.Sard.Basic
import TauCeti.Geometry.Manifold.Submersion.Basic
import TauCeti.Geometry.Manifold.Submersion.Split
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Measure.Haar.Differentiable
import TauCeti.Probability.Kernel.Composition.Power

/-!
# Zero-Set Equivalence, Assumption `A1)`, and Embedded Chain Ergodicity

This module completes Section 4 (`main.tex:1101-1154`) of `arXiv:1503.04531`:
- **Lemma 7** (`liouvilleMeasure_eq_zero_iff_volume_preimage_eq_zero`,
  `main.tex:1116-1142`): for $m \ge \max(2N - 1, 1)$ covering $\mathcal{M}_h$ from the positive
  orthant $\Omega_m$ (`GlobalCovering.exists_jumpCount_image_posOrthant_eq_energySurface`) and
  every $\psi \in \mathcal{M}_h$, a measurable set $B \subseteq \mathcal{M}_h$ satisfies
  $\pi(B) = 0 \iff \lambda(\{\tau \in \Omega_m \mid J_m^\psi(\tau) \in B\}) = 0$, proved via
  analytic determinant zero-locus nullity, submersion normal forms on regular points, and Sard's
  theorem on critical points.
- **Assumption `A1)`** (`isAssumpA1_embeddedKernel`, `main.tex:1144-1154`): `embeddedKernel`
  satisfies `IsAssumpA1` with respect to `liouvilleMeasure V.1 h` with Radon–Nikodym density
  `embeddedKernelDensity`.
- **Corollary 2 (Embedded Chain Ergodicity)** (`embeddedKernel_ergodic`, `main.tex:1101-1104`):
  uniqueness of `liouvilleMeasure V.1 h` as invariant probability measure and uniform
  total-variation convergence of `(embeddedKernel hV h ρ ^ n) ψ` to `liouvilleMeasure V.1 h`.
-/

public section

open Filter Function Manifold MeasureTheory Measure Metric Module Set Topology
open scoped ContDiff ENNReal InnerProductSpace Manifold Matrix NNReal

namespace Papers.arxiv_1503_04531

noncomputable section

section ZeroSetEquivalence

variable {N : ℕ}

attribute [local instance] finrank_phaseSpace_fact

private lemma jumpEval_add_state [NeZero N] (V : Matrix (Fin N) (Fin N) ℝ)
    (u w : PhaseSpace N) (k : ℕ) (τ : Fin k → ℝ) :
    jumpEval V (u + w) k τ = jumpEval V u k τ + jumpEval V w k τ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [jumpEval_succ, jumpEval_succ, jumpEval_succ, ih (Fin.init τ), map_add]

private lemma jumpEval_smul_state [NeZero N] (V : Matrix (Fin N) (Fin N) ℝ) (r : ℝ)
    (u : PhaseSpace N) (k : ℕ) (τ : Fin k → ℝ) :
    jumpEval V (r • u) k τ = r • jumpEval V u k τ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [jumpEval_succ, jumpEval_succ, ih (Fin.init τ), map_smul]

private lemma jumpInv_add_state [NeZero N] (V : Matrix (Fin N) (Fin N) ℝ)
    (u w : PhaseSpace N) (k : ℕ) (τ : Fin k → ℝ) :
    jumpInv V k τ (u + w) = jumpInv V k τ u + jumpInv V k τ w := by
  induction k generalizing u w with
  | zero => simp [jumpInv_zero]
  | succ k ih =>
    rw [jumpInv_succ, jumpInv_succ, jumpInv_succ, map_add, map_add, ih]

private lemma jumpInv_smul_state [NeZero N] (V : Matrix (Fin N) (Fin N) ℝ) (r : ℝ)
    (u : PhaseSpace N) (k : ℕ) (τ : Fin k → ℝ) :
    jumpInv V k τ (r • u) = r • jumpInv V k τ u := by
  induction k generalizing u with
  | zero => simp [jumpInv_zero]
  | succ k ih =>
    rw [jumpInv_succ, jumpInv_succ, map_smul, map_smul, ih]

private lemma jumpEval_reindex [NeZero N] (V : Matrix (Fin N) (Fin N) ℝ) (ψ : PhaseSpace N)
    {k₁ k₂ : ℕ} (hk : k₁ = k₂) (τ : Fin k₁ → ℝ) :
    jumpEval V ψ k₂ (τ ∘ (finCongr hk).symm) = jumpEval V ψ k₁ τ := by
  subst hk; rfl

private lemma contMDiff_jumpEvalSphere_local [NeZero N] (V : Matrix (Fin N) (Fin N) ℝ)
    (hV : V.PosDef) {h : ℝ} (hh : 0 < h) (ψ : energySurface V h) (k : ℕ) :
    ContMDiff 𝓘(ℝ, Fin k → ℝ) (𝓡 (2 * N - 1)) ∞ (jumpEvalSphere V hV hh ψ k) := by
  have hcoe : ContMDiff 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, PhaseSpace N) ∞
      (fun τ : Fin k → ℝ ↦ energyToSphereCLE hV hh (jumpEval V ψ.1 k τ)) :=
    ((energyToSphereCLE hV hh).contDiff.comp (contDiff_jumpEval V ψ.1 k)).contMDiff
  have hmem : ∀ τ, energyToSphereCLE hV hh (jumpEval V ψ.1 k τ) ∈
      Metric.sphere (0 : PhaseSpace N) 1 := fun τ ↦
    (coe_jumpEvalSphere V hV hh ψ k τ) ▸ (jumpEvalSphere V hV hh ψ k τ).2
  rw [show jumpEvalSphere V hV hh ψ k = Set.codRestrict
      (fun τ ↦ energyToSphereCLE hV hh (jumpEval V ψ.1 k τ))
      (Metric.sphere (0 : PhaseSpace N) 1) hmem from
    funext fun τ ↦ Subtype.ext (coe_jumpEvalSphere V hV hh ψ k τ)]
  exact hcoe.codRestrict_sphere hmem

private lemma exists_posOrthant_surjective_mfderiv_jumpEvalSphere [NeZero N] {V : SymMatrix N}
    (hV : V ∈ Vplus N) {h : ℝ} (hh : 0 < h) (ψ : energySurface V.1 h) {m : ℕ}
    (hm : 2 * N - 1 ≤ m) :
    ∃ τ₀ ∈ posOrthant m,
      Function.Surjective (mfderiv 𝓘(ℝ, Fin m → ℝ) (𝓡 (2 * N - 1))
        (jumpEvalSphere V.1 (posDef_of_mem_Vplus hV) hh ψ m) τ₀) := by
  have hVpos : V.1.PosDef := posDef_of_mem_Vplus hV
  let n : ℕ := 2 * N - 1
  let d : ℕ := m - n
  have hmd : n + d = m := by omega
  obtain ⟨τ', hτ'_pos, hloc⟩ := exists_posOrthant_isLocalDiffeomorphAt_jumpEvalSphere hV hh ψ.2
  let c : Fin d → ℝ := fun _ ↦ 1
  let e : Fin (n + d) ≃ Fin m := finCongr hmd
  let τ₀ : Fin m → ℝ := (Fin.append τ' c) ∘ e.symm
  have hτ₀_pos : τ₀ ∈ posOrthant m := by
    rw [mem_posOrthant_iff] at hτ'_pos ⊢
    intro i
    dsimp only [τ₀, Function.comp_apply]
    refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) (e.symm i)
    · rw [Fin.append_left]; exact hτ'_pos j
    · rw [Fin.append_right]; exact zero_lt_one
  refine ⟨τ₀, hτ₀_pos, ?_⟩
  let ι : (Fin n → ℝ) → (Fin m → ℝ) := fun x ↦ (Fin.append x c) ∘ e.symm
  have hι_diff : ContMDiff 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, Fin m → ℝ) ∞ ι := by
    rw [contMDiff_iff_contDiff]
    refine contDiff_pi.mpr fun i ↦ ?_
    cases h_es : e.symm i using Fin.addCases with
    | left j =>
      have heq : (fun x : Fin n → ℝ ↦ ι x i) = fun x ↦ x j := funext fun x ↦ by
        simp [ι, h_es]
      rw [heq]
      exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j).contDiff
    | right j =>
      have heq : (fun x : Fin n → ℝ ↦ ι x i) = fun _ ↦ c j := funext fun x ↦ by
        simp [ι, h_es]
      rw [heq]
      exact contDiff_const
  let T := energyToSphereCLE hVpos hh
  let M_d : PhaseSpace N →L[ℝ] PhaseSpace N :=
    LinearMap.toContinuousLinearMap
      { toFun := fun φ ↦ T (jumpEval V.1 (T.symm φ) d c)
        map_add' := fun a b ↦ by rw [map_add, jumpEval_add_state, map_add]
        map_smul' := fun r a ↦ by
          rw [map_smul, jumpEval_smul_state, map_smul, RingHom.id_apply] }
  let M_d_inv : PhaseSpace N →L[ℝ] PhaseSpace N :=
    LinearMap.toContinuousLinearMap
      { toFun := fun φ ↦ T (jumpInv V.1 d c (T.symm φ))
        map_add' := fun a b ↦ by rw [map_add, jumpInv_add_state, map_add]
        map_smul' := fun r a ↦ by
          rw [map_smul, jumpInv_smul_state, map_smul, RingHom.id_apply] }
  have hM_norm : ∀ u : Metric.sphere (0 : PhaseSpace N) 1,
      M_d u.1 ∈ Metric.sphere (0 : PhaseSpace N) 1 := fun u ↦ by
    have hsq : ‖M_d u.1‖ ^ 2 = 1 := by
      change ‖T (jumpEval V.1 (T.symm u.1) d c)‖ ^ 2 = 1
      rw [energyToSphereCLE_apply hVpos hh, norm_sq_energyToSphereCLM hVpos hh,
        hamiltonian_jumpEval V.1 hVpos.isHermitian, ← norm_sq_energyToSphereCLM hVpos hh,
        ← energyToSphereCLE_apply hVpos hh, T.apply_symm_apply, mem_sphere_zero_iff_norm.mp u.2,
        one_pow]
    exact mem_sphere_zero_iff_norm.mpr
      ((sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using hsq))
  have hMinv_norm : ∀ u : Metric.sphere (0 : PhaseSpace N) 1,
      M_d_inv u.1 ∈ Metric.sphere (0 : PhaseSpace N) 1 := fun u ↦ by
    have hsq : ‖M_d_inv u.1‖ ^ 2 = 1 := by
      change ‖T (jumpInv V.1 d c (T.symm u.1))‖ ^ 2 = 1
      rw [energyToSphereCLE_apply hVpos hh, norm_sq_energyToSphereCLM hVpos hh,
        hamiltonian_jumpInv V.1 hVpos.isHermitian, ← norm_sq_energyToSphereCLM hVpos hh,
        ← energyToSphereCLE_apply hVpos hh, T.apply_symm_apply, mem_sphere_zero_iff_norm.mp u.2,
        one_pow]
    exact mem_sphere_zero_iff_norm.mpr
      ((sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using hsq))
  let Φ : Metric.sphere (0 : PhaseSpace N) 1 → Metric.sphere (0 : PhaseSpace N) 1 :=
    fun u ↦ ⟨M_d u.1, hM_norm u⟩
  let Φ_inv : Metric.sphere (0 : PhaseSpace N) 1 → Metric.sphere (0 : PhaseSpace N) 1 :=
    fun u ↦ ⟨M_d_inv u.1, hMinv_norm u⟩
  have hΦ_diff : ContMDiff (𝓡 n) (𝓡 n) ∞ Φ :=
    (M_d.contDiff.contMDiff.comp (contMDiff_coe_sphere (m := ∞))).codRestrict_sphere hM_norm
  have hΦinv_diff : ContMDiff (𝓡 n) (𝓡 n) ∞ Φ_inv :=
    (M_d_inv.contDiff.contMDiff.comp (contMDiff_coe_sphere (m := ∞))).codRestrict_sphere hMinv_norm
  have hΦ_right : ∀ u, Φ (Φ_inv u) = u := fun u ↦ Subtype.ext <| by
    change T (jumpEval V.1 (T.symm (T (jumpInv V.1 d c (T.symm u.1)))) d c) = u.1
    rw [T.symm_apply_apply, jumpEval_jumpInv, T.apply_symm_apply]
  have hΦ_left : ∀ u, Φ_inv (Φ u) = u := fun u ↦ Subtype.ext <| by
    change T (jumpInv V.1 d c (T.symm (T (jumpEval V.1 (T.symm u.1) d c)))) = u.1
    rw [T.symm_apply_apply, jumpInv_jumpEval, T.apply_symm_apply]
  have hcomp_eq : jumpEvalSphere V.1 hVpos hh ψ m ∘ ι =
      Φ ∘ jumpEvalSphere V.1 hVpos hh ψ n := by
    funext x
    apply Subtype.ext
    rw [comp_apply, comp_apply, coe_jumpEvalSphere]
    have h_rhs : ((Φ (jumpEvalSphere V.1 hVpos hh ψ n x) :
        Metric.sphere (0 : PhaseSpace N) 1) : PhaseSpace N) =
        T (jumpEval V.1 (T.symm (T (jumpEval V.1 ψ.1 n x))) d c) := by
      change M_d (jumpEvalSphere V.1 hVpos hh ψ n x).1 = _
      rw [coe_jumpEvalSphere]
      rfl
    rw [h_rhs, T.symm_apply_apply]
    congr 1
    exact (jumpEval_reindex V.1 ψ.1 hmd (Fin.append x c)).trans (jumpEval_append V.1 ψ.1 n d x c)
  have hmf_lhs := mfderiv_comp τ'
    ((contMDiff_jumpEvalSphere_local V.1 hVpos hh ψ m).mdifferentiableAt (by simp))
    (hι_diff.mdifferentiableAt (by simp))
  have hmf_rhs := mfderiv_comp τ' (hΦ_diff.mdifferentiableAt (by simp))
    ((contMDiff_jumpEvalSphere_local V.1 hVpos hh ψ n).mdifferentiableAt (by simp))
  have hloc_surj : Function.Surjective
      (mfderiv 𝓘(ℝ, Fin n → ℝ) (𝓡 n) (jumpEvalSphere V.1 hVpos hh ψ n) τ') :=
    (hloc.isInvertible_mfderiv (by simp)).surjective
  have hΦ_surj : Function.Surjective
      (mfderiv (𝓡 n) (𝓡 n) Φ (jumpEvalSphere V.1 hVpos hh ψ n τ')) := by
    have hcomp_id := mfderiv_comp (Φ (jumpEvalSphere V.1 hVpos hh ψ n τ'))
      (hΦ_diff.mdifferentiableAt (by simp)) (hΦinv_diff.mdifferentiableAt (by simp))
    have hid : Φ ∘ Φ_inv = id := funext hΦ_right
    rw [hid, mfderiv_id, hΦ_left] at hcomp_id
    intro v
    refine ⟨mfderiv (𝓡 n) (𝓡 n) Φ_inv (Φ (jumpEvalSphere V.1 hVpos hh ψ n τ')) v, ?_⟩
    exact DFunLike.congr_fun hcomp_id.symm v
  have hsurj_comp : Function.Surjective
      (mfderiv 𝓘(ℝ, Fin n → ℝ) (𝓡 n) (jumpEvalSphere V.1 hVpos hh ψ m ∘ ι) τ') := by
    rw [hcomp_eq, hmf_rhs]
    exact hΦ_surj.comp hloc_surj
  rw [hmf_lhs] at hsurj_comp
  exact Function.Surjective.of_comp hsurj_comp

private lemma exists_linearIndependent_extension_fin [NeZero N] (f₀ : PhaseSpace N)
    (hf₀ : f₀ ≠ 0) {m : ℕ} (v : Fin m → PhaseSpace N)
    (hspan : Submodule.span ℝ (insert f₀ (Set.range v)) = ⊤) :
    ∀ k : ℕ, k ≤ 2 * N - 1 →
      ∃ σ : Fin k → Fin m, LinearIndependent ℝ (Fin.cons f₀ (v ∘ σ))
  | 0, _ => ⟨Fin.elim0, by
      rw [Fintype.linearIndependent_iff]
      intro c hc i
      fin_cases i
      simpa [hf₀] using hc⟩
  | k + 1, hk => by
    obtain ⟨σ', hσ'⟩ := exists_linearIndependent_extension_fin f₀ hf₀ v hspan k (by omega)
    let w : Fin (k + 1) → PhaseSpace N := Fin.cons f₀ (v ∘ σ')
    have hne_top : Submodule.span ℝ (Set.range w) ≠ ⊤ := by
      intro htop
      have hcard := finrank_span_eq_card hσ'
      rw [htop, finrank_top, finrank_phaseSpace_fact.out, Fintype.card_fin] at hcard
      omega
    obtain ⟨j, hj⟩ : ∃ j : Fin m, v j ∉ Submodule.span ℝ (Set.range w) := by
      by_contra hnot
      push Not at hnot
      apply hne_top
      rw [eq_top_iff, ← hspan, Submodule.span_le]
      rintro y (rfl | ⟨j, rfl⟩)
      · exact Submodule.subset_span ⟨0, rfl⟩
      · exact hnot j
    refine ⟨Fin.snoc σ' j, ?_⟩
    have hsnoc : Fin.cons f₀ (v ∘ Fin.snoc σ' j) =
        Fin.snoc (α := fun _ ↦ PhaseSpace N) w (v j) := by
      ext i
      refine Fin.cases rfl (fun a ↦ Fin.lastCases ?_ ?_ a) i
      · simp [Fin.snoc_last]
      · intro b
        simp only [Function.comp_apply, Fin.cons_succ, Fin.snoc_castSucc]
        rw [Fin.succ_castSucc, Fin.snoc_castSucc]
        rfl
    rw [hsnoc, Fintype.linearIndependent_iff]
    intro c hc
    rw [Fin.sum_univ_castSucc, Fin.snoc_last] at hc
    simp_rw [Fin.snoc_castSucc] at hc
    have hclast : c (Fin.last (k + 1)) = 0 := by
      by_contra h0
      have hv_mem : v j ∈ Submodule.span ℝ (Set.range w) := by
        have hsum_eq : v j = -(c (Fin.last (k + 1)))⁻¹ •
            ∑ i : Fin (k + 1), c i.castSucc • w i := by
          have heq : c (Fin.last (k + 1)) • v j = -∑ i : Fin (k + 1), c i.castSucc • w i :=
            eq_neg_of_add_eq_zero_right hc
          calc v j = (c (Fin.last (k + 1)))⁻¹ • (c (Fin.last (k + 1)) • v j) := by
                rw [smul_smul, inv_mul_cancel₀ h0, one_smul]
            _ = (c (Fin.last (k + 1)))⁻¹ • (-∑ i : Fin (k + 1), c i.castSucc • w i) := by
                rw [heq]
            _ = _ := by rw [smul_neg, neg_smul]
        rw [hsum_eq]
        exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ ↦
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
      exact hj hv_mem
    rw [hclast, zero_smul, add_zero] at hc
    have hcast := Fintype.linearIndependent_iff.mp hσ' (fun i ↦ c i.castSucc) hc
    exact Fin.lastCases hclast hcast

private lemma analyticOnNhd_finset_sum_real {α ι : Type*} [NormedAddCommGroup α]
    [NormedSpace ℝ α] {s : Set α} (t : Finset ι) {f : ι → α → ℝ}
    (hf : ∀ i ∈ t, AnalyticOnNhd ℝ (f i) s) :
    AnalyticOnNhd ℝ (fun x ↦ ∑ i ∈ t, f i x) s := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using analyticOnNhd_const
  | @insert a t ha ih =>
    have h1 : AnalyticOnNhd ℝ (f a) s := hf a (Finset.mem_insert_self a t)
    have h2 : AnalyticOnNhd ℝ (fun x ↦ ∑ i ∈ t, f i x) s :=
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    exact h1.add h2

private lemma analyticOnNhd_finset_prod_real {α ι : Type*} [NormedAddCommGroup α]
    [NormedSpace ℝ α] {s : Set α} (t : Finset ι) {f : ι → α → ℝ}
    (hf : ∀ i ∈ t, AnalyticOnNhd ℝ (f i) s) :
    AnalyticOnNhd ℝ (fun x ↦ ∏ i ∈ t, f i x) s := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using analyticOnNhd_const
  | @insert a t ha ih =>
    have h1 : AnalyticOnNhd ℝ (f a) s := hf a (Finset.mem_insert_self a t)
    have h2 : AnalyticOnNhd ℝ (fun x ↦ ∏ i ∈ t, f i x) s :=
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.prod_insert ha]
    exact h1.mul h2

/-- **Lemma 7** (`main.tex:1116-1142`): for $V \in \mathbf{V}^+ \cap
\mathbf{V}_{ind}'$, $h > 0$, $m \ge \max(2N - 1, 1)$ covering $\mathcal{M}_h$ from the positive
orthant $\Omega_m$, $\psi \in \mathcal{M}_h$, and measurable $B \subseteq \mathcal{M}_h$,
$\pi(B) = 0 \iff \lambda((J_m^\psi)^{-1}(B) \cap \Omega_m) = 0$. -/
theorem liouvilleMeasure_eq_zero_iff_volume_preimage_eq_zero [NeZero N] {V : SymMatrix N}
    (hV : V ∈ Vplus N ∩ VindSharp N) {h : ℝ} (hh : 0 < h) {m : ℕ}
    (hm1 : 2 * N - 1 ≤ m)
    (hcov : ∀ φ ∈ energySurface (V : Matrix (Fin N) (Fin N) ℝ) h,
      jumpEval (V : Matrix (Fin N) (Fin N) ℝ) φ m '' posOrthant m =
        energySurface (V : Matrix (Fin N) (Fin N) ℝ) h)
    (ψ : energySurface (V : Matrix (Fin N) (Fin N) ℝ) h)
    {B : Set (energySurface (V : Matrix (Fin N) (Fin N) ℝ) h)} (hB : MeasurableSet B) :
    liouvilleMeasure (V : Matrix (Fin N) (Fin N) ℝ) h B = 0 ↔
      (volume : Measure (Fin m → ℝ))
        {τ ∈ posOrthant m | (⟨jumpEval (V : Matrix (Fin N) (Fin N) ℝ) ψ.1 m τ, by
          rw [mem_energySurface_iff, hamiltonian_jumpEval _
            (posDef_of_mem_Vplus hV.1).isHermitian]
          exact (mem_energySurface_iff _ _ _).mp ψ.2⟩ :
            energySurface (V : Matrix (Fin N) (Fin N) ℝ) h) ∈ B} = 0 := by
  have hN : 1 ≤ N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hVpos : V.1.PosDef := posDef_of_mem_Vplus hV.1
  let n : ℕ := 2 * N - 1
  have : Fact (Module.finrank ℝ (PhaseSpace N) = n + 1) := finrank_phaseSpace_fact
  let Sph := Metric.sphere (0 : PhaseSpace N) 1
  let F : (Fin m → ℝ) → Sph := jumpEvalSphere V.1 hVpos hh ψ m
  let S : Set Sph := (sphereEquivEnergy hVpos hh) ⁻¹' B
  have hS_meas : MeasurableSet S := hB.preimage (sphereEquivEnergy hVpos hh).continuous.measurable
  have hpre_eq : {τ ∈ posOrthant m | (⟨jumpEval V.1 ψ.1 m τ, by
      rw [mem_energySurface_iff, hamiltonian_jumpEval _ hVpos.isHermitian]
      exact (mem_energySurface_iff _ _ _).mp ψ.2⟩ : energySurface V.1 h) ∈ B} =
      posOrthant m ∩ F ⁻¹' S := by
    ext τ
    simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, F, S]
    refine and_congr_right fun _ ↦ ?_
    have heq : (sphereEquivEnergy hVpos hh) (jumpEvalSphere V.1 hVpos hh ψ m τ) =
        ⟨jumpEval V.1 ψ.1 m τ, by
          rw [mem_energySurface_iff, hamiltonian_jumpEval _ hVpos.isHermitian]
          exact (mem_energySurface_iff _ _ _).mp ψ.2⟩ := by
      rw [jumpEvalSphere_def, (sphereEquivEnergy hVpos hh).apply_symm_apply]
    rw [heq]
  rw [hpre_eq]
  have hL_iff : liouvilleMeasure V.1 h B = 0 ↔ TauCeti.IsNullSet (𝓡 n) S := by
    rw [liouvilleMeasure_eq_map_normalizedToSphere hVpos hh,
      Measure.map_apply (sphereEquivEnergy hVpos hh).continuous.measurable hB]
    change normalizedToSphere N S = 0 ↔ _
    rw [normalizedToSphere_def, _root_.smul_apply, smul_eq_mul, mul_eq_zero]
    have hinv_ne : ((volume : Measure (PhaseSpace N)).toSphere Set.univ)⁻¹ ≠ 0 :=
      ENNReal.inv_ne_zero.mpr (toSphere_volume_univ_lt_top N).ne
    simp only [hinv_ne, false_or]
    exact toSphere_eq_zero_iff_isNullSet hS_meas
  rw [hL_iff]
  have hF_smooth : ContMDiff 𝓘(ℝ, Fin m → ℝ) (𝓡 n) ∞ F :=
    contMDiff_jumpEvalSphere_local V.1 hVpos hh ψ m
  let f : (Fin m → ℝ) → PhaseSpace N := fun τ' ↦ (F τ' : PhaseSpace N)
  have hf_eq : f = fun τ' ↦ energyToSphereCLE hVpos hh (jumpEval V.1 ψ.1 m τ') :=
    funext (coe_jumpEvalSphere V.1 hVpos hh ψ m)
  have hf_ana : AnalyticOnNhd ℝ f Set.univ := by
    rw [hf_eq]
    exact ((energyToSphereCLE hVpos hh).toContinuousLinearMap.analyticOnNhd Set.univ).comp
      (analyticOnNhd_jumpEval V.1 ψ.1 m) (mapsTo_univ _ _)
  have hf_diff : ∀ τ, DifferentiableAt ℝ f τ := fun τ ↦
    (hf_ana τ (mem_univ τ)).differentiableAt
  have hF_surj_equiv : ∀ τ : Fin m → ℝ,
      Function.Surjective (mfderiv 𝓘(ℝ, Fin m → ℝ) (𝓡 n) F τ) ↔
        Submodule.span ℝ (insert (f τ)
          (Set.range fun j : Fin m ↦ fderiv ℝ f τ (Pi.single j 1))) = ⊤ := fun τ ↦ by
    have hnorm1 : ∀ τ' : Fin m → ℝ, ⟪f τ', f τ'⟫_ℝ = 1 := fun τ' ↦ by
      rw [real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp (F τ').2, one_pow]
    have hderiv_orth : ∀ u, ⟪f τ, fderiv ℝ f τ u⟫_ℝ = 0 := fun u ↦ by
      have h0 := HasFDerivAt.unique
        (((hf_diff τ).hasFDerivAt.inner ℝ (hf_diff τ).hasFDerivAt).congr_of_eventuallyEq
          (Eventually.of_forall fun τ' ↦ (hnorm1 τ').symm)) (hasFDerivAt_const (𝕜 := ℝ) (1 : ℝ) τ)
      have hu := congrArg (· u) h0
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        fderivInnerCLM_apply, _root_.zero_apply] at hu
      linarith [real_inner_comm (fderiv ℝ f τ u) (f τ)]
    have hchain := mfderiv_comp τ ((contMDiff_coe_sphere (m := 1)).mdifferentiableAt one_ne_zero)
      (hF_smooth.mdifferentiableAt (by simp))
    have hchain_eval : ∀ u : TangentSpace 𝓘(ℝ, Fin m → ℝ) τ,
        mvfderiv (𝓡 n) ((↑) : Sph → PhaseSpace N) (F τ)
          (mfderiv 𝓘(ℝ, Fin m → ℝ) (𝓡 n) F τ u) =
          fderiv ℝ f τ (NormedSpace.fromTangentSpace τ u) := fun u ↦ by
      rw [mvfderiv_apply_eq_mfderiv_apply]
      have h1 := congrArg (· u) hchain
      simp only [ContinuousLinearMap.coe_comp, Function.comp_apply] at h1
      rw [← h1]
      have hf_eq' : ((↑) : Sph → PhaseSpace N) ∘ F = f := rfl
      rw [hf_eq', ← mvfderiv_apply_eq_mfderiv_apply, TauCeti.mvfderiv_eq_fderiv_apply,
        NormedSpace.fromTangentSpace_apply]
    let S_span : Submodule ℝ (PhaseSpace N) :=
      Submodule.span ℝ (insert (f τ) (Set.range fun j : Fin m ↦ fderiv ℝ f τ (Pi.single j 1)))
    have hspan_deriv : ∀ u : Fin m → ℝ, fderiv ℝ f τ u ∈ S_span := fun u ↦ by
      have hu_sum : u = ∑ j : Fin m, u j • Pi.single j (1 : ℝ) := by
        ext k; simp [Finset.sum_apply, Pi.single_apply]
      rw [hu_sum, _root_.map_sum]
      refine Submodule.sum_mem _ fun j _ ↦ ?_
      rw [map_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr ⟨j, rfl⟩))
    have hspan_ex : ∀ y ∈ Submodule.span ℝ (Set.range fun j : Fin m ↦ fderiv ℝ f τ (Pi.single j 1)),
        ∃ u : Fin m → ℝ, y = fderiv ℝ f τ u := by
      intro y hy_mem
      induction hy_mem using Submodule.span_induction with
      | mem _ hx => obtain ⟨j, rfl⟩ := hx; exact ⟨Pi.single j 1, rfl⟩
      | zero => exact ⟨0, (map_zero _).symm⟩
      | add _ _ _ _ ih1 ih2 =>
        obtain ⟨u₁, rfl⟩ := ih1; obtain ⟨u₂, rfl⟩ := ih2; exact ⟨u₁ + u₂, (map_add _ _ _).symm⟩
      | smul c _ _ ih =>
        obtain ⟨u₁, rfl⟩ := ih; exact ⟨c • u₁, (map_smul _ _ _).symm⟩
    have hrng_val : (mvfderiv (𝓡 n) ((↑) : Sph → PhaseSpace N) (F τ)).range = (ℝ ∙ f τ)ᗮ :=
      range_mvfderiv_subtypeVal (n := n) (F τ)
    constructor
    · intro hsurj
      rw [eq_top_iff]
      intro z _
      let x := (ℝ ∙ f τ).starProjection z
      let y := z - x
      have hx_mem : x ∈ ℝ ∙ f τ := by
        dsimp only [x]
        rw [Submodule.starProjection_apply]
        exact SetLike.coe_mem _
      have hy_mem : y ∈ (ℝ ∙ f τ)ᗮ := Submodule.sub_starProjection_mem_orthogonal z
      rw [← hrng_val] at hy_mem
      obtain ⟨w, hw⟩ := hy_mem
      have hw' : mvfderiv (𝓡 n) ((↑) : Sph → PhaseSpace N) (F τ) w = y := hw
      obtain ⟨u, hu⟩ := hsurj w
      have hy_eq : y = fderiv ℝ f τ (NormedSpace.fromTangentSpace τ u) := by
        rw [← hw', ← hu, hchain_eval u]
      have hz_eq : z = x + y := by simp [y]
      have hx_span : x ∈ S_span :=
        (Submodule.span_mono (singleton_subset_iff.mpr (Or.inl rfl))) hx_mem
      rw [hz_eq]
      exact S_span.add_mem hx_span (hy_eq ▸ hspan_deriv (NormedSpace.fromTangentSpace τ u))
    · intro htop w
      let z := mvfderiv (𝓡 n) ((↑) : Sph → PhaseSpace N) (F τ) w
      have hz_orth : ⟪f τ, z⟫_ℝ = 0 := by
        have hz_mem : z ∈ (mvfderiv (𝓡 n) ((↑) : Sph → PhaseSpace N) (F τ)).range := ⟨w, rfl⟩
        rw [hrng_val] at hz_mem
        exact (Submodule.mem_orthogonal_singleton_iff_inner_right.mp hz_mem)
      have hz_span : z ∈ S_span := by
        have hmem : z ∈ (⊤ : Submodule ℝ (PhaseSpace N)) := trivial
        have htop' : S_span = ⊤ := htop
        rwa [← htop'] at hmem
      rw [Submodule.mem_span_insert] at hz_span
      obtain ⟨a, y, hy_mem, hz_eq⟩ := hz_span
      obtain ⟨u, rfl⟩ := hspan_ex y hy_mem
      have ha0 : a = 0 := by
        have hip := congrArg (⟪f τ, ·⟫_ℝ) hz_eq
        rw [hz_orth, inner_add_right, inner_smul_right, hnorm1 τ, hderiv_orth u, mul_one,
          add_zero] at hip
        exact hip.symm
      let u' : TangentSpace 𝓘(ℝ, Fin m → ℝ) τ := (NormedSpace.fromTangentSpace τ).symm u
      have hu'_eq : NormedSpace.fromTangentSpace τ u' = u :=
        (NormedSpace.fromTangentSpace τ).apply_symm_apply u
      rw [ha0, zero_smul, zero_add, ← hu'_eq, ← hchain_eval u'] at hz_eq
      exact ⟨u', (injective_mvfderiv_subtypeVal_sphere (n := n) (F τ) hz_eq).symm⟩
  let A_cr : Set (Fin m → ℝ) :=
    {τ ∈ posOrthant m | ¬ Function.Surjective (mfderiv 𝓘(ℝ, Fin m → ℝ) (𝓡 n) F τ)}
  have hA_cr_vol : (volume : Measure (Fin m → ℝ)) A_cr = 0 := by
    obtain ⟨τ₀, _, hτ₀_surj⟩ := exists_posOrthant_surjective_mfderiv_jumpEvalSphere hV.1 hh ψ hm1
    have hτ₀_span := (hF_surj_equiv τ₀).mp hτ₀_surj
    have hf₀_ne : f τ₀ ≠ 0 := norm_ne_zero_iff.mp
      ((mem_sphere_zero_iff_norm.mp (F τ₀).2).trans_ne one_ne_zero)
    obtain ⟨σ, hσ_indep⟩ := exists_linearIndependent_extension_fin (f τ₀) hf₀_ne
      (fun j ↦ fderiv ℝ f τ₀ (Pi.single j 1)) hτ₀_span n le_rfl
    let eCoord : Fin (n + 1) ≃ (Fin N ⊕ Fin N) :=
      (finCongr (show n + 1 = Fintype.card (Fin N ⊕ Fin N) by
        simp only [n, Fintype.card_sum, Fintype.card_fin]; omega)).trans
        (Fintype.equivFin (Fin N ⊕ Fin N)).symm
    let vCol : (Fin m → ℝ) → Fin (n + 1) → PhaseSpace N := fun τ ↦
      Fin.cons (f τ) (fun j ↦ fderiv ℝ f τ (Pi.single (σ j) 1))
    let M : (Fin m → ℝ) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := fun τ i k ↦
      EuclideanSpace.proj (eCoord i) (vCol τ k)
    have hM_entry_ana : ∀ i k, AnalyticOnNhd ℝ (fun τ ↦ M τ i k) Set.univ := fun i k ↦ by
      refine (EuclideanSpace.proj (eCoord i) : PhaseSpace N →L[ℝ] ℝ).analyticOnNhd Set.univ
        |>.comp ?_ (mapsTo_univ _ _)
      refine Fin.cases hf_ana (fun j ↦ ?_) k
      exact (ContinuousLinearMap.apply ℝ (PhaseSpace N) (Pi.single (σ j) 1)).analyticOnNhd Set.univ
        |>.comp hf_ana.fderiv (mapsTo_univ _ _)
    have hM_det_ana : AnalyticOnNhd ℝ (fun τ ↦ (M τ).det) Set.univ := by
      simp_rw [Matrix.det_apply']
      refine analyticOnNhd_finset_sum_real Finset.univ fun π _ ↦ ?_
      exact analyticOnNhd_const.mul (analyticOnNhd_finset_prod_real Finset.univ
        fun i _ ↦ hM_entry_ana (π i) i)
    have hmulVec_zero_iff : ∀ τ (c : Fin (n + 1) → ℝ),
        (M τ) *ᵥ c = 0 ↔ ∑ k : Fin (n + 1), c k • vCol τ k = 0 := fun τ c ↦ by
      constructor
      · intro hmv
        apply PiLp.ext
        intro a
        have hia := congrFun hmv (eCoord.symm a)
        simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, M, eCoord.apply_symm_apply] at hia
        have hproj : (∑ k : Fin (n + 1), c k • vCol τ k).ofLp a =
            ∑ k : Fin (n + 1), (EuclideanSpace.proj a) (vCol τ k) * c k := by
          rw [show (∑ k : Fin (n + 1), c k • vCol τ k).ofLp a =
              EuclideanSpace.proj a (∑ k : Fin (n + 1), c k • vCol τ k) from rfl,
            _root_.map_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [map_smul, smul_eq_mul, mul_comm]
        rw [hproj, WithLp.ofLp_zero]
        exact hia
      · intro hsum
        ext i
        have hia := congrArg (EuclideanSpace.proj (eCoord i)) hsum
        simp only [_root_.map_sum, map_smul, map_zero, smul_eq_mul] at hia
        simpa [Matrix.mulVec, dotProduct, M, mul_comm] using hia
    have hdet_τ₀ : (M τ₀).det ≠ 0 := by
      intro hdet0
      obtain ⟨c, hc_ne, hc_mv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
      exact hc_ne (funext (Fintype.linearIndependent_iff.mp hσ_indep c
        ((hmulVec_zero_iff τ₀ c).mp hc_mv)))
    have hA_sub : A_cr ⊆ {τ : Fin m → ℝ | (M τ).det = 0} := fun τ hτ ↦ by
      by_contra hdet_ne
      have hv_indep : LinearIndependent ℝ (vCol τ) := by
        rw [Fintype.linearIndependent_iff]
        intro c hc
        by_contra hc_ne
        exact hdet_ne (Matrix.exists_mulVec_eq_zero_iff.mp
          ⟨c, fun h0 ↦ hc_ne (congrFun h0), (hmulVec_zero_iff τ c).mpr hc⟩)
      have hcard : Module.finrank ℝ (Submodule.span ℝ (Set.range (vCol τ))) =
          Module.finrank ℝ (PhaseSpace N) := by
        rw [finrank_span_eq_card hv_indep, Fintype.card_fin, finrank_phaseSpace_fact.out]
      have hv_top : Submodule.span ℝ (Set.range (vCol τ)) = ⊤ :=
        Submodule.eq_top_of_finrank_eq hcard
      have hrng_sub : Set.range (vCol τ) ⊆
          insert (f τ) (Set.range fun j : Fin m ↦ fderiv ℝ f τ (Pi.single j 1)) := by
        rintro _ ⟨k, rfl⟩
        refine Fin.cases (Or.inl rfl) (fun j ↦ Or.inr ⟨σ j, rfl⟩) k
      have hspan_top : Submodule.span ℝ
          (insert (f τ) (Set.range fun j : Fin m ↦ fderiv ℝ f τ (Pi.single j 1))) = ⊤ :=
        eq_top_iff.mpr (hv_top ▸ Submodule.span_mono hrng_sub)
      exact hτ.2 ((hF_surj_equiv τ).mpr hspan_top)
    exact measure_mono_null hA_sub
      (volume_zeroSet_eq_zero_of_analyticOnNhd hM_det_ana ⟨τ₀, hdet_τ₀⟩)
  let U_reg : Set (Fin m → ℝ) :=
    {τ ∈ posOrthant m | Function.Surjective (mfderiv 𝓘(ℝ, Fin m → ℝ) (𝓡 n) F τ)}
  have hpos_split : posOrthant m = A_cr ∪ U_reg := by
    ext τ
    simp only [mem_union, mem_ofPred_eq, A_cr, U_reg]
    tauto
  let hsub (p : {τ : Fin m → ℝ // τ ∈ U_reg}) :=
    hF_smooth.contMDiffOn.isSubmersionAtOfComplement_of_surjective_mfderiv isOpen_univ
      (mem_univ p.1) (by simp) p.2.2
  obtain ⟨C, hC_cnt, hC_cov⟩ := TopologicalSpace.isOpen_iUnion_countable
    (fun p : {τ : Fin m → ℝ // τ ∈ U_reg} ↦ (hsub p).domChart.source)
    (fun p ↦ (hsub p).domChart.open_source)
  let D (p : {τ : Fin m → ℝ // τ ∈ U_reg}) : Set (Fin m → ℝ) :=
    posOrthant m ∩ (hsub p).domChart.source
  have hD_sub : ∀ p, D p ⊆ U_reg := fun p y hy ↦
    ⟨hy.1, (hsub p).surjective_mfderiv_of_mem (by simp) hy.2⟩
  have hU_reg_cov : U_reg = ⋃ p ∈ C, D p := by
    refine Subset.antisymm (fun y hy ↦ ?_) (iUnion₂_subset fun p _ ↦ hD_sub p)
    have hy_in : y ∈ ⋃ p : {τ : Fin m → ℝ // τ ∈ U_reg}, (hsub p).domChart.source :=
      mem_iUnion.mpr ⟨⟨y, hy⟩, (hsub ⟨y, hy⟩).mem_domChart_source⟩
    rw [← hC_cov] at hy_in
    obtain ⟨p, hpC, hyp⟩ := mem_iUnion₂.mp hy_in
    exact mem_iUnion₂.mpr ⟨p, hpC, hy.1, hyp⟩
  let E_n := EuclideanSpace ℝ (Fin n)
  let F_d := Fin (Module.finrank ℝ (Fin m → ℝ) - Module.finrank ℝ E_n) → ℝ
  let Φ (p : {τ : Fin m → ℝ // τ ∈ U_reg}) : (Fin m → ℝ) → E_n × F_d :=
    fun y ↦ (hsub p).equiv ((hsub p).domChart y)
  let Φ_inv (p : {τ : Fin m → ℝ // τ ∈ U_reg}) : E_n × F_d → (Fin m → ℝ) :=
    fun z ↦ (hsub p).domChart.symm ((hsub p).equiv.symm z)
  have hchart_step : ∀ (p : {τ : Fin m → ℝ // τ ∈ U_reg}),
      IsOpen (D p) ∧
      DifferentiableOn ℝ (Φ p) (D p) ∧
      DifferentiableOn ℝ (Φ_inv p) (Φ p '' D p) ∧
      IsOpen (Φ p '' D p) ∧
      (Φ p '' (D p ∩ F ⁻¹' S) =
        (Φ p '' D p) ∩ Prod.fst ⁻¹' ((hsub p).codChart '' (S ∩ F '' D p))) ∧
      (D p ∩ F ⁻¹' S = Φ_inv p '' (Φ p '' (D p ∩ F ⁻¹' S))) ∧
      ((hsub p).codChart '' (S ∩ F '' D p) ⊆
        (hsub p).codChart '' (S ∩ (hsub p).codChart.source)) ∧
      (S ∩ F '' D p ⊆ (hsub p).codChart.source) := fun p ↦ by
    have hD_open : IsOpen (D p) := (isOpen_posOrthant m).inter (hsub p).domChart.open_source
    have hdom_diff : DifferentiableOn ℝ ((hsub p).domChart : (Fin m → ℝ) → (Fin m → ℝ))
        (hsub p).domChart.source := by
      have hc := (contMDiffOn_iff_contDiffOn.mp
        ((hsub p).domChart.contMDiffOn_extend (hsub p).domChart_mem_maximalAtlas)).differentiableOn
        (by simp)
      exact hc.congr fun y _ ↦ rfl
    have hΦ_diff : DifferentiableOn ℝ (Φ p) (D p) :=
      ((hsub p).equiv.toContinuousLinearMap.differentiable.comp_differentiableOn hdom_diff).mono
        inter_subset_right
    have hdom_symm_diff : DifferentiableOn ℝ ((hsub p).domChart.symm : (Fin m → ℝ) → (Fin m → ℝ))
        (hsub p).domChart.target := by
      have hc := (contMDiffOn_iff_contDiffOn.mp
        ((contMDiffOn_extend_symm (hsub p).domChart_mem_maximalAtlas).mono
          fun y hy ↦ ⟨y, hy, rfl⟩)).differentiableOn (by simp)
      exact hc.congr fun y _ ↦ rfl
    have hΦ_img_sub : Φ p '' D p ⊆ (hsub p).equiv '' (hsub p).domChart.target := by
      rintro z ⟨y, hy, rfl⟩
      exact ⟨(hsub p).domChart y, (hsub p).domChart.map_source hy.2, rfl⟩
    have hΦ_inv_diff : DifferentiableOn ℝ (Φ_inv p) (Φ p '' D p) :=
      (hdom_symm_diff.comp (hsub p).equiv.symm.differentiable.differentiableOn
        (fun z hz ↦ by
          obtain ⟨w, hw, hwz⟩ := hΦ_img_sub hz
          simpa [← hwz] using hw))
    have hΦ_eq_set : Φ p '' D p =
        ((hsub p).equiv.symm ⁻¹' (hsub p).domChart.target) ∩ Φ_inv p ⁻¹' D p := by
      ext z
      simp only [mem_image, mem_inter_iff, mem_preimage]
      constructor
      · rintro ⟨y, hy, rfl⟩
        refine ⟨?_, ?_⟩
        · simpa [Φ] using (hsub p).domChart.map_source hy.2
        · simpa [Φ, Φ_inv, (hsub p).domChart.left_inv hy.2] using hy
      · rintro ⟨hz1, hz2⟩
        refine ⟨Φ_inv p z, hz2, ?_⟩
        simp only [Φ, Φ_inv, (hsub p).domChart.right_inv hz1,
          ContinuousLinearEquiv.apply_symm_apply]
    have hΦ_open : IsOpen (Φ p '' D p) := by
      rw [hΦ_eq_set]
      have hO₁ : IsOpen ((hsub p).equiv.symm ⁻¹' (hsub p).domChart.target) :=
        (hsub p).domChart.open_target.preimage (hsub p).equiv.symm.continuous
      have hcont : ContinuousOn (Φ_inv p) ((hsub p).equiv.symm ⁻¹' (hsub p).domChart.target) :=
        (hsub p).domChart.continuousOn_symm.comp (hsub p).equiv.symm.continuous.continuousOn
          fun _ hz ↦ hz
      exact hcont.isOpen_inter_preimage hO₁ hD_open
    have hΦ_fst : ∀ y ∈ D p, (Φ p y).1 = (hsub p).codChart (F y) := fun y hy ↦ by
      have h1 := (hsub p).codChart_extend_apply hy.2
      change (hsub p).codChart (F y) =
          (hsub p).projection ((hsub p).domChart.extend 𝓘(ℝ, Fin m → ℝ) y) at h1
      rw [h1]
      exact ((hsub p).projection_apply ((hsub p).domChart.extend 𝓘(ℝ, Fin m → ℝ) y)).symm
    have hF_src : F '' D p ⊆ (hsub p).codChart.source := by
      rintro _ ⟨y, hy, rfl⟩
      exact (hsub p).source_subset_preimage_source hy.2
    have hset_rel : Φ p '' (D p ∩ F ⁻¹' S) =
        (Φ p '' D p) ∩ Prod.fst ⁻¹' ((hsub p).codChart '' (S ∩ F '' D p)) := by
      ext z
      simp only [mem_image, mem_inter_iff, mem_preimage]
      constructor
      · rintro ⟨y, ⟨hyD, hyS⟩, rfl⟩
        exact ⟨⟨y, hyD, rfl⟩, ⟨F y, ⟨hyS, y, hyD, rfl⟩, (hΦ_fst y hyD).symm⟩⟩
      · rintro ⟨⟨y, hyD, rfl⟩, ⟨w, ⟨hwS, y', hy'D, rfl⟩, hweq⟩⟩
        have hFy : F y ∈ (hsub p).codChart.source := hF_src ⟨y, hyD, rfl⟩
        have hFy' : F y' ∈ (hsub p).codChart.source := hF_src ⟨y', hy'D, rfl⟩
        rw [hΦ_fst y hyD] at hweq
        have heqF : F y' = F y := (hsub p).codChart.injOn hFy' hFy hweq
        exact ⟨y, ⟨hyD, heqF ▸ hwS⟩, rfl⟩
    have hinv_eq : D p ∩ F ⁻¹' S = Φ_inv p '' (Φ p '' (D p ∩ F ⁻¹' S)) := by
      ext y
      simp only [mem_image, mem_inter_iff, mem_preimage]
      constructor
      · intro hy
        refine ⟨Φ p y, ⟨y, hy, rfl⟩, ?_⟩
        simp only [Φ, Φ_inv, ContinuousLinearEquiv.symm_apply_apply,
          (hsub p).domChart.left_inv hy.1.2]
      · rintro ⟨_, ⟨y', hy', rfl⟩, rfl⟩
        simpa [Φ, Φ_inv, (hsub p).domChart.left_inv hy'.1.2] using hy'
    exact ⟨hD_open, hΦ_diff, hΦ_inv_diff, hΦ_open, hset_rel, hinv_eq,
      image_mono (inter_subset_inter_right S hF_src), inter_subset_right.trans hF_src⟩
  have hdim_le₁ : Module.finrank ℝ (Fin m → ℝ) ≤ Module.finrank ℝ (E_n × F_d) := by
    simp only [Module.finrank_prod, Module.finrank_fin_fun, finrank_euclideanSpace_fin, E_n, F_d]
    omega
  have hdim_le₂ : Module.finrank ℝ (E_n × F_d) ≤ Module.finrank ℝ (Fin m → ℝ) := by
    simp only [Module.finrank_prod, Module.finrank_fin_fun, finrank_euclideanSpace_fin, E_n, F_d]
    omega
  have : (volume : Measure (E_n × F_d)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    exact Measure.prod.instIsAddHaarMeasure volume volume
  constructor
  · intro hS_null
    rw [hpos_split, union_inter_distrib_right, hU_reg_cov, iUnion₂_inter]
    refine measure_union_null (measure_mono_null inter_subset_left hA_cr_vol) ?_
    have := hC_cnt.to_subtype
    rw [biUnion_eq_iUnion]
    refine measure_iUnion_null fun ⟨p, _⟩ ↦ ?_
    rcases hchart_step p with ⟨_, _, hΦ_inv_diff, _, hset_rel, hinv_eq, hsub_img, _⟩
    have hcod_null : (volume : Measure E_n)
        ((hsub p).codChart '' (S ∩ (hsub p).codChart.source)) = 0 :=
      (volume_chart_image_eq_zero_iff_isNullSet (hsub p).codChart_mem_maximalAtlas
        inter_subset_right).mpr (hS_null.mono inter_subset_left)
    have hfst_null : (volume : Measure (E_n × F_d))
        (Prod.fst ⁻¹' ((hsub p).codChart '' (S ∩ F '' D p))) = 0 := by
      rw [Measure.volume_eq_prod]
      have hpre_prod : (Prod.fst : E_n × F_d → E_n) ⁻¹' ((hsub p).codChart '' (S ∩ F '' D p)) =
          ((hsub p).codChart '' (S ∩ F '' D p)) ×ˢ (Set.univ : Set F_d) := by
        ext z; simp
      rw [hpre_prod, Measure.prod_prod, measure_mono_null hsub_img hcod_null, zero_mul]
    have hΦ_null : (volume : Measure (E_n × F_d)) (Φ p '' (D p ∩ F ⁻¹' S)) = 0 := by
      rw [hset_rel]
      exact measure_mono_null inter_subset_right hfst_null
    rw [hinv_eq]
    exact (hΦ_inv_diff.mono (image_mono inter_subset_left)).addHaar_image_eq_zero
      volume volume hdim_le₂ hΦ_null
  · intro hpre_null
    by_contra hnot_null
    have hcrit_null : TauCeti.IsNullSet (𝓡 n) (F '' A_cr) := by
      have hSard := hF_smooth.isNullSet_image_criticalPoints (by simp)
      refine hSard.mono (image_mono fun τ hτ ↦ ?_)
      change ¬ TauCeti.IsRegularPoint 𝓘(ℝ, Fin m → ℝ) (𝓡 n) F τ
      rw [TauCeti.isRegularPoint_iff]
      exact hτ.2
    have hF_univ : F '' posOrthant m = Set.univ := by
      refine eq_univ_iff_forall.mpr fun u ↦ ?_
      have hmem : (sphereEquivEnergy hVpos hh u).1 ∈
          jumpEval V.1 ψ.1 m '' posOrthant m :=
        (hcov ψ.1 ψ.2).symm ▸ (sphereEquivEnergy hVpos hh u).2
      obtain ⟨τ, hτ_pos, hτ_eq⟩ := hmem
      refine ⟨τ, hτ_pos, ?_⟩
      apply Subtype.ext
      rw [coe_jumpEvalSphere, hτ_eq, coe_sphereEquivEnergy_apply,
        (energyToSphereCLE hVpos hh).apply_symm_apply]
    have hS_cov : S ⊆ F '' A_cr ∪ ⋃ p ∈ C, (S ∩ F '' D p) := by
      intro y hyS
      have hy_im : y ∈ F '' posOrthant m := hF_univ.symm ▸ mem_univ y
      obtain ⟨τ, hτ, rfl⟩ := hy_im
      rw [hpos_split] at hτ
      rcases hτ with hτ | hτ
      · exact Or.inl ⟨τ, hτ, rfl⟩
      · rw [hU_reg_cov] at hτ
        obtain ⟨p, hpC, hpD⟩ := mem_iUnion₂.mp hτ
        exact Or.inr (mem_iUnion₂.mpr ⟨p, hpC, hyS, τ, hpD, rfl⟩)
    have hex_p : ∃ p ∈ C, ¬ TauCeti.IsNullSet (𝓡 n) (S ∩ F '' D p) := by
      by_contra hnone
      push Not at hnone
      exact hnot_null ((hcrit_null.union (TauCeti.IsNullSet.biUnion hC_cnt hnone)).mono hS_cov)
    obtain ⟨p, _, hp_not_null⟩ := hex_p
    rcases hchart_step p with ⟨_, hΦ_diff, _, hΦ_open, hset_rel, _, _, hS₁_src⟩
    let S₁ := S ∩ F '' D p
    have hS₁_pos : 0 < (volume : Measure E_n) ((hsub p).codChart '' S₁) := by
      refine pos_iff_ne_zero.mpr fun h0 ↦ hp_not_null ?_
      exact (volume_chart_image_eq_zero_iff_isNullSet (hsub p).codChart_mem_maximalAtlas
        hS₁_src).mp h0
    obtain ⟨B₁, hB₁_cnt, _, hB₁_basis⟩ := TopologicalSpace.exists_countable_basis E_n
    obtain ⟨B₂, hB₂_cnt, _, hB₂_basis⟩ := TopologicalSpace.exists_countable_basis F_d
    let Boxes : Set (Set E_n × Set F_d) :=
      {q ∈ B₁ ×ˢ B₂ | q.1 ×ˢ q.2 ⊆ Φ p '' D p ∧ q.2.Nonempty}
    have hBoxes_cnt : Boxes.Countable := (hB₁_cnt.prod hB₂_cnt).mono fun _ hq ↦ hq.1
    have hS₁_cov : (hsub p).codChart '' S₁ ⊆ ⋃ q ∈ Boxes, q.1 := by
      rintro u ⟨y, ⟨_, ⟨τ, hτD, rfl⟩⟩, rfl⟩
      have hΦτ : Φ p τ ∈ Φ p '' D p := ⟨τ, hτD, rfl⟩
      obtain ⟨W₁, hW₁, W₂, hW₂, hW_sub⟩ := mem_nhds_prod_iff.mp (hΦ_open.mem_nhds hΦτ)
      obtain ⟨U, hUB₁, hU_mem, hUW₁⟩ := hB₁_basis.mem_nhds_iff.mp hW₁
      obtain ⟨V', hVB₂, hV_mem, hVW₂⟩ := hB₂_basis.mem_nhds_iff.mp hW₂
      refine mem_iUnion₂.mpr ⟨(U, V'), ⟨⟨hUB₁, hVB₂⟩, (prod_mono hUW₁ hVW₂).trans hW_sub,
        ⟨(Φ p τ).2, hV_mem⟩⟩, ?_⟩
      have hfst : (Φ p τ).1 = (hsub p).codChart (F τ) := by
        have h1 := (hsub p).codChart_extend_apply hτD.2
        change (hsub p).codChart (F τ) =
            (hsub p).projection ((hsub p).domChart.extend 𝓘(ℝ, Fin m → ℝ) τ) at h1
        rw [h1]
        exact ((hsub p).projection_apply ((hsub p).domChart.extend 𝓘(ℝ, Fin m → ℝ) τ)).symm
      rwa [← hfst]
    obtain ⟨⟨U, V'⟩, ⟨⟨_, hVB₂⟩, hUV_sub, hV_ne⟩, hU_pos⟩ :
        ∃ q ∈ Boxes, 0 < (volume : Measure E_n) ((hsub p).codChart '' S₁ ∩ q.1) := by
      by_contra hnone
      push Not at hnone
      have h0 : (volume : Measure E_n) ((hsub p).codChart '' S₁) = 0 := by
        have hinter : (hsub p).codChart '' S₁ = ⋃ q ∈ Boxes, ((hsub p).codChart '' S₁ ∩ q.1) := by
          rw [← inter_iUnion₂]
          exact (inter_eq_left.mpr hS₁_cov).symm
        rw [hinter]
        have := hBoxes_cnt.to_subtype
        rw [biUnion_eq_iUnion]
        exact measure_iUnion_null fun ⟨q, hq⟩ ↦ nonpos_iff_eq_zero.mp (hnone q hq)
      exact hS₁_pos.ne' h0
    have hV_pos : 0 < (volume : Measure F_d) V' :=
      (hB₂_basis.isOpen hVB₂).measure_pos volume hV_ne
    have hbox_sub : ((hsub p).codChart '' S₁ ∩ U) ×ˢ V' ⊆ Φ p '' (D p ∩ F ⁻¹' S) := by
      rw [hset_rel]
      rintro ⟨u, v⟩ ⟨⟨hu1, hu2⟩, hv⟩
      exact ⟨hUV_sub ⟨hu2, hv⟩, hu1⟩
    have hΦ_pos : 0 < (volume : Measure (E_n × F_d)) (Φ p '' (D p ∩ F ⁻¹' S)) := by
      refine lt_of_lt_of_le ?_ (measure_mono hbox_sub)
      rw [Measure.volume_eq_prod, Measure.prod_prod]
      exact ENNReal.mul_pos hU_pos.ne' hV_pos.ne'
    have hDp_null : (volume : Measure (Fin m → ℝ)) (D p ∩ F ⁻¹' S) = 0 :=
      measure_mono_null (inter_subset_inter_left _ (hD_sub p |>.trans fun _ h ↦ h.1)) hpre_null
    exact hΦ_pos.ne' ((hΦ_diff.mono inter_subset_left).addHaar_image_eq_zero
      volume volume hdim_le₁ hDp_null)

end ZeroSetEquivalence

section AssumptionA1AndErgodicity

variable {N : ℕ}

/-- Law of the `m`-step iterate of `embeddedKernel` evaluated via `Measure.pi (fun _ ↦ tauLaw ρ)`
(`main.tex:1118-1122`). -/
theorem embeddedKernel_pow_apply_eq [NeZero N] {V : Matrix (Fin N) (Fin N) ℝ} (hV : V.PosDef)
    (h : ℝ) {ρ : ℝ → ℝ} (hρ : IsInterFlipDensity ρ) :
    ∀ (m : ℕ) (ψ : energySurface V h) {B : Set (energySurface V h)}, MeasurableSet B →
      ((embeddedKernel hV h ρ ^ m) ψ) B =
        (Measure.pi fun _ : Fin m ↦ tauLaw ρ)
          {τ : Fin m → ℝ | (⟨jumpEval V ψ.1 m τ, by
            rw [mem_energySurface_iff, hamiltonian_jumpEval V hV.isHermitian]
            exact (mem_energySurface_iff V h ψ.1).mp ψ.2⟩ : energySurface V h) ∈ B}
  | 0, ψ, B, hB => by
    have : ∀ _ : Fin 0, IsProbabilityMeasure (tauLaw ρ) := fun _ ↦ isProbabilityMeasure_tauLaw hρ
    rw [pow_zero, ProbabilityTheory.Kernel.one_def, ProbabilityTheory.Kernel.id_apply,
      Measure.dirac_apply' _ hB]
    by_cases hψ : ψ ∈ B
    · have huniv : {τ : Fin 0 → ℝ | (⟨jumpEval V ψ.1 0 τ, by
          rw [mem_energySurface_iff, hamiltonian_jumpEval V hV.isHermitian]
          exact (mem_energySurface_iff V h ψ.1).mp ψ.2⟩ : energySurface V h) ∈ B} = Set.univ := by
        ext τ; simp [hψ]
      rw [huniv, measure_univ, indicator_of_mem hψ, Pi.one_apply]
    · have hemp : {τ : Fin 0 → ℝ | (⟨jumpEval V ψ.1 0 τ, by
          rw [mem_energySurface_iff, hamiltonian_jumpEval V hV.isHermitian]
          exact (mem_energySurface_iff V h ψ.1).mp ψ.2⟩ : energySurface V h) ∈ B} = ∅ := by
        ext τ; simp [hψ]
      rw [hemp, measure_empty, indicator_of_notMem hψ]
  | m + 1, ψ, B, hB => by
    have : ProbabilityTheory.IsMarkovKernel (embeddedKernel hV h ρ) :=
      isMarkovKernel_embeddedKernel hV h hρ
    have : ∀ _ : Fin m, IsProbabilityMeasure (tauLaw ρ) := fun _ ↦ isProbabilityMeasure_tauLaw hρ
    have : IsProbabilityMeasure (tauLaw ρ) := isProbabilityMeasure_tauLaw hρ
    rw [ProbabilityTheory.Kernel.pow_succ_apply_eq_lintegral _ m ψ hB]
    have hih : ∀ {C : Set (energySurface V h)}, MeasurableSet C →
        ((embeddedKernel hV h ρ ^ m) ψ) C =
          (Measure.pi fun _ : Fin m ↦ tauLaw ρ)
            {τ : Fin m → ℝ | (⟨jumpEval V ψ.1 m τ, by
              rw [mem_energySurface_iff, hamiltonian_jumpEval V hV.isHermitian]
              exact (mem_energySurface_iff V h ψ.1).mp ψ.2⟩ : energySurface V h) ∈ C} :=
      fun hC ↦ embeddedKernel_pow_apply_eq hV h hρ m ψ hC
    let G : energySurface V h → ℝ≥0∞ := fun φ ↦ embeddedKernel hV h ρ φ B
    have hG_meas : Measurable G := (embeddedKernel hV h ρ).measurable_coe hB
    let F_m : (Fin m → ℝ) → energySurface V h := fun τ' ↦ ⟨jumpEval V ψ.1 m τ', by
      rw [mem_energySurface_iff, hamiltonian_jumpEval V hV.isHermitian]
      exact (mem_energySurface_iff V h ψ.1).mp ψ.2⟩
    have hF_m_meas : Measurable F_m :=
      ((continuous_jumpEval V ψ.1 m).subtype_mk _).measurable
    have heq_map : (embeddedKernel hV h ρ ^ m) ψ =
        (Measure.pi fun _ : Fin m ↦ tauLaw ρ).map F_m := by
      ext C hC
      rw [hih hC, Measure.map_apply hF_m_meas hC]
      rfl
    rw [heq_map, lintegral_map hG_meas hF_m_meas]
    have heq_set : ∀ τ' : Fin m → ℝ,
        G (F_m τ') = ∫⁻ t : ℝ, B.indicator (1 : energySurface V h → ℝ≥0∞)
          ⟨jumpMap V t (F_m τ').1, by
            rw [mem_energySurface_iff, hamiltonian_jumpMap V hV.isHermitian]
            exact (mem_energySurface_iff V h (F_m τ').1).mp (F_m τ').2⟩ ∂(tauLaw ρ) := fun τ' ↦ by
      dsimp only [G]
      rw [embeddedKernel_apply_eval hV h ρ (F_m τ') hB]
      have hm_t : Measurable fun t : ℝ ↦ (⟨jumpMap V t (F_m τ').1, by
          rw [mem_energySurface_iff, hamiltonian_jumpMap V hV.isHermitian]
          exact (mem_energySurface_iff V h (F_m τ').1).mp (F_m τ').2⟩ : energySurface V h) :=
        ((continuous_jumpMap V).comp (continuous_id.prodMk continuous_const)).subtype_mk _
          |>.measurable
      rw [show {t : ℝ | (⟨jumpMap V t (F_m τ').1, _⟩ : energySurface V h) ∈ B} =
          (fun t ↦ (⟨jumpMap V t (F_m τ').1, _⟩ : energySurface V h)) ⁻¹' B from rfl,
        ← Measure.map_apply hm_t hB, ← lintegral_indicator_one hB,
        lintegral_map (measurable_one.indicator hB) hm_t]
    simp_rw [heq_set]
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) (Fin.last m)
    have he_mp : MeasurePreserving e (Measure.pi fun _ : Fin (m + 1) ↦ tauLaw ρ)
        ((tauLaw ρ).prod (Measure.pi fun _ : Fin m ↦ tauLaw ρ)) :=
      MeasureTheory.measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ tauLaw ρ) (Fin.last m)
    let T_set : Set (Fin (m + 1) → ℝ) := {τ | (⟨jumpEval V ψ.1 (m + 1) τ, by
      rw [mem_energySurface_iff, hamiltonian_jumpEval V hV.isHermitian]
      exact (mem_energySurface_iff V h ψ.1).mp ψ.2⟩ : energySurface V h) ∈ B}
    have hT_meas : MeasurableSet T_set :=
      hB.preimage ((continuous_jumpEval V ψ.1 (m + 1)).subtype_mk _).measurable
    let H : ℝ × (Fin m → ℝ) → ℝ≥0∞ := fun p ↦
      B.indicator (1 : energySurface V h → ℝ≥0∞)
        ⟨jumpMap V p.1 (F_m p.2).1, by
          rw [mem_energySurface_iff, hamiltonian_jumpMap V hV.isHermitian]
          exact (mem_energySurface_iff V h (F_m p.2).1).mp (F_m p.2).2⟩
    have hH_meas : Measurable H := by
      refine (measurable_one.indicator hB).comp ?_
      exact (((continuous_jumpMap V).comp
        (continuous_fst.prodMk ((continuous_jumpEval V ψ.1 m).comp continuous_snd))).subtype_mk
          _).measurable
    rw [← lintegral_lintegral_swap hH_meas.aemeasurable, ← lintegral_prod _ hH_meas.aemeasurable]
    have he_eq : H ∘ e = T_set.indicator (1 : (Fin (m + 1) → ℝ) → ℝ≥0∞) := by
      funext τ
      dsimp only [H, comp_apply, e]
      have he_fst : (e τ).1 = τ (Fin.last m) := rfl
      have he_snd : (e τ).2 = Fin.init τ := by
        ext i
        change τ ((Fin.last m).succAbove i) = τ i.castSucc
        rw [Fin.succAbove_of_castSucc_lt _ _ i.isLt]
      have hje : jumpMap V (e τ).1 (F_m (e τ).2).1 = jumpEval V ψ.1 (m + 1) τ := by
        rw [he_fst, he_snd, ← jumpEval_succ]
      have hmem_jm : jumpMap V (e τ).1 (F_m (e τ).2).1 ∈ energySurface V h := by
        rw [mem_energySurface_iff, hamiltonian_jumpMap V hV.isHermitian, ← mem_energySurface_iff]
        exact (F_m (e τ).2).2
      by_cases hmem : τ ∈ T_set
      · have hmem' : (⟨jumpMap V (e τ).1 (F_m (e τ).2).1, hmem_jm⟩ : energySurface V h) ∈ B := by
          simpa [T_set, hje] using hmem
        rw [indicator_of_mem hmem', indicator_of_mem hmem, Pi.one_apply, Pi.one_apply]
      · have hmem' : (⟨jumpMap V (e τ).1 (F_m (e τ).2).1, hmem_jm⟩ : energySurface V h) ∉ B := by
          simpa [T_set, hje] using hmem
        rw [indicator_of_notMem hmem', indicator_of_notMem hmem]
    rw [← he_mp.lintegral_comp hH_meas, show (fun a ↦ H (e a)) = H ∘ e from rfl, he_eq,
      lintegral_indicator_one hT_meas]

private lemma measure_pi_tauLaw_eq_zero_iff {ρ : ℝ → ℝ} (hρ : IsInterFlipDensity ρ) :
    ∀ {m : ℕ} {T : Set (Fin m → ℝ)}, MeasurableSet T → T ⊆ posOrthant m →
      ((Measure.pi fun _ : Fin m ↦ tauLaw ρ) T = 0 ↔ (volume : Measure (Fin m → ℝ)) T = 0)
  | 0, T, _, _ => by
    have : ∀ _ : Fin 0, IsProbabilityMeasure (tauLaw ρ) := fun _ ↦ isProbabilityMeasure_tauLaw hρ
    by_cases hT : (fun _ : Fin 0 ↦ (0 : ℝ)) ∈ T
    · have huniv : T = Set.univ := eq_univ_iff_forall.mpr fun τ ↦ by convert hT using 1
      have hpos : 0 < (volume : Measure (Fin 0 → ℝ)) Set.univ :=
        isOpen_univ.measure_pos volume Set.univ_nonempty
      rw [huniv, measure_univ]
      simp [hpos.ne']
    · have hemp : T = ∅ := eq_empty_iff_forall_notMem.mpr fun τ hτ ↦ hT (by convert hτ using 1)
      rw [hemp, measure_empty, measure_empty]
  | m + 1, T, hT_meas, hT_sub => by
    have : ∀ _ : Fin m, IsProbabilityMeasure (tauLaw ρ) := fun _ ↦ isProbabilityMeasure_tauLaw hρ
    have : IsProbabilityMeasure (tauLaw ρ) := isProbabilityMeasure_tauLaw hρ
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0
    have he_pi := MeasureTheory.measurePreserving_piFinSuccAbove
      (fun _ : Fin (m + 1) ↦ tauLaw ρ) 0
    have he_vol := MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0
    let S : Set (ℝ × (Fin m → ℝ)) := e.symm ⁻¹' T
    have hS_meas : MeasurableSet S := hT_meas.preimage e.symm.measurable
    have hT_pre : T = e ⁻¹' S := by ext τ; simp [S]
    rw [hT_pre, he_pi.measure_preimage hS_meas.nullMeasurableSet,
      he_vol.measure_preimage hS_meas.nullMeasurableSet,
      Measure.volume_eq_prod, Measure.prod_apply hS_meas, Measure.prod_apply hS_meas]
    have hslice_sub : ∀ t : ℝ, Prod.mk t ⁻¹' S ⊆ posOrthant m := fun t τ' hτ' ↦ by
      have hpos := hT_sub hτ'
      rw [mem_posOrthant_iff] at hpos ⊢
      intro i
      have hi := hpos i.succ
      rw [MeasurableEquiv.piFinSuccAbove_zero_symm_apply_eq_cons, Fin.cons_succ] at hi
      exact hi
    have hslice_iff : ∀ t : ℝ,
        (Measure.pi fun _ : Fin m ↦ tauLaw ρ) (Prod.mk t ⁻¹' S) = 0 ↔
          (volume : Measure (Fin m → ℝ)) (Prod.mk t ⁻¹' S) = 0 := fun t ↦
      measure_pi_tauLaw_eq_zero_iff hρ (hS_meas.preimage measurable_prodMk_left) (hslice_sub t)
    have hzero_le : ∀ t ≤ 0, Prod.mk t ⁻¹' S = ∅ := fun t ht ↦
      eq_empty_iff_forall_notMem.mpr fun τ' hτ' ↦ by
        have hpos := hT_sub hτ'
        rw [mem_posOrthant_iff] at hpos
        have h0 := hpos 0
        rw [MeasurableEquiv.piFinSuccAbove_zero_symm_apply_eq_cons, Fin.cons_zero] at h0
        linarith
    let f_pi : ℝ → ℝ≥0∞ := fun t ↦ (Measure.pi fun _ : Fin m ↦ tauLaw ρ) (Prod.mk t ⁻¹' S)
    let f_vol : ℝ → ℝ≥0∞ := fun t ↦ (volume : Measure (Fin m → ℝ)) (Prod.mk t ⁻¹' S)
    have hf_pi_m : Measurable f_pi := measurable_measure_prodMk_left hS_meas
    have hf_vol_m : Measurable f_vol := measurable_measure_prodMk_left hS_meas
    rw [lintegral_eq_zero_iff hf_pi_m, lintegral_eq_zero_iff hf_vol_m]
    simp only [EventuallyEq, Pi.zero_apply, ae_iff]
    have hsupp : {t : ℝ | f_pi t ≠ 0} = {t : ℝ | f_vol t ≠ 0} := by
      ext t; simp [f_pi, f_vol, hslice_iff t]
    have hsub_Ioi : {t : ℝ | f_vol t ≠ 0} ⊆ Set.Ioi (0 : ℝ) := fun t ht ↦ by
      by_contra hnot
      rw [mem_Ioi, not_lt] at hnot
      have hemp := hzero_le t hnot
      simp [f_vol, hemp] at ht
    rw [hsupp]
    have hmeas_nz : MeasurableSet {t : ℝ | f_vol t ≠ 0} :=
      (hf_vol_m (measurableSet_singleton 0)).compl
    rw [tauLaw_def, withDensity_apply _ hmeas_nz, Measure.restrict_restrict hmeas_nz,
      inter_eq_left.mpr hsub_Ioi, setLIntegral_eq_zero_iff' hmeas_nz
        hρ.measurable.ennreal_ofReal.aemeasurable]
    constructor
    · intro h0
      refine measure_mono_null (fun t (ht : f_vol t ≠ 0) ↦ ?_) h0
      intro himp
      exact (hρ.pos_on_Ioi t (hsub_Ioi ht)).not_ge (ENNReal.ofReal_eq_zero.mp (himp ht))
    · intro h0
      refine measure_mono_null (fun t (ht : ¬ _) ↦ ?_) h0
      by_contra hfv
      exact ht fun hne ↦ absurd hne hfv

/-- Equivalence between `m`-step transition probabilities of `embeddedKernel` and `liouvilleMeasure`
(`main.tex:1118-1122`). -/
theorem embeddedKernel_pow_equiv_liouvilleMeasure [NeZero N] {V : SymMatrix N}
    (hV : V ∈ Vplus N ∩ VindSharp N) {h : ℝ} (hh : 0 < h) {ρ : ℝ → ℝ}
    (hρ : IsInterFlipDensity ρ) {m : ℕ} (hm1 : 2 * N - 1 ≤ m)
    (hcov : ∀ φ ∈ energySurface (V : Matrix (Fin N) (Fin N) ℝ) h,
      jumpEval (V : Matrix (Fin N) (Fin N) ℝ) φ m '' posOrthant m =
        energySurface (V : Matrix (Fin N) (Fin N) ℝ) h)
    (ψ : energySurface (V : Matrix (Fin N) (Fin N) ℝ) h)
    {B : Set (energySurface (V : Matrix (Fin N) (Fin N) ℝ) h)} (hB : MeasurableSet B) :
    ((embeddedKernel (posDef_of_mem_Vplus hV.1) h ρ ^ m) ψ) B = 0 ↔
      liouvilleMeasure (V : Matrix (Fin N) (Fin N) ℝ) h B = 0 := by
  have hVpos : V.1.PosDef := posDef_of_mem_Vplus hV.1
  let A_all : Set (Fin m → ℝ) :=
    {τ : Fin m → ℝ | (⟨jumpEval V.1 ψ.1 m τ, by
      rw [mem_energySurface_iff, hamiltonian_jumpEval V.1 hVpos.isHermitian]
      exact (mem_energySurface_iff V.1 h ψ.1).mp ψ.2⟩ : energySurface V.1 h) ∈ B}
  have hA_all_meas : MeasurableSet A_all :=
    hB.preimage ((continuous_jumpEval V.1 ψ.1 m).subtype_mk _).measurable
  let A_pos : Set (Fin m → ℝ) := posOrthant m ∩ A_all
  have hA_pos_meas : MeasurableSet A_pos := (isOpen_posOrthant m).measurableSet.inter hA_all_meas
  have hpi_compl : (Measure.pi fun _ : Fin m ↦ tauLaw ρ) (posOrthant m)ᶜ = 0 := by
    have : ∀ _ : Fin m, IsProbabilityMeasure (tauLaw ρ) := fun _ ↦ isProbabilityMeasure_tauLaw hρ
    have hcompl : (posOrthant m)ᶜ = ⋃ i : Fin m, {τ : Fin m → ℝ | τ i ≤ 0} := by
      ext τ; simp [mem_posOrthant_iff]
    rw [hcompl]
    refine measure_iUnion_null fun i ↦ ?_
    have hbox : {τ : Fin m → ℝ | τ i ≤ 0} =
        Set.univ.pi (Function.update (fun _ ↦ Set.univ) i (Set.Iic (0 : ℝ))) := by
      ext τ
      simp only [mem_ofPred_eq, mem_univ_pi]
      refine ⟨fun hi j ↦ ?_, fun h_all ↦ ?_⟩
      · by_cases hji : j = i
        · subst hji; simpa using hi
        · simp [Function.update_of_ne hji]
      · simpa using h_all i
    rw [hbox, Measure.pi_pi]
    have hIic : (tauLaw ρ) (Set.Iic (0 : ℝ)) = 0 :=
      measure_mono_null (fun t ht ↦ not_lt.mpr ht) (tauLaw_compl_Ioi_eq_zero ρ)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hIic])
  have hpi_eq : (Measure.pi fun _ : Fin m ↦ tauLaw ρ) A_all =
      (Measure.pi fun _ : Fin m ↦ tauLaw ρ) A_pos := by
    have hsplit := measure_inter_add_sdiff A_all (isOpen_posOrthant m).measurableSet
      (μ := Measure.pi fun _ : Fin m ↦ tauLaw ρ)
    have hdiff0 : (Measure.pi fun _ : Fin m ↦ tauLaw ρ) (A_all \ posOrthant m) = 0 :=
      measure_mono_null (fun _ hx ↦ hx.2) hpi_compl
    rw [hdiff0, add_zero, inter_comm] at hsplit
    exact hsplit.symm
  rw [embeddedKernel_pow_apply_eq hVpos h hρ m ψ hB]
  change (Measure.pi fun _ : Fin m ↦ tauLaw ρ) A_all = 0 ↔ _
  rw [hpi_eq, measure_pi_tauLaw_eq_zero_iff hρ hA_pos_meas inter_subset_left, iff_comm,
    liouvilleMeasure_eq_zero_iff_volume_preimage_eq_zero hV hh hm1 hcov ψ hB]
  rfl

/-- Radon–Nikodym transition density $p_m(\psi, \varphi)$ of $P^m(\psi, \cdot)$ with respect to
`liouvilleMeasure V h`. -/
def embeddedKernelDensity [NeZero N] {V : Matrix (Fin N) (Fin N) ℝ} (hV : V.PosDef) (h : ℝ)
    (ρ : ℝ → ℝ) (m : ℕ) (ψ φ : energySurface V h) : ℝ :=
  (ProbabilityTheory.Kernel.rnDeriv
    ((embeddedKernel hV h ρ) ^ m)
    (ProbabilityTheory.Kernel.const (energySurface V h) (liouvilleMeasure V h)) ψ φ).toReal

/-- **Verification of Assumption `A1)`** (`main.tex:1144-1154`): for $V \in \mathbf{V}^+ \cap
\mathbf{V}_{ind}'$, $h > 0$, and an inter-flip density $\rho$, there exist $m \ge \max(2N - 1, 1)$
and a measurable nonnegative transition density $p$ making `embeddedKernel` satisfy `IsAssumpA1`
with respect to `liouvilleMeasure V.1 h`. -/
theorem isAssumpA1_embeddedKernel [NeZero N] {V : SymMatrix N} (hV : V ∈ Vplus N ∩ VindSharp N)
    {h : ℝ} (hh : 0 < h) {ρ : ℝ → ℝ} (hρ : IsInterFlipDensity ρ) :
    ∃ m : ℕ, 2 * N - 1 ≤ m ∧ 1 ≤ m ∧
      IsAssumpA1 (embeddedKernel (posDef_of_mem_Vplus hV.1) h ρ)
        (liouvilleMeasure (V : Matrix (Fin N) (Fin N) ℝ) h) m
        (embeddedKernelDensity (posDef_of_mem_Vplus hV.1) h ρ m) := by
  have hVpos : V.1.PosDef := posDef_of_mem_Vplus hV.1
  obtain ⟨m, hm1, hm2, hcov⟩ := exists_jumpCount_image_posOrthant_eq_energySurface hV hh
  have : IsProbabilityMeasure (liouvilleMeasure V.1 h) :=
    isProbabilityMeasure_liouvilleMeasure N hVpos hh
  have : ProbabilityTheory.IsMarkovKernel (embeddedKernel hVpos h ρ) :=
    isMarkovKernel_embeddedKernel hVpos h hρ
  have : ProbabilityTheory.IsMarkovKernel ((embeddedKernel hVpos h ρ) ^ m) := inferInstance
  let κ := (embeddedKernel hVpos h ρ) ^ m
  let η := ProbabilityTheory.Kernel.const (energySurface V.1 h) (liouvilleMeasure V.1 h)
  have : ProbabilityTheory.IsFiniteKernel κ := inferInstance
  have : ProbabilityTheory.IsFiniteKernel η := inferInstance
  refine ⟨m, hm1, hm2, ?_⟩
  rw [isAssumpA1_iff]
  refine ⟨hm2, inferInstance, IsProbabilityMeasure.ne_zero _,
    isOpenPosMeasure_liouvilleMeasure N hVpos hh, ?_, fun _ _ ↦ ENNReal.toReal_nonneg,
    fun ψ ↦ ?_, fun ψ B hB ↦ embeddedKernel_pow_equiv_liouvilleMeasure hV hh hρ hm1 hcov ψ hB⟩
  · exact (ProbabilityTheory.Kernel.measurable_rnDeriv κ η).ennreal_toReal
  · have hac : κ ψ ≪ liouvilleMeasure V.1 h := by
      refine Measure.AbsolutelyContinuous.mk fun B hB hB0 ↦ ?_
      exact (embeddedKernel_pow_equiv_liouvilleMeasure hV hh hρ hm1 hcov ψ hB).mpr hB0
    have hrn := ProbabilityTheory.Kernel.withDensity_rnDeriv_eq (κ := κ) (η := η) (a := ψ) hac
    rw [ProbabilityTheory.Kernel.withDensity_apply _
      (ProbabilityTheory.Kernel.measurable_rnDeriv _ _)] at hrn
    have hae_top : ∀ᵐ φ ∂(liouvilleMeasure V.1 h), κ.rnDeriv η ψ φ ≠ (∞ : ℝ≥0∞) :=
      ProbabilityTheory.Kernel.rnDeriv_ne_top κ η
    have hcongr :
        (fun φ ↦ ENNReal.ofReal (embeddedKernelDensity hVpos h ρ m ψ φ))
          =ᵐ[liouvilleMeasure V.1 h] (fun φ ↦ κ.rnDeriv η ψ φ) := by
      filter_upwards [hae_top] with φ hφ
      exact ENNReal.ofReal_toReal hφ
    rw [withDensity_congr_ae hcongr, ← hrn]
    rfl

/-- **Embedded Markov Chain Ergodicity Corollary** (`main.tex:1101-1104`): for
$V \in \mathbf{V}^+ \cap \mathbf{V}_{ind}'$, $h > 0$, and an inter-flip density $\rho$, the
Liouville measure $\pi$ is the unique invariant probability measure of `embeddedKernel`, and
$\sup_B |P^n(\psi, B) - \pi(B)| \to 0$ uniformly in $\psi \in \mathcal{M}_h$. -/
theorem embeddedKernel_ergodic [NeZero N] {V : SymMatrix N} (hV : V ∈ Vplus N ∩ VindSharp N)
    {h : ℝ} (hh : 0 < h) {ρ : ℝ → ℝ} (hρ : IsInterFlipDensity ρ) :
    (∃! π : Measure (energySurface (V : Matrix (Fin N) (Fin N) ℝ) h),
      IsProbabilityMeasure π ∧
      (embeddedKernel (posDef_of_mem_Vplus hV.1) h ρ).Invariant π) ∧
      Tendsto (fun n : ℕ ↦
        ⨆ (ψ : energySurface (V : Matrix (Fin N) (Fin N) ℝ) h)
          (B : Set (energySurface (V : Matrix (Fin N) (Fin N) ℝ) h)) (_ : MeasurableSet B),
          |((embeddedKernel (posDef_of_mem_Vplus hV.1) h ρ ^ n) ψ).real B -
            (liouvilleMeasure (V : Matrix (Fin N) (Fin N) ℝ) h).real B|)
        atTop (𝓝 0) := by
  have hVpos : V.1.PosDef := posDef_of_mem_Vplus hV.1
  have : CompactSpace (energySurface V.1 h) :=
    isCompact_iff_compactSpace.mp (isCompact_energySurface hVpos hh)
  have : ProbabilityTheory.IsMarkovKernel (embeddedKernel hVpos h ρ) :=
    isMarkovKernel_embeddedKernel hVpos h hρ
  have : IsProbabilityMeasure (liouvilleMeasure V.1 h) :=
    isProbabilityMeasure_liouvilleMeasure N hVpos hh
  obtain ⟨m, _, _, hA1⟩ := isAssumpA1_embeddedKernel hV hh hρ
  have hA2 : IsAssumpA2 (embeddedKernel hVpos h ρ) := isAssumpA2_embeddedKernel hVpos h hρ
  have hinv := invariant_embeddedKernel_liouvilleMeasure hVpos hh hρ
  have herg := markov_chain_ergodic hA1 hA2
  exact ⟨herg.1, herg.2 (liouvilleMeasure V.1 h) inferInstance hinv⟩

end AssumptionA1AndErgodicity

end

end Papers.arxiv_1503_04531
