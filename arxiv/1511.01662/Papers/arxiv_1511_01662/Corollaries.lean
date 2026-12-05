module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karina Gulyaeva, Sergei Kalmykov, Elena
   Prilepkina, "Extremal decomposition problems in the Euclidean space", arXiv:1511.01662v1,
   https://arxiv.org/abs/1511.01662. Original paper copyright (c) 2015 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1511_01662.Defs
public import Papers.arxiv_1511_01662.Uniqueness
public import Papers.arxiv_1511_01662.CompositionPrinciples
public import Papers.arxiv_1511_01662.BallRobin
public import Papers.arxiv_1511_01662.HalfBall3D

/-!
# Corollaries: Harmonic Radius Decomposition, Domain Monotonicity, and 3D Unit-Ball Bounds

This module proves the three corollaries (Corollaries 2.5, 2.6, and 2.7) of the composition
principles for generalized reduced moduli in $\mathbb{R}^n$ ($n \ge 3$), the explicit 3D unit-ball
inequality, and concrete 3D half-ball equality and positive regular-constant witnesses, under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_1511_01662.harmonicRadius_ineq_of_isWeakRobinPair`,
  `Papers.arxiv_1511_01662.harmonicRadius_ineq_of_exhaustion`:
  harmonic radius extremal decomposition inequality for non-overlapping domains.
* `Papers.arxiv_1511_01662.reducedModulus_mono_extend_across_dirichlet`,
  `Papers.arxiv_1511_01662.reducedModulus_mono_extend_across_dirichlet_of_dense`,
  `Papers.arxiv_1511_01662.reducedModulus_mono_extend_across_neumann`:
  monotonicity of reduced moduli under domain extension across Dirichlet and Neumann boundaries.
* `Papers.arxiv_1511_01662.frontier_inter_closure_sdiff_subset_of_ball`,
  `Papers.arxiv_1511_01662.reducedModulus_two_subdomains_unitBall`,
  `Papers.arxiv_1511_01662.harmonicRadius_two_subdomains_unitBall`,
  `Papers.arxiv_1511_01662.corollary3_explicit_three`,
  `Papers.arxiv_1511_01662.corollary3_explicit_three_ne_zero`:
  two-subdomain unit-ball bounds and explicit 3D inequality.
* `Papers.arxiv_1511_01662.halfBall3D_unitBall_hypotheses`,
  `Papers.arxiv_1511_01662.corollary3_equality_halfBall_witness`,
  `Papers.arxiv_1511_01662.corollary3_equality_positive_regularConst_witness`:
  3D half-ball equality and positive regular-constant witnesses.

## Source correspondence

* Section 2 of `arXiv:1511.01662v1`: Corollary 2.5 (`main.tex:366–395`), Corollary 2.6
  (`main.tex:402–428`), Corollary 2.7 and Eq. (8) (`main.tex:448–458`), and the explicit 3D
  inequality (`main.tex:473–480`).
-/

public section

noncomputable section

namespace Papers.arxiv_1511_01662

open Filter InnerProductSpace MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal Gradient RealInnerProductSpace Topology

/-! ### 1. Index equivalence helpers and Corollary 2.5: Harmonic radius extremal decomposition -/

section HarmonicRadiusCorollary

private def sigmaFinOneEquiv (p : ℕ) : (Σ _ : Fin p, Fin 1) ≃ Fin p where
  toFun x := x.1
  invFun i := ⟨i, 0⟩
  left_inv x := by cases x with | mk i j => fin_cases j; rfl
  right_inv _ := rfl

private def sigmaUniqueFinEquiv (m : ℕ) : (Σ _ : Fin 1, Fin m) ≃ Fin m where
  toFun x := x.2
  invFun j := ⟨0, j⟩
  left_inv x := by cases x with | mk i j => fin_cases i; rfl
  right_inv _ := rfl

/-- Harmonic radius extremal decomposition inequality for pairwise disjoint bounded domains in
$\mathbb{R}^n$ ($n \ge 3$):
$-\sum_{l=1}^m \delta_l^2 r(D_l, x_l)^{2-n} \le
\sum_{l=1}^m \sum_{p \ne l} \delta_l \delta_p \|x_l - x_p\|^{2-n}$. -/
theorem harmonicRadius_ineq_of_isWeakRobinPair {n m : ℕ} (hn : 3 ≤ n)
    (D : Fin m → Set (EuclideanSpace ℝ (Fin n)))
    (hpair : ∀ l : Fin m, IsWeakRobinPair (D l) (frontier (D l)))
    (hdisj : Pairwise fun l p ↦ Disjoint (D l) (D p))
    (x : Fin m → EuclideanSpace ℝ (Fin n)) (hx : ∀ l : Fin m, x l ∈ D l)
    (δ : Fin m → ℝ) :
    -(∑ l : Fin m, (δ l) ^ 2 * (harmonicRadius (D l) (x l)) ^ (2 - (n : ℝ))) ≤
      ∑ l : Fin m, ∑ p ∈ Finset.univ.erase l, δ l * δ p * ‖x l - x p‖ ^ (2 - (n : ℝ)) := by
  have hx_inj : Function.Injective x := fun l p heq ↦ by
    by_contra hne
    exact Set.disjoint_left.mp (hdisj hne) (hx l) (heq ▸ hx p)
  choose R hR using fun l : Fin m ↦
    (hpair l).isBoundedDomain.isBounded.subset_ball (0 : EuclideanSpace ℝ (Fin n))
  let R₀ : ℝ := 1 + ∑ l : Fin m, max (R l) 0
  have hR₀_pos : 0 < R₀ := by
    have hsum : 0 ≤ ∑ l : Fin m, max (R l) 0 := Finset.sum_nonneg fun _ _ ↦ le_max_right _ _
    linarith
  let F : ℝ → ℝ := fun ρ ↦ ∑ l : Fin m,
    ((δ l) ^ 2 * robinRegularConst (Metric.ball 0 ρ) (frontier (Metric.ball 0 ρ)) (x l) +
      ∑ p ∈ Finset.univ.erase l, δ l * δ p * ballDirichletGreen n 0 ρ (x p) (x l))
  have hF_ev : ∀ᶠ ρ in Filter.atTop,
      fundamentalConst n *
          (-(∑ l : Fin m, (δ l) ^ 2 * (harmonicRadius (D l) (x l)) ^ (2 - (n : ℝ)))) ≤
        F ρ := by
    filter_upwards [Filter.eventually_ge_atTop R₀] with ρ hρ
    have hρ_pos : 0 < ρ := hR₀_pos.trans_le hρ
    have hsub : ∀ l : Fin m, D l ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ρ := fun l y hy ↦ by
      have hyR : dist y 0 < R l := Metric.mem_ball.mp (hR l hy)
      have hle : R l ≤ ∑ k : Fin m, max (R k) 0 :=
        (le_max_left (R l) 0).trans
          (Finset.single_le_sum (fun k _ ↦ le_max_right (R k) 0) (Finset.mem_univ l))
      exact Metric.mem_ball.mpr (by linarith)
    have hx_ball : ∀ l : Fin m, x l ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ρ :=
      fun l ↦ hsub l (hx l)
    have hz_ball : IsValidPoleConfig (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ρ)
        (frontier (Metric.ball 0 ρ)) x δ :=
      isValidPoleConfig_iff.mpr ⟨hx_ball, hx_inj, fun hempty ↦
        False.elim (((isBoundedDomain_ball 0 hρ_pos).frontier_nonempty (by omega)).ne_empty
          hempty)⟩
    have hz_sub : ∀ l : Fin m,
        IsValidPoleConfig (D l) (frontier (D l)) (fun _ : Fin 1 ↦ x l) (fun _ ↦ δ l) :=
      fun l ↦ isValidPoleConfig_iff.mpr ⟨fun _ ↦ hx l, fun a b _ ↦ Subsingleton.elim a b,
        fun hempty ↦ False.elim (((hpair l).isBoundedDomain.frontier_nonempty
          (by omega)).ne_empty hempty)⟩
    have hcomp := (reducedModulus_subdomains_le (isWeakRobinPair_ball hn 0 hρ_pos) hz_ball hpair
      hsub hdisj (fun _ ↦ Set.inter_subset_left) (fun _ ↦ Set.inter_subset_right) hz_sub
      (sigmaFinOneEquiv m) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)).2.2
    have hlhs : ∑ l : Fin m,
          reducedModulus (D l) (frontier (D l)) (fun _ : Fin 1 ↦ x l) (fun _ ↦ δ l) =
        fundamentalConst n *
          (-(∑ l : Fin m, (δ l) ^ 2 * (harmonicRadius (D l) (x l)) ^ (2 - (n : ℝ)))) := by
      have hterm : ∀ l : Fin m,
          reducedModulus (D l) (frontier (D l)) (fun _ : Fin 1 ↦ x l) (fun _ ↦ δ l) =
            fundamentalConst n *
              (-((δ l) ^ 2 * (harmonicRadius (D l) (x l)) ^ (2 - (n : ℝ)))) := fun l ↦ by
        rw [(hpair l).isAdmissiblePair_frontier.reducedModulus_fin_one (hx l) (fun _ ↦ δ l),
          harmonicRadius_apply]
        ring
      simp_rw [hterm, ← Finset.mul_sum, Finset.sum_neg_distrib]
    have hrhs : reducedModulus (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ρ)
          (frontier (Metric.ball 0 ρ)) x δ = F ρ := by
      rw [reducedModulus_def]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ l), robinFunction_self]
      congr 1
      · ring
      · refine Finset.sum_congr rfl fun p hp ↦ ?_
        have hne : x l ≠ x p := hx_inj.ne (Finset.ne_of_mem_erase hp).symm
        rw [robinFunction_ball_eq hn 0 hρ_pos (hx_ball p)
          ⟨Metric.ball_subset_closedBall (hx_ball l), hne⟩]
    rw [← hlhs, ← hrhs]
    exact hcomp
  have hF_tend : Filter.Tendsto F Filter.atTop
      (nhds (fundamentalConst n *
        ∑ l : Fin m, ∑ p ∈ Finset.univ.erase l, δ l * δ p * ‖x l - x p‖ ^ (2 - (n : ℝ)))) := by
    have hsum_eq : fundamentalConst n *
          (∑ l : Fin m, ∑ p ∈ Finset.univ.erase l, δ l * δ p * ‖x l - x p‖ ^ (2 - (n : ℝ))) =
        ∑ l : Fin m, ((δ l) ^ 2 * 0 +
          ∑ p ∈ Finset.univ.erase l,
            δ l * δ p * (fundamentalConst n * ‖x l - x p‖ ^ (2 - (n : ℝ)))) := by
      simp only [mul_zero, zero_add, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun p _ ↦ by ring
    rw [hsum_eq]
    refine tendsto_finsetSum Finset.univ fun l _ ↦ ?_
    refine (tendsto_const_nhds.mul (tendsto_ballDirichletGreen_atTop hn (x l) (x l)).2).add ?_
    refine tendsto_finsetSum _ fun p _ ↦ ?_
    exact tendsto_const_nhds.mul (tendsto_ballDirichletGreen_atTop hn (x p) (x l)).1
  exact le_of_mul_le_mul_left (ge_of_tendsto hF_tend hF_ev) (fundamentalConst_pos hn)

/-- Harmonic radius extremal decomposition inequality for possibly unbounded pairwise disjoint
domains via bounded inner exhaustions. -/
theorem harmonicRadius_ineq_of_exhaustion {n m : ℕ} (hn : 3 ≤ n)
    (D : Fin m → Set (EuclideanSpace ℝ (Fin n)))
    (hdisj : Pairwise fun l p ↦ Disjoint (D l) (D p))
    (x : Fin m → EuclideanSpace ℝ (Fin n)) (δ : Fin m → ℝ)
    (R₀ : ℝ) (Dρ : ℝ → Fin m → Set (EuclideanSpace ℝ (Fin n))) (r : Fin m → ℝ)
    (hr : ∀ l : Fin m, 0 < r l)
    (hDρ_sub : ∀ ρ ≥ R₀, ∀ l : Fin m, Dρ ρ l ⊆ D l ∩ Metric.ball 0 ρ)
    (hDρ_pair : ∀ ρ ≥ R₀, ∀ l : Fin m, IsWeakRobinPair (Dρ ρ l) (frontier (Dρ ρ l)))
    (hxρ : ∀ ρ ≥ R₀, ∀ l : Fin m, x l ∈ Dρ ρ l)
    (hr_tend : ∀ l : Fin m,
      Filter.Tendsto (fun ρ ↦ harmonicRadius (Dρ ρ l) (x l)) Filter.atTop (nhds (r l))) :
    -(∑ l : Fin m, (δ l) ^ 2 * (r l) ^ (2 - (n : ℝ))) ≤
      ∑ l : Fin m, ∑ p ∈ Finset.univ.erase l, δ l * δ p * ‖x l - x p‖ ^ (2 - (n : ℝ)) := by
  have h_ev : ∀ᶠ ρ in Filter.atTop,
      -(∑ l : Fin m, (δ l) ^ 2 * (harmonicRadius (Dρ ρ l) (x l)) ^ (2 - (n : ℝ))) ≤
        ∑ l : Fin m, ∑ p ∈ Finset.univ.erase l, δ l * δ p * ‖x l - x p‖ ^ (2 - (n : ℝ)) := by
    filter_upwards [Filter.eventually_ge_atTop R₀] with ρ hρ
    have hdisj_ρ : Pairwise fun l p ↦ Disjoint (Dρ ρ l) (Dρ ρ p) := fun l p hne ↦
      (hdisj hne).mono ((hDρ_sub ρ hρ l).trans Set.inter_subset_left)
        ((hDρ_sub ρ hρ p).trans Set.inter_subset_left)
    exact harmonicRadius_ineq_of_isWeakRobinPair hn (Dρ ρ) (hDρ_pair ρ hρ) hdisj_ρ x
      (hxρ ρ hρ) δ
  have hlim : Filter.Tendsto
      (fun ρ ↦ -(∑ l : Fin m, (δ l) ^ 2 * (harmonicRadius (Dρ ρ l) (x l)) ^ (2 - (n : ℝ))))
      Filter.atTop (nhds (-(∑ l : Fin m, (δ l) ^ 2 * (r l) ^ (2 - (n : ℝ))))) := by
    refine (tendsto_finsetSum Finset.univ fun l _ ↦ ?_).neg
    exact tendsto_const_nhds.mul ((hr_tend l).rpow_const (Or.inl (hr l).ne'))
  exact le_of_tendsto hlim h_ev

end HarmonicRadiusCorollary

/-! ### 2. Corollary 2.6: Monotonicity under domain extension -/

section DomainMonotonicity

/-- Monotonicity of reduced moduli under domain extension across the Dirichlet boundary $\Gamma$:
if $D \subseteq \tilde{D}$ with matching condition $\partial D \cap \overline{\tilde{D} \setminus D}
\subseteq \Gamma$ and $\tilde{\Gamma} \subseteq \Gamma \cup (\overline{D})^c$, then
$M(D, \Gamma, Z, \Delta) + I(\tilde{u} - u, D) \le M(\tilde{D}, \tilde{\Gamma}, Z, \Delta)$. -/
theorem reducedModulus_mono_extend_across_dirichlet {n m : ℕ}
    {D Γ Dtilde Γtilde : Set (EuclideanSpace ℝ (Fin n))}
    {z : Fin m → EuclideanSpace ℝ (Fin n)} {δ : Fin m → ℝ}
    (hpair : IsWeakRobinPair D Γ) (hpair_ext : IsWeakRobinPair Dtilde Γtilde)
    (hz : IsValidPoleConfig D Γ z δ) (hsub : D ⊆ Dtilde)
    (hmatch : frontier D ∩ closure (Dtilde \ D) ⊆ Γ)
    (hΓtilde : Γtilde ⊆ Γ ∪ (closure D)ᶜ)
    (hsum0 : Γtilde = ∅ → ∑ k : Fin m, δ k = 0) :
    IsValidPoleConfig Dtilde Γtilde z δ ∧
    MeasureTheory.IntegrableOn
      (fun x ↦ ‖∇ (potentialFun Dtilde Γtilde z δ - potentialFun D Γ z δ) x‖ ^ 2)
      D MeasureTheory.volume ∧
    (reducedModulus D Γ z δ +
      dirichletIntegral (potentialFun Dtilde Γtilde z δ - potentialFun D Γ z δ) D ≤
      reducedModulus Dtilde Γtilde z δ) ∧
    reducedModulus D Γ z δ ≤ reducedModulus Dtilde Γtilde z δ := by
  have hz_ext : IsValidPoleConfig Dtilde Γtilde z δ :=
    isValidPoleConfig_iff.mpr ⟨fun k ↦ hsub (hz.mem k), hz.injective, hsum0⟩
  have hcond2 : ∀ _ : Fin 1, Γtilde ∩ frontier D ⊆ Γ := fun _ x ⟨hxΓ, hxfr⟩ ↦
    (hΓtilde hxΓ).elim id fun hnc ↦ False.elim (hnc (frontier_subset_closure hxfr))
  have hres := reducedModulus_subdomains_le hpair_ext hz_ext (fun _ ↦ hpair) (fun _ ↦ hsub)
    (fun i j hij ↦ False.elim (hij (Subsingleton.elim i j))) (fun _ ↦ hmatch) hcond2
    (fun _ ↦ hz) (sigmaUniqueFinEquiv m) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  simp only [Fin.sum_univ_one] at hres
  exact ⟨hz_ext, hres.1 0, hres.2.1, hres.2.2⟩

/-- Variant of `reducedModulus_mono_extend_across_dirichlet` assuming
$\partial D \cap \tilde{D} \subseteq \Gamma$ and density of $\partial D \cap \tilde{D}$ in
$\partial D \cap \overline{\tilde{D} \setminus D}$. -/
theorem reducedModulus_mono_extend_across_dirichlet_of_dense {n m : ℕ}
    {D Γ Dtilde Γtilde : Set (EuclideanSpace ℝ (Fin n))}
    {z : Fin m → EuclideanSpace ℝ (Fin n)} {δ : Fin m → ℝ}
    (hpair : IsWeakRobinPair D Γ) (hpair_ext : IsWeakRobinPair Dtilde Γtilde)
    (hz : IsValidPoleConfig D Γ z δ) (hsub : D ⊆ Dtilde)
    (hfr : frontier D ∩ Dtilde ⊆ Γ)
    (hdense : frontier D ∩ closure (Dtilde \ D) ⊆ closure (frontier D ∩ Dtilde))
    (hΓtilde : Γtilde ⊆ Γ ∪ (closure D)ᶜ)
    (hsum0 : Γtilde = ∅ → ∑ k : Fin m, δ k = 0) :
    IsValidPoleConfig Dtilde Γtilde z δ ∧
    MeasureTheory.IntegrableOn
      (fun x ↦ ‖∇ (potentialFun Dtilde Γtilde z δ - potentialFun D Γ z δ) x‖ ^ 2)
      D MeasureTheory.volume ∧
    (reducedModulus D Γ z δ +
      dirichletIntegral (potentialFun Dtilde Γtilde z δ - potentialFun D Γ z δ) D ≤
      reducedModulus Dtilde Γtilde z δ) ∧
    reducedModulus D Γ z δ ≤ reducedModulus Dtilde Γtilde z δ := by
  have hmatch : frontier D ∩ closure (Dtilde \ D) ⊆ Γ :=
    frontier_inter_closure_sdiff_subset_of_dense hpair.isClosed
      (Set.inter_comm (frontier D) Dtilde ▸ hfr)
      (by simpa only [Set.inter_comm Dtilde (frontier D)] using hdense)
  exact reducedModulus_mono_extend_across_dirichlet hpair hpair_ext hz hsub hmatch hΓtilde hsum0

/-- Monotonicity of reduced moduli under domain extension across the Neumann boundary
$\partial D \setminus \Gamma$: if $D \subseteq \tilde{D}$ and $\tilde{\Gamma} = \Gamma$, then
$M(\tilde{D}, \Gamma, Z, \Delta) + I(\tilde{u} - u, D) \le M(D, \Gamma, Z, \Delta)$. -/
theorem reducedModulus_mono_extend_across_neumann {n m : ℕ}
    {D Γ Dtilde : Set (EuclideanSpace ℝ (Fin n))}
    {z : Fin m → EuclideanSpace ℝ (Fin n)} {δ : Fin m → ℝ}
    (hpair : IsWeakRobinPair D Γ) (hpair_ext : IsWeakRobinPair Dtilde Γ)
    (hz : IsValidPoleConfig D Γ z δ) (hsub : D ⊆ Dtilde) :
    IsValidPoleConfig Dtilde Γ z δ ∧
    MeasureTheory.IntegrableOn
      (fun x ↦ ‖∇ (potentialFun Dtilde Γ z δ - potentialFun D Γ z δ) x‖ ^ 2)
      D MeasureTheory.volume ∧
    (reducedModulus Dtilde Γ z δ +
      dirichletIntegral (potentialFun Dtilde Γ z δ - potentialFun D Γ z δ) D ≤
      reducedModulus D Γ z δ) ∧
    reducedModulus Dtilde Γ z δ ≤ reducedModulus D Γ z δ := by
  have hz_ext : IsValidPoleConfig Dtilde Γ z δ :=
    isValidPoleConfig_iff.mpr ⟨fun k ↦ hsub (hz.mem k), hz.injective, hz.sum_eq_zero⟩
  have hres := sum_reducedModulus_ge_add_dirichletIntegral hpair_ext hz_ext (fun _ ↦ hpair)
    (fun _ ↦ hsub) (fun i j hij ↦ False.elim (hij (Subsingleton.elim i j))) (fun _ ↦ Subset.rfl)
    (fun _ ↦ hz) (sigmaUniqueFinEquiv m) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  simp only [Fin.sum_univ_one] at hres
  exact ⟨hz_ext, hres.1 0, hres.2.1, hres.2.2⟩

end DomainMonotonicity

/-! ### 3. Corollary 2.7: Two subdomains in the unit ball, explicit 3D inequality, and witnesses -/

section UnitBallTwoSubdomains

/-- For any subset $S \subseteq B(c, \rho)$ and closed set $\Gamma_1$ containing
$\partial S \cap B(c, \rho)$, every point of $\partial S \cap \overline{B(c, \rho) \setminus S}$
belongs to $\Gamma_1$. -/
theorem frontier_inter_closure_sdiff_subset_of_ball {n : ℕ}
    (c : EuclideanSpace ℝ (Fin n)) {ρ : ℝ}
    {S Γ₁ : Set (EuclideanSpace ℝ (Fin n))}
    (hsub : S ⊆ Metric.ball c ρ) (hΓ₁_cl : IsClosed Γ₁)
    (hfr : frontier S ∩ Metric.ball c ρ ⊆ Γ₁) :
    frontier S ∩ closure (Metric.ball c ρ \ S) ⊆ Γ₁ := by
  have hdense : frontier S ∩ closure (Metric.ball c ρ \ S) ⊆
      closure (Metric.ball c ρ ∩ frontier S) := by
    intro x ⟨hxfr, hxcl⟩
    rw [_root_.mem_closure_iff]
    intro U hUo hxU
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hUo x hxU
    obtain ⟨y, hyb, hyS⟩ := _root_.mem_closure_iff.mp (frontier_subset_closure hxfr)
      (Metric.ball x ε) Metric.isOpen_ball (Metric.mem_ball_self hε)
    obtain ⟨z, hzb, hzB, hznS⟩ := _root_.mem_closure_iff.mp hxcl
      (Metric.ball x ε) Metric.isOpen_ball (Metric.mem_ball_self hε)
    by_contra hnot
    let W : Set (EuclideanSpace ℝ (Fin n)) := Metric.ball x ε ∩ Metric.ball c ρ
    have hW_nfr : ∀ w ∈ W, w ∉ frontier S := fun w hw hwfr ↦
      hnot ⟨w, hball hw.1, hw.2, hwfr⟩
    have hW_cov : W ⊆ interior S ∪ (closure S)ᶜ := fun w hw ↦ by
      by_cases hwcl : w ∈ closure S
      · left
        by_contra hni
        exact hW_nfr w hw ⟨hwcl, hni⟩
      · right; exact hwcl
    have hy_in : y ∈ W ∩ interior S := by
      refine ⟨⟨hyb, hsub hyS⟩, ?_⟩
      by_contra hni
      exact hW_nfr y ⟨hyb, hsub hyS⟩ ⟨subset_closure hyS, hni⟩
    have hW_conn : IsPreconnected W :=
      ((convex_ball x ε).inter (convex_ball c ρ)).isPreconnected
    have hW_sub := hW_conn.subset_left_of_subset_union isOpen_interior
      isClosed_closure.isOpen_compl
      (Set.disjoint_compl_right_iff_subset.mpr interior_subset_closure)
      hW_cov ⟨y, hy_in⟩
    exact hznS (interior_subset (hW_sub ⟨hzb, hzB⟩))
  exact frontier_inter_closure_sdiff_subset_of_dense hΓ₁_cl
    (Set.inter_comm (frontier S) (Metric.ball c ρ) ▸ hfr) hdense

private lemma frontier_inter_ball_nonempty_of_disjoint {n : ℕ}
    {c : EuclideanSpace ℝ (Fin n)} {ρ : ℝ}
    {D₁ D₂ : Set (EuclideanSpace ℝ (Fin n))}
    (h₁_open : IsOpen D₁) (hdisj : Disjoint D₁ D₂)
    (h₁ : D₁ ⊆ Metric.ball c ρ) (h₂ : D₂ ⊆ Metric.ball c ρ)
    (ha₁ : D₁.Nonempty) (ha₂ : D₂.Nonempty) :
    (frontier D₁ ∩ Metric.ball c ρ).Nonempty := by
  by_contra hempty
  have hnfr : ∀ w ∈ Metric.ball c ρ, w ∉ frontier D₁ :=
    fun w hwB hwfr ↦ hempty ⟨w, hwfr, hwB⟩
  have hcov : Metric.ball c ρ ⊆ interior D₁ ∪ (closure D₁)ᶜ := fun w hwB ↦ by
    by_cases hwcl : w ∈ closure D₁
    · left
      by_contra hni
      exact hnfr w hwB ⟨hwcl, hni⟩
    · right; exact hwcl
  obtain ⟨a₁, ha₁⟩ := ha₁
  obtain ⟨a₂, ha₂⟩ := ha₂
  have ha₁_int : a₁ ∈ Metric.ball c ρ ∩ interior D₁ :=
    ⟨h₁ ha₁, h₁_open.interior_eq.symm ▸ ha₁⟩
  have hsub := (convex_ball c ρ).isPreconnected.subset_left_of_subset_union isOpen_interior
    isClosed_closure.isOpen_compl
    (Set.disjoint_compl_right_iff_subset.mpr interior_subset_closure)
    hcov ⟨a₁, ha₁_int⟩
  exact Set.disjoint_left.mp hdisj (interior_subset (hsub (h₂ ha₂))) ha₂

/-- Two-subdomain unit-ball inequality for regular constants of weak Robin pairs, with explicit
Dirichlet energy remainder terms. -/
theorem reducedModulus_two_subdomains_unitBall {n : ℕ}
    (hpairU : IsWeakRobinPair (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) ∅)
    {D₁ D₂ Γ₁ Γ₂ : Set (EuclideanSpace ℝ (Fin n))}
    (hpair₁ : IsWeakRobinPair D₁ Γ₁) (hpair₂ : IsWeakRobinPair D₂ Γ₂)
    (hdisj : Disjoint D₁ D₂)
    (h₁ : D₁ ⊆ Metric.ball 0 1) (h₂ : D₂ ⊆ Metric.ball 0 1)
    (hfr₁ : frontier D₁ ∩ Metric.ball 0 1 ⊆ Γ₁)
    (hfr₂ : frontier D₂ ∩ Metric.ball 0 1 ⊆ Γ₂)
    {a₁ a₂ : EuclideanSpace ℝ (Fin n)} (ha₁ : a₁ ∈ D₁) (ha₂ : a₂ ∈ D₂) :
    let u := potentialFun (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) ∅ ![a₁, a₂] ![1, -1]
    MeasureTheory.IntegrableOn
      (fun x ↦ ‖∇ (u - robinFunction D₁ Γ₁ a₁) x‖ ^ 2) D₁ MeasureTheory.volume ∧
    MeasureTheory.IntegrableOn
      (fun x ↦ ‖∇ (u + robinFunction D₂ Γ₂ a₂) x‖ ^ 2) D₂ MeasureTheory.volume ∧
    (robinRegularConst D₁ Γ₁ a₁ + robinRegularConst D₂ Γ₂ a₂ +
      dirichletIntegral (u - robinFunction D₁ Γ₁ a₁) D₁ +
      dirichletIntegral (u + robinFunction D₂ Γ₂ a₂) D₂ ≤
      reducedModulus (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) ∅ ![a₁, a₂] ![1, -1]) ∧
    robinRegularConst D₁ Γ₁ a₁ + robinRegularConst D₂ Γ₂ a₂ ≤
      reducedModulus (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) ∅ ![a₁, a₂] ![1, -1] := by
  have hΓ₁_ne : Γ₁.Nonempty := (frontier_inter_ball_nonempty_of_disjoint
    hpair₁.isBoundedDomain.isOpen hdisj h₁ h₂ ⟨a₁, ha₁⟩ ⟨a₂, ha₂⟩).mono hfr₁
  have hΓ₂_ne : Γ₂.Nonempty := (frontier_inter_ball_nonempty_of_disjoint
    hpair₂.isBoundedDomain.isOpen hdisj.symm h₂ h₁ ⟨a₂, ha₂⟩ ⟨a₁, ha₁⟩).mono hfr₂
  have hne : a₁ ≠ a₂ := fun h ↦ Set.disjoint_left.mp hdisj ha₁ (h ▸ ha₂)
  have hzU : IsValidPoleConfig (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) ∅
      ![a₁, a₂] ![1, -1] := by
    refine isValidPoleConfig_iff.mpr ⟨fun k ↦ ?_, fun i j hij ↦ ?_, fun _ ↦ by
      norm_num [Fin.sum_univ_two]⟩
    · fin_cases k <;> [exact h₁ ha₁; exact h₂ ha₂]
    · fin_cases i <;> fin_cases j
      · rfl
      · exact absurd hij hne
      · exact absurd hij.symm hne
      · rfl
  let Dsub : Fin 2 → Set (EuclideanSpace ℝ (Fin n)) := ![D₁, D₂]
  let Γsub : Fin 2 → Set (EuclideanSpace ℝ (Fin n)) := ![Γ₁, Γ₂]
  let zSub : ∀ _ : Fin 2, Fin 1 → EuclideanSpace ℝ (Fin n) := fun i _ ↦ ![a₁, a₂] i
  let δSub : ∀ _ : Fin 2, Fin 1 → ℝ := fun i _ ↦ ![1, -1] i
  have hpair_sub : ∀ i : Fin 2, IsWeakRobinPair (Dsub i) (Γsub i) := fun i ↦ by
    fin_cases i <;> assumption
  have hsub_D : ∀ i : Fin 2, Dsub i ⊆ Metric.ball 0 1 := fun i ↦ by
    fin_cases i <;> assumption
  have hdisj_sub : Pairwise fun i j : Fin 2 ↦ Disjoint (Dsub i) (Dsub j) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j
    · exact False.elim (hij rfl)
    · exact hdisj
    · exact hdisj.symm
    · exact False.elim (hij rfl)
  have hcond1 : ∀ i : Fin 2,
      frontier (Dsub i) ∩ closure (Metric.ball 0 1 \ Dsub i) ⊆ Γsub i := fun i ↦ by
    fin_cases i
    · exact frontier_inter_closure_sdiff_subset_of_ball 0 h₁ hpair₁.isClosed hfr₁
    · exact frontier_inter_closure_sdiff_subset_of_ball 0 h₂ hpair₂.isClosed hfr₂
  have hz_sub : ∀ i : Fin 2, IsValidPoleConfig (Dsub i) (Γsub i) (zSub i) (δSub i) := fun i ↦ by
    fin_cases i
    · exact isValidPoleConfig_iff.mpr ⟨fun _ ↦ ha₁, fun a b _ ↦ Subsingleton.elim a b,
        fun hempty ↦ False.elim (hΓ₁_ne.ne_empty hempty)⟩
    · exact isValidPoleConfig_iff.mpr ⟨fun _ ↦ ha₂, fun a b _ ↦ Subsingleton.elim a b,
        fun hempty ↦ False.elim (hΓ₂_ne.ne_empty hempty)⟩
  have hres := reducedModulus_subdomains_le hpairU hzU hpair_sub hsub_D hdisj_sub hcond1
    (fun _ _ hx ↦ False.elim hx.1) hz_sub (sigmaFinOneEquiv 2)
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl)
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl)
  have hu0 : potentialFun (Dsub 0) (Γsub 0) (zSub 0) (δSub 0) = robinFunction D₁ Γ₁ a₁ := by
    ext x
    dsimp only [Dsub, Γsub, zSub, δSub]
    rw [potentialFun_apply, Fin.sum_univ_one]
    simp only [Fin.isValue, Matrix.cons_val_zero, one_mul]
  have hu1 : potentialFun (Dsub 1) (Γsub 1) (zSub 1) (δSub 1) = -robinFunction D₂ Γ₂ a₂ := by
    ext x
    dsimp only [Dsub, Γsub, zSub, δSub]
    rw [potentialFun_apply, Fin.sum_univ_one]
    simp only [Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one, neg_one_mul,
      Pi.neg_apply]
  have hm0 : reducedModulus (Dsub 0) (Γsub 0) (zSub 0) (δSub 0) =
      robinRegularConst D₁ Γ₁ a₁ := by
    dsimp only [Dsub, Γsub, zSub, δSub]
    rw [reducedModulus_fin_one]
    simp only [Fin.isValue, Matrix.cons_val_zero, one_pow, one_mul]
  have hm1 : reducedModulus (Dsub 1) (Γsub 1) (zSub 1) (δSub 1) =
      robinRegularConst D₂ Γ₂ a₂ := by
    dsimp only [Dsub, Γsub, zSub, δSub]
    rw [reducedModulus_fin_one]
    simp only [Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one, even_two,
      Even.neg_pow, one_pow, one_mul]
  have hsub_add : potentialFun (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) ∅ ![a₁, a₂] ![1, -1] -
        potentialFun (Dsub 1) (Γsub 1) (zSub 1) (δSub 1) =
      potentialFun (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) ∅ ![a₁, a₂] ![1, -1] +
        robinFunction D₂ Γ₂ a₂ := by
    rw [hu1, sub_neg_eq_add]
  have hint0 := hres.1 0
  have hint1 := hres.1 1
  rw [hu0] at hint0
  rw [hsub_add] at hint1
  dsimp only [Dsub] at hint0 hint1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hint0 hint1
  have hineq1 := hres.2.1
  have hineq2 := hres.2.2
  simp only [Fin.sum_univ_two, Fin.isValue] at hineq1 hineq2
  rw [hm0, hm1, hu0, hsub_add] at hineq1
  dsimp only [Dsub] at hineq1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hineq1
  rw [hm0, hm1] at hineq2
  exact ⟨hint0, hint1, by linarith, hineq2⟩

/-- Two-subdomain unit-ball inequality for positive Robin radii in $\mathbb{R}^n$ ($n \ge 3$). -/
theorem harmonicRadius_two_subdomains_unitBall {n : ℕ}
    (hpairU : IsWeakRobinPair (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) ∅)
    {D₁ D₂ Γ₁ Γ₂ : Set (EuclideanSpace ℝ (Fin n))}
    (hpair₁ : IsWeakRobinPair D₁ Γ₁) (hpair₂ : IsWeakRobinPair D₂ Γ₂)
    (hdisj : Disjoint D₁ D₂)
    (h₁ : D₁ ⊆ Metric.ball 0 1) (h₂ : D₂ ⊆ Metric.ball 0 1)
    (hfr₁ : frontier D₁ ∩ Metric.ball 0 1 ⊆ Γ₁)
    (hfr₂ : frontier D₂ ∩ Metric.ball 0 1 ⊆ Γ₂)
    {a₁ a₂ : EuclideanSpace ℝ (Fin n)} (ha₁ : a₁ ∈ D₁) (ha₂ : a₂ ∈ D₂)
    {r₁ r₂ : ℝ} (hr₁ : HasRobinRadius D₁ Γ₁ a₁ r₁) (hr₂ : HasRobinRadius D₂ Γ₂ a₂ r₂) :
    -fundamentalConst n * r₁ ^ (2 - (n : ℝ)) - fundamentalConst n * r₂ ^ (2 - (n : ℝ)) ≤
      reducedModulus (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) ∅ ![a₁, a₂] ![1, -1] := by
  have hΓ₁_ne : Γ₁.Nonempty := (frontier_inter_ball_nonempty_of_disjoint
    hpair₁.isBoundedDomain.isOpen hdisj h₁ h₂ ⟨a₁, ha₁⟩ ⟨a₂, ha₂⟩).mono hfr₁
  have hΓ₂_ne : Γ₂.Nonempty := (frontier_inter_ball_nonempty_of_disjoint
    hpair₂.isBoundedDomain.isOpen hdisj.symm h₂ h₁ ⟨a₂, ha₂⟩ ⟨a₁, ha₁⟩).mono hfr₂
  obtain ⟨g₁, hg₁⟩ := hr₁.exists_isRobinFunction
  obtain ⟨g₂, hg₂⟩ := hr₂.exists_isRobinFunction
  have hc₁ : robinRegularConst D₁ Γ₁ a₁ = -fundamentalConst n * r₁ ^ (2 - (n : ℝ)) := by
    rw [robinRegularConst_def]
    exact ((hpair₁.isRobinFunction_robinFunction ha₁).eq_of_nonempty hpairU.dim_ge_three hΓ₁_ne
      hg₁).2
  have hc₂ : robinRegularConst D₂ Γ₂ a₂ = -fundamentalConst n * r₂ ^ (2 - (n : ℝ)) := by
    rw [robinRegularConst_def]
    exact ((hpair₂.isRobinFunction_robinFunction ha₂).eq_of_nonempty hpairU.dim_ge_three hΓ₂_ne
      hg₂).2
  have hineq := (reducedModulus_two_subdomains_unitBall hpairU hpair₁ hpair₂ hdisj h₁ h₂ hfr₁ hfr₂
    ha₁ ha₂).2.2.2
  linarith

/-- Explicit 3D unit-ball inequality for two disjoint subdomains, valid for all
$a_1 \ne a_2 \in B(0, 1)$ including $a_2 = 0$. -/
theorem corollary3_explicit_three
    {D₁ D₂ Γ₁ Γ₂ : Set (EuclideanSpace ℝ (Fin 3))}
    (hpair₁ : IsWeakRobinPair D₁ Γ₁) (hpair₂ : IsWeakRobinPair D₂ Γ₂)
    (hdisj : Disjoint D₁ D₂)
    (h₁ : D₁ ⊆ Metric.ball 0 1) (h₂ : D₂ ⊆ Metric.ball 0 1)
    (hfr₁ : frontier D₁ ∩ Metric.ball 0 1 ⊆ Γ₁)
    (hfr₂ : frontier D₂ ∩ Metric.ball 0 1 ⊆ Γ₂)
    {a₁ a₂ : EuclideanSpace ℝ (Fin 3)} (ha₁ : a₁ ∈ D₁) (ha₂ : a₂ ∈ D₂)
    {r₁ r₂ : ℝ} (hr₁ : HasRobinRadius D₁ Γ₁ a₁ r₁) (hr₂ : HasRobinRadius D₂ Γ₂ a₂ r₂) :
    -(r₁⁻¹) - (r₂⁻¹) ≤
      -2 * ‖a₁ - a₂‖⁻¹ - 2 * (Real.sqrt (reflectionPoly3D a₁ a₂))⁻¹ +
        2 * Real.log (1 - ⟪a₁, a₂⟫_ℝ + Real.sqrt (reflectionPoly3D a₁ a₂)) +
        (1 - ‖a₁‖ ^ 2)⁻¹ + (1 - ‖a₂‖ ^ 2)⁻¹ -
        Real.log (4 * (1 - ‖a₁‖ ^ 2) * (1 - ‖a₂‖ ^ 2)) := by
  have hne : a₁ ≠ a₂ := fun h ↦ Set.disjoint_left.mp hdisj ha₁ (h ▸ ha₂)
  have hineq := harmonicRadius_two_subdomains_unitBall isWeakRobinPair_unitBall_empty hpair₁ hpair₂
    hdisj h₁ h₂ hfr₁ hfr₂ ha₁ ha₂ hr₁ hr₂
  have hmul := mul_le_mul_of_nonneg_left hineq (by positivity : 0 ≤ 4 * Real.pi)
  have h4pi : (4 * Real.pi : ℝ) ≠ 0 := by positivity
  have hlhs : (4 * Real.pi) * (-fundamentalConst 3 * r₁ ^ (2 - ((3 : ℕ) : ℝ)) -
      fundamentalConst 3 * r₂ ^ (2 - ((3 : ℕ) : ℝ))) = -(r₁⁻¹) - (r₂⁻¹) := by
    rw [fundamentalConst_three, show (2 : ℝ) - ((3 : ℕ) : ℝ) = -1 by norm_num]
    simp_rw [Real.rpow_neg_one]
    field_simp [h4pi]
  have hrhs : (4 * Real.pi) *
        reducedModulus (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) ∅ ![a₁, a₂] ![1, -1] =
      -2 * ‖a₁ - a₂‖⁻¹ - 2 * (Real.sqrt (reflectionPoly3D a₁ a₂))⁻¹ +
        2 * Real.log (1 - ⟪a₁, a₂⟫_ℝ + Real.sqrt (reflectionPoly3D a₁ a₂)) +
        (1 - ‖a₁‖ ^ 2)⁻¹ + (1 - ‖a₂‖ ^ 2)⁻¹ -
        Real.log (4 * (1 - ‖a₁‖ ^ 2) * (1 - ‖a₂‖ ^ 2)) := by
    rw [reducedModulus_unitBall_empty_two (h₁ ha₁) (h₂ ha₂) hne, ← mul_assoc,
      mul_inv_cancel₀ h4pi, one_mul]
  rw [hlhs, hrhs] at hmul
  exact hmul

/-- Literal 3D unit-ball inequality when $a_2 \ne 0$. -/
theorem corollary3_explicit_three_ne_zero
    {D₁ D₂ Γ₁ Γ₂ : Set (EuclideanSpace ℝ (Fin 3))}
    (hpair₁ : IsWeakRobinPair D₁ Γ₁) (hpair₂ : IsWeakRobinPair D₂ Γ₂)
    (hdisj : Disjoint D₁ D₂)
    (h₁ : D₁ ⊆ Metric.ball 0 1) (h₂ : D₂ ⊆ Metric.ball 0 1)
    (hfr₁ : frontier D₁ ∩ Metric.ball 0 1 ⊆ Γ₁)
    (hfr₂ : frontier D₂ ∩ Metric.ball 0 1 ⊆ Γ₂)
    {a₁ a₂ : EuclideanSpace ℝ (Fin 3)} (ha₁ : a₁ ∈ D₁) (ha₂ : a₂ ∈ D₂) (ha₂0 : a₂ ≠ 0)
    {r₁ r₂ : ℝ} (hr₁ : HasRobinRadius D₁ Γ₁ a₁ r₁) (hr₂ : HasRobinRadius D₂ Γ₂ a₂ r₂) :
    -(r₁⁻¹) - (r₂⁻¹) ≤
      -2 / ‖a₁ - a₂‖ - 2 * ‖a₂‖ / ‖‖a₂‖ ^ 2 • a₁ - a₂‖ +
        2 * Real.log |1 - ⟪a₁, a₂⟫_ℝ + ‖‖a₂‖ ^ 2 • a₁ - a₂‖ / ‖a₂‖| +
        (1 - ‖a₁‖ ^ 2)⁻¹ + (1 - ‖a₂‖ ^ 2)⁻¹ -
        Real.log (4 * (1 - ‖a₁‖ ^ 2) * (1 - ‖a₂‖ ^ 2)) := by
  have hne : a₁ ≠ a₂ := fun h ↦ Set.disjoint_left.mp hdisj ha₁ (h ▸ ha₂)
  have hineq := harmonicRadius_two_subdomains_unitBall isWeakRobinPair_unitBall_empty hpair₁ hpair₂
    hdisj h₁ h₂ hfr₁ hfr₂ ha₁ ha₂ hr₁ hr₂
  have hmul := mul_le_mul_of_nonneg_left hineq (by positivity : 0 ≤ 4 * Real.pi)
  have h4pi : (4 * Real.pi : ℝ) ≠ 0 := by positivity
  have hlhs : (4 * Real.pi) * (-fundamentalConst 3 * r₁ ^ (2 - ((3 : ℕ) : ℝ)) -
      fundamentalConst 3 * r₂ ^ (2 - ((3 : ℕ) : ℝ))) = -(r₁⁻¹) - (r₂⁻¹) := by
    rw [fundamentalConst_three, show (2 : ℝ) - ((3 : ℕ) : ℝ) = -1 by norm_num]
    simp_rw [Real.rpow_neg_one]
    field_simp [h4pi]
  rw [hlhs, reducedModulus_unitBall_empty_two_ne_zero (h₁ ha₁) (h₂ ha₂) hne ha₂0] at hmul
  exact hmul

end UnitBallTwoSubdomains

/-! ### 4. 3D half-ball equality and positive regular-constant witnesses -/

section HalfBallWitnesses

/-- The upper and lower 3D half-balls with equatorial disk Dirichlet boundary satisfy all
hypotheses of the two-subdomain unit-ball inequality. -/
theorem halfBall3D_unitBall_hypotheses :
    Disjoint upperHalfBall3D lowerHalfBall3D ∧
    upperHalfBall3D ⊆ Metric.ball 0 1 ∧
    lowerHalfBall3D ⊆ Metric.ball 0 1 ∧
    frontier upperHalfBall3D ∩ Metric.ball 0 1 ⊆ equatorDisk3D ∧
    frontier lowerHalfBall3D ∩ Metric.ball 0 1 ⊆ equatorDisk3D := by
  refine ⟨disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_,
    fun x hx ↦ mem_ball_zero_iff.mpr (mem_upperHalfBall3D_iff.mp hx).1,
    fun x hx ↦ mem_ball_zero_iff.mpr (mem_lowerHalfBall3D_iff.mp hx).1,
    fun x ⟨hxfr, hxB⟩ ↦ ?_, fun x ⟨hxfr, hxB⟩ ↦ ?_⟩
  · linarith [(mem_upperHalfBall3D_iff.mp hx₁).2, (mem_lowerHalfBall3D_iff.mp hx₂).2]
  · have hcl1 : closure upperHalfBall3D ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
      closure_minimal (fun y hy ↦ mem_closedBall_zero_iff.mpr
        (mem_upperHalfBall3D_iff.mp hy).1.le) isClosed_closedBall
    have hcl2 : closure upperHalfBall3D ⊆ {y : EuclideanSpace ℝ (Fin 3) | 0 ≤ y 2} :=
      closure_minimal (fun y hy ↦ (mem_upperHalfBall3D_iff.mp hy).2.le)
        (isClosed_le continuous_const (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 2))
    have hxcl1 : ‖x‖ ≤ 1 := mem_closedBall_zero_iff.mp (hcl1 (frontier_subset_closure hxfr))
    have hxcl2 : 0 ≤ x 2 := hcl2 (frontier_subset_closure hxfr)
    have hxB' : ‖x‖ < 1 := mem_ball_zero_iff.mp hxB
    have hnpos : ¬ 0 < x 2 := fun hpos ↦ hxfr.2 (by
      rw [isBoundedDomain_upperHalfBall3D.isOpen.interior_eq]
      exact mem_upperHalfBall3D_iff.mpr ⟨hxB', hpos⟩)
    exact mem_equatorDisk3D_iff.mpr ⟨hxcl1, le_antisymm (not_lt.mp hnpos) hxcl2⟩
  · have hcl1 : closure lowerHalfBall3D ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
      closure_minimal (fun y hy ↦ mem_closedBall_zero_iff.mpr
        (mem_lowerHalfBall3D_iff.mp hy).1.le) isClosed_closedBall
    have hcl2 : closure lowerHalfBall3D ⊆ {y : EuclideanSpace ℝ (Fin 3) | y 2 ≤ 0} :=
      closure_minimal (fun y hy ↦ (mem_lowerHalfBall3D_iff.mp hy).2.le)
        (isClosed_le (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 2) continuous_const)
    have hxcl1 : ‖x‖ ≤ 1 := mem_closedBall_zero_iff.mp (hcl1 (frontier_subset_closure hxfr))
    have hxcl2 : x 2 ≤ 0 := hcl2 (frontier_subset_closure hxfr)
    have hxB' : ‖x‖ < 1 := mem_ball_zero_iff.mp hxB
    have hnneg : ¬ x 2 < 0 := fun hneg ↦ hxfr.2 (by
      rw [isBoundedDomain_lowerHalfBall3D.isOpen.interior_eq]
      exact mem_lowerHalfBall3D_iff.mpr ⟨hxB', hneg⟩)
    exact mem_equatorDisk3D_iff.mpr ⟨hxcl1, le_antisymm hxcl2 (not_lt.mp hnneg)⟩

private lemma upperHalfBall3D_lowerHalfBall3D_regularConst_eq_and_add
    {a₁ : EuclideanSpace ℝ (Fin 3)} (ha₁ : a₁ ∈ upperHalfBall3D) :
    let a₂ := reflectZ3D a₁
    a₂ ∈ lowerHalfBall3D ∧
    robinRegularConst lowerHalfBall3D equatorDisk3D a₂ =
      robinRegularConst upperHalfBall3D equatorDisk3D a₁ ∧
    robinRegularConst upperHalfBall3D equatorDisk3D a₁ +
        robinRegularConst lowerHalfBall3D equatorDisk3D a₂ =
      reducedModulus (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) ∅ ![a₁, a₂] ![1, -1] := by
  intro a₂
  obtain ⟨ha₁_norm, ha₁_pos⟩ := mem_upperHalfBall3D_iff.mp ha₁
  have ha₂_mem : a₂ ∈ lowerHalfBall3D := by
    rw [mem_lowerHalfBall3D_iff, norm_reflectZ3D, reflectZ3D_apply]
    exact ⟨ha₁_norm, by simp; linarith⟩
  have hΓne : equatorDisk3D.Nonempty := ⟨0, by simp⟩
  have hc₁ : robinRegularConst upperHalfBall3D equatorDisk3D a₁ =
      unitBallNeumann3D_regularConst a₁ - unitBallNeumann3D a₂ a₁ := by
    rw [robinRegularConst_def]
    exact ((isWeakRobinPair_upperHalfBall3D_equator.isRobinFunction_robinFunction
      ha₁).eq_of_nonempty le_rfl hΓne (isRobinFunction_upperHalfBall3D_equator ha₁)).2
  have hc₂ : robinRegularConst lowerHalfBall3D equatorDisk3D a₂ =
      unitBallNeumann3D_regularConst a₂ - unitBallNeumann3D a₁ a₂ := by
    rw [robinRegularConst_def]
    have h := ((isWeakRobinPair_lowerHalfBall3D_equator.isRobinFunction_robinFunction
      ha₂_mem).eq_of_nonempty le_rfl hΓne (isRobinFunction_lowerHalfBall3D_equator ha₂_mem)).2
    simpa [a₂] using h
  have hsym : robinRegularConst lowerHalfBall3D equatorDisk3D a₂ =
      robinRegularConst upperHalfBall3D equatorDisk3D a₁ := by
    rw [hc₁, hc₂, unitBallNeumann3D_regularConst_def, unitBallNeumann3D_regularConst_def,
      norm_reflectZ3D, unitBallNeumann3D_comm a₁ a₂]
  have hne : a₁ ≠ a₂ := fun h ↦ by
    have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) h
    simp only [a₂, reflectZ3D_apply, ↓reduceIte] at h2
    linarith
  have hvalid : IsValidPoleConfig (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) ∅
      ![a₁, a₂] ![1, -1] := by
    refine isValidPoleConfig_iff.mpr ⟨fun k ↦ ?_, fun i j hij ↦ ?_, fun _ ↦ by
      norm_num [Fin.sum_univ_two]⟩
    · fin_cases k
      · exact mem_ball_zero_iff.mpr ha₁_norm
      · exact mem_ball_zero_iff.mpr (by simpa [a₂] using ha₁_norm)
    · fin_cases i <;> fin_cases j
      · rfl
      · exact absurd hij hne
      · exact absurd hij.symm hne
      · rfl
  have hg : ∀ k : Fin 2, IsRobinFunction (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) ∅
      (![a₁, a₂] k) (unitBallNeumann3D (![a₁, a₂] k))
      (unitBallNeumann3D_regularConst (![a₁, a₂] k)) := fun k ↦ by
    fin_cases k
    · exact isRobinFunction_unitBallNeumann3D ha₁_norm
    · exact isRobinFunction_unitBallNeumann3D (by simpa [a₂] using ha₁_norm)
  have hmod : reducedModulus (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) ∅ ![a₁, a₂] ![1, -1] =
      robinRegularConst upperHalfBall3D equatorDisk3D a₁ +
        robinRegularConst lowerHalfBall3D equatorDisk3D a₂ := by
    rw [← reducedModulusWith_eq_reducedModulus isWeakRobinPair_unitBall_empty hvalid hg,
      reducedModulusWith_def, Fin.sum_univ_two]
    simp only [expansionConstWith_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    rw [show (Finset.univ : Finset (Fin 2)).erase 0 = {1} from by decide,
      show (Finset.univ : Finset (Fin 2)).erase 1 = {0} from by decide,
      Finset.sum_singleton, Finset.sum_singleton, hc₁, hc₂]
    norm_num [Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  exact ⟨ha₂_mem, hsym, hmod.symm⟩

/-- Non-vacuity and exact equality witness for Corollary 2.7 in $\mathbb{R}^3$: for the upper and
lower unit half-balls with equatorial disk Dirichlet boundary and poles $(0, 0, \pm 1/5)$, both
domains have positive Robin radii and achieve exact equality. -/
theorem corollary3_equality_halfBall_witness :
    let a₁ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 (1 / 5 : ℝ)
    let a₂ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 (-1 / 5 : ℝ)
    ∃ r₁ > 0, ∃ r₂ > 0,
      HasRobinRadius upperHalfBall3D equatorDisk3D a₁ r₁ ∧
      HasRobinRadius lowerHalfBall3D equatorDisk3D a₂ r₂ ∧
      -(r₁⁻¹) - (r₂⁻¹) =
        (4 * Real.pi) *
          reducedModulus (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) ∅ ![a₁, a₂] ![1, -1] := by
  intro a₁ a₂
  have ha₁ : a₁ ∈ upperHalfBall3D := by
    rw [mem_upperHalfBall3D_iff, PiLp.norm_single, PiLp.single_apply]
    norm_num
  have href : reflectZ3D a₁ = a₂ := by
    ext i; fin_cases i <;> simp [a₁, a₂, reflectZ3D_apply]; norm_num
  obtain ⟨ha₂_mem, hsym, hadd⟩ := upperHalfBall3D_lowerHalfBall3D_regularConst_eq_and_add ha₁
  rw [href] at ha₂_mem hsym hadd
  let c := robinRegularConst upperHalfBall3D equatorDisk3D a₁
  have hc_neg : c < 0 := robinRegularConst_upperHalfBall3D_equator_one_fifth_neg
  have hc_pos : 0 < -(4 * Real.pi * c) :=
    neg_pos.mpr (mul_neg_of_pos_of_neg (by positivity) hc_neg)
  let r : ℝ := (-(4 * Real.pi * c))⁻¹
  have hr_pos : 0 < r := inv_pos.mpr hc_pos
  have hcr : -fundamentalConst 3 * r ^ (2 - ((3 : ℕ) : ℝ)) = c := by
    rw [fundamentalConst_three, show (2 : ℝ) - ((3 : ℕ) : ℝ) = -1 by norm_num, Real.rpow_neg_one,
      inv_inv]
    field_simp [Real.pi_pos.ne']
  have hrob₁ := isWeakRobinPair_upperHalfBall3D_equator.isRobinFunction_robinFunction ha₁
  rw [robinFunction_self] at hrob₁
  have hrob₂ := isWeakRobinPair_lowerHalfBall3D_equator.isRobinFunction_robinFunction ha₂_mem
  rw [robinFunction_self, hsym] at hrob₂
  refine ⟨r, hr_pos, r, hr_pos, ?_, ?_, ?_⟩
  · rw [hasRobinRadius_iff]
    refine ⟨hr_pos, robinFunction upperHalfBall3D equatorDisk3D a₁, ?_⟩
    rw [hcr]
    exact hrob₁
  · rw [hasRobinRadius_iff]
    refine ⟨hr_pos, robinFunction lowerHalfBall3D equatorDisk3D a₂, ?_⟩
    rw [hcr]
    exact hrob₂
  · have heq_r : -(r⁻¹) = (4 * Real.pi) * c := by
      rw [inv_inv]; ring
    rw [← hadd, hsym]
    linarith [heq_r]

/-- Regular-constant equality witness at $(0, 0, \pm 4/5)$: both regular constants are strictly
positive (see Eq. (3) and `README.md`), so Robin radii do not exist, yet the regular-constant
equality still holds verbatim. -/
theorem corollary3_equality_positive_regularConst_witness :
    let a₁ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 (4 / 5 : ℝ)
    let a₂ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 (-4 / 5 : ℝ)
    0 < robinRegularConst upperHalfBall3D equatorDisk3D a₁ ∧
    0 < robinRegularConst lowerHalfBall3D equatorDisk3D a₂ ∧
    robinRegularConst upperHalfBall3D equatorDisk3D a₁ +
        robinRegularConst lowerHalfBall3D equatorDisk3D a₂ =
      reducedModulus (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) ∅ ![a₁, a₂] ![1, -1] := by
  intro a₁ a₂
  have ha₁ : a₁ ∈ upperHalfBall3D := by
    rw [mem_upperHalfBall3D_iff, PiLp.norm_single, PiLp.single_apply]
    norm_num
  have href : reflectZ3D a₁ = a₂ := by
    ext i; fin_cases i <;> simp [a₁, a₂, reflectZ3D_apply]; norm_num
  obtain ⟨-, hsym, hadd⟩ := upperHalfBall3D_lowerHalfBall3D_regularConst_eq_and_add ha₁
  rw [href] at hsym hadd
  have hpos := robinRegularConst_upperHalfBall3D_equator_pos
  exact ⟨hpos, hsym.symm ▸ hpos, hadd⟩

end HalfBallWitnesses

end Papers.arxiv_1511_01662

end
