module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. A. Lykov, V. A. Malyshev, "Liouville
   ergodicity of linear multi-particle hamiltonian system with one marked particle velocity
   flips", arXiv:1503.04531, https://arxiv.org/abs/1503.04531. Public domain dedication under CC
   Public Domain (https://creativecommons.org/licenses/publicdomain/), provided without
   warranties. Modifications: formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_1503_04531.ActionAngle
public import Papers.arxiv_1503_04531.Defs
public import Papers.arxiv_1503_04531.MixingSubspace

import Mathlib.Topology.MetricSpace.Basic

/-!
# Contraction Theorem, Cube Lemma, and Sharp Closure Theorem

Formalizes the $(r, \tilde{p})$ and $(r, p)$ torus action transformation (`main.tex:463-547`),
contraction theorem (Theorem 5), cube lemma (Lemma 3), $\Delta$-contraction corollary
(Corollary 1), $g_1$-reachability lemma (Lemma 4), trajectory-reversal approximation
(`main.tex:786-803`), sharp closure theorem on $\mathcal{M}_h$ (Theorem 3), and the counterexample
at $\psi = 0$ (`arXiv:1503.04531`, `main.tex:327-332, 578-805, 1609-1674`).

## Formalization notes

- `main.tex:1667` has a factor-of-two typo in the proof of Lemma 3
  ($c(\gamma_k^2 - 1)/(2 f^-(\gamma_k)) = 2 f^+(\gamma_k)$, not $f^+$); `contractionWitnessMom`
  avoids it via quadratic factorization.
- Literal `main.tex:327-332` quantifies over $\psi \in L$, failing at $\psi = 0$
  (`not_literal_th_closure`); `closure_reachableSet_eq_energySurface` restricts to $\mathcal{M}_h$.
-/

public section

open Filter MeasureTheory Metric Module Set Topology
open scoped InnerProductSpace Matrix MatrixOrder Topology

namespace Papers.arxiv_1503_04531

noncomputable section

section TorusActionTransformation
variable {N : ℕ}

/-- Spectral expansion coefficient $\beta_k = (e_1, v_k)_2$ (`main.tex:471-474`). -/
def betaCoeff [NeZero N] (V : SymMatrix N) (k : Fin N) : ℝ := ⟪eVec 0, specBasis V k⟫_ℝ
lemma betaCoeff_def [NeZero N] (V : SymMatrix N) (k : Fin N) :
    betaCoeff V k = ⟪eVec 0, specBasis V k⟫_ℝ := by rfl

/-- Parseval identity $\sum_{k=1}^N \beta_k^2 = \|e_1\|_2^2 = 1$ (`main.tex:472`). -/
theorem sum_sq_betaCoeff [NeZero N] (V : SymMatrix N) : ∑ k : Fin N, betaCoeff V k ^ 2 = 1 := by
  have hrepr : eVec (0 : Fin N) = ∑ k : Fin N, betaCoeff V k • specBasis V k := by
    simpa only [betaCoeff_def, real_inner_comm] using ((specBasis V).sum_repr' (eVec 0)).symm
  rw [← show ⟪eVec (0 : Fin N), eVec 0⟫_ℝ = 1 by
    rw [real_inner_self_eq_norm_sq, norm_eVec, one_pow]]
  nth_rw 2 [hrepr]; simp only [inner_sum, inner_smul_right, betaCoeff_def]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- For $V \in \mathbf{V}^+$, every coefficient $\beta_k$ is nonzero (`main.tex:585`). -/
theorem betaCoeff_ne_zero_of_mem_Vplus [NeZero N] {V : SymMatrix N} (hV : V ∈ Vplus N)
    (k : Fin N) : betaCoeff V k ≠ 0 := by
  rw [betaCoeff_def, specBasis_def]
  exact eigenvectorBasis_inner_eVec_zero_ne_zero_of_mem_Vplus hV k

private lemma abs_betaCoeff_pos [NeZero N] {V : SymMatrix N} (hV : V ∈ Vplus N) (k : Fin N) :
    0 < |betaCoeff V k| := abs_pos.mpr (betaCoeff_ne_zero_of_mem_Vplus hV k)

/-- Relation $p_1 = \sum_{k=1}^N \tilde{p}_k \beta_k$ (`main.tex:491`). -/
theorem pPart_zero_eq_sum_pTilde_mul_betaCoeff [NeZero N] (V : SymMatrix N) (ψ : PhaseSpace N) :
    pPart ψ 0 = ∑ k : Fin N, pTilde V ψ k * betaCoeff V k := by
  rw [← inner_eVec_right 0 (pPart ψ)]; nth_rw 1 [pPart_eq_sum_pTilde V ψ]
  simp only [sum_inner, inner_smul_left, RCLike.conj_to_real]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [betaCoeff_def, real_inner_comm]

private lemma coord_zero_eq_sum_inner_mul_betaCoeff [NeZero N] (V : SymMatrix N)
    (p : CoordSpace N) : p 0 = ∑ k : Fin N, ⟪p, specBasis V k⟫_ℝ * betaCoeff V k := by
  simpa only [pPart_mkPhase, pTilde_mkPhase] using
    pPart_zero_eq_sum_pTilde_mul_betaCoeff V (mkPhase 0 p)

private lemma actionSq_velFlip [NeZero N] (V : SymMatrix N) (ψ : PhaseSpace N) (k : Fin N) :
    actionSq V (velFlip ψ) k = actionSq V ψ k + 4 * pPart ψ 0 ^ 2 * betaCoeff V k ^ 2 -
      4 * pPart ψ 0 * betaCoeff V k * pTilde V ψ k := by
  rw [actionSq_def, actionSq_def, qTilde_def, qPart_velFlip, ← qTilde_def, velFlip_apply,
    pTilde_sub, pTilde_smul, inner_gUnit_right, pTilde_def (ψ := gUnit), pPart_gUnit,
    ← betaCoeff_def]; ring

/-- Distinguished torus $\bar{r}^* = (|\beta_1|, \dots, |\beta_N|)$ (`main.tex:583-584`). -/
def rStar [NeZero N] (V : SymMatrix N) : Fin N → ℝ := fun k ↦ |betaCoeff V k|
lemma rStar_def [NeZero N] (V : SymMatrix N) : rStar V = fun k ↦ |betaCoeff V k| := by rfl
@[simp] lemma rStar_apply [NeZero N] (V : SymMatrix N) (k : Fin N) :
    rStar V k = |betaCoeff V k| := by rfl
/-- $\bar{r}^* \in \mathbf{T}$ (`main.tex:583`). -/
theorem rStar_mem_torusIndexSet [NeZero N] (V : SymMatrix N) : rStar V ∈ torusIndexSet N := by
  rw [mem_torusIndexSet_iff]
  exact ⟨fun _ ↦ abs_nonneg _, by simp_rw [rStar_apply, sq_abs]; exact sum_sq_betaCoeff V⟩

/-- Momentum projection $T_p(\bar{r}) = \{p \mid \exists q, (q, p)^T \in T(\bar{r})\}$
(`main.tex:522-524`). -/
def torusMomentumProj (V : SymMatrix N) (r : Fin N → ℝ) : Set (CoordSpace N) :=
  {p | ∃ q, mkPhase q p ∈ invTorus V r}
lemma torusMomentumProj_def (V : SymMatrix N) (r : Fin N → ℝ) :
    torusMomentumProj V r = {p | ∃ q, mkPhase q p ∈ invTorus V r} := by rfl
lemma torusMomentumProj_eq_image_pPart (V : SymMatrix N) (r : Fin N → ℝ) :
    torusMomentumProj V r = pPart '' invTorus V r := by
  ext p; exact ⟨fun ⟨q, hq⟩ ↦ ⟨mkPhase q p, hq, pPart_mkPhase q p⟩,
    fun ⟨ψ, _, h⟩ ↦ ⟨qPart ψ, by rwa [← h, mkPhase_qPart_pPart]⟩⟩

/-- Cube characterization ((16), `main.tex:606-613`):
$p \in T_p(\bar{r})$ iff $|\tilde{p}_k| \le r_k$ for all $k$. -/
theorem mem_torusMomentumProj_iff {V : SymMatrix N} (hV : V ∈ posDefSet N) {r : Fin N → ℝ}
    (hr : ∀ k, 0 ≤ r k) (p : CoordSpace N) :
    p ∈ torusMomentumProj V r ↔ ∀ k, |⟪p, specBasis V k⟫_ℝ| ≤ r k := by
  refine ⟨fun ⟨q, hq⟩ k ↦ ?_, fun hp ↦ ?_⟩
  · have hact : actionSq V (mkPhase q p) k = r k ^ 2 := by
      rw [← sq_action hV, (mem_invTorus_iff V r _).mp hq k]
    rw [actionSq_def, pTilde_mkPhase, qTilde_mkPhase] at hact
    exact abs_le.mpr (abs_le_of_sq_le_sq'
      (by nlinarith [specEig_pos hV k, sq_nonneg ⟪q, specBasis V k⟫_ℝ]) (hr k))
  · let q : CoordSpace N := ∑ k : Fin N,
      Real.sqrt ((r k ^ 2 - ⟪p, specBasis V k⟫_ℝ ^ 2) / specEig V k) • specBasis V k
    refine ⟨q, (mem_invTorus_iff V r (mkPhase q p)).mpr fun k ↦ ?_⟩
    have hsq : ⟪p, specBasis V k⟫_ℝ ^ 2 ≤ r k ^ 2 := by
      simpa [sq_abs] using sq_le_sq' (neg_le_of_abs_le (hp k)) (le_of_abs_le (hp k))
    have hω := specEig_pos hV k
    rw [action_def, actionSq_def, qTilde_mkPhase, pTilde_mkPhase, show ⟪q, specBasis V k⟫_ℝ =
        Real.sqrt ((r k ^ 2 - ⟪p, specBasis V k⟫_ℝ ^ 2) / specEig V k) by
        simp [q, sum_inner, inner_smul_left, orthonormal_iff_ite.mp (specBasis V).orthonormal],
      Real.sq_sqrt (div_nonneg (sub_nonneg.mpr hsq) hω.le), mul_div_cancel₀ _ hω.ne',
      add_sub_cancel, Real.sqrt_sq (hr k)]

/-- Compactness of any invariant torus $T(\bar{r})$ for $V \in \mathbf{V}$. -/
theorem isCompact_invTorus {V : SymMatrix N} (hV : V ∈ posDefSet N) (r : Fin N → ℝ) :
    IsCompact (invTorus V r) := by
  by_cases hr : ∀ k, 0 ≤ r k
  · rw [← range_invTorusEmbed V ((mem_posDefSet_iff V).mp hV) hr]
    exact isCompact_range (continuous_invTorusEmbed V r)
  · obtain ⟨k, hk⟩ := not_forall.mp hr
    exact (Set.eq_empty_of_forall_notMem fun ψ hψ ↦
      hk ((mem_invTorus_iff V r ψ).mp hψ k ▸ action_nonneg V ψ k)) ▸ isCompact_empty

/-- Compactness of the momentum projection $T_p(\bar{r})$ for $V \in \mathbf{V}$. -/
theorem isCompact_torusMomentumProj {V : SymMatrix N} (hV : V ∈ posDefSet N) (r : Fin N → ℝ) :
    IsCompact (torusMomentumProj V r) := by
  rw [torusMomentumProj_eq_image_pPart]; exact (isCompact_invTorus hV r).image continuous_pPart

/-- Squared torus action transformation $\Psi_k^2(\bar{r}, p)$ (`main.tex:516`). -/
def torusActionTransSq [NeZero N] (V : SymMatrix N) (r : Fin N → ℝ) (p : CoordSpace N)
    (k : Fin N) : ℝ :=
  r k ^ 2 + 4 * p 0 ^ 2 * betaCoeff V k ^ 2 - 4 * p 0 * betaCoeff V k * ⟪p, specBasis V k⟫_ℝ
lemma torusActionTransSq_def [NeZero N] (V : SymMatrix N) (r : Fin N → ℝ) (p : CoordSpace N)
    (k : Fin N) : torusActionTransSq V r p k = r k ^ 2 + 4 * p 0 ^ 2 * betaCoeff V k ^ 2 -
      4 * p 0 * betaCoeff V k * ⟪p, specBasis V k⟫_ℝ := by rfl

/-- Torus action transformation $\Psi_k(\bar{r}, p) = \sqrt{\Psi_k^2(\bar{r}, p)}$
(`main.tex:516`). -/
def torusActionTrans [NeZero N] (V : SymMatrix N) (r : Fin N → ℝ) (p : CoordSpace N)
    (k : Fin N) : ℝ := Real.sqrt (torusActionTransSq V r p k)
lemma torusActionTrans_def [NeZero N] (V : SymMatrix N) (r : Fin N → ℝ) (p : CoordSpace N)
    (k : Fin N) : torusActionTrans V r p k = Real.sqrt (torusActionTransSq V r p k) := by rfl
lemma torusActionTrans_nonneg [NeZero N] (V : SymMatrix N) (r : Fin N → ℝ) (p : CoordSpace N)
    (k : Fin N) : 0 ≤ torusActionTrans V r p k := by
  rw [torusActionTrans_def]; exact Real.sqrt_nonneg _

@[fun_prop] lemma continuous_torusActionTrans [NeZero N] (V : SymMatrix N) (r : Fin N → ℝ) :
    Continuous (fun p : CoordSpace N ↦ torusActionTrans V r p) := by
  refine continuous_pi fun k ↦ Continuous.sqrt ?_
  have hp0 : Continuous (fun p : CoordSpace N ↦ p 0) := (EuclideanSpace.proj 0).continuous
  exact (((continuous_const.add ((continuous_const.mul (hp0.pow 2)).mul continuous_const)).sub
    (((continuous_const.mul hp0).mul continuous_const).mul
      (continuous_id.inner continuous_const))).congr
    fun p ↦ (torusActionTransSq_def V r p k).symm)

/-- Evolution formula (`main.tex:507`): $r_k^2(J(t)\psi) = \Psi_k^2(\bar{r}(\psi), p(t))$. -/
theorem actionSq_jumpMap [NeZero N] {V : SymMatrix N} (hV : V ∈ posDefSet N) (t : ℝ)
    (ψ : PhaseSpace N) (k : Fin N) : actionSq V (jumpMap V.1 t ψ) k =
      torusActionTransSq V (action V ψ) (pPart (hamFlow V.1 t ψ)) k := by
  rw [jumpMap_apply, actionSq_velFlip, actionSq_hamFlow hV, ← sq_action hV ψ k, pTilde_def,
    torusActionTransSq_def]

/-- Evolution formula (`main.tex:512`): $\bar{r}(J(t)\psi) = \Psi(\bar{r}(\psi), p(t))$. -/
theorem action_jumpMap [NeZero N] {V : SymMatrix N} (hV : V ∈ posDefSet N) (t : ℝ)
    (ψ : PhaseSpace N) (k : Fin N) : action V (jumpMap V.1 t ψ) k =
      torusActionTrans V (action V ψ) (pPart (hamFlow V.1 t ψ)) k := by
  rw [action_def, torusActionTrans_def, actionSq_jumpMap hV]

/-- Nonnegativity of $\Psi_k^2(\bar{r}, p)$ on $p \in T_p(\bar{r})$ (`main.tex:516-520`). -/
theorem torusActionTransSq_nonneg_of_mem [NeZero N] {V : SymMatrix N} (hV : V ∈ posDefSet N)
    {r : Fin N → ℝ} {p : CoordSpace N} (hp : p ∈ torusMomentumProj V r) (k : Fin N) :
    0 ≤ torusActionTransSq V r p k := by
  obtain ⟨q, hq⟩ := hp
  have hact : actionSq V (mkPhase q p) k = r k ^ 2 := by
    rw [← sq_action hV, (mem_invTorus_iff V r _).mp hq k]
  have := actionSq_nonneg hV (velFlip (mkPhase q p)) k
  rwa [actionSq_velFlip, hact, pPart_mkPhase, pTilde_mkPhase, ← torusActionTransSq_def] at this

lemma sum_torusActionTransSq_eq [NeZero N] (V : SymMatrix N) (r : Fin N → ℝ) (p : CoordSpace N) :
    ∑ k : Fin N, torusActionTransSq V r p k = ∑ k : Fin N, r k ^ 2 := by
  have h1 : ∑ k : Fin N, 4 * p 0 ^ 2 * betaCoeff V k ^ 2 = 4 * p 0 ^ 2 := by
    simp only [mul_assoc, ← Finset.mul_sum, sum_sq_betaCoeff, mul_one]
  have h2 : ∑ k : Fin N, 4 * p 0 * betaCoeff V k * ⟪p, specBasis V k⟫_ℝ = 4 * p 0 ^ 2 := by
    rw [show (∑ k : Fin N, 4 * p 0 * betaCoeff V k * ⟪p, specBasis V k⟫_ℝ) =
        (4 * p 0) * ∑ k : Fin N, ⟪p, specBasis V k⟫_ℝ * betaCoeff V k by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
      ← coord_zero_eq_sum_inner_mul_betaCoeff]; ring
  simp only [torusActionTransSq_def, Finset.sum_sub_distrib, Finset.sum_add_distrib, h1, h2]; ring

/-- Energy conservation under $\Psi$: $\sum_k \Psi_k^2(\bar{r}, p) = \sum_k r_k^2$. -/
theorem sum_sq_torusActionTrans_eq [NeZero N] {V : SymMatrix N} (hV : V ∈ posDefSet N)
    {r : Fin N → ℝ} {p : CoordSpace N} (hp : p ∈ torusMomentumProj V r) :
    ∑ k : Fin N, torusActionTrans V r p k ^ 2 = ∑ k : Fin N, r k ^ 2 := by
  simp_rw [fun k ↦ show torusActionTrans V r p k ^ 2 = torusActionTransSq V r p k by
    rw [torusActionTrans_def, Real.sq_sqrt (torusActionTransSq_nonneg_of_mem hV hp k)]]
  exact sum_torusActionTransSq_eq V r p

/-- Invariance of $\mathbf{T}$ under $\Psi$ (`main.tex:528`). -/
theorem torusActionTrans_mem_torusIndexSet [NeZero N] {V : SymMatrix N} (hV : V ∈ posDefSet N)
    {r : Fin N → ℝ} (hr : r ∈ torusIndexSet N) {p : CoordSpace N}
    (hp : p ∈ torusMomentumProj V r) : torusActionTrans V r p ∈ torusIndexSet N := by
  rw [mem_torusIndexSet_iff] at hr ⊢
  exact ⟨torusActionTrans_nonneg V r p, by rw [sum_sq_torusActionTrans_eq hV hp, hr.2]⟩

/-- One-step reachable torus closure $\mathcal{T}_1(\psi)$ (`main.tex:528`). -/
def torusOneStepImage [NeZero N] (V : SymMatrix N) (ψ : PhaseSpace N) : Set (Fin N → ℝ) :=
  closure {action V (jumpMap (V : Matrix (Fin N) (Fin N) ℝ) t ψ) | t ≥ 0}
lemma torusOneStepImage_def [NeZero N] (V : SymMatrix N) (ψ : PhaseSpace N) :
    torusOneStepImage V ψ = closure {action V (jumpMap V.1 t ψ) | t ≥ 0} := by rfl

/-- Characterization (`main.tex:546`): for $V \in \mathbf{V}_{ind}'$,
$\mathcal{T}_1(\psi) = \{\Psi(\bar{r}(\psi), p) : p \in T_p(\bar{r}(\psi))\}$. -/
theorem torusOneStepImage_eq_image_torusMomentumProj [NeZero N] {V : SymMatrix N}
    (hV : V ∈ VindSharp N) (ψ : PhaseSpace N) :
    torusOneStepImage V ψ =
      torusActionTrans V (action V ψ) '' torusMomentumProj V (action V ψ) := by
  have hVpos : V ∈ posDefSet N := (mem_posDefSet_iff V).mpr ((mem_VindSharp_iff V).mp hV).1
  let f : PhaseSpace N → (Fin N → ℝ) := fun φ ↦ torusActionTrans V (action V ψ) (pPart φ)
  have hf : Continuous f := (continuous_torusActionTrans V (action V ψ)).comp continuous_pPart
  let S : Set (PhaseSpace N) := {hamFlow V.1 t ψ | t ≥ 0}
  have himg : {action V (jumpMap V.1 t ψ) | t ≥ 0} = f '' S := by
    ext r'; constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨hamFlow V.1 t ψ, ⟨t, ht, rfl⟩, funext fun k ↦ (action_jumpMap hVpos t ψ k).symm⟩
    · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩; exact ⟨t, ht, funext fun k ↦ action_jumpMap hVpos t ψ k⟩
  have hcl : closure S = invTorus V (action V ψ) := closure_hamFlow_nonneg_eq_invTorus hV ψ
  rw [torusOneStepImage_def, himg, Set.Subset.antisymm (((hcl ▸ isCompact_invTorus hVpos
    (action V ψ)).image hf).isClosed.closure_subset_iff.mpr (Set.image_mono subset_closure))
    (image_closure_subset_closure_image hf), hcl, torusMomentumProj_eq_image_pPart, Set.image_image]
end TorusActionTransformation

section ContractionAndCubeLemma
variable {N : ℕ}

/-- Torus distance $\rho(\bar{r}, \bar{r}') = \sum_{k=1}^N |r_k^2 - (r'_k)^2|$ (`main.tex:580`). -/
def torusDist (r r' : Fin N → ℝ) : ℝ := ∑ k : Fin N, |r k ^ 2 - r' k ^ 2|
lemma torusDist_def (r r' : Fin N → ℝ) :
    torusDist r r' = ∑ k : Fin N, |r k ^ 2 - r' k ^ 2| := by rfl
lemma torusDist_nonneg (r r' : Fin N → ℝ) : 0 ≤ torusDist r r' := by
  rw [torusDist_def]; exact Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
lemma torusDist_comm (r r' : Fin N → ℝ) : torusDist r r' = torusDist r' r := by
  simp only [torusDist_def, abs_sub_comm]

/-- Minimal scaled action $A(\bar{r}) = \min_k r_k / |\beta_k|$ (`main.tex:598, 659`). -/
def torusRatioMin [NeZero N] (V : SymMatrix N) (r : Fin N → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun k ↦ r k / |betaCoeff V k|
/-- Maximal scaled action $B(\bar{r}) = \max_k r_k / |\beta_k|$ (`main.tex:598, 659`). -/
def torusRatioMax [NeZero N] (V : SymMatrix N) (r : Fin N → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun k ↦ r k / |betaCoeff V k|
/-- Spread $D(\bar{r}) = B(\bar{r}) - A(\bar{r})$ (`main.tex:598`). -/
def torusSpread [NeZero N] (V : SymMatrix N) (r : Fin N → ℝ) : ℝ :=
  torusRatioMax V r - torusRatioMin V r
/-- Contraction constant $c(\bar{r}) = (\max\{1, D^2(\bar{r})\})^{-1}$ (`main.tex:598`). -/
def contractionConst [NeZero N] (V : SymMatrix N) (r : Fin N → ℝ) : ℝ :=
  (max 1 (torusSpread V r ^ 2))⁻¹
/-- $\Delta(\bar{r}) = B^2(\bar{r}) - A^2(\bar{r})$ (`main.tex:659`). -/
def torusDelta [NeZero N] (V : SymMatrix N) (r : Fin N → ℝ) : ℝ :=
  torusRatioMax V r ^ 2 - torusRatioMin V r ^ 2
lemma torusRatioMin_def [NeZero N] (V : SymMatrix N) (r : Fin N → ℝ) :
    torusRatioMin V r = Finset.univ.inf' Finset.univ_nonempty fun k ↦ r k / |betaCoeff V k| := by
  rfl
lemma torusRatioMax_def [NeZero N] (V : SymMatrix N) (r : Fin N → ℝ) :
    torusRatioMax V r = Finset.univ.sup' Finset.univ_nonempty fun k ↦ r k / |betaCoeff V k| := by
  rfl
lemma torusSpread_def [NeZero N] (V : SymMatrix N) (r : Fin N → ℝ) :
    torusSpread V r = torusRatioMax V r - torusRatioMin V r := by rfl
lemma contractionConst_def [NeZero N] (V : SymMatrix N) (r : Fin N → ℝ) :
    contractionConst V r = (max 1 (torusSpread V r ^ 2))⁻¹ := by rfl
lemma torusDelta_def [NeZero N] (V : SymMatrix N) (r : Fin N → ℝ) :
    torusDelta V r = torusRatioMax V r ^ 2 - torusRatioMin V r ^ 2 := by rfl

private lemma torusRatioMin_le [NeZero N] (V : SymMatrix N) (r : Fin N → ℝ) (k : Fin N) :
    torusRatioMin V r ≤ r k / |betaCoeff V k| := by
  rw [torusRatioMin_def]; exact Finset.inf'_le (fun j ↦ r j / |betaCoeff V j|) (Finset.mem_univ k)
private lemma le_torusRatioMax [NeZero N] (V : SymMatrix N) (r : Fin N → ℝ) (k : Fin N) :
    r k / |betaCoeff V k| ≤ torusRatioMax V r := by
  rw [torusRatioMax_def]; exact Finset.le_sup' (fun j ↦ r j / |betaCoeff V j|) (Finset.mem_univ k)
private lemma torusRatioMin_nonneg [NeZero N] (V : SymMatrix N) {r : Fin N → ℝ}
    (hr : ∀ k, 0 ≤ r k) : 0 ≤ torusRatioMin V r := by
  rw [torusRatioMin_def]
  exact (Finset.le_inf'_iff _ _).mpr fun k _ ↦ div_nonneg (hr k) (abs_nonneg _)
private lemma torusRatioMin_le_torusRatioMax [NeZero N] (V : SymMatrix N) (r : Fin N → ℝ) :
    torusRatioMin V r ≤ torusRatioMax V r := (torusRatioMin_le V r 0).trans (le_torusRatioMax V r 0)
private lemma contractionConst_pos [NeZero N] (V : SymMatrix N) (r : Fin N → ℝ) :
    0 < contractionConst V r := by
  rw [contractionConst_def]; exact inv_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
private lemma contractionConst_le_one [NeZero N] (V : SymMatrix N) (r : Fin N → ℝ) :
    contractionConst V r ≤ 1 := by
  rw [contractionConst_def]; exact inv_le_one_of_one_le₀ (le_max_left _ _)

@[fun_prop] lemma continuous_torusDelta [NeZero N] (V : SymMatrix N) :
    Continuous (torusDelta V) := by
  have hmin : Continuous (torusRatioMin V) :=
    (Continuous.finset_inf'_apply Finset.univ_nonempty
      fun k _ ↦ (continuous_apply k).div_const _).congr fun r ↦ (torusRatioMin_def V r).symm
  have hmax : Continuous (torusRatioMax V) :=
    (Continuous.finset_sup'_apply Finset.univ_nonempty
      fun k _ ↦ (continuous_apply k).div_const _).congr fun r ↦ (torusRatioMax_def V r).symm
  exact ((hmax.pow 2).sub (hmin.pow 2)).congr fun r ↦ (torusDelta_def V r).symm

private lemma torusRatioMin_le_one_and_one_le_torusRatioMax [NeZero N] {V : SymMatrix N}
    (hV : V ∈ Vplus N) {r : Fin N → ℝ} (hr : r ∈ torusIndexSet N) :
    torusRatioMin V r ≤ 1 ∧ 1 ≤ torusRatioMax V r := by
  rw [mem_torusIndexSet_iff] at hr; refine ⟨?_, ?_⟩ <;> by_contra hlt <;> push Not at hlt
  · have hk : ∀ k : Fin N, betaCoeff V k ^ 2 < r k ^ 2 := fun k ↦ by
      have := (lt_div_iff₀ (abs_betaCoeff_pos hV k)).mp (hlt.trans_le (torusRatioMin_le V r k))
      nlinarith [abs_nonneg (betaCoeff V k), sq_abs (betaCoeff V k)]
    have hs := Finset.sum_lt_sum (fun k _ ↦ (hk k).le) ⟨0, Finset.mem_univ 0, hk 0⟩
    rw [sum_sq_betaCoeff, hr.2] at hs; exact lt_irrefl 1 hs
  · have hk : ∀ k : Fin N, r k ^ 2 < betaCoeff V k ^ 2 := fun k ↦ by
      have := (div_lt_one (abs_betaCoeff_pos hV k)).mp ((le_torusRatioMax V r k).trans_lt hlt)
      nlinarith [hr.1 k, sq_abs (betaCoeff V k)]
    have hs := Finset.sum_lt_sum (fun k _ ↦ (hk k).le) ⟨0, Finset.mem_univ 0, hk 0⟩
    rw [sum_sq_betaCoeff, hr.2] at hs; exact lt_irrefl 1 hs

/-- Bound ((18), `main.tex:672`): $\rho(\bar{r}, \bar{r}^*) \le \Delta(\bar{r})$. -/
theorem torusDist_rStar_le_torusDelta [NeZero N] {V : SymMatrix N} (hV : V ∈ Vplus N)
    {r : Fin N → ℝ} (hr : r ∈ torusIndexSet N) : torusDist r (rStar V) ≤ torusDelta V r := by
  have hr' := (mem_torusIndexSet_iff N r).mp hr
  obtain ⟨hA1, h1B⟩ := torusRatioMin_le_one_and_one_le_torusRatioMax hV hr
  have hA0 := torusRatioMin_nonneg V hr'.1
  rw [torusDist_def, ← one_mul (torusDelta V r), ← sum_sq_betaCoeff V, Finset.sum_mul]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hβpos := abs_betaCoeff_pos hV k
  have hβne : betaCoeff V k ^ 2 ≠ 0 := pow_ne_zero 2 (betaCoeff_ne_zero_of_mem_Vplus hV k)
  let qk := (r k / |betaCoeff V k|) ^ 2
  have hq_lo : torusRatioMin V r ^ 2 ≤ qk := by have := torusRatioMin_le V r k; nlinarith
  have hq_hi : qk ≤ torusRatioMax V r ^ 2 := by
    have := le_torusRatioMax V r k; have := div_nonneg (hr'.1 k) hβpos.le; nlinarith
  rw [show |r k ^ 2 - rStar V k ^ 2| = betaCoeff V k ^ 2 * |qk - 1| by
    rw [rStar_apply, sq_abs, show qk = r k ^ 2 / betaCoeff V k ^ 2 by
        dsimp [qk]; rw [div_pow, sq_abs],
      show r k ^ 2 - betaCoeff V k ^ 2 = betaCoeff V k ^ 2 * (r k ^ 2 / betaCoeff V k ^ 2 - 1) by
        rw [mul_sub, mul_div_cancel₀ _ hβne, mul_one], abs_mul, abs_of_nonneg (sq_nonneg _)]]
  exact mul_le_mul_of_nonneg_left (by rw [torusDelta_def, abs_le]; constructor <;> nlinarith)
    (sq_nonneg _)

/-- Auxiliary root $f^+(x) = \frac{1}{2}(x + \sqrt{x^2 + c(1 - x^2)})$ (`main.tex:621`). -/
def fPlus (c x : ℝ) : ℝ := (1 / 2 : ℝ) * (x + Real.sqrt (x ^ 2 + c * (1 - x ^ 2)))
/-- Auxiliary root $f^-(x) = \frac{1}{2}(x - \sqrt{x^2 + c(1 - x^2)})$ (`main.tex:621`). -/
def fMinus (c x : ℝ) : ℝ := (1 / 2 : ℝ) * (x - Real.sqrt (x ^ 2 + c * (1 - x ^ 2)))
lemma fPlus_def (c x : ℝ) :
    fPlus c x = (1 / 2 : ℝ) * (x + Real.sqrt (x ^ 2 + c * (1 - x ^ 2))) := by rfl
lemma fMinus_def (c x : ℝ) :
    fMinus c x = (1 / 2 : ℝ) * (x - Real.sqrt (x ^ 2 + c * (1 - x ^ 2))) := by rfl

private lemma fPlus_pos {c x : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) (hx : 0 ≤ x) : 0 < fPlus c x := by
  rw [fPlus_def]
  have hr : 0 < Real.sqrt (x ^ 2 + c * (1 - x ^ 2)) :=
    Real.sqrt_pos.mpr (lt_of_lt_of_le hc0 (by nlinarith [sq_nonneg x]))
  linarith

private lemma fPlus_quad_factor {c x y : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    4 * y ^ 2 - 4 * x * y + c * (x ^ 2 - 1) = 4 * (y - fMinus c x) * (y - fPlus c x) := by
  have hsum : fPlus c x + fMinus c x = x := by rw [fPlus_def, fMinus_def]; ring
  have hsq : Real.sqrt (x ^ 2 + c * (1 - x ^ 2)) ^ 2 = x ^ 2 + c * (1 - x ^ 2) :=
    Real.sq_sqrt (hc0.trans (by nlinarith [sq_nonneg x]))
  have hprod : 4 * fPlus c x * fMinus c x = c * (x ^ 2 - 1) := by
    rw [fPlus_def, fMinus_def]; linear_combination -hsq
  linear_combination 4 * y * hsum - hprod

/-- Witness momentum $p'$ achieving the contraction (`main.tex:630-634`). -/
def contractionWitnessMom [NeZero N] (V : SymMatrix N) (r : Fin N → ℝ) : CoordSpace N :=
  let c := contractionConst V r; let y := fPlus c (torusRatioMin V r)
  ∑ k : Fin N,
    (y * betaCoeff V k - c * (betaCoeff V k ^ 2 - r k ^ 2) / (4 * y * betaCoeff V k)) •
      specBasis V k
lemma contractionWitnessMom_def [NeZero N] (V : SymMatrix N) (r : Fin N → ℝ) :
    contractionWitnessMom V r =
      let c := contractionConst V r; let y := fPlus c (torusRatioMin V r)
      ∑ k : Fin N,
        (y * betaCoeff V k - c * (betaCoeff V k ^ 2 - r k ^ 2) / (4 * y * betaCoeff V k)) •
          specBasis V k := by rfl

private lemma inner_contractionWitnessMom [NeZero N] (V : SymMatrix N) (r : Fin N → ℝ)
    (k : Fin N) : ⟪contractionWitnessMom V r, specBasis V k⟫_ℝ =
      let c := contractionConst V r; let y := fPlus c (torusRatioMin V r)
      y * betaCoeff V k - c * (betaCoeff V k ^ 2 - r k ^ 2) / (4 * y * betaCoeff V k) := by
  rw [contractionWitnessMom_def]
  simp [sum_inner, inner_smul_left, orthonormal_iff_ite.mp (specBasis V).orthonormal]

/-- Lemma 3 (`main.tex:647-650, 1609-1674`):
$|\tilde{p}'_k| \le r_k$ for all $k$, so $p' \in T_p(\bar{r})$. -/
theorem contractionWitnessMom_mem_torusMomentumProj [NeZero N] {V : SymMatrix N}
    (hV : V ∈ Vplus N) {r : Fin N → ℝ} (hr : ∀ k, 0 ≤ r k) :
    contractionWitnessMom V r ∈ torusMomentumProj V r := by
  rw [mem_torusMomentumProj_iff ((mem_Vplus_iff V).mp hV).1 hr]; intro k
  let c := contractionConst V r; let γn := torusRatioMin V r
  let γN := torusRatioMax V r; let γk := r k / |betaCoeff V k|; let y := fPlus c γn
  have hc0 := contractionConst_pos V r; have hc1 := contractionConst_le_one V r
  have hγn0 := torusRatioMin_nonneg V hr; have hy_pos := fPlus_pos hc0 hc1 hγn0
  have hβpos := abs_betaCoeff_pos hV k; have hβne := betaCoeff_ne_zero_of_mem_Vplus hV k
  have hinner_eq : ⟪contractionWitnessMom V r, specBasis V k⟫_ℝ =
      betaCoeff V k * ((4 * y ^ 2 - c * (1 - γk ^ 2)) / (4 * y)) := by
    rw [inner_contractionWitnessMom, show r k ^ 2 = γk ^ 2 * betaCoeff V k ^ 2 by
      dsimp [γk]; rw [div_pow, sq_abs, div_mul_cancel₀ _ (pow_ne_zero 2 hβne)]]
    dsimp [c, y, γn]; field_simp [hy_pos.ne', hβne]
  have hfrac_nonneg : 0 ≤ (4 * y ^ 2 - c * (1 - γk ^ 2)) / (4 * y) := by
    have h2y : 2 * y = γn + Real.sqrt (γn ^ 2 + c * (1 - γn ^ 2)) := by
      dsimp [y]; rw [fPlus_def]; ring
    have hsq : Real.sqrt (γn ^ 2 + c * (1 - γn ^ 2)) ^ 2 = γn ^ 2 + c * (1 - γn ^ 2) :=
      Real.sq_sqrt (hc0.le.trans (by nlinarith [sq_nonneg γn]))
    have h4y : 4 * y ^ 2 - c * (1 - γk ^ 2) = 2 * γn ^ 2 +
        2 * γn * Real.sqrt (γn ^ 2 + c * (1 - γn ^ 2)) + c * (γk ^ 2 - γn ^ 2) := by
      linear_combination (2 * y + γn + Real.sqrt (γn ^ 2 + c * (1 - γn ^ 2))) * h2y + hsq
    have : 0 ≤ γk ^ 2 - γn ^ 2 := by have := torusRatioMin_le V r k; nlinarith
    exact div_nonneg (by rw [h4y]; positivity) (by positivity)
  have hy_le_plus : y ≤ fPlus c γk := by
    dsimp [y]; rw [fPlus_def, fPlus_def]
    have := Real.sqrt_le_sqrt (show γn ^ 2 + c * (1 - γn ^ 2) ≤ γk ^ 2 + c * (1 - γk ^ 2) by
      have : γn ^ 2 ≤ γk ^ 2 := by have := torusRatioMin_le V r k; nlinarith
      nlinarith [mul_le_mul_of_nonneg_left this (sub_nonneg.mpr hc1)])
    linarith [torusRatioMin_le V r k]
  have hminus_le_y : fMinus c γk ≤ y := by
    have h1 : fMinus c γk ≤ (c / 2) * γN := (by
      rw [fMinus_def]; linarith [Real.le_sqrt_of_sq_le (show ((1 - c) * γk) ^ 2 ≤
        γk ^ 2 + c * (1 - γk ^ 2) by
          nlinarith [sq_nonneg γk, mul_nonneg hc0.le (sub_nonneg.mpr hc1)])] :
      fMinus c γk ≤ (c / 2) * γk).trans (mul_le_mul_of_nonneg_left (le_torusRatioMax V r k)
        (by positivity))
    have h3 : (1 / 2 : ℝ) * (c * γn + Real.sqrt c) ≤ y := by
      dsimp [y]; rw [fPlus_def]
      have := Real.sqrt_le_sqrt (show c ≤ γn ^ 2 + c * (1 - γn ^ 2) by nlinarith [sq_nonneg γn])
      nlinarith [mul_nonneg (sub_nonneg.mpr hc1) hγn0]
    have hspread : c * (γN - γn) ^ 2 ≤ 1 := by
      rw [show c = contractionConst V r from rfl, contractionConst_def,
        show γN - γn = torusSpread V r from (torusSpread_def V r).symm]
      exact inv_mul_le_one_of_le₀ (le_max_right _ _) (by positivity)
    have hcsqrt : Real.sqrt c * (γN - γn) ≤ 1 := by
      have hsq : (Real.sqrt c * (γN - γn)) ^ 2 ≤ 1 := by
        rw [mul_pow, Real.sq_sqrt hc0.le]; exact hspread
      nlinarith [Real.sqrt_nonneg c, sub_nonneg.mpr (torusRatioMin_le_torusRatioMax V r)]
    linarith [show c * (γN - γn) ≤ Real.sqrt c by
      nlinarith [Real.mul_self_sqrt hc0.le, Real.sqrt_nonneg c]]
  have hquad := fPlus_quad_factor hc0.le hc1 (x := γk) (y := y)
  have hnp : 4 * (y - fMinus c γk) * (y - fPlus c γk) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (sub_nonneg.mpr hminus_le_y))
      (sub_nonpos.mpr hy_le_plus)
  rw [hinner_eq, abs_mul, abs_of_nonneg hfrac_nonneg]
  exact (mul_le_mul_of_nonneg_left ((div_le_iff₀ (by positivity)).mpr (by
    change 4 * y ^ 2 - 4 * γk * y + c * (γk ^ 2 - 1) =
      4 * (y - fMinus c γk) * (y - fPlus c γk) at hquad
    linarith)) hβpos.le).trans_eq (mul_div_cancel₀ _ hβpos.ne')

private lemma contractionWitnessMom_zero_eq [NeZero N] {V : SymMatrix N} (hV : V ∈ Vplus N)
    {r : Fin N → ℝ} (hr : r ∈ torusIndexSet N) :
    contractionWitnessMom V r 0 = fPlus (contractionConst V r) (torusRatioMin V r) := by
  let c := contractionConst V r; let y := fPlus c (torusRatioMin V r)
  have hr' := (mem_torusIndexSet_iff N r).mp hr
  have hy_ne : y ≠ 0 := (fPlus_pos (contractionConst_pos V r) (contractionConst_le_one V r)
    (torusRatioMin_nonneg V hr'.1)).ne'
  rw [coord_zero_eq_sum_inner_mul_betaCoeff V]
  have hterm : ∀ k : Fin N, ⟪contractionWitnessMom V r, specBasis V k⟫_ℝ * betaCoeff V k =
      y * betaCoeff V k ^ 2 - c / (4 * y) * (betaCoeff V k ^ 2 - r k ^ 2) := fun k ↦ by
    have hβne := betaCoeff_ne_zero_of_mem_Vplus hV k; rw [inner_contractionWitnessMom]
    change (y * betaCoeff V k - c * (betaCoeff V k ^ 2 - r k ^ 2) / (4 * y * betaCoeff V k)) *
      betaCoeff V k = _; field_simp [hy_ne, hβne]
  simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
    sum_sq_betaCoeff, hr'.2, sub_self, mul_zero, sub_zero, mul_one]; rfl

private lemma torusActionTransSq_contractionWitnessMom [NeZero N] {V : SymMatrix N}
    (hV : V ∈ Vplus N) {r : Fin N → ℝ} (hr : r ∈ torusIndexSet N) (k : Fin N) :
    torusActionTransSq V r (contractionWitnessMom V r) k =
      r k ^ 2 + contractionConst V r * (betaCoeff V k ^ 2 - r k ^ 2) := by
  let y := fPlus (contractionConst V r) (torusRatioMin V r)
  have hy_ne : y ≠ 0 := (fPlus_pos (contractionConst_pos V r) (contractionConst_le_one V r)
    (torusRatioMin_nonneg V ((mem_torusIndexSet_iff N r).mp hr).1)).ne'
  have hβne := betaCoeff_ne_zero_of_mem_Vplus hV k
  rw [torusActionTransSq_def, contractionWitnessMom_zero_eq hV hr, inner_contractionWitnessMom]
  change r k ^ 2 + 4 * y ^ 2 * betaCoeff V k ^ 2 - 4 * y * betaCoeff V k *
    (y * betaCoeff V k - contractionConst V r * (betaCoeff V k ^ 2 - r k ^ 2) /
      (4 * y * betaCoeff V k)) = _
  field_simp [hy_ne, hβne]; ring

private lemma action_mem_torusIndexSet_of_mem_unitEnergySurface {V : SymMatrix N}
    (hV : V ∈ posDefSet N) {ψ : PhaseSpace N} (hψ : ψ ∈ unitEnergySurface V.1) :
    action V ψ ∈ torusIndexSet N := by
  rw [← invTorus_subset_unitEnergySurface_iff hV (action_nonneg V ψ), unitEnergySurface_def]
  intro φ hφ; rw [mem_energySurface_iff, hamiltonian_eq_half_sum_actionSq]
  simp_rw [fun k ↦ show actionSq V φ k = actionSq V ψ k by
    rw [← sq_action hV φ k, (mem_invTorus_iff _ _ _).mp hφ k, sq_action hV ψ k]]
  rwa [← hamiltonian_eq_half_sum_actionSq, ← mem_energySurface_iff, ← unitEnergySurface_def]

/-- **Contraction Theorem** (Theorem 5, `main.tex:590-646`). -/
theorem contractTheorem [NeZero N] {V : SymMatrix N} (hV : V ∈ Vplus N) {r : Fin N → ℝ}
    (hr : r ∈ torusIndexSet N) :
    torusDist (torusActionTrans V r (contractionWitnessMom V r)) (rStar V) =
      (1 - contractionConst V r) * torusDist r (rStar V) := by
  have hVpos : V ∈ posDefSet N := ((mem_Vplus_iff V).mp hV).1
  have hp := contractionWitnessMom_mem_torusMomentumProj hV ((mem_torusIndexSet_iff N r).mp hr).1
  rw [torusDist_def, torusDist_def, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [torusActionTrans_def, Real.sq_sqrt (torusActionTransSq_nonneg_of_mem hVpos hp k),
    torusActionTransSq_contractionWitnessMom hV hr k, rStar_apply, sq_abs,
    show r k ^ 2 + contractionConst V r * (betaCoeff V k ^ 2 - r k ^ 2) - betaCoeff V k ^ 2 =
      (1 - contractionConst V r) * (r k ^ 2 - betaCoeff V k ^ 2) by ring,
    abs_mul, abs_of_nonneg (sub_nonneg.mpr (contractionConst_le_one V r))]

/-- **One-step image Contraction Theorem** (Theorem 5, `main.tex:594`). -/
theorem contractTheorem_oneStepImage [NeZero N] {V : SymMatrix N}
    (hV : V ∈ Vplus N ∩ VindSharp N) {ψ : PhaseSpace N}
    (hψ : ψ ∈ unitEnergySurface (V : Matrix (Fin N) (Fin N) ℝ)) :
    ∃ r' ∈ torusOneStepImage V ψ,
      torusDist r' (rStar V) ≤ (1 - contractionConst V (action V ψ)) *
        torusDist (action V ψ) (rStar V) := by
  refine ⟨torusActionTrans V (action V ψ) (contractionWitnessMom V (action V ψ)), ?_,
    (contractTheorem hV.1 (action_mem_torusIndexSet_of_mem_unitEnergySurface
      ((mem_Vplus_iff V).mp hV.1).1 hψ)).le⟩
  rw [torusOneStepImage_eq_image_torusMomentumProj hV.2 ψ]
  exact ⟨contractionWitnessMom V (action V ψ),
    contractionWitnessMom_mem_torusMomentumProj hV.1 (action_nonneg V ψ), rfl⟩

/-- Corollary 1 (`main.tex:677-719`):
for $\bar{r} \in \mathbf{T}$, $\exists p \in T_p(\bar{r})$ with
$\Delta(\Psi(\bar{r}, p)) \le \max\{\Delta(\bar{r}) - 1, 0\}$. -/
theorem torusDelta_contraction_le [NeZero N] {V : SymMatrix N} (hV : V ∈ Vplus N)
    {r : Fin N → ℝ} (hr : r ∈ torusIndexSet N) :
    ∃ p ∈ torusMomentumProj V r,
      torusDelta V (torusActionTrans V r p) ≤ max (torusDelta V r - 1) 0 := by
  have hVpos : V ∈ posDefSet N := ((mem_Vplus_iff V).mp hV).1
  have hr' := (mem_torusIndexSet_iff N r).mp hr
  let p := contractionWitnessMom V r
  have hp : p ∈ torusMomentumProj V r := contractionWitnessMom_mem_torusMomentumProj hV hr'.1
  refine ⟨p, hp, ?_⟩
  let c := contractionConst V r; let r' := torusActionTrans V r p
  have hratio_sq : ∀ k : Fin N,
      (r' k / |betaCoeff V k|) ^ 2 = (1 - c) * (r k / |betaCoeff V k|) ^ 2 + c := fun k ↦ by
    have hβne := betaCoeff_ne_zero_of_mem_Vplus hV k
    have hr'sq : r' k ^ 2 = r k ^ 2 + c * (betaCoeff V k ^ 2 - r k ^ 2) := by
      dsimp [r', p]; rw [torusActionTrans_def,
        Real.sq_sqrt (torusActionTransSq_nonneg_of_mem hVpos hp k),
        torusActionTransSq_contractionWitnessMom hV hr k]
    rw [div_pow, hr'sq, sq_abs, div_pow, sq_abs]; field_simp [hβne]; ring
  obtain ⟨k₁, _, hk₁⟩ :=
    Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun k ↦ r' k / |betaCoeff V k|)
  obtain ⟨k₂, _, hk₂⟩ :=
    Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun k ↦ r' k / |betaCoeff V k|)
  have hΔ_bound : torusDelta V r' ≤ (1 - c) * torusDelta V r := by
    rw [torusDelta_def, show torusRatioMax V r' = r' k₂ / |betaCoeff V k₂| from hk₂,
      show torusRatioMin V r' = r' k₁ / |betaCoeff V k₁| from hk₁,
      hratio_sq k₂, hratio_sq k₁, torusDelta_def]
    nlinarith [show 0 ≤ 1 - c from sub_nonneg.mpr (contractionConst_le_one V r),
      show torusRatioMin V r ^ 2 ≤ (r k₁ / |betaCoeff V k₁|) ^ 2 by
        have := torusRatioMin_nonneg V hr'.1; have := torusRatioMin_le V r k₁; nlinarith,
      show (r k₂ / |betaCoeff V k₂|) ^ 2 ≤ torusRatioMax V r ^ 2 by
        have := div_nonneg (hr'.1 k₂) (abs_nonneg (betaCoeff V k₂))
        have := le_torusRatioMax V r k₂; nlinarith]
  have hc_ge : (max 1 (torusDelta V r))⁻¹ ≤ c := by
    dsimp [c]; rw [contractionConst_def]
    refine inv_anti₀ (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) (max_le_max le_rfl ?_)
    rw [torusSpread_def, torusDelta_def]
    nlinarith [torusRatioMin_nonneg V hr'.1, torusRatioMin_le_torusRatioMax V r]
  have hΔ0 : 0 ≤ torusDelta V r := by
    rw [torusDelta_def]
    nlinarith [torusRatioMin_nonneg V hr'.1, torusRatioMin_le_torusRatioMax V r]
  calc torusDelta V r' ≤ (1 - c) * torusDelta V r := hΔ_bound
    _ ≤ (1 - (max 1 (torusDelta V r))⁻¹) * torusDelta V r := by nlinarith
    _ = max (torusDelta V r - 1) 0 := by
        by_cases h1 : torusDelta V r ≤ 1
        · rw [max_eq_left h1, max_eq_right (sub_nonpos.mpr h1)]; norm_num
        · push Not at h1
          rw [max_eq_right h1.le, max_eq_left (sub_nonneg.mpr h1.le)]; field_simp [h1.ne']
end ContractionAndCubeLemma

section ReachabilityAndClosure
variable {N : ℕ}

private lemma jumpEval_smul [NeZero N] (V : Matrix (Fin N) (Fin N) ℝ) (c : ℝ) (ψ : PhaseSpace N) :
    ∀ (m : ℕ) (τ : Fin m → ℝ), jumpEval V (c • ψ) m τ = c • jumpEval V ψ m τ
  | 0, τ => by rw [jumpEval_zero, jumpEval_zero]
  | m + 1, τ => by rw [jumpEval_succ, jumpEval_succ, jumpEval_smul V c ψ m (Fin.init τ), map_smul]

private lemma jumpEval_zero_state [NeZero N] (V : Matrix (Fin N) (Fin N) ℝ) :
    ∀ (m : ℕ) (τ : Fin m → ℝ), jumpEval V 0 m τ = 0
  | 0, τ => by rw [jumpEval_zero]
  | m + 1, τ => by rw [jumpEval_succ, jumpEval_zero_state V m (Fin.init τ), map_zero]

private lemma jumpEval_cons [NeZero N] (V : Matrix (Fin N) (Fin N) ℝ) (φ : PhaseSpace N)
    (t₀ : ℝ) : ∀ (m : ℕ) (s : Fin m → ℝ),
    jumpEval V φ (m + 1) (Fin.cons t₀ s) = jumpEval V (jumpMap V t₀ φ) m s
  | 0, _ => by rw [jumpEval_succ, jumpEval_zero, jumpEval_zero]; rfl
  | m + 1, s => by
    have hinit : Fin.init (Fin.cons (α := fun _ ↦ ℝ) t₀ s) =
        Fin.cons (α := fun _ ↦ ℝ) t₀ (Fin.init s) := by ext i; cases i using Fin.cases <;> rfl
    rw [jumpEval_succ, show Fin.cons (α := fun _ ↦ ℝ) t₀ s (Fin.last (m + 1)) = s (Fin.last m) by
      simp, hinit, jumpEval_cons V φ t₀ m (Fin.init s), ← jumpEval_succ]

private lemma jumpEval_add [NeZero N] (V : Matrix (Fin N) (Fin N) ℝ) (ψ : PhaseSpace N)
    (m₁ : ℕ) : ∀ (m₂ : ℕ) (τ : Fin (m₁ + m₂) → ℝ),
    jumpEval V ψ (m₁ + m₂) τ = jumpEval V (jumpEval V ψ m₁ (fun i ↦ τ (Fin.castAdd m₂ i))) m₂
      (fun j ↦ τ (Fin.natAdd m₁ j))
  | 0, τ => by rw [jumpEval_zero]; rfl
  | m₂ + 1, τ => by
    have hstep : jumpEval V ψ (m₁ + (m₂ + 1)) τ =
        jumpMap V (τ (Fin.last (m₁ + m₂))) (jumpEval V ψ (m₁ + m₂) (Fin.init τ)) :=
      jumpEval_succ V ψ (m₁ + m₂) τ
    rw [hstep, jumpEval_succ, jumpEval_add V ψ m₁ m₂ (Fin.init τ)]; rfl

private lemma jumpEval_append [NeZero N] (V : Matrix (Fin N) (Fin N) ℝ) (ψ : PhaseSpace N)
    (m₁ m₂ : ℕ) (τ₁ : Fin m₁ → ℝ) (τ₂ : Fin m₂ → ℝ) :
    jumpEval V ψ (m₁ + m₂) (Fin.append τ₁ τ₂) = jumpEval V (jumpEval V ψ m₁ τ₁) m₂ τ₂ := by
  rw [jumpEval_add, show (fun i : Fin m₁ ↦ Fin.append τ₁ τ₂ (Fin.castAdd m₂ i)) = τ₁ from
      funext (Fin.append_left τ₁ τ₂),
    show (fun j : Fin m₂ ↦ Fin.append τ₁ τ₂ (Fin.natAdd m₁ j)) = τ₂ from
      funext (Fin.append_right τ₁ τ₂)]

private lemma jumpEval_mem_unitEnergySurface [NeZero N] {V : SymMatrix N} (hV : V ∈ posDefSet N)
    {ψ : PhaseSpace N} (hψ : ψ ∈ unitEnergySurface V.1) {m : ℕ} {τ : Fin m → ℝ}
    (hτ : ∀ i, 0 ≤ τ i) : jumpEval V.1 ψ m τ ∈ unitEnergySurface V.1 := by
  rw [unitEnergySurface_def] at hψ ⊢
  exact reachableSet_subset_energySurface _ ((mem_posDefSet_iff V).mp hV).isHermitian m hψ
    ((mem_reachableSet_iff _ _ _ _).mpr ⟨τ, hτ, rfl⟩)

private lemma mem_unitEnergySurface_inv_smul_sqrt (V : Matrix (Fin N) (Fin N) ℝ) {h : ℝ}
    (hh : 0 < h) {φ : PhaseSpace N} (hφ : φ ∈ energySurface V h) :
    (Real.sqrt (2 * h))⁻¹ • φ ∈ unitEnergySurface V := by
  rw [unitEnergySurface_def, mem_energySurface_iff, hamiltonian_smul, inv_pow,
    Real.sq_sqrt (by positivity), (mem_energySurface_iff _ _ _).mp hφ]; field_simp [hh.ne']

private lemma reachableSet_eq_smul_unit [NeZero N] (V : Matrix (Fin N) (Fin N) ℝ) (m : ℕ) {h : ℝ}
    (hh : 0 < h) (ψ : PhaseSpace N) :
    reachableSet V m ψ = Homeomorph.smulOfNeZero (Real.sqrt (2 * h))
      (Real.sqrt_pos.mpr (by positivity)).ne' ''
        reachableSet V m ((Real.sqrt (2 * h))⁻¹ • ψ) := by
  have hc : (Real.sqrt (2 * h)) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hsmul : ∀ (c : ℝ) (φ : PhaseSpace N),
      reachableSet V m (c • φ) = (fun x ↦ c • x) '' reachableSet V m φ := fun c φ ↦ by
    ext x; simp only [mem_reachableSet_iff, Set.mem_image]
    exact ⟨fun ⟨τ, hτ, h⟩ ↦ ⟨jumpEval V φ m τ, ⟨τ, hτ, rfl⟩, h ▸ (jumpEval_smul V c φ m τ).symm⟩,
      fun ⟨_, ⟨τ, hτ, rfl⟩, h⟩ ↦ ⟨τ, hτ, h ▸ jumpEval_smul V c φ m τ⟩⟩
  nth_rw 1 [show ψ = Real.sqrt (2 * h) • ((Real.sqrt (2 * h))⁻¹ • ψ) by
    rw [smul_smul, mul_inv_cancel₀ hc, one_smul]]
  exact hsmul (Real.sqrt (2 * h)) _

private lemma exists_jumpEval_torusDelta_lt [NeZero N] {V : SymMatrix N}
    (hV : V ∈ Vplus N ∩ VindSharp N) :
    ∀ (j : ℕ) {M₀ δ : ℝ}, 0 < δ → (j : ℝ) * δ ≤ 1 / 2 →
      ∀ ψ ∈ unitEnergySurface (V : Matrix (Fin N) (Fin N) ℝ),
        torusDelta V (action V ψ) ≤ M₀ →
        ∃ τ : Fin j → ℝ, (∀ i, 0 ≤ τ i) ∧
          torusDelta V (action V (jumpEval V.1 ψ j τ)) ≤ max (M₀ - (j : ℝ)) 0 + (j : ℝ) * δ
  | 0, _, _, _, _, _, _, hΔ =>
    ⟨Fin.elim0, fun i ↦ Fin.elim0 i, by simpa [jumpEval_zero] using le_trans hΔ (le_max_left _ _)⟩
  | j + 1, M₀, δ, hδ, hjδ, ψ, hψ, hΔ => by
    have hVpos : V ∈ posDefSet N := ((mem_Vplus_iff V).mp hV.1).1
    obtain ⟨τ', hτ', hΔ'⟩ := exists_jumpEval_torusDelta_lt hV j hδ
      (le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ j) hδ.le) hjδ) ψ hψ hΔ
    let ψj := jumpEval V.1 ψ j τ'
    obtain ⟨p, hp, hstep⟩ := torusDelta_contraction_le hV.1
      (action_mem_torusIndexSet_of_mem_unitEnergySurface hVpos
        (jumpEval_mem_unitEnergySurface hVpos hψ hτ'))
    let r_next := torusActionTrans V (action V ψj) p
    obtain ⟨η, hη, hη_bound⟩ := Metric.continuousAt_iff.mp
      ((continuous_torusDelta V).continuousAt (x := r_next)) δ hδ
    have hr_next_mem : r_next ∈ torusOneStepImage V ψj := by
      rw [torusOneStepImage_eq_image_torusMomentumProj hV.2 ψj]; exact ⟨p, hp, rfl⟩
    rw [torusOneStepImage_def, Metric.mem_closure_iff] at hr_next_mem
    obtain ⟨_, ⟨t, ht, rfl⟩, hdist⟩ := hr_next_mem η hη
    have hΔ_hit : torusDelta V (action V (jumpMap V.1 t ψj)) < torusDelta V r_next + δ := by
      rw [dist_comm] at hdist; have h1 := hη_bound hdist; rw [Real.dist_eq, abs_lt] at h1; linarith
    have hbound1 : max (torusDelta V (action V ψj) - 1) 0 ≤
        max (M₀ - ((j + 1 : ℕ) : ℝ)) 0 + (j : ℝ) * δ := by
      rw [max_le_iff]
      refine ⟨?_, add_nonneg (le_max_right _ _) (mul_nonneg (Nat.cast_nonneg j) hδ.le)⟩
      by_cases hM : M₀ ≤ (j : ℝ)
      · rw [max_eq_right (sub_nonpos.mpr hM)] at hΔ'
        linarith [le_max_right (M₀ - ((j + 1 : ℕ) : ℝ)) 0]
      · push Not at hM; rw [max_eq_left (sub_nonneg.mpr hM.le)] at hΔ'
        push_cast; linarith [le_max_left (M₀ - ((j : ℝ) + 1)) 0]
    refine ⟨Fin.snoc τ' t, fun i ↦ Fin.lastCases (by simpa using ht)
      (fun k ↦ by simpa using hτ' k) i, ?_⟩
    rw [jumpEval_succ]; simp only [Fin.snoc_last, Fin.init_snoc]; push_cast at hbound1 ⊢
    linarith [hΔ_hit, hstep, hbound1]

private lemma norm_sq_mkPhase_zero_sum (V : SymMatrix N) (a : Fin N → ℝ) :
    ‖mkPhase 0 (∑ k : Fin N, a k • specBasis V k)‖ ^ 2 = ∑ k : Fin N, a k ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_mkPhase, inner_zero_left, zero_add]
  simp only [inner_sum, sum_inner, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
    orthonormal_iff_ite.mp (specBasis V).orthonormal, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Lemma 4 (`main.tex:726-768`):
uniformly in $\psi \in \mathcal{M}_{1/2}$, $g_1(1/2) \in \overline{\mathcal{J}_m(\psi)}$. -/
theorem exists_jumpCount_g1_mem_closure_reachableSet [NeZero N] {V : SymMatrix N}
    (hV : V ∈ Vplus N ∩ VindSharp N) :
    ∃ m ≥ 1, ∀ ψ ∈ unitEnergySurface (V : Matrix (Fin N) (Fin N) ℝ),
      g1 (1 / 2) ∈ closure (reachableSet (V : Matrix (Fin N) (Fin N) ℝ) m ψ) := by
  classical
  have hVpos : V ∈ posDefSet N := ((mem_Vplus_iff V).mp hV.1).1
  let M₀ : ℝ := Finset.univ.sup' Finset.univ_nonempty fun k : Fin N ↦ (betaCoeff V k ^ 2)⁻¹
  let m₀ : ℕ := Nat.floor M₀ + 1
  refine ⟨m₀ + 2, by omega, fun ψ hψ ↦ ?_⟩
  rw [Metric.mem_closure_iff]; intro ε hε
  let ε₁ : ℝ := min (ε ^ 2 / 4) (1 / 2); have hm₀_pos : (0 : ℝ) < (m₀ : ℝ) := by positivity
  let δ : ℝ := ε₁ / (m₀ : ℝ)
  have hδ : 0 < δ := div_pos (lt_min (by positivity) (by norm_num)) hm₀_pos
  have hjδ : (m₀ : ℝ) * δ ≤ 1 / 2 := by
    dsimp [δ]; rw [mul_div_cancel₀ _ hm₀_pos.ne']; exact min_le_right _ _
  have hΔ_init : torusDelta V (action V ψ) ≤ M₀ := by
    have hsum1 : ∑ k : Fin N, action V ψ k ^ 2 = 1 := by
      rw [unitEnergySurface_def, mem_energySurface_iff, hamiltonian_eq_half_sum_actionSq] at hψ
      simp_rw [fun k ↦ (sq_action hVpos ψ k).symm] at hψ; linarith
    obtain ⟨kmax, _, hkmax⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun k : Fin N ↦ action V ψ k / |betaCoeff V k|)
    have hrk := hsum1 ▸ Finset.single_le_sum (fun j _ ↦ sq_nonneg (action V ψ j))
      (Finset.mem_univ kmax)
    rw [torusDelta_def]; linarith [sq_nonneg (torusRatioMin V (action V ψ)),
      show torusRatioMax V (action V ψ) ^ 2 ≤ M₀ by
        rw [torusRatioMax_def, hkmax, div_pow, sq_abs, div_eq_mul_inv]
        exact (mul_le_of_le_one_left (inv_nonneg.mpr (sq_nonneg _)) hrk).trans
          (Finset.le_sup' (fun j ↦ (betaCoeff V j ^ 2)⁻¹) (Finset.mem_univ kmax))]
  obtain ⟨τ₀, hτ₀, hΔ_small⟩ := exists_jumpEval_torusDelta_lt hV m₀ hδ hjδ ψ hψ hΔ_init
  let ψ' := jumpEval V.1 ψ m₀ τ₀
  have hΔ_eps : torusDelta V (action V ψ') ≤ ε₁ := by
    have hM : M₀ ≤ (m₀ : ℝ) := by dsimp [m₀]; push_cast; exact (Nat.lt_floor_add_one M₀).le
    rw [max_eq_right (sub_nonpos.mpr hM), zero_add,
      show (m₀ : ℝ) * δ = ε₁ from mul_div_cancel₀ _ hm₀_pos.ne'] at hΔ_small; exact hΔ_small
  let sgn : Fin N → ℝ := fun k ↦ if 0 ≤ betaCoeff V k then 1 else -1
  have hsgn_sq : ∀ k, sgn k ^ 2 = 1 := fun k ↦ by dsimp [sgn]; split_ifs <;> norm_num
  have hsgn_abs : ∀ k, sgn k * |betaCoeff V k| = betaCoeff V k := fun k ↦ by
    dsimp [sgn]; split_ifs with h
    · rw [abs_of_nonneg h, one_mul]
    · push Not at h; rw [abs_of_neg h]; ring
  let φ : PhaseSpace N := mkPhase 0 (∑ k : Fin N, (sgn k * action V ψ' k) • specBasis V k)
  have hφ_mem : φ ∈ invTorus V (action V ψ') := (mem_invTorus_iff _ _ _).mpr fun k ↦ by
    have hp_val : pTilde V φ k = sgn k * action V ψ' k := by
      simp [φ, sum_inner, inner_smul_left, orthonormal_iff_ite.mp (specBasis V).orthonormal]
    rw [action_def, actionSq_def, show qTilde V φ k = 0 by simp [φ], hp_val, zero_pow two_ne_zero,
      mul_zero, add_zero, mul_pow, hsgn_sq k, one_mul, Real.sqrt_sq (action_nonneg V ψ' k)]
  have hg_eq : (g1 (1 / 2) : PhaseSpace N) =
      mkPhase 0 (∑ k : Fin N, (sgn k * rStar V k) • specBasis V k) := by
    rw [g1_def, show Real.sqrt (2 * (1 / 2 : ℝ)) = 1 by norm_num, one_smul, gUnit_def,
      show eVec (0 : Fin N) = ∑ k : Fin N, betaCoeff V k • specBasis V k by
        simpa only [betaCoeff_def, real_inner_comm] using ((specBasis V).sum_repr' (eVec 0)).symm]
    congr 1; exact Finset.sum_congr rfl fun k _ ↦ by rw [rStar_apply, hsgn_abs k]
  have hdist_φg : dist φ (g1 (1 / 2)) ≤ ε / 2 := by
    have hdiff : φ - g1 (1 / 2) =
        mkPhase 0 (∑ k : Fin N, (sgn k * (action V ψ' k - rStar V k)) • specBasis V k) := by
      rw [hg_eq]; dsimp only [φ]
      rw [sub_eq_add_neg, ← mkPhase_neg, neg_zero, ← mkPhase_add, add_zero,
        ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← neg_smul, ← add_smul]; congr 1; ring
    have hle : ‖φ - g1 (1 / 2)‖ ^ 2 ≤ torusDist (action V ψ') (rStar V) := by
      rw [hdiff, norm_sq_mkPhase_zero_sum]; refine Finset.sum_le_sum fun k _ ↦ ?_
      rw [mul_pow, hsgn_sq k, one_mul]
      have ha := action_nonneg V ψ' k; have hb : 0 ≤ rStar V k := abs_nonneg _
      rcases le_total (action V ψ' k) (rStar V k) with h | h <;>
        [rw [abs_of_nonpos (by nlinarith)]; rw [abs_of_nonneg (by nlinarith)]] <;> nlinarith
    have hsq_le : ‖φ - g1 (1 / 2)‖ ^ 2 ≤ (ε / 2) ^ 2 :=
      (hle.trans ((torusDist_rStar_le_torusDelta hV.1
        (action_mem_torusIndexSet_of_mem_unitEnergySurface hVpos
          (jumpEval_mem_unitEnergySurface hVpos hψ hτ₀))).trans hΔ_eps)).trans
        (by linarith [min_le_left (ε ^ 2 / 4) (1 / 2)])
    rw [dist_eq_norm]; nlinarith [norm_nonneg (φ - g1 (1 / 2))]
  rw [← closure_hamFlow_nonneg_eq_invTorus hV.2 ψ', Metric.mem_closure_iff] at hφ_mem
  obtain ⟨_, ⟨t, ht, rfl⟩, hdu⟩ := hφ_mem (ε / 2) (by positivity)
  refine ⟨jumpEval V.1 ψ (m₀ + 2) (Fin.append τ₀ ![t, 0]), (mem_reachableSet_iff _ _ _ _).mpr
    ⟨_, Fin.addCases (fun i ↦ by simpa [Fin.append_left] using hτ₀ i)
      (Fin.cases (by simpa [Fin.append_right] using ht) (fun _ ↦ by simp [Fin.append_right])),
      rfl⟩, ?_⟩
  rw [jumpEval_append, show jumpEval V.1 ψ' 2 ![t, 0] = hamFlow V.1 t ψ' by
    rw [jumpEval_succ, jumpEval_succ, jumpEval_zero,
      show (![t, 0] : Fin 2 → ℝ) (Fin.last 1) = 0 from rfl,
      show Fin.init (![t, 0] : Fin 2 → ℝ) (Fin.last 0) = t from rfl,
      jumpMap_apply, jumpMap_apply, hamFlow_zero, ContinuousLinearMap.id_apply, velFlip_velFlip]]
  linarith [dist_triangle (g1 (1 / 2)) φ (hamFlow V.1 t ψ'), dist_comm (g1 (1 / 2)) φ]

/-- General energy surface $g_1$-reachability lemma (Lemma 4, `main.tex:726-733`):
for $h > 0$, uniformly in $\psi \in \mathcal{M}_h$, $g_1(h) \in \overline{\mathcal{J}_m(\psi)}$. -/
theorem exists_jumpCount_g1_mem_closure_reachableSet_energySurface [NeZero N] {V : SymMatrix N}
    (hV : V ∈ Vplus N ∩ VindSharp N) {h : ℝ} (hh : 0 < h) :
    ∃ m ≥ 1, ∀ ψ ∈ energySurface (V : Matrix (Fin N) (Fin N) ℝ) h,
      g1 h ∈ closure (reachableSet (V : Matrix (Fin N) (Fin N) ℝ) m ψ) := by
  obtain ⟨m, hm, hhalf⟩ := exists_jumpCount_g1_mem_closure_reachableSet hV
  refine ⟨m, hm, fun ψ hψ ↦ ?_⟩
  have hc : (Real.sqrt (2 * h)) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  rw [reachableSet_eq_smul_unit V.1 m hh ψ,
    ← (Homeomorph.smulOfNeZero (Real.sqrt (2 * h)) hc).image_closure,
    show g1 (N := N) h = Homeomorph.smulOfNeZero (Real.sqrt (2 * h)) hc (g1 (1 / 2)) by
      change g1 h = Real.sqrt (2 * h) • g1 (1 / 2)
      rw [g1_def, g1_def, show Real.sqrt (2 * (1 / 2 : ℝ)) = 1 by norm_num, one_smul]]
  exact ⟨g1 (1 / 2), hhalf _ (mem_unitEnergySurface_inv_smul_sqrt V.1 hh hψ), rfl⟩

/-- Formal inverse of the iterated jump operator $J(\tau_1, \dots, \tau_m)$ (`main.tex:793`). -/
def jumpInv [NeZero N] (V : Matrix (Fin N) (Fin N) ℝ) :
    (m : ℕ) → (Fin m → ℝ) → PhaseSpace N → PhaseSpace N
  | 0, _, φ => φ
  | m + 1, τ, φ => jumpInv V m (Fin.init τ) (hamFlow V (-τ (Fin.last m)) (velFlip φ))
lemma jumpInv_zero [NeZero N] (V : Matrix (Fin N) (Fin N) ℝ) (τ : Fin 0 → ℝ) (φ : PhaseSpace N) :
    jumpInv V 0 τ φ = φ := by rfl
lemma jumpInv_succ [NeZero N] (V : Matrix (Fin N) (Fin N) ℝ) (m : ℕ) (τ : Fin (m + 1) → ℝ)
    (φ : PhaseSpace N) : jumpInv V (m + 1) τ φ =
      jumpInv V m (Fin.init τ) (hamFlow V (-τ (Fin.last m)) (velFlip φ)) := by rfl

lemma jumpInv_jumpEval [NeZero N] (V : Matrix (Fin N) (Fin N) ℝ) (ψ : PhaseSpace N) :
    ∀ (m : ℕ) (τ : Fin m → ℝ), jumpInv V m τ (jumpEval V ψ m τ) = ψ
  | 0, τ => by rw [jumpInv_zero, jumpEval_zero]
  | m + 1, τ => by
    rw [jumpInv_succ, jumpEval_succ, jumpMap_apply, velFlip_velFlip]
    have hc := congrArg (· (jumpEval V ψ m (Fin.init τ))) (hamFlow_neg_comp V (τ (Fin.last m)))
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hc
    rw [hc, jumpInv_jumpEval V ψ m (Fin.init τ)]

lemma jumpEval_jumpInv [NeZero N] (V : Matrix (Fin N) (Fin N) ℝ) (φ : PhaseSpace N) :
    ∀ (m : ℕ) (τ : Fin m → ℝ), jumpEval V (jumpInv V m τ φ) m τ = φ
  | 0, τ => by rw [jumpEval_zero, jumpInv_zero]
  | m + 1, τ => by
    rw [jumpEval_succ, jumpInv_succ, jumpEval_jumpInv V _ m (Fin.init τ), jumpMap_apply]
    have hc := congrArg (· (velFlip φ)) (hamFlow_comp_neg V (τ (Fin.last m)))
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hc
    rw [hc, velFlip_velFlip]

private lemma jumpInv_sub [NeZero N] (V : Matrix (Fin N) (Fin N) ℝ) (u w : PhaseSpace N) :
    ∀ (m : ℕ) (τ : Fin m → ℝ), jumpInv V m τ (u - w) = jumpInv V m τ u - jumpInv V m τ w
  | 0, _ => by rw [jumpInv_zero, jumpInv_zero, jumpInv_zero]
  | m + 1, τ => by
    rw [jumpInv_succ, jumpInv_succ, jumpInv_succ, map_sub, map_sub,
      jumpInv_sub V _ _ m (Fin.init τ)]

private lemma hamNorm_jumpInv [NeZero N] {V : Matrix (Fin N) (Fin N) ℝ} (hV : V.IsHermitian)
    (φ : PhaseSpace N) : ∀ (m : ℕ) (τ : Fin m → ℝ), hamNorm V (jumpInv V m τ φ) = hamNorm V φ
  | 0, _ => by rw [jumpInv_zero]
  | m + 1, τ => by
    rw [jumpInv_succ, hamNorm_jumpInv hV _ m (Fin.init τ), hamNorm_def, hamNorm_def,
      hamiltonian_hamFlow V hV, hamiltonian_velFlip]

private lemma hamNorm_sub_le_and_bounds {V : SymMatrix N} (hV : V ∈ posDefSet N) :
    (∀ u w : PhaseSpace N, hamNorm V.1 (u - w) ≤ hamNorm V.1 u + hamNorm V.1 w) ∧
    ∃ (C_hi C_inv : ℝ), 0 < C_hi ∧ 0 < C_inv ∧
      (∀ ψ : PhaseSpace N, hamNorm V.1 ψ ≤ C_hi * ‖ψ‖) ∧
      (∀ ψ : PhaseSpace N, ‖ψ‖ ≤ C_inv * hamNorm V.1 ψ) := by
  let T := energyToSphereCLE ((mem_posDefSet_iff V).mp hV) (by norm_num : (0 : ℝ) < 1 / 2)
  have hnorm : ∀ ψ : PhaseSpace N, hamNorm V.1 ψ = (Real.sqrt 2)⁻¹ * ‖T ψ‖ := fun ψ ↦ by
    have hsq : ‖T ψ‖ ^ 2 = 2 * hamiltonian V.1 ψ := by
      dsimp [T]
      rw [energyToSphereCLE_apply,
        norm_sq_energyToSphereCLM ((mem_posDefSet_iff V).mp hV) (by norm_num : (0 : ℝ) < 1 / 2)]
      ring
    rw [hamNorm_def, show hamiltonian V.1 ψ = ((Real.sqrt 2)⁻¹ * ‖T ψ‖) ^ 2 by
      rw [mul_pow, inv_pow, Real.sq_sqrt (by norm_num), hsq]; ring]
    exact Real.sqrt_sq (by positivity)
  refine ⟨fun u w ↦ ?_, (Real.sqrt 2)⁻¹ * (‖(T : PhaseSpace N →L[ℝ] PhaseSpace N)‖ + 1),
    Real.sqrt 2 * (‖(T.symm : PhaseSpace N →L[ℝ] PhaseSpace N)‖ + 1),
    by positivity, by positivity, fun ψ ↦ ?_, fun ψ ↦ ?_⟩
  · rw [hnorm, hnorm, hnorm, map_sub, ← mul_add]
    exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity)
  · rw [hnorm, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((T.toContinuousLinearMap.le_opNorm ψ).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg ψ)))
      (by positivity)
  · rw [hnorm]
    have h1 : ‖ψ‖ ≤ ‖(T.symm : PhaseSpace N →L[ℝ] PhaseSpace N)‖ * ‖T ψ‖ := by
      simpa [T.symm_apply_apply] using T.symm.toContinuousLinearMap.le_opNorm (T ψ)
    calc ‖ψ‖ ≤ (‖(T.symm : PhaseSpace N →L[ℝ] PhaseSpace N)‖ + 1) * ‖T ψ‖ :=
          h1.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _))
      _ = Real.sqrt 2 * (‖(T.symm : PhaseSpace N →L[ℝ] PhaseSpace N)‖ + 1) *
          ((Real.sqrt 2)⁻¹ * ‖T ψ‖) := by
        dsimp only [T]; field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne']

private lemma exists_jumpEval_velFlip_approx_jumpInv [NeZero N] {V : SymMatrix N}
    (hV : V ∈ VindSharp N) {C_hi : ℝ} (hC : 0 < C_hi)
    (hbound : ∀ ψ : PhaseSpace N, hamNorm (V : Matrix (Fin N) (Fin N) ℝ) ψ ≤ C_hi * ‖ψ‖) :
    ∀ (m : ℕ) (τ : Fin m → ℝ) (φ : PhaseSpace N) {ε : ℝ}, 0 < ε →
      ∃ s : Fin m → ℝ, (∀ i, 0 ≤ s i) ∧
        hamNorm V.1 (velFlip (jumpEval V.1 (velFlip φ) m s) - jumpInv V.1 m τ φ) < ε
  | 0, _, φ, _, hε => ⟨Fin.elim0, fun i ↦ Fin.elim0 i, by
    rw [jumpEval_zero, jumpInv_zero, velFlip_velFlip, sub_self, hamNorm_def,
      hamiltonian_eq_half_sum_actionSq]; simp [hε]⟩
  | m + 1, τ, φ, ε, hε => by
    have hVpos : V ∈ posDefSet N := (mem_posDefSet_iff V).mpr ((mem_VindSharp_iff V).mp hV).1
    let u := velFlip φ; let w₁ := hamFlow V.1 (-τ (Fin.last m)) u
    have hw₁_mem : w₁ ∈ closure {hamFlow V.1 t u | t ≥ 0} := by
      rw [closure_hamFlow_nonneg_eq_invTorus hV u, ← closure_range_hamFlow_eq_invTorus hV u]
      exact subset_closure ⟨-τ (Fin.last m), rfl⟩
    rw [Metric.mem_closure_iff] at hw₁_mem
    obtain ⟨_, ⟨t₀, ht₀, rfl⟩, hdu⟩ := hw₁_mem ((ε / 2) / C_hi) (by positivity)
    have hham₁ : hamNorm V.1 (hamFlow V.1 t₀ u - w₁) < ε / 2 := (hbound _).trans_lt (by
      rw [dist_comm, dist_eq_norm] at hdu
      simpa [mul_div_cancel₀ _ hC.ne'] using mul_lt_mul_of_pos_left hdu hC)
    obtain ⟨s', hs', hih⟩ := exists_jumpEval_velFlip_approx_jumpInv hV hC hbound m (Fin.init τ)
      (hamFlow V.1 t₀ u) (by positivity : 0 < ε / 2)
    refine ⟨Fin.cons t₀ s', fun i ↦ Fin.cases ht₀ hs' i, ?_⟩
    rw [jumpEval_cons, jumpMap_apply, jumpInv_succ]
    have hinv_eq : hamNorm V.1
        (jumpInv V.1 m (Fin.init τ) w₁ - jumpInv V.1 m (Fin.init τ) (hamFlow V.1 t₀ u)) =
        hamNorm V.1 (hamFlow V.1 t₀ u - w₁) := by
      rw [← jumpInv_sub, hamNorm_jumpInv ((mem_posDefSet_iff V).mp hVpos).isHermitian,
        show w₁ - hamFlow V.1 t₀ u = -(1 : ℝ) • (hamFlow V.1 t₀ u - w₁) by simp,
        hamNorm_def, hamiltonian_smul]; simp [hamNorm_def]
    rw [show velFlip (jumpEval V.1 (velFlip (hamFlow V.1 t₀ u)) m s') -
        jumpInv V.1 m (Fin.init τ) w₁ =
        (velFlip (jumpEval V.1 (velFlip (hamFlow V.1 t₀ u)) m s') -
          jumpInv V.1 m (Fin.init τ) (hamFlow V.1 t₀ u)) -
        (jumpInv V.1 m (Fin.init τ) w₁ - jumpInv V.1 m (Fin.init τ) (hamFlow V.1 t₀ u)) by abel]
    linarith [(hamNorm_sub_le_and_bounds hVpos).1
      (velFlip (jumpEval V.1 (velFlip (hamFlow V.1 t₀ u)) m s') -
        jumpInv V.1 m (Fin.init τ) (hamFlow V.1 t₀ u))
      (jumpInv V.1 m (Fin.init τ) w₁ - jumpInv V.1 m (Fin.init τ) (hamFlow V.1 t₀ u))]

/-- **Reversal approximation lemma** (`main.tex:786-803`):
for $V \in \mathbf{V}_{ind}'$, $\tau \in \mathbb{R}^m$, $\varphi \in L$, and $\varepsilon > 0$,
some $s_1, \dots, s_{m+2} \ge 0$ approximate $J(\tau)^{-1} \varphi$ within $\varepsilon$. -/
theorem exists_jumpEval_approx_jumpInv [NeZero N] {V : SymMatrix N} (hV : V ∈ VindSharp N)
    (m : ℕ) (τ : Fin m → ℝ) (φ : PhaseSpace N) {ε : ℝ} (hε : 0 < ε) :
    ∃ s : Fin (m + 2) → ℝ, (∀ i, 0 ≤ s i) ∧
      ‖jumpEval (V : Matrix (Fin N) (Fin N) ℝ) φ (m + 2) s -
        jumpInv (V : Matrix (Fin N) (Fin N) ℝ) m τ φ‖ < ε := by
  have hVpos : V ∈ posDefSet N := (mem_posDefSet_iff V).mpr ((mem_VindSharp_iff V).mp hV).1
  obtain ⟨_, C_hi, C_inv, hC_hi, hC_inv, hle_hi, hle_inv⟩ := hamNorm_sub_le_and_bounds hVpos
  obtain ⟨s', hs', happrox⟩ := exists_jumpEval_velFlip_approx_jumpInv hV hC_hi hle_hi m τ φ
    (div_pos hε hC_inv)
  let s : Fin (m + 2) → ℝ := Fin.snoc (Fin.cons 0 s') 0
  refine ⟨s, fun i ↦ Fin.lastCases (by simp [s]) (fun j ↦ by
    simpa [s] using Fin.cases (le_refl 0) hs' j) i, ?_⟩
  rw [show jumpEval V.1 φ (m + 2) s = velFlip (jumpEval V.1 (velFlip φ) m s') by
    rw [jumpEval_succ, show s (Fin.last (m + 1)) = 0 by simp [s],
      show Fin.init s = Fin.cons 0 s' by ext i; simp [s], jumpEval_cons, jumpMap_apply,
      jumpMap_apply, hamFlow_zero, ContinuousLinearMap.id_apply, ContinuousLinearMap.id_apply]]
  exact (hle_inv _).trans_lt (by
    simpa [mul_div_cancel₀ _ hC_inv.ne'] using mul_lt_mul_of_pos_left happrox hC_inv)

/-- Sharp **Closure Theorem** on $\mathcal{M}_{1/2}$ (Theorem 3,
`main.tex:327-332, 770-805`). -/
theorem closure_reachableSet_eq_unitEnergySurface [NeZero N] {V : SymMatrix N}
    (hV : V ∈ Vplus N ∩ VindSharp N) :
    ∃ m ≥ 1, ∀ ψ ∈ unitEnergySurface (V : Matrix (Fin N) (Fin N) ℝ),
      closure (reachableSet (V : Matrix (Fin N) (Fin N) ℝ) m ψ) =
        unitEnergySurface (V : Matrix (Fin N) (Fin N) ℝ) := by
  have hVpos : V ∈ posDefSet N := ((mem_Vplus_iff V).mp hV.1).1
  have hVherm := ((mem_posDefSet_iff V).mp hVpos).isHermitian
  obtain ⟨m₁, _, hg₁⟩ := exists_jumpCount_g1_mem_closure_reachableSet hV
  obtain ⟨hsub, C_hi, C_inv, hC_hi, hC_inv, hle_hi, hle_inv⟩ := hamNorm_sub_le_and_bounds hVpos
  refine ⟨m₁ + (m₁ + 2), by omega, fun ψ hψ ↦ Set.Subset.antisymm ?_ ?_⟩
  · rw [unitEnergySurface_def] at hψ ⊢
    have hcl : IsClosed (energySurface V.1 (1 / 2)) := by
      rw [show energySurface V.1 (1 / 2) = hamiltonian V.1 ⁻¹' {1 / 2} from
        Set.ext fun x ↦ mem_energySurface_iff V.1 (1 / 2) x]
      exact isClosed_singleton.preimage (continuous_hamiltonian _)
    exact hcl.closure_subset_iff.mpr (reachableSet_subset_energySurface _ hVherm _ hψ)
  · intro ψ' hψ'; rw [Metric.mem_closure_iff]; intro ε hε
    let δ : ℝ := ε / (3 * C_inv); have hδ : 0 < δ := by positivity
    have hmemψ := hg₁ ψ hψ; have hmemψ' := hg₁ ψ' hψ'
    rw [Metric.mem_closure_iff] at hmemψ hmemψ'
    obtain ⟨_, hu, hdu⟩ := hmemψ (δ / C_hi) (div_pos hδ hC_hi)
    obtain ⟨_, hw, hdw⟩ := hmemψ' (δ / C_hi) (div_pos hδ hC_hi)
    rw [mem_reachableSet_iff] at hu hw
    obtain ⟨τ, hτ, rfl⟩ := hu; obtain ⟨τ', hτ', rfl⟩ := hw
    have hham_g1 : ∀ {φ τ₀}, dist (g1 (1 / 2)) (jumpEval V.1 φ m₁ τ₀) < δ / C_hi →
        hamNorm V.1 (jumpEval V.1 φ m₁ τ₀ - g1 (1 / 2)) < δ := fun hdist ↦
      (hle_hi _).trans_lt (by
        rw [dist_comm, dist_eq_norm] at hdist
        simpa [mul_div_cancel₀ _ hC_hi.ne'] using mul_lt_mul_of_pos_left hdist hC_hi)
    have hham_uw : hamNorm V.1 (jumpEval V.1 ψ m₁ τ - jumpEval V.1 ψ' m₁ τ') < 2 * δ := by
      rw [show jumpEval V.1 ψ m₁ τ - jumpEval V.1 ψ' m₁ τ' =
          (jumpEval V.1 ψ m₁ τ - g1 (1 / 2)) - (jumpEval V.1 ψ' m₁ τ' - g1 (1 / 2)) by abel]
      linarith [hsub (jumpEval V.1 ψ m₁ τ - g1 (1 / 2)) (jumpEval V.1 ψ' m₁ τ' - g1 (1 / 2)),
        hham_g1 hdu, hham_g1 hdw]
    have hinv_close : ‖jumpInv V.1 m₁ τ' (jumpEval V.1 ψ m₁ τ) - ψ'‖ < 2 * ε / 3 := by
      refine (hle_inv _).trans_lt ?_
      rw [show jumpInv V.1 m₁ τ' (jumpEval V.1 ψ m₁ τ) - ψ' =
          jumpInv V.1 m₁ τ' (jumpEval V.1 ψ m₁ τ - jumpEval V.1 ψ' m₁ τ') by
        rw [jumpInv_sub, jumpInv_jumpEval], hamNorm_jumpInv hVherm]
      exact (mul_lt_mul_of_pos_left hham_uw hC_inv).trans_eq (by dsimp [δ]; field_simp [hC_inv.ne'])
    obtain ⟨s, hs, hrev⟩ := exists_jumpEval_approx_jumpInv hV.2 m₁ τ'
      (jumpEval V.1 ψ m₁ τ) (by positivity : 0 < ε / 3)
    refine ⟨jumpEval V.1 ψ (m₁ + (m₁ + 2)) (Fin.append τ s), (mem_reachableSet_iff _ _ _ _).mpr
      ⟨Fin.append τ s, Fin.addCases (fun i ↦ by simpa [Fin.append_left] using hτ i)
        (fun j ↦ by simpa [Fin.append_right] using hs j), rfl⟩, ?_⟩
    rw [jumpEval_append, dist_comm, dist_eq_norm, show jumpEval V.1 (jumpEval V.1 ψ m₁ τ)
      (m₁ + 2) s - ψ' = (jumpEval V.1 (jumpEval V.1 ψ m₁ τ) (m₁ + 2) s -
        jumpInv V.1 m₁ τ' (jumpEval V.1 ψ m₁ τ)) +
      (jumpInv V.1 m₁ τ' (jumpEval V.1 ψ m₁ τ) - ψ') by abel]
    linarith [norm_add_le
      (jumpEval V.1 (jumpEval V.1 ψ m₁ τ) (m₁ + 2) s - jumpInv V.1 m₁ τ' (jumpEval V.1 ψ m₁ τ))
      (jumpInv V.1 m₁ τ' (jumpEval V.1 ψ m₁ τ) - ψ')]

/-- Sharp **Closure Theorem** (Theorem 3, `main.tex:327-332, 770-805`):
for $V \in \mathbf{V}^+ \cap \mathbf{V}_{ind}'$ and $h > 0$, there exists $m \ge 1$ such that
for all $\psi \in \mathcal{M}_h$, $\overline{\mathcal{J}_m(\psi)} = \mathcal{M}_h$. -/
theorem closure_reachableSet_eq_energySurface [NeZero N] {V : SymMatrix N}
    (hV : V ∈ Vplus N ∩ VindSharp N) {h : ℝ} (hh : 0 < h) :
    ∃ m ≥ 1, ∀ ψ ∈ energySurface (V : Matrix (Fin N) (Fin N) ℝ) h,
      closure (reachableSet (V : Matrix (Fin N) (Fin N) ℝ) m ψ) =
        energySurface (V : Matrix (Fin N) (Fin N) ℝ) h := by
  obtain ⟨m, hm, hunit⟩ := closure_reachableSet_eq_unitEnergySurface hV
  refine ⟨m, hm, fun ψ hψ ↦ ?_⟩
  let c : ℝ := Real.sqrt (2 * h); have hc_pos : 0 < c := Real.sqrt_pos.mpr (by positivity)
  have hsmul_energy : Homeomorph.smulOfNeZero c hc_pos.ne' ''
      unitEnergySurface (V : Matrix (Fin N) (Fin N) ℝ) =
      energySurface (V : Matrix (Fin N) (Fin N) ℝ) h := by
    ext φ; constructor
    · rintro ⟨x, hx, rfl⟩
      rw [unitEnergySurface_def, mem_energySurface_iff] at hx; rw [mem_energySurface_iff]
      change hamiltonian V.1 (c • x) = h
      rw [hamiltonian_smul, Real.sq_sqrt (by positivity), hx]; ring
    · intro hφ; refine ⟨c⁻¹ • φ, mem_unitEnergySurface_inv_smul_sqrt V.1 hh hφ, ?_⟩
      change c • (c⁻¹ • φ) = φ; rw [smul_smul, mul_inv_cancel₀ hc_pos.ne', one_smul]
  rw [reachableSet_eq_smul_unit V.1 m hh ψ, ← (Homeomorph.smulOfNeZero c hc_pos.ne').image_closure,
    hunit _ (mem_unitEnergySurface_inv_smul_sqrt V.1 hh hψ), hsmul_energy]

/-- Closure of the reachable set from the origin equals `{0}`. -/
lemma closure_reachableSet_zero_eq_singleton [NeZero N] (V : SymMatrix N) (m : ℕ) :
    closure (reachableSet (V : Matrix (Fin N) (Fin N) ℝ) m 0) = {0} := by
  have hreach : reachableSet (V : Matrix (Fin N) (Fin N) ℝ) m 0 = {0} := by
    ext φ; simp only [mem_reachableSet_iff, Set.mem_singleton_iff]
    exact ⟨fun ⟨τ, _, h⟩ ↦ h ▸ jumpEval_zero_state _ m τ,
      fun h ↦ ⟨0, fun _ ↦ le_rfl, by rw [h, jumpEval_zero_state]⟩⟩
  rw [hreach, closure_singleton]

/-- **Counterexample to literal Theorem 3** (`main.tex:327-332`):
the literal statement fails at $\psi = 0$ for every $m \in \mathbb{N}$ and $h > 0$. -/
theorem not_literal_th_closure [NeZero N] (V : SymMatrix N) {h : ℝ} (hh : 0 < h) (m : ℕ) :
    closure (reachableSet (V : Matrix (Fin N) (Fin N) ℝ) m 0) ≠
      energySurface (V : Matrix (Fin N) (Fin N) ℝ) h := by
  intro heq
  have h0_mem : (0 : PhaseSpace N) ∈ energySurface (V : Matrix (Fin N) (Fin N) ℝ) h := by
    rw [← heq, closure_reachableSet_zero_eq_singleton]; exact Set.mem_singleton 0
  rw [mem_energySurface_iff, hamiltonian_def] at h0_mem
  simp only [pPart_zero, qPart_zero, map_zero, inner_zero_left, mul_zero, add_zero] at h0_mem
  linarith

/-- Non-vacuous counterexample: there exists $V \in \mathbf{V}^+ \cap \mathbf{V}_{ind}'$
whose reachable set closure from $\psi = 0$ fails to equal $\mathcal{M}_h$ for all
$m \in \mathbb{N}$. -/
theorem exists_Vplus_inter_VindSharp_not_literal_th_closure [NeZero N] {h : ℝ} (hh : 0 < h) :
    ∃ V ∈ Vplus N ∩ VindSharp N, ∀ m : ℕ,
      closure (reachableSet (V : Matrix (Fin N) (Fin N) ℝ) m 0) ≠
        energySurface (V : Matrix (Fin N) (Fin N) ℝ) h := by
  let I₁ : SymMatrix N := ⟨1, Matrix.isHermitian_one⟩
  have h1 : I₁ ∈ posDefSet N := by rw [mem_posDefSet_iff]; exact Matrix.PosDef.one
  obtain ⟨V, hV, _⟩ := Metric.mem_closure_iff.mp
    (posDefSet_subset_closure_Vplus_inter_VindSharp h1) 1 zero_lt_one
  exact ⟨V, hV, fun m ↦ not_literal_th_closure V hh m⟩

end ReachabilityAndClosure
end
end Papers.arxiv_1503_04531
