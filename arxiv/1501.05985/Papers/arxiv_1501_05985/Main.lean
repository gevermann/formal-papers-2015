/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

public import PaperLib.Analysis.BanachAlgebra.CyclicIdeal
public import PaperLib.Analysis.Complex.HardySobolev.Korenblum

import Mathlib.Analysis.PSeries

/-!
# Invariant Subspaces of the Shift Plus Complex Volterra Operator

Formalization of Željko Čučković and Bhupendra Paudyal, *Invariant subspaces of the shift plus
complex Volterra operator* (`arXiv:1501.05985v1`, *J. Math. Anal. Appl.* 426(2), 1174–1181, 2015).

All structural results, operator similarities, codimension-one ideal correspondences, positive
arc-length measure vanishing, non-vacuity witnesses, and both formalization-note counterexamples
are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`); the
closed-ideal classification of $\mathcal{S}^2(\mathbb{D})$ (Theorem 2, cited from Korenblum 1972)
and the two downstream consequences that invoke it (`korenblum_closed_ideals_zeroSubspace` and
`lat_shiftPlusVolterra`) rely on the external literature pillar
`PaperLib.Complex.HardySobolevSpace.korenblum_closed_ideals`.

The paper characterizes the lattice $\mathrm{Lat}(T)$ of closed invariant subspaces of the bounded
linear operator
\[
  (Tf)(z) = z f(z) + \int_0^z f(w)\,dw
\]
acting on the Hardy Hilbert space $H^2(\mathbb{D})$ (`TauCeti.HardySpace`):
1. **Proposition 1** (`hardySobolev_props`): $\mathcal{S}^2(\mathbb{D}) \subseteq
   H^\infty(\mathbb{D})$, $\mathcal{S}^2(\mathbb{D})$ is a Banach algebra under an equivalent
   $\mathbb{C}$-homogeneous submultiplicative norm, and analytic polynomials are dense in
   $\mathcal{S}^2(\mathbb{D})$.
2. **Definition 1 & Corollary 1** (`zeroSubspace_props`):
   $\mathcal{S}_0^2(\mathbb{D}) = \{f \in \mathcal{S}^2(\mathbb{D}) : f(0) = 0\}$ is a closed
   Banach subalgebra of $\mathcal{S}^2(\mathbb{D})$ satisfying
   $\mathcal{S}^2(\mathbb{D}) = \mathbb{C}\cdot 1 \oplus \mathcal{S}_0^2(\mathbb{D})$ and
   $\mathcal{S}_0^2(\mathbb{D}) = \overline{\mathrm{span}}\{z^n : n \ge 1\}$.
3. **Theorem 1** (`volterra_isomorphism_and_similarity`): the complex Volterra operator
   $\mathcal{V}$ maps $H^2(\mathbb{D})$ isomorphically onto $\mathcal{S}_0^2(\mathbb{D})$ with
   inverse $D$ and intertwines $T = M_z + \mathcal{V}$ with multiplication $M_z$ on
   $\mathcal{S}_0^2(\mathbb{D})$.
4. **Proposition 2** (`closedInvtSubmodules_mul_cyclic_eq_closedIdeals`): in any Hausdorff
   topological $\mathbb{C}$-algebra (such as any Banach algebra), the closed invariant subspaces of
   multiplication by a cyclic element are precisely the closed two-sided ideals.
5. **Lemma 1** (`isClosedIdeal_zeroSubspace_iff_ideal_hardySobolev`): a subspace $J$ of
   $\mathcal{S}_0^2(\mathbb{D})$ is a closed ideal of $\mathcal{S}_0^2(\mathbb{D})$ if and only
   if $J$ is a closed ideal of $\mathcal{S}^2(\mathbb{D})$ contained in
   $\mathcal{S}_0^2(\mathbb{D})$.
6. **Theorem 2 & Corollary 2** (`korenblum_closed_ideals_hardySobolev`,
   `korenblum_closed_ideals_zeroSubspace`): closed ideals of $\mathcal{S}^2(\mathbb{D})$ and
   $\mathcal{S}_0^2(\mathbb{D})$ are precisely $I_{\mathcal{S}^2}(G; K)$ and
   $I_{\mathcal{S}_0^2}(G; K)$ for closed $K \subseteq \partial\mathbb{D}$ and inner functions
   $G$ associated with $K$ (relying on the external Korenblum 1972 classification pillar
   `PaperLib.Complex.HardySobolevSpace.korenblum_closed_ideals`).
7. **Theorem 3 (Main Theorem)** (`lat_shiftPlusVolterra`):
   $\mathrm{Lat}(T) = \{\{Df : f \in I_{\mathcal{S}_0^2}(G; K)\} : K \subseteq \partial\mathbb{D}
   \text{ closed},\ G \text{ inner associated with } K\}$.
8. **Remark 2 (Counterexample & Repair)** (`remark_zero_measure_counterexample`,
   `korenblumZeroIdeal_eq_bot_of_measure_pos`): the concluding remark in `arXiv:1501.05985v1`
   states that $I_{\mathcal{S}_0^2}(G; K) = \{0\}$ when $K$ has arc-length measure zero; we
   disprove this statement using $K = \{1\}$ and $G = 1$ (where $z - z^2 \in
   I_{\mathcal{S}_0^2}(1; \{1\})$) and prove the repaired positive-measure vanishing statement.

## Main declarations

* `Papers.arxiv_1501_05985.shiftPlusVolterraOp`
* `Papers.arxiv_1501_05985.shiftPlusVolterraOp_def`
* `Papers.arxiv_1501_05985.shiftPlusVolterraOp_diskFunction`
* `Papers.arxiv_1501_05985.hardySobolev_props`
* `Papers.arxiv_1501_05985.zeroSubspace_props`
* `Papers.arxiv_1501_05985.volterra_isomorphism_and_similarity`
* `Papers.arxiv_1501_05985.closedInvtSubmodules_mul_cyclic_eq_closedIdeals`
* `Papers.arxiv_1501_05985.isClosedIdeal_zeroSubspace_iff_ideal_hardySobolev`
* `Papers.arxiv_1501_05985.lemma1_nonclosed_ideal_counterexample`
* `Papers.arxiv_1501_05985.korenblum_closed_ideals_hardySobolev`
* `Papers.arxiv_1501_05985.korenblum_closed_ideals_zeroSubspace`
* `Papers.arxiv_1501_05985.lat_shiftPlusVolterra`
* `Papers.arxiv_1501_05985.exists_nontrivial_closedInvtSubmodule_shiftPlusVolterra`
* `Papers.arxiv_1501_05985.remark_zero_measure_counterexample`
* `Papers.arxiv_1501_05985.korenblumZeroIdeal_eq_bot_of_measure_pos`

## Source correspondence

Formalizes `main.tex` (`arXiv:1501.05985v1`):
* Eq. (2): `shiftPlusVolterraOp`, `shiftPlusVolterraOp_diskFunction`.
* Proposition 1: `hardySobolev_props`.
* Definition 1 & Corollary 1: `zeroSubspace_props`.
* Theorem 1: `volterra_isomorphism_and_similarity`.
* Definition 2 & Proposition 2: `closedInvtSubmodules_mul_cyclic_eq_closedIdeals`.
* Lemma 1: `isClosedIdeal_zeroSubspace_iff_ideal_hardySobolev`,
  `lemma1_nonclosed_ideal_counterexample`.
* Definition 3 & Theorem 2: `korenblum_closed_ideals_hardySobolev`.
* Corollary 2: `korenblum_closed_ideals_zeroSubspace`.
* Theorem 3 (Main Theorem): `lat_shiftPlusVolterra`,
  `exists_nontrivial_closedInvtSubmodule_shiftPlusVolterra`.
* Remark 2 (concluding remark): `remark_zero_measure_counterexample` (counterexample) and
  `korenblumZeroIdeal_eq_bot_of_measure_pos` (repaired positive-measure statement).

## Formalization Notes

See `README.md` (`## Formalization Notes`) for two statement discrepancies
in `arXiv:1501.05985v1`: (1) the omission of "closed" on the right-hand side of Lemma 1 (disproved
by the non-closed principal ideal $(z - z^2)\mathcal{S}^2(\mathbb{D})$ in
`lemma1_nonclosed_ideal_counterexample` and repaired by requiring $J$ to be closed in
$\mathcal{S}^2(\mathbb{D})$); and (2) Remark 2 stating $I_{\mathcal{S}_0^2}(G; K) = \{0\}$ when
$K$ has Lebesgue arc-length measure zero (disproved at $K = \{1\}$, $G = 1$ in
`remark_zero_measure_counterexample` and repaired to positive arc-length measure in
`korenblumZeroIdeal_eq_bot_of_measure_pos`).
-/

public section

noncomputable section

open Complex PaperLib.Complex PaperLib.Complex.HardySobolevSpace Filter MeasureTheory Metric Set
  Submodule Topology
open scoped ENNReal InnerProductSpace NNReal Real

namespace Papers.arxiv_1501_05985

/-! ### Section 1: The Shift Plus Complex Volterra Operator -/

/-- The shift plus complex Volterra operator $(Tf)(z) = z f(z) + \int_0^z f(w)\,dw$ acting on
the Hardy Hilbert space `TauCeti.HardySpace` ($H^2(\mathbb{D})$). -/
@[expose] def shiftPlusVolterraOp : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace :=
  TauCeti.hardyShift + PaperLib.HardySpace.volterraOp

/-- Explicit formula for `shiftPlusVolterraOp`. -/
theorem shiftPlusVolterraOp_def :
    shiftPlusVolterraOp = TauCeti.hardyShift + PaperLib.HardySpace.volterraOp :=
  rfl

/-- Pointwise evaluation of `shiftPlusVolterraOp` on the open unit disc `Metric.ball 0 1`:
`(Tf)(z) = z * f(z) + ∫_0^1 z * f(t * z) dt`. -/
theorem shiftPlusVolterraOp_diskFunction (f : TauCeti.HardySpace) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    (shiftPlusVolterraOp f).diskFunction z =
      z * f.diskFunction z + ∫ t in (0 : ℝ)..1, z * f.diskFunction ((t : ℂ) * z) := by
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  rw [shiftPlusVolterraOp_def, FunLike.coe_add, Pi.add_apply,
    TauCeti.HardySpace.diskFunction_add _ _ hz1, TauCeti.diskFunction_hardyShift f hz1,
    PaperLib.HardySpace.volterraOp_diskFunction_eq_integral f hz]

/-! ### Section 2: Structure of $\mathcal{S}^2(\mathbb{D})$ and $\mathcal{S}_0^2(\mathbb{D})$ -/

/-- (i) $\mathcal{S}^2(\mathbb{D})$ embeds injectively and continuously into $H^\infty(\mathbb{D})$
(`toHInftyAlgHom`);
(ii) $\mathcal{S}^2(\mathbb{D})$ is a complete normed space admitting an equivalent
$\mathbb{C}$-homogeneous submultiplicative Banach-algebra norm; and
(iii) analytic polynomials are dense in $\mathcal{S}^2(\mathbb{D})$. -/
theorem hardySobolev_props :
    (Function.Injective toHInftyAlgHom ∧ Continuous toHInftyAlgHom) ∧
      (CompleteSpace HardySobolevSpace ∧
        ∃ n : HardySobolevSpace → ℝ,
          (∀ x, 0 ≤ n x) ∧ (∀ x, n x = 0 ↔ x = 0) ∧ (∀ x, n (-x) = n x) ∧
          (∀ (c : ℂ) (x : HardySobolevSpace), n (c • x) = ‖c‖ * n x) ∧
          (∀ x y, n (x + y) ≤ n x + n y) ∧ (∀ x y, n (x * y) ≤ n x * n y) ∧
          ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ x, c₁ * ‖x‖ ≤ n x ∧ n x ≤ c₂ * ‖x‖) ∧
      (Submodule.span ℂ (Set.range monomial)).topologicalClosure = ⊤ := by
  have hcont_inf : Continuous toHInftyAlgHom :=
    isometry_diskAlgebraToHInfty.continuous.comp toDiskAlgebraCLM.continuous
  exact ⟨⟨toHInftyAlgHom_injective, hcont_inf⟩,
    ⟨inferInstance,
      NormedSpace.exists_equiv_submultiplicative_norm ℂ (C := 5) (by norm_num) norm_mul_le⟩,
    dense_span_monomial⟩

/-- $\mathcal{S}_0^2(\mathbb{D}) = \{f \in \mathcal{S}^2(\mathbb{D}) : f(0) = 0\}$ is a closed
complete subalgebra of $\mathcal{S}^2(\mathbb{D})$ (admitting an equivalent
$\mathbb{C}$-homogeneous submultiplicative norm), satisfies the direct-sum decomposition
$\mathcal{S}^2(\mathbb{D}) = \mathbb{C}\cdot 1 \oplus \mathcal{S}_0^2(\mathbb{D})$, and equals
the closed linear span of $\{z^n : n \ge 1\}$ (so $z$ is cyclic in
$\mathcal{S}_0^2(\mathbb{D})$). -/
theorem zeroSubspace_props :
    IsClosed (zeroSubspace : Set HardySobolevSpace) ∧
      (CompleteSpace zeroSubspace ∧
        ∃ n : zeroSubspace → ℝ,
          (∀ x, 0 ≤ n x) ∧ (∀ x, n x = 0 ↔ x = 0) ∧ (∀ x, n (-x) = n x) ∧
          (∀ (c : ℂ) (x : zeroSubspace), n (c • x) = ‖c‖ * n x) ∧
          (∀ x y, n (x + y) ≤ n x + n y) ∧ (∀ x y, n (x * y) ≤ n x * n y) ∧
          ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ x, c₁ * ‖x‖ ≤ n x ∧ n x ≤ c₂ * ‖x‖) ∧
      IsCompl (Submodule.span ℂ ({(1 : HardySobolevSpace)} : Set HardySobolevSpace))
        zeroSubspace ∧
      (Submodule.span ℂ (Set.range fun n : ℕ+ ↦ monomial (n : ℕ))).topologicalClosure =
        zeroSubspace ∧
      NonUnitalAlgebra.IsCyclicElement ℂ coordZero := by
  refine ⟨isClosed_zeroSubspace,
    ⟨isClosed_zeroSubspace.completeSpace_coe,
      NormedSpace.exists_equiv_submultiplicative_norm ℂ (C := 5) (by norm_num)
        (fun x y ↦ norm_mul_le x.1 y.1)⟩,
    isCompl_span_one_zeroSubspace, ?_, isCyclicElement_coordZero⟩
  apply le_antisymm
  · refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_) isClosed_zeroSubspace
    rintro _ ⟨n, rfl⟩
    dsimp only
    rw [← coe_coordZero_pnatPow n]
    exact (NonUnitalAlgebra.pnatPow coordZero n).2
  · intro f hf
    have hcyc := (NonUnitalAlgebra.isCyclicElement_iff_dense_span_pnatPow ℂ coordZero).mp
      isCyclicElement_coordZero
    have hmem : (⟨f, hf⟩ : zeroSubspace) ∈
        closure (Submodule.span ℂ (Set.range fun n : ℕ+ ↦ NonUnitalAlgebra.pnatPow coordZero n) :
          Set zeroSubspace) := by
      rw [hcyc.closure_eq]; trivial
    rw [Metric.mem_closure_iff] at hmem
    change f ∈ closure (Submodule.span ℂ (Set.range fun n : ℕ+ ↦ monomial (n : ℕ)) :
      Set HardySobolevSpace)
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨p, hp, hdist⟩ := hmem ε hε
    refine ⟨p.1, ?_, hdist⟩
    have hmap : ∀ q ∈ Submodule.span ℂ
          (Set.range fun n : ℕ+ ↦ NonUnitalAlgebra.pnatPow coordZero n),
        q.1 ∈ Submodule.span ℂ (Set.range fun n : ℕ+ ↦ monomial (n : ℕ)) := by
      intro q hq
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hq
      · rintro _ ⟨n, rfl⟩
        dsimp only
        rw [coe_coordZero_pnatPow]
        exact Submodule.subset_span ⟨n, rfl⟩
      · exact Submodule.zero_mem _
      · intro u v _ _ hu hv
        exact Submodule.add_mem _ hu hv
      · intro c u _ hu
        exact Submodule.smul_mem _ c hu
    exact hmap p hp

/-- For the complex Volterra operator $\mathcal{V}$ on $H^2(\mathbb{D})$:
(i) the image of $\mathcal{V}$ inside $\mathcal{S}^2(\mathbb{D})$ is $\mathcal{S}_0^2(\mathbb{D})$;
(ii) `volterraEquiv : H^2(𝔻) ≃L[ℂ] S_0^2(𝔻)` is a bounded linear isomorphism with inverse
`derivCLM` restricted to $\mathcal{S}_0^2(\mathbb{D})$; and
(iii) $T = M_z + \mathcal{V}$ on $H^2(\mathbb{D})$ is similar under $\mathcal{V}$ to
multiplication by $z$ (`mulCoordZeroCLM`) on $\mathcal{S}_0^2(\mathbb{D})$:
$\mathcal{V} T = M_z \mathcal{V}$ and $\mathcal{V} T \mathcal{V}^{-1} = M_z$. -/
theorem volterra_isomorphism_and_similarity :
    (∀ f : HardySobolevSpace, f ∈ zeroSubspace ↔ ∃ h : TauCeti.HardySpace,
      f.toHardy = PaperLib.HardySpace.volterraOp h) ∧
      (∀ f : TauCeti.HardySpace, volterraEquiv.symm (volterraEquiv f) = f) ∧
      (∀ g : zeroSubspace, volterraEquiv.symm g = g.1.derivHardy) ∧
      (∀ f : TauCeti.HardySpace,
        volterraEquiv (shiftPlusVolterraOp f) = mulCoordZeroCLM (volterraEquiv f)) ∧
      (∀ g : zeroSubspace,
        volterraEquiv (shiftPlusVolterraOp (volterraEquiv.symm g)) = mulCoordZeroCLM g) := by
  refine ⟨fun f ↦ ⟨fun hf ↦ ⟨f.derivHardy, by
      rw [f.toHardy_eq_const_add_volterraOp, mem_zeroSubspace_iff.mp hf, zero_smul, zero_add]⟩,
    fun ⟨h, hh⟩ ↦ by
      rw [mem_zeroSubspace_iff, hh, PaperLib.HardySpace.volterraOp_diskFunction_zero]⟩,
    fun f ↦ volterraEquiv.symm_apply_apply f,
    fun g ↦ volterraEquiv_symm_apply g,
    fun f ↦ by rw [shiftPlusVolterraOp_def]; exact volterraEquiv_shift_add_volterra f,
    fun g ↦ by
      rw [shiftPlusVolterraOp_def, volterraEquiv_shift_add_volterra,
        volterraEquiv.apply_symm_apply]⟩

/-! ### Section 3: Cyclic Multipliers and Closed Ideals -/

/-- In any Hausdorff topological $\mathbb{C}$-algebra `A` with continuous multiplication (in
particular, any Banach algebra), the closed invariant subspaces of left multiplication by a cyclic
element `a : A` are precisely the closed two-sided ideals of `A`. -/
theorem closedInvtSubmodules_mul_cyclic_eq_closedIdeals
    {A : Type*} [NonUnitalRing A] [Module ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
    [TopologicalSpace A] [T2Space A] [ContinuousMul A]
    {a : A} (ha : NonUnitalAlgebra.IsCyclicElement ℂ a)
    (M : A →L[ℂ] A) (hM : ∀ x : A, M x = a * x) (W : Submodule ℂ A) :
    W ∈ ContinuousLinearMap.closedInvtSubmodules M ↔ NonUnitalAlgebra.IsClosedIdeal ℂ W := by
  constructor
  · rintro ⟨hWcl, hWinv⟩
    exact (NonUnitalAlgebra.isClosedIdeal_iff_mul_left_invariant_of_isCyclicElement ℂ ha hWcl).mpr
      fun x hx ↦ hM x ▸ hWinv x hx
  · intro hI
    refine ⟨hI.1, fun x hx ↦ ?_⟩
    rw [hM x]
    exact (hI.2 a x hx).1

/-- A subspace $J$ of $\mathcal{S}_0^2(\mathbb{D})$ is a closed ideal of
$\mathcal{S}_0^2(\mathbb{D})$ if and only if its image in $\mathcal{S}^2(\mathbb{D})$ is a closed
ideal of $\mathcal{S}^2(\mathbb{D})$ contained in $\mathcal{S}_0^2(\mathbb{D})$. -/
theorem isClosedIdeal_zeroSubspace_iff_ideal_hardySobolev (J : Submodule ℂ zeroSubspace) :
    NonUnitalAlgebra.IsClosedIdeal ℂ J ↔
      NonUnitalAlgebra.IsClosedIdeal ℂ (J.map zeroSubspace.subtype) ∧
        J.map zeroSubspace.subtype ≤ zeroSubspace := by
  have hle : J.map zeroSubspace.subtype ≤ zeroSubspace := by
    rintro x ⟨y, _, rfl⟩
    exact y.2
  have hcl : IsClosed (J : Set zeroSubspace) ↔
      IsClosed (J.map zeroSubspace.subtype : Set HardySobolevSpace) := by
    have h := AlgHom.isClosed_ker_ideal_iff evalZeroAlgHom continuous_evalZeroAlgHom J
    have hset : (J.map zeroSubspace.subtype : Set HardySobolevSpace) =
        ((↑) : zeroSubspace → HardySobolevSpace) '' (J : Set zeroSubspace) := rfl
    rw [hset]
    exact h
  constructor
  · intro hJ
    refine ⟨(NonUnitalAlgebra.isClosedIdeal_iff_left ℂ).mpr ⟨hcl.mp hJ.1, ?_⟩, hle⟩
    have hsub := (AlgHom.submodule_ker_ideal_iff evalZeroAlgHom J).mp
      fun h j hj ↦ (hJ.2 h j hj).1
    rcases hsub with ⟨I, _, hI_eq⟩
    intro a x hx
    have hxI : x ∈ I := by
      rw [← SetLike.mem_coe, hI_eq]
      exact hx
    have haxI : a * x ∈ I := I.mul_mem_left a hxI
    rw [← SetLike.mem_coe, hI_eq] at haxI
    exact haxI
  · rintro ⟨hJ', _⟩
    refine (NonUnitalAlgebra.isClosedIdeal_iff_left ℂ).mpr ⟨hcl.mpr hJ'.1, fun h j hj ↦ ?_⟩
    have hmul : (h : HardySobolevSpace) * (j : HardySobolevSpace) ∈ J.map zeroSubspace.subtype :=
      (hJ'.2 h.1 j.1 ⟨j, hj, rfl⟩).1
    rcases hmul with ⟨k, hk, hkeq⟩
    have : h * j = k := Subtype.ext hkeq.symm
    rwa [this]

/-- Taylor coefficients of $g(z) = -\log(1 - z) = \sum_{k=1}^\infty z^k / k$. -/
private def logCoeff (n : ℕ) : ℂ :=
  if n = 0 then 0 else ((n : ℂ))⁻¹

private theorem memℓp_logCoeff : Memℓp logCoeff 2 := by
  refine memℓp_gen ?_
  have hsum : Summable fun n : ℕ ↦ ‖logCoeff n‖ ^ 2 := by
    rw [← summable_nat_add_iff 1]
    have h2 : Summable fun k : ℕ ↦ (1 : ℝ) / (k : ℝ) ^ 2 :=
      Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)
    rw [← summable_nat_add_iff 1] at h2
    exact h2.congr fun n ↦ by
      simp only [logCoeff, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, norm_inv,
        inv_pow, one_div]
      rw [Complex.norm_natCast]
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hsum

/-- The Hardy space function $g(z) = \sum_{k=1}^\infty z^k / k \in H^2(\mathbb{D})$. -/
private def logHardy : TauCeti.HardySpace :=
  TauCeti.hardyBasis.repr.symm ⟨logCoeff, memℓp_logCoeff⟩

private theorem hardyBasis_repr_logHardy (n : ℕ) :
    TauCeti.hardyBasis.repr logHardy n = logCoeff n :=
  congrFun (congrArg Subtype.val
    (TauCeti.hardyBasis.repr.apply_symm_apply ⟨logCoeff, memℓp_logCoeff⟩)) n

/-- The witness function $f(z) = (1 - z) g(z) = z - \sum_{n=2}^\infty \frac{z^n}{n(n-1)} \in
\mathcal{S}_0^2(\mathbb{D})$ with $Df = 1 - g \in H^2(\mathbb{D})$. -/
private def nonclosedIdealWitness : HardySobolevSpace :=
  ofZeroDeriv 0 (TauCeti.hardyBasis 0 - logHardy)

private theorem nonclosedIdealWitness_diskFunction (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) :
    nonclosedIdealWitness.toHardy.diskFunction z = (1 - z) * logHardy.diskFunction z := by
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hf_repr : ∀ n : ℕ, TauCeti.hardyBasis.repr nonclosedIdealWitness.toHardy n =
      logCoeff n - (if n = 0 then 0 else logCoeff (n - 1)) := by
    intro n
    dsimp only [nonclosedIdealWitness]
    rw [ofZeroDeriv_toHardy, zero_smul, zero_add]
    cases n with
    | zero =>
      rw [PaperLib.HardySpace.hardyBasis_repr_volterraOp_zero]
      simp only [logCoeff, ↓reduceIte, sub_self]
    | succ m =>
      rw [PaperLib.HardySpace.hardyBasis_repr_volterraOp_succ, map_sub, lp.coeFn_sub,
        Pi.sub_apply, HilbertBasis.repr_self, lp.single_apply, hardyBasis_repr_logHardy]
      cases m with
      | zero =>
        simp only [Pi.single_eq_same, logCoeff, ↓reduceIte, sub_zero, zero_add, div_one,
          one_ne_zero, Nat.cast_one, inv_one]
      | succ k =>
        rw [Pi.single_eq_of_ne (Nat.succ_ne_zero k), zero_sub]
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
          Nat.add_sub_cancel, logCoeff]
        have h1 : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
        have h2 : ((k + 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero (k + 1))
        field_simp [h1, h2]
        push_cast; ring
  rw [TauCeti.HardySpace.diskFunction_def, TauCeti.HardySpace.diskFunction_def]
  simp_rw [← TauCeti.hardyBasis_repr, hf_repr, hardyBasis_repr_logHardy]
  have hsum_g : Summable fun n : ℕ ↦ logCoeff n * z ^ n := by
    have h := (logHardy.summable_norm_fourierCoeff_mul_pow hz1).of_norm
    exact h.congr fun n ↦ by rw [← TauCeti.hardyBasis_repr, hardyBasis_repr_logHardy]
  have hsum_shift : Summable fun n : ℕ ↦ (if n = 0 then 0 else logCoeff (n - 1)) * z ^ n := by
    rw [← summable_nat_add_iff 1]
    exact (hsum_g.mul_right z).congr fun n ↦ by
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
        pow_succ]; ring
  have hshift_eq : ∑' n : ℕ, (if n = 0 then 0 else logCoeff (n - 1)) * z ^ n =
      z * ∑' n : ℕ, logCoeff n * z ^ n := by
    rw [hsum_shift.tsum_eq_zero_add]
    simp only [↓reduceIte, zero_mul, zero_add, Nat.add_eq_zero_iff, one_ne_zero, and_false,
      Nat.add_sub_cancel]
    rw [← tsum_mul_left]
    exact tsum_congr fun n ↦ by rw [pow_succ]; ring
  calc ∑' n : ℕ, (logCoeff n - if n = 0 then 0 else logCoeff (n - 1)) * z ^ n
      = ∑' n : ℕ, (logCoeff n * z ^ n - (if n = 0 then 0 else logCoeff (n - 1)) * z ^ n) :=
        tsum_congr fun n ↦ sub_mul _ _ _
    _ = (∑' n : ℕ, logCoeff n * z ^ n) -
          ∑' n : ℕ, (if n = 0 then 0 else logCoeff (n - 1)) * z ^ n :=
        hsum_g.tsum_sub hsum_shift
    _ = (1 - z) * ∑' n : ℕ, logCoeff n * z ^ n := by rw [hshift_eq]; ring

private theorem hardyBasis_repr_hardyShift (u : TauCeti.HardySpace) (k : ℕ) :
    TauCeti.hardyBasis.repr (TauCeti.hardyShift u) k =
      if k = 0 then 0 else TauCeti.hardyBasis.repr u (k - 1) := by
  cases k with
  | zero =>
    simp only [↓reduceIte]
    rw [TauCeti.hardyBasis_repr, TauCeti.coe_hardyShift_apply,
      TauCeti.fourierCoeff_fourierLp_smul]
    exact TauCeti.HardySpace.fourierCoeff_eq_zero u (by omega)
  | succ m =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    rw [TauCeti.hardyBasis_repr, TauCeti.coe_hardyShift_apply,
      TauCeti.fourierCoeff_fourierLp_smul, TauCeti.hardyBasis_repr]
    congr 1
    omega

private theorem exists_radialQuotient {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ∃ q : HardySobolevSpace, ∀ n : ℕ,
      TauCeti.hardyBasis.repr q.toHardy n = (r : ℂ) ^ (n + 1) / ((n + 1 : ℕ) : ℂ) := by
  let qC : ℕ → ℂ := fun n ↦ (r : ℂ) ^ (n + 1) / ((n + 1 : ℕ) : ℂ)
  let dqC : ℕ → ℂ := fun n ↦ ((n + 1 : ℕ) : ℂ) * qC (n + 1)
  have hgeom : Summable fun n : ℕ ↦ (r ^ 2) ^ n :=
    summable_geometric_of_lt_one (sq_nonneg r) (by nlinarith)
  have hq_mem : Memℓp qC 2 := by
    refine memℓp_gen ?_
    have hsum : Summable fun n : ℕ ↦ ‖qC n‖ ^ 2 := by
      refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun n ↦ ?_) hgeom
      dsimp only [qC]
      rw [norm_div, norm_pow, Complex.norm_of_nonneg hr0.le, Complex.norm_natCast]
      have hle1 : r ^ (n + 1) / ((n + 1 : ℕ) : ℝ) ≤ r ^ n := by
        have hge : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
        exact (div_le_self (pow_nonneg hr0.le _) hge).trans (by
          rw [pow_succ]; exact mul_le_of_le_one_right (pow_nonneg hr0.le _) hr1.le)
      calc (r ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) ^ 2 ≤ (r ^ n) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hle1 2
        _ = (r ^ 2) ^ n := by rw [← pow_mul, mul_comm, pow_mul]
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hsum
  have hdq_mem : Memℓp dqC 2 := by
    refine memℓp_gen ?_
    have hsum : Summable fun n : ℕ ↦ ‖dqC n‖ ^ 2 := by
      refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun n ↦ ?_) hgeom
      dsimp only [dqC, qC]
      rw [norm_mul, norm_div, norm_pow, Complex.norm_of_nonneg hr0.le, Complex.norm_natCast,
        Complex.norm_natCast]
      have hle1 : ((n + 1 : ℕ) : ℝ) * (r ^ (n + 2) / ((n + 2 : ℕ) : ℝ)) ≤ r ^ n := by
        have hfrac : ((n + 1 : ℕ) : ℝ) / ((n + 2 : ℕ) : ℝ) ≤ 1 :=
          div_le_one_of_le₀ (by exact_mod_cast Nat.le_succ (n + 1)) (by positivity)
        have hrew : ((n + 1 : ℕ) : ℝ) * (r ^ (n + 2) / ((n + 2 : ℕ) : ℝ)) =
            (((n + 1 : ℕ) : ℝ) / ((n + 2 : ℕ) : ℝ)) * (r ^ (n + 2)) := by ring
        rw [hrew]
        calc (((n + 1 : ℕ) : ℝ) / ((n + 2 : ℕ) : ℝ)) * r ^ (n + 2)
            ≤ 1 * r ^ (n + 2) := mul_le_mul_of_nonneg_right hfrac (pow_nonneg hr0.le _)
          _ = r ^ n * r ^ 2 := by rw [one_mul, pow_add]
          _ ≤ r ^ n * 1 := mul_le_mul_of_nonneg_left (by nlinarith) (pow_nonneg hr0.le _)
          _ = r ^ n := mul_one _
      calc (((n + 1 : ℕ) : ℝ) * (r ^ (n + 2) / ((n + 2 : ℕ) : ℝ))) ^ 2 ≤ (r ^ n) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hle1 2
        _ = (r ^ 2) ^ n := by rw [← pow_mul, mul_comm, pow_mul]
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hsum
  let qH : TauCeti.HardySpace := TauCeti.hardyBasis.repr.symm ⟨qC, hq_mem⟩
  let dqH : TauCeti.HardySpace := TauCeti.hardyBasis.repr.symm ⟨dqC, hdq_mem⟩
  have hqH_repr (n : ℕ) : TauCeti.hardyBasis.repr qH n = qC n :=
    congrFun (congrArg Subtype.val (TauCeti.hardyBasis.repr.apply_symm_apply ⟨qC, hq_mem⟩)) n
  have hdqH_repr (n : ℕ) : TauCeti.hardyBasis.repr dqH n = dqC n :=
    congrFun (congrArg Subtype.val (TauCeti.hardyBasis.repr.apply_symm_apply ⟨dqC, hdq_mem⟩)) n
  let q : HardySobolevSpace := ofZeroDeriv (qC 0) dqH
  have hq_toHardy : q.toHardy = qH := by
    apply TauCeti.hardyBasis.repr.injective
    ext n
    dsimp only [q]
    rw [ofZeroDeriv_toHardy, map_add, map_smul, lp.coeFn_add, Pi.add_apply, lp.coeFn_smul,
      Pi.smul_apply, smul_eq_mul, HilbertBasis.repr_self, lp.single_apply, hqH_repr]
    cases n with
    | zero =>
      rw [Pi.single_eq_same, mul_one, PaperLib.HardySpace.hardyBasis_repr_volterraOp_zero,
        add_zero]
    | succ m =>
      rw [Pi.single_eq_of_ne (Nat.succ_ne_zero m), mul_zero, zero_add,
        PaperLib.HardySpace.hardyBasis_repr_volterraOp_succ, hdqH_repr]
      dsimp only [dqC]
      rw [mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m))]
  exact ⟨q, fun n ↦ by rw [hq_toHardy, hqH_repr]⟩

private theorem radialApprox_deriv_repr {r : ℝ} {q : HardySobolevSpace}
    (hq : ∀ n : ℕ, TauCeti.hardyBasis.repr q.toHardy n = (r : ℂ) ^ (n + 1) / ((n + 1 : ℕ) : ℂ))
    (n : ℕ) :
    TauCeti.hardyBasis.repr
      (((monomial 1 - monomial 2) * q).derivHardy - nonclosedIdealWitness.derivHardy) n =
      (1 - ((r : ℂ) ^ n)) * logCoeff n - (1 - (r : ℂ)) * (r : ℂ) ^ n := by
  let fr : HardySobolevSpace := (monomial 1 - monomial 2) * q
  have hfr_z (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) :
      fr.toHardy.diskFunction z = (1 - z) * (z * q.toHardy.diskFunction z) := by
    dsimp only [fr]
    rw [diskFunction_mul _ _ hz, toHardy_sub,
      TauCeti.HardySpace.diskFunction_sub _ _ (mem_ball_zero_iff.mp hz),
      toHardy_monomial, toHardy_monomial, TauCeti.HardySpace.diskFunction_hardyBasis,
      TauCeti.HardySpace.diskFunction_hardyBasis]
    ring
  have hzq_repr (k : ℕ) :
      TauCeti.hardyBasis.repr (TauCeti.hardyShift q.toHardy) k = (r : ℂ) ^ k * logCoeff k := by
    rw [hardyBasis_repr_hardyShift]
    cases k with
    | zero => simp only [↓reduceIte, logCoeff, mul_zero]
    | succ m =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
        hq, logCoeff, div_eq_mul_inv]
  have hfr_repr (k : ℕ) :
      TauCeti.hardyBasis.repr fr.toHardy k =
        (r : ℂ) ^ k * logCoeff k - (if k = 0 then 0 else (r : ℂ) ^ (k - 1) * logCoeff (k - 1)) := by
    have heq_H : fr.toHardy =
        TauCeti.hardyShift q.toHardy - TauCeti.hardyShift (TauCeti.hardyShift q.toHardy) := by
      refine sub_eq_zero.mp ?_
      rw [← TauCeti.HardySpace.eqOn_diskFunction_zero_iff]
      intro z hz
      have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
      change (fr.toHardy -
        (TauCeti.hardyShift q.toHardy -
          TauCeti.hardyShift (TauCeti.hardyShift q.toHardy))).diskFunction z = 0
      rw [TauCeti.HardySpace.diskFunction_sub _ _ hz1, hfr_z z hz,
        TauCeti.HardySpace.diskFunction_sub _ _ hz1, TauCeti.diskFunction_hardyShift _ hz1,
        TauCeti.diskFunction_hardyShift _ hz1, TauCeti.diskFunction_hardyShift _ hz1]
      ring
    rw [heq_H, map_sub, lp.coeFn_sub, Pi.sub_apply, hzq_repr k, hardyBasis_repr_hardyShift]
    cases k with
    | zero => simp only [↓reduceIte]
    | succ m =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
        hzq_repr m]
  rw [map_sub, lp.coeFn_sub, Pi.sub_apply,
    PaperLib.HardySpace.hardyBasis_repr_deriv_eq fr.deriv_eq' n, hfr_repr (n + 1)]
  dsimp only [nonclosedIdealWitness]
  rw [ofZeroDeriv_derivHardy, map_sub, lp.coeFn_sub, Pi.sub_apply, HilbertBasis.repr_self,
    lp.single_apply, hardyBasis_repr_logHardy n]
  cases n with
  | zero =>
    simp only [one_ne_zero, ↓reduceIte, zero_add, pow_one, logCoeff, Nat.cast_one, inv_one,
      mul_one, tsub_self, mul_zero, sub_zero, Pi.single_eq_same, pow_zero]
    ring
  | succ m =>
    rw [Pi.single_eq_of_ne (Nat.succ_ne_zero m), zero_sub]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      Nat.add_sub_cancel, logCoeff]
    have h1 : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    have h2 : ((m + 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero (m + 1))
    field_simp [h1, h2]
    push_cast; ring

private theorem radialApprox_deriv_norm_sq_le {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    {q : HardySobolevSpace}
    (hq : ∀ n : ℕ, TauCeti.hardyBasis.repr q.toHardy n = (r : ℂ) ^ (n + 1) / ((n + 1 : ℕ) : ℂ)) :
    ‖((monomial 1 - monomial 2) * q).derivHardy - nonclosedIdealWitness.derivHardy‖ ^ 2 ≤
      2 * (∑' n : ℕ, ‖((r : ℂ) ^ n - 1) * logCoeff n‖ ^ 2) + 2 * ((1 - r) / (1 + r)) := by
  let d : TauCeti.HardySpace :=
    ((monomial 1 - monomial 2) * q).derivHardy - nonclosedIdealWitness.derivHardy
  have hparseval : ‖d‖ ^ 2 = ∑' n : ℕ, ‖TauCeti.hardyBasis.repr d n‖ ^ 2 := by
    have h := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) (TauCeti.hardyBasis.repr d)
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two, LinearIsometryEquiv.norm_map] using h
  have hsum_lhs : Summable fun n : ℕ ↦ ‖TauCeti.hardyBasis.repr d n‖ ^ 2 := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      (lp.memℓp (TauCeti.hardyBasis.repr d)).summable (by norm_num)
  have hsum_1 : Summable fun n : ℕ ↦ ‖((r : ℂ) ^ n - 1) * logCoeff n‖ ^ 2 := by
    refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun n ↦ ?_)
      (by simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
        memℓp_logCoeff.summable (by norm_num))
    rw [norm_mul]
    have h1 : ‖(r : ℂ) ^ n - 1‖ ≤ 1 := by
      rw [← Complex.ofReal_pow, ← Complex.ofReal_one, ← Complex.ofReal_sub,
        Complex.norm_real, Real.norm_eq_abs, abs_le]
      constructor <;> nlinarith [pow_le_one₀ hr0.le hr1.le (n := n), pow_nonneg hr0.le n]
    exact pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left (norm_nonneg _) h1) 2
  have hsum_2 : Summable fun n : ℕ ↦ ‖(1 - (r : ℂ)) * (r : ℂ) ^ n‖ ^ 2 := by
    have hgeom : Summable fun n : ℕ ↦ (1 - r) ^ 2 * (r ^ 2) ^ n :=
      (summable_geometric_of_lt_one (sq_nonneg r) (by nlinarith)).mul_left _
    exact hgeom.congr fun n ↦ by
      rw [norm_mul, norm_pow, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hr1), Complex.norm_of_nonneg hr0.le,
        mul_pow, ← pow_mul, mul_comm 2 n, pow_mul]
  have htsum_2 : ∑' n : ℕ, ‖(1 - (r : ℂ)) * (r : ℂ) ^ n‖ ^ 2 = (1 - r) / (1 + r) := by
    have heq : (fun n : ℕ ↦ ‖(1 - (r : ℂ)) * (r : ℂ) ^ n‖ ^ 2) =
        fun n : ℕ ↦ (1 - r) ^ 2 * (r ^ 2) ^ n := funext fun n ↦ by
      rw [norm_mul, norm_pow, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hr1), Complex.norm_of_nonneg hr0.le,
        mul_pow, ← pow_mul, mul_comm n 2, pow_mul]
    rw [heq, tsum_mul_left, tsum_geometric_of_lt_one (sq_nonneg r) (by nlinarith)]
    have hpos1 : 0 < 1 - r := sub_pos.mpr hr1
    have hpos2 : 0 < 1 + r := by linarith
    field_simp [hpos1.ne', hpos2.ne', (show 1 - r ^ 2 ≠ 0 by nlinarith)]
    ring
  change ‖d‖ ^ 2 ≤ _
  rw [hparseval]
  calc ∑' n : ℕ, ‖TauCeti.hardyBasis.repr d n‖ ^ 2
      ≤ ∑' n : ℕ, (2 * ‖((r : ℂ) ^ n - 1) * logCoeff n‖ ^ 2 +
          2 * ‖(1 - (r : ℂ)) * (r : ℂ) ^ n‖ ^ 2) := by
        refine Summable.tsum_le_tsum (fun n ↦ ?_) hsum_lhs
          ((hsum_1.mul_left 2).add (hsum_2.mul_left 2))
        rw [radialApprox_deriv_repr hq n]
        have hneg : ‖(1 - (r : ℂ) ^ n) * logCoeff n‖ = ‖((r : ℂ) ^ n - 1) * logCoeff n‖ := by
          rw [show (1 - (r : ℂ) ^ n) * logCoeff n = -(((r : ℂ) ^ n - 1) * logCoeff n) by ring,
            norm_neg]
        have htri := norm_sub_le ((1 - (r : ℂ) ^ n) * logCoeff n) ((1 - (r : ℂ)) * (r : ℂ) ^ n)
        rw [hneg] at htri
        have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
        nlinarith [sq_nonneg (‖((r : ℂ) ^ n - 1) * logCoeff n‖ - ‖(1 - (r : ℂ)) * (r : ℂ) ^ n‖)]
    _ = 2 * (∑' n : ℕ, ‖((r : ℂ) ^ n - 1) * logCoeff n‖ ^ 2) +
          2 * (∑' n : ℕ, ‖(1 - (r : ℂ)) * (r : ℂ) ^ n‖ ^ 2) := by
        rw [Summable.tsum_add (hsum_1.mul_left 2) (hsum_2.mul_left 2), tsum_mul_left,
          tsum_mul_left]
    _ = 2 * (∑' n : ℕ, ‖((r : ℂ) ^ n - 1) * logCoeff n‖ ^ 2) + 2 * ((1 - r) / (1 + r)) := by
        rw [htsum_2]

private theorem nonclosedIdealWitness_mem_closure
    (hI_le : ∀ x ∈ Ideal.span ({monomial 1 - monomial 2} : Set HardySobolevSpace),
      x ∈ zeroSubspace) :
    nonclosedIdealWitness ∈
      closure (Ideal.span ({monomial 1 - monomial 2} : Set HardySobolevSpace) :
        Set HardySobolevSpace) := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hlim_g : Tendsto (fun r : ℝ ↦ ∑' n : ℕ, ‖((r : ℂ) ^ n - 1) * logCoeff n‖ ^ 2)
      (𝓝[<] (1 : ℝ)) (𝓝 0) := by
    have hdom := tendsto_tsum_of_dominated_convergence (𝓕 := 𝓝[<] (1 : ℝ))
      (f := fun r (n : ℕ) ↦ ‖((r : ℂ) ^ n - 1) * logCoeff n‖ ^ 2)
      (g := fun _ ↦ (0 : ℝ))
      (bound := fun n : ℕ ↦ ‖logCoeff n‖ ^ 2) ?_ ?_ ?_
    · simpa only [tsum_zero] using hdom
    · simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
        memℓp_logCoeff.summable (by norm_num)
    · intro n
      have hc : Continuous fun r : ℝ ↦ ‖((r : ℂ) ^ n - 1) * logCoeff n‖ ^ 2 := by fun_prop
      simpa only [Complex.ofReal_one, one_pow, sub_self, zero_mul, norm_zero,
        ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] using
        (hc.tendsto 1).mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r ⟨hr0, hr1⟩ n
      rw [Real.norm_of_nonneg (sq_nonneg _), norm_mul]
      have h1 : ‖(r : ℂ) ^ n - 1‖ ≤ 1 := by
        rw [← Complex.ofReal_pow, ← Complex.ofReal_one, ← Complex.ofReal_sub,
          Complex.norm_real, Real.norm_eq_abs, abs_le]
        constructor <;> nlinarith [pow_le_one₀ hr0.le hr1.le (n := n), pow_nonneg hr0.le n]
      exact pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left (norm_nonneg _) h1) 2
  have hlim_err : Tendsto (fun r : ℝ ↦ (1 - r) / (1 + r)) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
    have hc : ContinuousAt (fun r : ℝ ↦ (1 - r) / (1 + r)) 1 :=
      (continuousAt_const.sub continuousAt_id).div
        (continuousAt_const.add continuousAt_id) (by norm_num)
    simpa only [sub_self, zero_div] using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hcomb : Tendsto (fun r : ℝ ↦
      4 * (∑' n : ℕ, ‖((r : ℂ) ^ n - 1) * logCoeff n‖ ^ 2) + 4 * ((1 - r) / (1 + r)))
      (𝓝[<] (1 : ℝ)) (𝓝 0) := by
    simpa only [mul_zero, add_zero] using (hlim_g.const_mul 4).add (hlim_err.const_mul 4)
  have hev : ∀ᶠ r : ℝ in 𝓝[<] (1 : ℝ),
      r ∈ Ioo (0 : ℝ) 1 ∧
      4 * (∑' n : ℕ, ‖((r : ℂ) ^ n - 1) * logCoeff n‖ ^ 2) + 4 * ((1 - r) / (1 + r)) < ε ^ 2 :=
    Filter.Eventually.and (Ioo_mem_nhdsLT zero_lt_one)
      (hcomb.eventually (gt_mem_nhds (sq_pos_of_pos hε)))
  obtain ⟨r, ⟨hr0, hr1⟩, hsmall⟩ := hev.exists
  obtain ⟨q, hq⟩ := exists_radialQuotient hr0 hr1
  let fr : HardySobolevSpace := (monomial 1 - monomial 2) * q
  have hfr_mem : fr ∈ Ideal.span ({monomial 1 - monomial 2} : Set HardySobolevSpace) := by
    rw [Ideal.mem_span_singleton]
    exact ⟨q, rfl⟩
  refine ⟨fr, hfr_mem, ?_⟩
  have hfr0 : fr ∈ zeroSubspace := hI_le fr hfr_mem
  have hf0 : nonclosedIdealWitness ∈ zeroSubspace := by
    dsimp only [nonclosedIdealWitness]
    rw [mem_zeroSubspace_iff, ofZeroDeriv_diskFunction_zero]
  have hsub_norm :
      ‖fr - nonclosedIdealWitness‖ ^ 2 ≤
        2 * ‖fr.derivHardy - nonclosedIdealWitness.derivHardy‖ ^ 2 := by
    have h0 : (fr - nonclosedIdealWitness).toHardy.diskFunction 0 = 0 := by
      rw [toHardy_sub, TauCeti.HardySpace.diskFunction_sub _ _ (by norm_num : ‖(0 : ℂ)‖ < 1),
        mem_zeroSubspace_iff.mp hfr0, mem_zeroSubspace_iff.mp hf0, sub_self]
    have hrec : (fr - nonclosedIdealWitness).toHardy =
        PaperLib.HardySpace.volterraOp (fr.derivHardy - nonclosedIdealWitness.derivHardy) := by
      rw [(fr - nonclosedIdealWitness).toHardy_eq_const_add_volterraOp, h0, zero_smul, zero_add,
        derivHardy_sub]
    rw [norm_sq_eq, hrec, derivHardy_sub]
    have hV := PaperLib.HardySpace.norm_volterraOp_apply_le
      (fr.derivHardy - nonclosedIdealWitness.derivHardy)
    nlinarith [norm_nonneg (PaperLib.HardySpace.volterraOp
        (fr.derivHardy - nonclosedIdealWitness.derivHardy)),
      norm_nonneg (fr.derivHardy - nonclosedIdealWitness.derivHardy)]
  have hderiv_sq := radialApprox_deriv_norm_sq_le hr0 hr1 hq
  rw [dist_eq_norm, norm_sub_rev]
  have hsq_lt : ‖fr - nonclosedIdealWitness‖ ^ 2 < ε ^ 2 := by linarith
  nlinarith [norm_nonneg (fr - nonclosedIdealWitness)]

private theorem nonclosedIdealWitness_not_mem_ideal :
    nonclosedIdealWitness ∉ Ideal.span ({monomial 1 - monomial 2} : Set HardySobolevSpace) := by
  intro hf_in_I
  rw [Ideal.mem_span_singleton] at hf_in_I
  rcases hf_in_I with ⟨a, ha_eq⟩
  let M : ℝ := ‖a.toDiskAlgebra‖
  have hM_nn : 0 ≤ M := norm_nonneg _
  have hbound : ∀ x : ℝ, 0 < x → x < 1 → ‖logHardy.diskFunction (x : ℂ)‖ ≤ M := by
    intro x hx0 hx1
    have hx_ball : (x : ℂ) ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, Complex.norm_of_nonneg hx0.le]; exact hx1
    have h1 := nonclosedIdealWitness_diskFunction (x : ℂ) hx_ball
    have h2 : nonclosedIdealWitness.toHardy.diskFunction (x : ℂ) =
        ((x : ℂ) - (x : ℂ) ^ 2) * a.toHardy.diskFunction (x : ℂ) := by
      rw [ha_eq, diskFunction_mul _ _ hx_ball, toHardy_sub,
        TauCeti.HardySpace.diskFunction_sub _ _ (mem_ball_zero_iff.mp hx_ball),
        toHardy_monomial, toHardy_monomial, TauCeti.HardySpace.diskFunction_hardyBasis,
        TauCeti.HardySpace.diskFunction_hardyBasis, pow_one]
    have h1mx : (1 : ℂ) - (x : ℂ) ≠ 0 := by
      rw [sub_ne_zero]; exact fun h ↦ hx1.ne (Complex.ofReal_injective h.symm)
    have hgx : logHardy.diskFunction (x : ℂ) = (x : ℂ) * a.toHardy.diskFunction (x : ℂ) := by
      apply mul_left_cancel₀ h1mx
      rw [← h1, h2]; ring
    rw [hgx, norm_mul, Complex.norm_of_nonneg hx0.le, ← toDiskAlgebra_apply_of_mem_ball a hx_ball]
    calc x * ‖(a.toDiskAlgebra : C(closedBall (0 : ℂ) 1, ℂ)) _‖
        ≤ 1 * M := mul_le_mul hx1.le (norm_diskAlgebra_apply_le a.toDiskAlgebra _)
          (norm_nonneg _) zero_le_one
      _ = M := one_mul M
  have hnot_summ : ¬ Summable fun k : ℕ ↦ (1 : ℝ) / (k : ℝ) := Real.not_summable_one_div_natCast
  have hex_N : ∃ N : ℕ, M + 2 < ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (k : ℝ) := by
    by_contra hle
    push Not at hle
    refine hnot_summ (summable_of_sum_range_le (fun _ ↦ by positivity) (c := M + 2) fun N ↦ ?_)
    cases N with
    | zero =>
      rw [Finset.range_zero, Finset.sum_empty]
      linarith
    | succ m =>
      have hsub : ∑ k ∈ Finset.range (m + 1), (1 : ℝ) / (k : ℝ) =
          ∑ k ∈ Finset.Icc 1 m, (1 : ℝ) / (k : ℝ) := by
        rw [Finset.range_eq_Ico, ← Finset.sum_erase_add _ _ (Finset.mem_Ico.mpr ⟨le_rfl,
          Nat.succ_pos m⟩)]
        simp only [Nat.cast_zero, div_zero, add_zero]
        refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext k; simp only [Finset.mem_erase, Finset.mem_Ico, Finset.mem_Icc]; omega
      rw [hsub]
      exact hle m
  obtain ⟨N, hN⟩ := hex_N
  have hlim_part : Tendsto (fun x : ℝ ↦ ∑ k ∈ Finset.Icc 1 N, x ^ k / (k : ℝ))
      (𝓝[<] (1 : ℝ)) (𝓝 (∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (k : ℝ))) := by
    have hc : Continuous fun x : ℝ ↦ ∑ k ∈ Finset.Icc 1 N, x ^ k / (k : ℝ) := by fun_prop
    simpa only [one_pow] using (hc.tendsto 1).mono_left nhdsWithin_le_nhds
  obtain ⟨x, ⟨hx0, hx1⟩, hx_big⟩ :=
    (Filter.Eventually.and (Ioo_mem_nhdsLT zero_lt_one)
      (hlim_part.eventually (lt_mem_nhds hN))).exists
  have hgx_re : ∑ k ∈ Finset.Icc 1 N, x ^ k / (k : ℝ) ≤ (logHardy.diskFunction (x : ℂ)).re := by
    have hsum_c : Summable fun k : ℕ ↦ (logCoeff k * (x : ℂ) ^ k).re := by
      have h := (logHardy.summable_norm_fourierCoeff_mul_pow
        (by rw [Complex.norm_of_nonneg hx0.le]; exact hx1)).of_norm
      have h' := Complex.reCLM.hasSum (h.hasSum)
      exact h'.summable.congr fun k ↦ by
        simp only [Complex.reCLM_apply, ← TauCeti.hardyBasis_repr, hardyBasis_repr_logHardy]
    have hre_eq : (logHardy.diskFunction (x : ℂ)).re = ∑' k : ℕ, (logCoeff k * (x : ℂ) ^ k).re := by
      have h := (logHardy.hasSum_diskFunction (by rw [Complex.norm_of_nonneg hx0.le]; exact hx1))
      have h' := Complex.reCLM.hasSum h
      rw [← Complex.reCLM_apply, ← h'.tsum_eq]
      exact tsum_congr fun k ↦ by
        simp only [Complex.reCLM_apply, ← TauCeti.hardyBasis_repr, hardyBasis_repr_logHardy]
    rw [hre_eq]
    have hterm : ∀ k ∈ Finset.Icc 1 N,
        x ^ k / (k : ℝ) = (logCoeff k * (x : ℂ) ^ k).re := fun k hk ↦ by
      have hk0 : k ≠ 0 := by have := (Finset.mem_Icc.mp hk).1; omega
      simp only [logCoeff, hk0, ↓reduceIte, ← Complex.ofReal_pow, ← Complex.ofReal_natCast,
        ← Complex.ofReal_inv, ← Complex.ofReal_mul, Complex.ofReal_re, div_eq_inv_mul]
    rw [Finset.sum_congr rfl hterm]
    refine hsum_c.sum_le_tsum (Finset.Icc 1 N) fun k _ ↦ ?_
    by_cases hk0 : k = 0
    · simp only [logCoeff, hk0, ↓reduceIte, zero_mul, Complex.zero_re, le_refl]
    · simp only [logCoeff, hk0, ↓reduceIte, ← Complex.ofReal_pow, ← Complex.ofReal_natCast,
        ← Complex.ofReal_inv, ← Complex.ofReal_mul, Complex.ofReal_re]
      positivity
  have hnorm_ge : (logHardy.diskFunction (x : ℂ)).re ≤ ‖logHardy.diskFunction (x : ℂ)‖ :=
    Complex.re_le_norm _
  linarith [hbound x hx0 hx1]

/-- Auxiliary counterexample showing that the principal ideal
$I = (z - z^2)\mathcal{S}^2(\mathbb{D}) \subseteq \mathcal{S}_0^2(\mathbb{D})$ is not closed in
$\mathcal{S}^2(\mathbb{D})$. Its $\mathcal{S}^2$-closure contains
$f(z) = (1 - z)(-\log(1 - z)) = z - \sum_{n=2}^\infty \frac{z^n}{n(n-1)}$, while $f \notin I$. -/
private theorem exists_nonclosed_ideal_in_zeroSubspace_aux :
    ∃ I : Ideal HardySobolevSpace,
      (∀ x ∈ I, x ∈ zeroSubspace) ∧ ¬ IsClosed (I : Set HardySobolevSpace) := by
  let I : Ideal HardySobolevSpace := Ideal.span {monomial 1 - monomial 2}
  have hI_le : ∀ x ∈ I, x ∈ zeroSubspace := by
    intro x hx
    rw [Ideal.mem_span_singleton] at hx
    rcases hx with ⟨a, rfl⟩
    have hm : monomial 1 - monomial 2 ∈ zeroSubspace := by
      rw [mem_zeroSubspace_iff, toHardy_sub,
        TauCeti.HardySpace.diskFunction_sub _ _ (by norm_num : ‖(0 : ℂ)‖ < 1),
        toHardy_monomial, toHardy_monomial, TauCeti.HardySpace.diskFunction_hardyBasis,
        TauCeti.HardySpace.diskFunction_hardyBasis]
      norm_num
    rw [mul_comm]
    exact mul_mem_zeroSubspace a hm
  refine ⟨I, hI_le, fun hcl ↦ nonclosedIdealWitness_not_mem_ideal ?_⟩
  rw [← SetLike.mem_coe, ← hcl.closure_eq]
  exact nonclosedIdealWitness_mem_closure hI_le

/-- There exists an ideal $I$ of $\mathcal{S}^2(\mathbb{D})$ contained in
$\mathcal{S}_0^2(\mathbb{D})$ whose preimage in $\mathcal{S}_0^2(\mathbb{D})$ is not closed in
$\mathcal{S}_0^2(\mathbb{D})$. -/
theorem lemma1_nonclosed_ideal_counterexample :
    ∃ J : Submodule ℂ zeroSubspace,
      (∃ I : Ideal HardySobolevSpace,
        (∀ x ∈ I, x ∈ zeroSubspace) ∧
        (I : Set HardySobolevSpace) =
          ((↑) : zeroSubspace → HardySobolevSpace) '' (J : Set zeroSubspace)) ∧
      ¬ NonUnitalAlgebra.IsClosedIdeal ℂ J := by
  obtain ⟨I, hI_le, hI_not_cl⟩ := exists_nonclosed_ideal_in_zeroSubspace_aux
  let J : Submodule ℂ zeroSubspace := (I.restrictScalars ℂ).comap zeroSubspace.subtype
  have hI_eq : (I : Set HardySobolevSpace) =
      ((↑) : zeroSubspace → HardySobolevSpace) '' (J : Set zeroSubspace) := by
    ext x
    simp only [SetLike.mem_coe, Set.mem_image, J, Submodule.mem_comap, Submodule.coe_subtype]
    exact ⟨fun hx ↦ ⟨⟨x, hI_le x hx⟩, hx, rfl⟩, fun ⟨y, hy, hyx⟩ ↦ hyx ▸ hy⟩
  refine ⟨J, ⟨I, hI_le, hI_eq⟩, fun hJcl ↦ hI_not_cl ?_⟩
  rw [hI_eq]
  exact (AlgHom.isClosed_ker_ideal_iff evalZeroAlgHom continuous_evalZeroAlgHom J).mp hJcl.1

/-! ### Section 4: Korenblum Ideals and the Main Invariant Subspace Theorem -/

/-- A subspace $J$ of $\mathcal{S}^2(\mathbb{D})$ is a closed ideal of $\mathcal{S}^2(\mathbb{D})$
if and only if $J = I_{\mathcal{S}^2}(G; K)$ for some closed $K \subseteq \partial\mathbb{D}$ and
some inner function $G$ associated with $K$ (Korenblum 1972). -/
theorem korenblum_closed_ideals_hardySobolev (J : Submodule ℂ HardySobolevSpace) :
    NonUnitalAlgebra.IsClosedIdeal ℂ J ↔
      ∃ (K : Set ℂ) (G : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))),
        IsClosed K ∧ K ⊆ sphere (0 : ℂ) 1 ∧ IsAssociatedInner K G ∧
          J = korenblumSubmodule G K :=
  isClosedIdeal_iff_exists_korenblumSubmodule J

/-- A subspace $J$ of $\mathcal{S}_0^2(\mathbb{D})$ is a closed ideal of
$\mathcal{S}_0^2(\mathbb{D})$ if and only if $J = I_{\mathcal{S}_0^2}(G; K)$ for some closed
$K \subseteq \partial\mathbb{D}$ and some inner function $G$ associated with $K$. -/
theorem korenblum_closed_ideals_zeroSubspace (J : Submodule ℂ zeroSubspace) :
    NonUnitalAlgebra.IsClosedIdeal ℂ J ↔
      ∃ (K : Set ℂ) (G : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))),
        IsClosed K ∧ K ⊆ sphere (0 : ℂ) 1 ∧ IsAssociatedInner K G ∧
          J = korenblumZeroSubmodule G K :=
  isClosedIdeal_zeroSubspace_iff_exists_korenblumZeroSubmodule J

/-- For the shift plus complex Volterra operator $(Tf)(z) = z f(z) + \int_0^z f(w)\,dw$ on the
Hardy space $H^2(\mathbb{D})$ (`TauCeti.HardySpace`), the lattice of closed invariant subspaces is
\[
  \mathrm{Lat}(T) = \bigl\{\{Df : f \in I_{\mathcal{S}_0^2}(G; K)\} :
    K \subseteq \partial\mathbb{D} \text{ closed},\ G \text{ inner associated with } K\bigr\}.
\] -/
theorem lat_shiftPlusVolterra (S : Submodule ℂ TauCeti.HardySpace) :
    S ∈ ContinuousLinearMap.closedInvtSubmodules shiftPlusVolterraOp ↔
      ∃ (K : Set ℂ) (G : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))),
        IsClosed K ∧ K ⊆ sphere (0 : ℂ) 1 ∧ IsAssociatedInner K G ∧
          S = (korenblumZeroSubmodule G K).map
            (derivCLM.comp zeroSubspace.subtypeL).toLinearMap := by
  have hinter : ∀ f : TauCeti.HardySpace,
      volterraEquiv (shiftPlusVolterraOp f) = mulCoordZeroCLM (volterraEquiv f) := by
    intro f
    rw [shiftPlusVolterraOp_def]
    exact volterraEquiv_shift_add_volterra f
  rw [ContinuousLinearMap.mem_closedInvtSubmodules_iff_of_intertwine volterraEquiv hinter]
  constructor
  · rintro ⟨U, hU, rfl⟩
    have hU_ideal : NonUnitalAlgebra.IsClosedIdeal ℂ U :=
      (closedInvtSubmodules_mul_cyclic_eq_closedIdeals isCyclicElement_coordZero
        mulCoordZeroCLM mulCoordZeroCLM_apply U).mp hU
    obtain ⟨K, G, hKcl, hKsub, hG, rfl⟩ :=
      (korenblum_closed_ideals_zeroSubspace U).mp hU_ideal
    refine ⟨K, G, hKcl, hKsub, hG, ?_⟩
    rfl
  · rintro ⟨K, G, hKcl, hKsub, hG, rfl⟩
    refine ⟨korenblumZeroSubmodule G K, ?_, rfl⟩
    rw [closedInvtSubmodules_mul_cyclic_eq_closedIdeals isCyclicElement_coordZero
      mulCoordZeroCLM mulCoordZeroCLM_apply]
    exact (korenblum_closed_ideals_zeroSubspace _).mpr ⟨K, G, hKcl, hKsub, hG, rfl⟩

/-- The shift-plus-Volterra operator `shiftPlusVolterraOp` admits an explicit nontrivial proper
closed invariant subspace $S = \{Df : f \in I_{\mathcal{S}_0^2}(1; \{1\})\} \in \mathrm{Lat}(T)$
strictly between `⊥` and `⊤` (it contains $1 - 2z = D(z - z^2) \ne 0$, and excludes $1 = D(z)$
because $z$ does not vanish at $1$). -/
theorem exists_nontrivial_closedInvtSubmodule_shiftPlusVolterra :
    ∃ S : Submodule ℂ TauCeti.HardySpace,
      S ∈ ContinuousLinearMap.closedInvtSubmodules shiftPlusVolterraOp ∧
        S ≠ ⊥ ∧ S ≠ ⊤ := by
  let U : Submodule ℂ zeroSubspace :=
    korenblumZeroSubmodule (1 : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) {(1 : ℂ)}
  let S : Submodule ℂ TauCeti.HardySpace :=
    U.map (derivCLM.comp zeroSubspace.subtypeL).toLinearMap
  have hinter : ∀ f : TauCeti.HardySpace,
      volterraEquiv (shiftPlusVolterraOp f) = mulCoordZeroCLM (volterraEquiv f) := by
    intro f
    rw [shiftPlusVolterraOp_def]
    exact volterraEquiv_shift_add_volterra f
  have hU_invt : U ∈ ContinuousLinearMap.closedInvtSubmodules mulCoordZeroCLM :=
    (closedInvtSubmodules_mul_cyclic_eq_closedIdeals isCyclicElement_coordZero
      mulCoordZeroCLM mulCoordZeroCLM_apply U).mpr
      (isClosedIdeal_korenblumZeroSubmodule TauCeti.isInnerMultiplier_one _)
  have hS_invt : S ∈ ContinuousLinearMap.closedInvtSubmodules shiftPlusVolterraOp := by
    rw [ContinuousLinearMap.mem_closedInvtSubmodules_iff_of_intertwine volterraEquiv hinter]
    exact ⟨U, hU_invt, rfl⟩
  have hS_ne_bot : S ≠ ⊥ := by
    intro hbot
    apply korenblumZeroSubmodule_one_singleton_ne_bot.2.2.2.2
    rw [eq_bot_iff]
    intro f hf
    have hDf : volterraEquiv.symm f ∈ S := ⟨f, hf, rfl⟩
    rw [hbot, Submodule.mem_bot] at hDf
    have : f = 0 := by
      rw [← volterraEquiv.apply_symm_apply f, hDf, map_zero]
    rw [Submodule.mem_bot]
    exact this
  have hS_ne_top : S ≠ ⊤ := by
    intro htop
    have h1 : TauCeti.hardyBasis 0 ∈ S := by rw [htop]; trivial
    rcases h1 with ⟨f, hfU, hfD⟩
    have hf_eq : f.1 = monomial 1 := by
      have hderiv : f.1.derivHardy = TauCeti.hardyBasis 0 := hfD
      have hV : f.1.toHardy = PaperLib.HardySpace.volterraOp (TauCeti.hardyBasis 0) := by
        rw [f.1.toHardy_eq_const_add_volterraOp, mem_zeroSubspace_iff.mp f.2, zero_smul, zero_add,
          hderiv]
      apply HardySobolevSpace.ext
      rw [hV, PaperLib.HardySpace.volterraOp_hardyBasis, toHardy_monomial]
      simp only [zero_add, Nat.cast_one, inv_one, one_smul]
    have hvan := hfU.2 (1 : ℂ) (Set.mem_singleton 1) (by rw [mem_closedBall_zero_iff, norm_one])
    simp only [Submodule.coe_subtype] at hvan
    rw [hf_eq] at hvan
    have hmono1 : (monomial 1).toDiskAlgebra = diskCoord := eq_of_eqOn_ball_diskAlgebra fun z ↦ by
      rw [toDiskAlgebra_apply_of_mem_ball _ z.2, toHardy_monomial,
        TauCeti.HardySpace.diskFunction_hardyBasis, pow_one, coe_diskCoord_apply]
    rw [hmono1, coe_diskCoord_apply] at hvan
    exact one_ne_zero hvan
  exact ⟨S, hS_invt, hS_ne_bot, hS_ne_top⟩

/-! ### Section 5: Concluding Remark — Counterexample and Repaired Vanishing Theorem -/

/-- There exist a closed subset $K \subseteq \partial\mathbb{D}$ of Lebesgue arc-length measure
zero (`K = {1}`) and an inner function $G$ associated with $K$ (`G = 1`) for which the Korenblum
ideal $I_{\mathcal{S}_0^2}(G; K)$ is nonzero (it contains $z - z^2$). -/
theorem remark_zero_measure_counterexample :
    ∃ (K : Set ℂ) (G : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))),
      IsClosed K ∧ K ⊆ sphere (0 : ℂ) 1 ∧ unitCircleMeasure K = 0 ∧
        IsAssociatedInner K G ∧ korenblumZeroSubmodule G K ≠ ⊥ :=
  ⟨{(1 : ℂ)}, 1, korenblumZeroSubmodule_one_singleton_ne_bot⟩

/-- If $K \subseteq \partial\mathbb{D}$ has positive Lebesgue arc-length measure
(`Complex.unitCircleMeasure K ≠ 0`), then $I_{\mathcal{S}_0^2}(G; K) = \{0\}$ for every $G$. -/
theorem korenblumZeroIdeal_eq_bot_of_measure_pos
    (G : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) {K : Set ℂ}
    (hK_sub : K ⊆ sphere (0 : ℂ) 1) (hK_pos : unitCircleMeasure K ≠ 0) :
    korenblumZeroSubmodule G K = ⊥ := by
  rw [eq_bot_iff]
  intro f hf
  rw [Submodule.mem_bot]
  have hbot := korenblumSubmodule_eq_bot_of_measure_pos G hK_sub hK_pos
  have hf' : (f : HardySobolevSpace) ∈ (⊥ : Submodule ℂ HardySobolevSpace) := hbot ▸ hf
  exact Subtype.ext ((Submodule.mem_bot ℂ).mp hf')

end Papers.arxiv_1501_05985
