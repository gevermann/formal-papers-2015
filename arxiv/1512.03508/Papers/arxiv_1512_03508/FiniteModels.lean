module

public import PaperLib.Statistics.Estimation.EstimatorDuality.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import TauCeti.Probability.Kernel.PMF

/-!
# Finite Statistical Models and Range–Orthogonal Duality (`arXiv:1512.03508v1`, Section 6)

Formalization of Section 6 ("Final remarks", lines 496–533) of Siamak Noorbaloochi and Glen
Meeden, *Unbiasedness and Bayes Estimation* (`arXiv:1512.03508v1`, CC0 1.0), built on
`PaperLib.Statistics.Estimation.EstimatorDuality.Basic`: general and closed-range range–orthogonal
duality, finite stochastic transition and posterior matrices (`P` and `Π`), linear equation
systems, matrix–vector operator actions, weighted adjointness `D_π * P = Πᵀ * D_m`, rank
equality, complementary range–kernel decompositions, subspace dimensions, and a $2 \times 3$
witness.

## Main declarations

- Range–orthogonal duality: `mem_topologicalClosure_range_unbiasedOp_iff`,
  `mem_range_unbiasedOp_iff_of_isClosed`, `mem_range_unbiasedOp_iff_forall_inner_of_isClosed`,
  `mem_topologicalClosure_range_bayesOp_iff`, `mem_range_bayesOp_iff_of_isClosed`,
  `mem_range_bayesOp_iff_forall_inner_of_isClosed`.
- Matrices and posterior kernel: `transitionMatrix`, `transitionMatrix_def`,
  `transitionMatrix_apply`, `transitionMatrix_nonneg`, `transitionMatrix_rowSum_eq_one`,
  `posteriorMatrix`, `posteriorMatrix_def`, `posteriorMatrix_apply`, `posteriorMatrix_nonneg`,
  `marginalModelMeasure_real_singleton`, `posteriorMatrix_rowSum_eq_one`,
  `posteriorMatrix_eq_posterior_kernel`,
  `diagonal_mul_transitionMatrix_eq_transpose_posteriorMatrix_mul_diagonal`.
- Finite `L²` spaces and systems: `eq_of_ae_eq_of_pos`, `finiteDimensional_lp_of_finite`,
  `finite_lp_finiteDimensional_param`, `finite_lp_finiteDimensional_data`, `lpEquivFun`,
  `lpEquivFun_apply`, `lpEquivFun_symm_apply`, `finrank_lp_eq_card`,
  `coeFn_unbiasedOp_eq_mulVec`, `coeFn_bayesOp_eq_mulVec`,
  `unbiasedOp_eq_iff_sum_sub_mul_eq_zero`, `bayesOp_eq_iff_sum_sub_mul_eq_zero`.
- Rank equality, subspace dimensions, and witness:
  `rank_transitionMatrix_eq_rank_posteriorMatrix`, `finrank_range_unbiasedOp_eq_rank`,
  `finrank_range_bayesOp_eq_rank`, `finrank_range_unbiasedOp_eq_finrank_range_bayesOp`,
  `isCompl_range_unbiasedOp_ker_bayesOp_finite`, `isCompl_range_bayesOp_ker_unbiasedOp_finite`,
  `finrank_range_unbiasedOp_add_finrank_ker_bayesOp`,
  `finrank_range_bayesOp_add_finrank_ker_unbiasedOp`, `finrank_ker_bayesOp_eq_card_sub_rank`,
  `finrank_ker_unbiasedOp_eq_card_sub_rank`, `exists_rectangular_finite_model_witness`.

## Source correspondence

From `main.tex` (`arXiv:1512.03508v1`, Section 6, lines 496–533):
- Lines 498–502 (range–orthogonal duality): `mem_topologicalClosure_range_unbiasedOp_iff`,
  `mem_range_unbiasedOp_iff_of_isClosed`, `mem_range_unbiasedOp_iff_forall_inner_of_isClosed`,
  `mem_topologicalClosure_range_bayesOp_iff`, `mem_range_bayesOp_iff_of_isClosed`,
  `mem_range_bayesOp_iff_forall_inner_of_isClosed`.
- Lines 504–518 (Equations `(6)` and `(7)`): `unbiasedOp_eq_iff_sum_sub_mul_eq_zero`,
  `bayesOp_eq_iff_sum_sub_mul_eq_zero`.
- Lines 519–528 (matrices $P$ and $\Pi$): `transitionMatrix`, `transitionMatrix_rowSum_eq_one`,
  `posteriorMatrix`, `posteriorMatrix_rowSum_eq_one`, `posteriorMatrix_eq_posterior_kernel`,
  `coeFn_unbiasedOp_eq_mulVec`, `coeFn_bayesOp_eq_mulVec`.
- Lines 529–532 (adjointness, ranks, and subspace dimensions):
  `diagonal_mul_transitionMatrix_eq_transpose_posteriorMatrix_mul_diagonal`,
  `rank_transitionMatrix_eq_rank_posteriorMatrix`, `finrank_range_unbiasedOp_eq_rank`,
  `finrank_range_bayesOp_eq_rank`, `finrank_range_unbiasedOp_eq_finrank_range_bayesOp`,
  `isCompl_range_unbiasedOp_ker_bayesOp_finite`, `isCompl_range_bayesOp_ker_unbiasedOp_finite`,
  `finrank_range_unbiasedOp_add_finrank_ker_bayesOp`,
  `finrank_range_bayesOp_add_finrank_ker_unbiasedOp`, `finrank_ker_bayesOp_eq_card_sub_rank`,
  `finrank_ker_unbiasedOp_eq_card_sub_rank`, `exists_rectangular_finite_model_witness`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory PaperLib.ProbabilityTheory Set Filter Matrix
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace Matrix

namespace Papers.arxiv_1512_03508

/-! ### General and closed-range range–orthogonal characterizations -/

section RangeOrthogonal

variable {X Θ : Type*} [MeasurableSpace X] [MeasurableSpace Θ]

/-- A parameter function `γ` lies in the closure of `(unbiasedOp π P).range` iff it is
orthogonal to `(bayesOp π P).ker`. -/
theorem mem_topologicalClosure_range_unbiasedOp_iff (π : Measure Θ) [IsProbabilityMeasure π]
    (P : Kernel Θ X) [IsMarkovKernel P] (γ : Lp ℝ 2 π) :
    γ ∈ (unbiasedOp π P).range.topologicalClosure ↔ γ ∈ (bayesOp π P).kerᗮ :=
  (topologicalClosure_range_unbiasedOp_eq_orthogonal_ker π P) ▸ Iff.rfl

/-- Closed-range specialization: when `(unbiasedOp π P).range` is closed, `γ` admits an
unbiased estimator iff `γ ∈ (bayesOp π P).kerᗮ`. -/
theorem mem_range_unbiasedOp_iff_of_isClosed {π : Measure Θ} {P : Kernel Θ X}
    [IsProbabilityMeasure π] [IsMarkovKernel P]
    (hclosed : IsClosed ((unbiasedOp π P).range : Set (Lp ℝ 2 π))) (γ : Lp ℝ 2 π) :
    γ ∈ (unbiasedOp π P).range ↔ γ ∈ (bayesOp π P).kerᗮ :=
  hclosed.submodule_topologicalClosure_eq ▸ mem_topologicalClosure_range_unbiasedOp_iff π P γ

/-- Inner-product form of `mem_range_unbiasedOp_iff_of_isClosed`: when `(unbiasedOp π P).range` is
closed, `γ` admits an unbiased estimator iff `⟪γ, α⟫_ℝ = 0` for every `α ∈ (bayesOp π P).ker`. -/
theorem mem_range_unbiasedOp_iff_forall_inner_of_isClosed {π : Measure Θ} {P : Kernel Θ X}
    [IsProbabilityMeasure π] [IsMarkovKernel P]
    (hclosed : IsClosed ((unbiasedOp π P).range : Set (Lp ℝ 2 π))) (γ : Lp ℝ 2 π) :
    γ ∈ (unbiasedOp π P).range ↔ ∀ α ∈ (bayesOp π P).ker, ⟪γ, α⟫_ℝ = 0 :=
  (mem_range_unbiasedOp_iff_of_isClosed hclosed γ).trans (Submodule.mem_orthogonal' _ _)

/-- An estimator `δ` lies in the closure of `(bayesOp π P).range` iff it is orthogonal to
`(unbiasedOp π P).ker`. -/
theorem mem_topologicalClosure_range_bayesOp_iff (π : Measure Θ) [IsProbabilityMeasure π]
    (P : Kernel Θ X) [IsMarkovKernel P] (δ : Lp ℝ 2 (marginalModelMeasure π P)) :
    δ ∈ (bayesOp π P).range.topologicalClosure ↔ δ ∈ (unbiasedOp π P).kerᗮ :=
  (topologicalClosure_range_bayesOp_eq_orthogonal_ker π P) ▸ Iff.rfl

/-- Closed-range specialization: when `(bayesOp π P).range` is closed, `δ` is a Bayes estimator
of some `γ ∈ Lp ℝ 2 π` iff `δ ∈ (unbiasedOp π P).kerᗮ`. -/
theorem mem_range_bayesOp_iff_of_isClosed {π : Measure Θ} {P : Kernel Θ X}
    [IsProbabilityMeasure π] [IsMarkovKernel P]
    (hclosed : IsClosed ((bayesOp π P).range : Set (Lp ℝ 2 (marginalModelMeasure π P))))
    (δ : Lp ℝ 2 (marginalModelMeasure π P)) :
    δ ∈ (bayesOp π P).range ↔ δ ∈ (unbiasedOp π P).kerᗮ :=
  hclosed.submodule_topologicalClosure_eq ▸ mem_topologicalClosure_range_bayesOp_iff π P δ

/-- Inner-product form of `mem_range_bayesOp_iff_of_isClosed`: when `(bayesOp π P).range` is
closed, `δ` is a Bayes estimator iff `⟪δ, δ₀⟫_ℝ = 0` for every `δ₀ ∈ (unbiasedOp π P).ker`. -/
theorem mem_range_bayesOp_iff_forall_inner_of_isClosed {π : Measure Θ} {P : Kernel Θ X}
    [IsProbabilityMeasure π] [IsMarkovKernel P]
    (hclosed : IsClosed ((bayesOp π P).range : Set (Lp ℝ 2 (marginalModelMeasure π P))))
    (δ : Lp ℝ 2 (marginalModelMeasure π P)) :
    δ ∈ (bayesOp π P).range ↔ ∀ δ₀ ∈ (unbiasedOp π P).ker, ⟪δ, δ₀⟫_ℝ = 0 :=
  (mem_range_bayesOp_iff_of_isClosed hclosed δ).trans (Submodule.mem_orthogonal' _ _)

end RangeOrthogonal

/-! ### Finite-space transition and posterior matrices -/

section Matrices

variable {Θ X : Type*} [MeasurableSpace Θ] [MeasurableSpace X]

/-- Stochastic transition matrix `P = (p_θ(x))` with rows indexed by parameters `θ : Θ` and
columns by observations `x : X`. -/
noncomputable def transitionMatrix (P : Kernel Θ X) : Matrix Θ X ℝ :=
  fun θ x ↦ (P θ).real {x}

/-- Definitional unfolding of `transitionMatrix`. -/
@[grind =] theorem transitionMatrix_def (P : Kernel Θ X) :
    transitionMatrix P = fun θ x ↦ (P θ).real {x} := rfl

/-- Entrywise evaluation of `transitionMatrix P`. -/
@[simp, grind =] theorem transitionMatrix_apply (P : Kernel Θ X) (θ : Θ) (x : X) :
    transitionMatrix P θ x = (P θ).real {x} := rfl

/-- Every entry of `transitionMatrix P` is nonnegative. -/
theorem transitionMatrix_nonneg (P : Kernel Θ X) (θ : Θ) (x : X) :
    0 ≤ transitionMatrix P θ x := measureReal_nonneg

/-- On a finite sample space with measurable singletons, every row of `transitionMatrix P` for a
Markov kernel sums to `1`. -/
theorem transitionMatrix_rowSum_eq_one [Fintype X] [MeasurableSingletonClass X]
    (P : Kernel Θ X) [IsMarkovKernel P] (θ : Θ) : ∑ x, transitionMatrix P θ x = 1 := by
  simp only [transitionMatrix_apply, sum_measureReal_singleton, Finset.coe_univ, probReal_univ]

/-- Posterior matrix `Π = (π(θ | x))` with rows indexed by observations `x : X` and columns by
parameters `θ : Θ`, totalized to `0` at marginal-null observations. -/
noncomputable def posteriorMatrix (π : Measure Θ) (P : Kernel Θ X) : Matrix X Θ ℝ :=
  fun x θ ↦ π.real {θ} * (P θ).real {x} / (marginalModelMeasure π P).real {x}

/-- Definitional unfolding of `posteriorMatrix`. -/
@[grind =] theorem posteriorMatrix_def (π : Measure Θ) (P : Kernel Θ X) :
    posteriorMatrix π P =
      fun x θ ↦ π.real {θ} * (P θ).real {x} / (marginalModelMeasure π P).real {x} := rfl

/-- Entrywise evaluation of `posteriorMatrix π P`. -/
@[simp, grind =] theorem posteriorMatrix_apply (π : Measure Θ) (P : Kernel Θ X) (x : X) (θ : Θ) :
    posteriorMatrix π P x θ = π.real {θ} * (P θ).real {x} / (marginalModelMeasure π P).real {x} :=
  rfl

/-- Every entry of `posteriorMatrix π P` is nonnegative. -/
theorem posteriorMatrix_nonneg (π : Measure Θ) (P : Kernel Θ X) (x : X) (θ : Θ) :
    0 ≤ posteriorMatrix π P x θ :=
  div_nonneg (mul_nonneg measureReal_nonneg measureReal_nonneg) measureReal_nonneg

/-- Marginal singleton mass `(marginalModelMeasure π P).real {x}` as a finite sum over `Θ`. -/
theorem marginalModelMeasure_real_singleton [Fintype Θ] [MeasurableSingletonClass Θ]
    [MeasurableSingletonClass X] (π : Measure Θ) [IsProbabilityMeasure π] (P : Kernel Θ X)
    [IsMarkovKernel P] (x : X) :
    (marginalModelMeasure π P).real {x} = ∑ θ, π.real {θ} * transitionMatrix P θ x := by
  rw [measureReal_def, marginalModelMeasure_def,
    Measure.bind_apply (measurableSet_singleton x) P.aemeasurable, lintegral_fintype,
    ENNReal.toReal_sum (fun θ _ ↦ ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))]
  refine Finset.sum_congr rfl fun θ _ ↦ ?_
  rw [ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def, transitionMatrix_apply, mul_comm]

/-- Each row of `posteriorMatrix π P` at `x` with `0 < (marginalModelMeasure π P).real {x}` sums
to `1`. -/
theorem posteriorMatrix_rowSum_eq_one [Fintype Θ] [MeasurableSingletonClass Θ]
    [MeasurableSingletonClass X] (π : Measure Θ) [IsProbabilityMeasure π] (P : Kernel Θ X)
    [IsMarkovKernel P] {x : X} (hx : 0 < (marginalModelMeasure π P).real {x}) :
    ∑ θ, posteriorMatrix π P x θ = 1 := by
  simp_rw [posteriorMatrix_apply, ← Finset.sum_div, ← transitionMatrix_apply,
    ← marginalModelMeasure_real_singleton]
  exact div_self hx.ne'

/-- At any observation `x` with `0 < (marginalModelMeasure π P).real {x}`, `posteriorMatrix π P x θ`
equals the singleton mass `((P†π) x).real {θ}` of the disintegrated posterior kernel. -/
theorem posteriorMatrix_eq_posterior_kernel [Countable Θ] [MeasurableSingletonClass Θ] [Nonempty Θ]
    [MeasurableSingletonClass X] (π : Measure Θ) [IsProbabilityMeasure π] (P : Kernel Θ X)
    [IsMarkovKernel P] {x : X} (hx : 0 < (marginalModelMeasure π P).real {x}) (θ : Θ) :
    posteriorMatrix π P x θ = ((P†π) x).real {θ} := by
  have hcomp := congrArg (fun μ : Measure (X × Θ) ↦ μ ({x} ×ˢ {θ}))
    (compProd_posterior_eq_map_swap (κ := P) (μ := π))
  rw [Measure.compProd_apply_prod (measurableSet_singleton x) (measurableSet_singleton θ),
    Measure.map_apply measurable_swap
      ((measurableSet_singleton x).prod (measurableSet_singleton θ)),
    Set.preimage_swap_prod,
    Measure.compProd_apply_prod (measurableSet_singleton θ) (measurableSet_singleton x),
    lintegral_singleton, lintegral_singleton, ← marginalModelMeasure_def] at hcomp
  have hreal := congrArg ENNReal.toReal hcomp
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def,
    ← measureReal_def, ← measureReal_def] at hreal
  rw [posteriorMatrix_apply, div_eq_iff hx.ne']; linarith

/-- Matrix-form weighted inner-product adjoint identity `D_π * P = Πᵀ * D_m`. -/
theorem diagonal_mul_transitionMatrix_eq_transpose_posteriorMatrix_mul_diagonal
    [Fintype Θ] [Fintype X] [DecidableEq Θ] [DecidableEq X] [MeasurableSingletonClass Θ]
    [MeasurableSingletonClass X] (π : Measure Θ) [IsProbabilityMeasure π] (P : Kernel Θ X)
    [IsMarkovKernel P] :
    Matrix.diagonal (fun θ ↦ π.real {θ}) * transitionMatrix P =
      (posteriorMatrix π P)ᵀ * Matrix.diagonal (fun x ↦ (marginalModelMeasure π P).real {x}) := by
  ext θ x
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.transpose_apply, transitionMatrix_apply,
    posteriorMatrix_apply]
  by_cases hx : (marginalModelMeasure π P).real {x} = 0
  · have hsum : ∑ θ', π.real {θ'} * (P θ').real {x} = 0 := by
      simpa [← transitionMatrix_apply, ← marginalModelMeasure_real_singleton] using hx
    have hzero : π.real {θ} * (P θ).real {x} = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun θ' _ ↦
        mul_nonneg measureReal_nonneg measureReal_nonneg).mp hsum θ (Finset.mem_univ θ)
    rw [hzero, hx, mul_zero]
  · rw [div_mul_cancel₀ _ hx]

end Matrices

/-! ### Finite-dimensional `L²` spaces, linear equations (6)–(7), and matrix actions -/

section FiniteLpActions

/-- On any measurable space, `f =ᵐ[μ] g` implies pointwise equality at any point whose
singleton has positive outer `μ`-measure. -/
theorem eq_of_ae_eq_of_pos {α : Type*} [MeasurableSpace α]
    {μ : Measure α} (hμ : ∀ a, 0 < μ.real {a}) {f g : α → ℝ} (h : f =ᵐ[μ] g) (a : α) :
    f a = g a := by
  by_contra hne
  have hs : μ {a} = 0 := measure_mono_null (Set.singleton_subset_iff.mpr hne) (ae_iff.mp h)
  have hpos := hμ a
  rw [measureReal_def, hs, ENNReal.toReal_zero] at hpos
  exact lt_irrefl 0 hpos

private lemma ae_eq_iff_forall_eq_of_pos {α : Type*} [MeasurableSpace α]
    {μ : Measure α} (hμ : ∀ a, 0 < μ.real {a}) {f g : α → ℝ} :
    f =ᵐ[μ] g ↔ ∀ a, f a = g a :=
  ⟨fun h a ↦ eq_of_ae_eq_of_pos hμ h a, fun h ↦ ae_of_all _ h⟩

/-- `Lp ℝ 2 μ` is finite-dimensional whenever the underlying measurable space is finite with
measurable singletons and `μ` is a finite measure. -/
theorem finiteDimensional_lp_of_finite {α : Type*} [MeasurableSpace α] [Finite α]
    [MeasurableSingletonClass α] (μ : Measure α) [IsFiniteMeasure μ] :
    FiniteDimensional ℝ (Lp ℝ 2 μ) := by
  let φ : (α → ℝ) →ₗ[ℝ] Lp ℝ 2 μ :=
    { toFun := fun u ↦ (MemLp.of_discrete (μ := μ) (p := 2) (f := u)).toLp u
      map_add' := fun _ _ ↦ (MemLp.toLp_add MemLp.of_discrete MemLp.of_discrete).symm
      map_smul' := fun c _ ↦ (MemLp.toLp_const_smul c MemLp.of_discrete).symm }
  exact Module.Finite.of_surjective φ fun f ↦ ⟨(f : α → ℝ), Lp.toLp_coeFn f (Lp.memLp f)⟩

/-- `Lp ℝ 2 π` is finite-dimensional when `Θ` is finite with measurable singletons. -/
theorem finite_lp_finiteDimensional_param {Θ : Type*} [MeasurableSpace Θ] [Finite Θ]
    [MeasurableSingletonClass Θ] (π : Measure Θ) [IsProbabilityMeasure π] :
    FiniteDimensional ℝ (Lp ℝ 2 π) :=
  finiteDimensional_lp_of_finite π

/-- `Lp ℝ 2 (marginalModelMeasure π P)` is finite-dimensional when `X` is finite with measurable
singletons. -/
theorem finite_lp_finiteDimensional_data {Θ X : Type*} [MeasurableSpace Θ] [MeasurableSpace X]
    [Finite X] [MeasurableSingletonClass X] (π : Measure Θ) [IsProbabilityMeasure π]
    (P : Kernel Θ X) [IsMarkovKernel P] :
    FiniteDimensional ℝ (Lp ℝ 2 (marginalModelMeasure π P)) :=
  finiteDimensional_lp_of_finite (marginalModelMeasure π P)

/-- Linear equivalence `Lp ℝ 2 μ ≃ₗ[ℝ] (α → ℝ)` when `α` is finite with measurable singletons
and every singleton has positive `μ`-measure. -/
noncomputable def lpEquivFun {α : Type*} [MeasurableSpace α] [Finite α]
    [MeasurableSingletonClass α] (μ : Measure α) [IsFiniteMeasure μ]
    (hμ : ∀ a, 0 < μ.real {a}) : Lp ℝ 2 μ ≃ₗ[ℝ] (α → ℝ) where
  toFun f := (f : α → ℝ)
  map_add' f g := funext fun a ↦ eq_of_ae_eq_of_pos hμ (Lp.coeFn_add f g) a
  map_smul' c f := funext fun a ↦ eq_of_ae_eq_of_pos hμ (Lp.coeFn_smul c f) a
  invFun u := (MemLp.of_discrete (μ := μ) (p := 2) (f := u)).toLp u
  left_inv f := Lp.toLp_coeFn f _
  right_inv u := funext fun a ↦
    eq_of_ae_eq_of_pos hμ (MemLp.of_discrete (μ := μ) (p := 2) (f := u)).coeFn_toLp a

/-- Evaluation of `lpEquivFun μ hμ f` is the function representative `(f : α → ℝ)`. -/
@[simp, grind =] theorem lpEquivFun_apply {α : Type*} [MeasurableSpace α] [Finite α]
    [MeasurableSingletonClass α] (μ : Measure α) [IsFiniteMeasure μ]
    (hμ : ∀ a, 0 < μ.real {a}) (f : Lp ℝ 2 μ) :
    lpEquivFun μ hμ f = (f : α → ℝ) := rfl

/-- Evaluation of `(lpEquivFun μ hμ).symm u` at `a` equals `u a`. -/
@[simp, grind =] theorem lpEquivFun_symm_apply {α : Type*} [MeasurableSpace α] [Finite α]
    [MeasurableSingletonClass α] (μ : Measure α) [IsFiniteMeasure μ]
    (hμ : ∀ a, 0 < μ.real {a}) (u : α → ℝ) (a : α) :
    ((lpEquivFun μ hμ).symm u : α → ℝ) a = u a :=
  eq_of_ae_eq_of_pos hμ (MemLp.of_discrete (μ := μ) (p := 2) (f := u)).coeFn_toLp a

/-- Under full support on a finite space, `Module.finrank ℝ (Lp ℝ 2 μ) = Fintype.card α`. -/
theorem finrank_lp_eq_card {α : Type*} [MeasurableSpace α] [Fintype α]
    [MeasurableSingletonClass α] (μ : Measure α) [IsFiniteMeasure μ]
    (hμ : ∀ a, 0 < μ.real {a}) : Module.finrank ℝ (Lp ℝ 2 μ) = Fintype.card α :=
  (lpEquivFun μ hμ).finrank_eq.trans (Module.finrank_fintype_fun_eq_card ℝ)

section ActionsAndSystems

variable {Θ X : Type*} [MeasurableSpace Θ] [MeasurableSpace X]

/-- Matrix–vector action of `unbiasedOp π P`: assuming `∀ θ, 0 < π.real {θ}`,
`(unbiasedOp π P δ : Θ → ℝ) θ = (transitionMatrix P *ᵥ (δ : X → ℝ)) θ`. -/
theorem coeFn_unbiasedOp_eq_mulVec [Fintype X]
    [MeasurableSingletonClass X] (π : Measure Θ) [IsProbabilityMeasure π] (P : Kernel Θ X)
    [IsMarkovKernel P] (hπ : ∀ θ, 0 < π.real {θ})
    (δ : Lp ℝ 2 (marginalModelMeasure π P)) (θ : Θ) :
    (unbiasedOp π P δ : Θ → ℝ) θ = (transitionMatrix P *ᵥ (δ : X → ℝ)) θ := by
  have hae := eq_of_ae_eq_of_pos hπ (coeFn_unbiasedOp_ae_eq_integral π P δ) θ
  rw [hae, integral_fintype Integrable.of_finite]
  simp only [Matrix.mulVec, dotProduct, transitionMatrix_apply, smul_eq_mul]

/-- Matrix–vector action of `bayesOp π P`: assuming `∀ x, 0 < (marginalModelMeasure π P).real {x}`,
`(bayesOp π P γ : X → ℝ) x = (posteriorMatrix π P *ᵥ (γ : Θ → ℝ)) x`. -/
theorem coeFn_bayesOp_eq_mulVec [Fintype Θ] [MeasurableSingletonClass Θ]
    [MeasurableSingletonClass X] (π : Measure Θ) [IsProbabilityMeasure π] (P : Kernel Θ X)
    [IsMarkovKernel P] (hm : ∀ x, 0 < (marginalModelMeasure π P).real {x})
    (γ : Lp ℝ 2 π) (x : X) :
    (bayesOp π P γ : X → ℝ) x = (posteriorMatrix π P *ᵥ (γ : Θ → ℝ)) x := by
  have : Nonempty Θ := nonempty_of_isProbabilityMeasure π
  have hae := eq_of_ae_eq_of_pos hm (coeFn_bayesOp_ae_eq_integral_posterior π P γ) x
  rw [hae, integral_fintype Integrable.of_finite]
  simp only [Matrix.mulVec, dotProduct, smul_eq_mul]
  refine Finset.sum_congr rfl fun θ _ ↦ ?_
  rw [posteriorMatrix_eq_posterior_kernel π P (hm x) θ]

/-- Linear system characterization of unbiasedness on finite spaces: assuming `∀ θ, 0 < π.real {θ}`,
`unbiasedOp π P δ = γ` iff `∑ x, ((δ : X → ℝ) x - (γ : Θ → ℝ) θ) * transitionMatrix P θ x = 0`
for all `θ`. -/
theorem unbiasedOp_eq_iff_sum_sub_mul_eq_zero [Fintype X]
    [MeasurableSingletonClass X] (π : Measure Θ) [IsProbabilityMeasure π] (P : Kernel Θ X)
    [IsMarkovKernel P] (hπ : ∀ θ, 0 < π.real {θ})
    (δ : Lp ℝ 2 (marginalModelMeasure π P)) (γ : Lp ℝ 2 π) :
    unbiasedOp π P δ = γ ↔
      ∀ θ, ∑ x, ((δ : X → ℝ) x - (γ : Θ → ℝ) θ) * transitionMatrix P θ x = 0 := by
  rw [Lp.ext_iff, ae_eq_iff_forall_eq_of_pos hπ]
  refine forall_congr' fun θ ↦ ?_
  have hsum : ∑ x, ((δ : X → ℝ) x - (γ : Θ → ℝ) θ) * transitionMatrix P θ x =
      (unbiasedOp π P δ : Θ → ℝ) θ - (γ : Θ → ℝ) θ := by
    simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum,
      transitionMatrix_rowSum_eq_one P θ, mul_one,
      coeFn_unbiasedOp_eq_mulVec π P hπ δ θ, Matrix.mulVec, dotProduct, mul_comm]
  rw [hsum, sub_eq_zero]

/-- Linear system characterization of Bayes estimators on finite spaces: assuming
`∀ x, 0 < (marginalModelMeasure π P).real {x}`, `bayesOp π P γ = δ` iff
`∑ θ, ((δ : X → ℝ) x - (γ : Θ → ℝ) θ) * posteriorMatrix π P x θ = 0` for all `x`. -/
theorem bayesOp_eq_iff_sum_sub_mul_eq_zero [Fintype Θ] [MeasurableSingletonClass Θ]
    [MeasurableSingletonClass X] (π : Measure Θ) [IsProbabilityMeasure π] (P : Kernel Θ X)
    [IsMarkovKernel P] (hm : ∀ x, 0 < (marginalModelMeasure π P).real {x})
    (γ : Lp ℝ 2 π) (δ : Lp ℝ 2 (marginalModelMeasure π P)) :
    bayesOp π P γ = δ ↔
      ∀ x, ∑ θ, ((δ : X → ℝ) x - (γ : Θ → ℝ) θ) * posteriorMatrix π P x θ = 0 := by
  rw [Lp.ext_iff, ae_eq_iff_forall_eq_of_pos hm]
  refine forall_congr' fun x ↦ ?_
  have hsum : ∑ θ, ((δ : X → ℝ) x - (γ : Θ → ℝ) θ) * posteriorMatrix π P x θ =
      (δ : X → ℝ) x - (bayesOp π P γ : X → ℝ) x := by
    simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum,
      posteriorMatrix_rowSum_eq_one π P (hm x), mul_one,
      coeFn_bayesOp_eq_mulVec π P hm γ x, Matrix.mulVec, dotProduct, mul_comm]
  rw [hsum, sub_eq_zero, eq_comm]

end ActionsAndSystems

end FiniteLpActions

/-! ### Rank equality, orthogonal complements, and subspace dimensions -/

section RankAndDimensions

variable {Θ X : Type*} [MeasurableSpace Θ] [MeasurableSpace X]

/-- Under full support on finite spaces, `transitionMatrix P` and `posteriorMatrix π P` have
equal rank. -/
theorem rank_transitionMatrix_eq_rank_posteriorMatrix [Fintype Θ] [Fintype X]
    [MeasurableSingletonClass Θ] [MeasurableSingletonClass X] (π : Measure Θ)
    [IsProbabilityMeasure π] (P : Kernel Θ X) [IsMarkovKernel P] (hπ : ∀ θ, 0 < π.real {θ})
    (hm : ∀ x, 0 < (marginalModelMeasure π P).real {x}) :
    (transitionMatrix P).rank = (posteriorMatrix π P).rank := by
  classical
  let dπ : Matrix Θ Θ ℝ := Matrix.diagonal fun θ ↦ π.real {θ}
  let dm : Matrix X X ℝ := Matrix.diagonal fun x ↦ (marginalModelMeasure π P).real {x}
  have hdπ : dπ.det ≠ 0 := by
    rw [Matrix.det_diagonal]; exact Finset.prod_ne_zero_iff.mpr fun θ _ ↦ (hπ θ).ne'
  have hdm : dm.det ≠ 0 := by
    rw [Matrix.det_diagonal]; exact Finset.prod_ne_zero_iff.mpr fun x _ ↦ (hm x).ne'
  rw [← Matrix.rank_mul_eq_right_of_det_ne_zero dπ _ hdπ,
    diagonal_mul_transitionMatrix_eq_transpose_posteriorMatrix_mul_diagonal,
    Matrix.rank_mul_eq_left_of_det_ne_zero dm _ hdm, Matrix.rank_transpose]

/-- Under full support on finite spaces, `Module.finrank ℝ (unbiasedOp π P).range` equals
`(transitionMatrix P).rank`. -/
theorem finrank_range_unbiasedOp_eq_rank [Finite Θ] [Fintype X] [MeasurableSingletonClass Θ]
    [MeasurableSingletonClass X] (π : Measure Θ) [IsProbabilityMeasure π] (P : Kernel Θ X)
    [IsMarkovKernel P] (hπ : ∀ θ, 0 < π.real {θ})
    (hm : ∀ x, 0 < (marginalModelMeasure π P).real {x}) :
    Module.finrank ℝ (unbiasedOp π P).range = (transitionMatrix P).rank := by
  let eΘ := lpEquivFun π hπ
  let eX := lpEquivFun (marginalModelMeasure π P) hm
  have hconj : eΘ.toLinearMap.comp (unbiasedOp π P).toLinearMap =
      (transitionMatrix P).mulVecLin.comp eX.toLinearMap :=
    LinearMap.ext fun δ ↦ funext fun θ ↦ coeFn_unbiasedOp_eq_mulVec π P hπ δ θ
  have hrange : (unbiasedOp π P).range.map eΘ.toLinearMap =
      LinearMap.range (transitionMatrix P).mulVecLin := by
    rw [← LinearMap.range_comp, hconj, LinearMap.range_comp, LinearEquiv.range, Submodule.map_top]
  rw [← eΘ.finrank_map_eq (unbiasedOp π P).range, hrange, Matrix.rank]

/-- Under full support on finite spaces, `Module.finrank ℝ (bayesOp π P).range` equals
`(posteriorMatrix π P).rank`. -/
theorem finrank_range_bayesOp_eq_rank [Fintype Θ] [Finite X] [MeasurableSingletonClass Θ]
    [MeasurableSingletonClass X] (π : Measure Θ) [IsProbabilityMeasure π] (P : Kernel Θ X)
    [IsMarkovKernel P] (hπ : ∀ θ, 0 < π.real {θ})
    (hm : ∀ x, 0 < (marginalModelMeasure π P).real {x}) :
    Module.finrank ℝ (bayesOp π P).range = (posteriorMatrix π P).rank := by
  let eΘ := lpEquivFun π hπ
  let eX := lpEquivFun (marginalModelMeasure π P) hm
  have hconj : eX.toLinearMap.comp (bayesOp π P).toLinearMap =
      (posteriorMatrix π P).mulVecLin.comp eΘ.toLinearMap :=
    LinearMap.ext fun γ ↦ funext fun x ↦ coeFn_bayesOp_eq_mulVec π P hm γ x
  have hrange : (bayesOp π P).range.map eX.toLinearMap =
      LinearMap.range (posteriorMatrix π P).mulVecLin := by
    rw [← LinearMap.range_comp, hconj, LinearMap.range_comp, LinearEquiv.range, Submodule.map_top]
  rw [← eX.finrank_map_eq (bayesOp π P).range, hrange, Matrix.rank]

/-- Under full support on finite spaces, `(unbiasedOp π P).range` and `(bayesOp π P).range` have
equal dimension. -/
theorem finrank_range_unbiasedOp_eq_finrank_range_bayesOp [Finite Θ] [Finite X]
    [MeasurableSingletonClass Θ] [MeasurableSingletonClass X] (π : Measure Θ)
    [IsProbabilityMeasure π] (P : Kernel Θ X) [IsMarkovKernel P] (hπ : ∀ θ, 0 < π.real {θ})
    (hm : ∀ x, 0 < (marginalModelMeasure π P).real {x}) :
    Module.finrank ℝ (unbiasedOp π P).range = Module.finrank ℝ (bayesOp π P).range := by
  have : Fintype Θ := Fintype.ofFinite Θ
  have : Fintype X := Fintype.ofFinite X
  rw [finrank_range_unbiasedOp_eq_rank π P hπ hm, finrank_range_bayesOp_eq_rank π P hπ hm,
    rank_transitionMatrix_eq_rank_posteriorMatrix π P hπ hm]

/-- On finite parameter spaces, `(unbiasedOp π P).range` and `(bayesOp π P).ker` are
complementary orthogonal subspaces of `Lp ℝ 2 π`. -/
theorem isCompl_range_unbiasedOp_ker_bayesOp_finite [Finite Θ] [MeasurableSingletonClass Θ]
    (π : Measure Θ) [IsProbabilityMeasure π] (P : Kernel Θ X) [IsMarkovKernel P] :
    IsCompl (unbiasedOp π P).range (bayesOp π P).ker := by
  have : FiniteDimensional ℝ (Lp ℝ 2 π) := finite_lp_finiteDimensional_param π
  have : CompleteSpace (unbiasedOp π P).range :=
    (isClosed_range_unbiasedOp_of_finiteDimensional π P).completeSpace_coe
  simpa only [orthogonal_range_unbiasedOp] using (unbiasedOp π P).range.isCompl_orthogonal

/-- On finite sample spaces, `(bayesOp π P).range` and `(unbiasedOp π P).ker` are
complementary orthogonal subspaces of `Lp ℝ 2 (marginalModelMeasure π P)`. -/
theorem isCompl_range_bayesOp_ker_unbiasedOp_finite [Finite X] [MeasurableSingletonClass X]
    (π : Measure Θ) [IsProbabilityMeasure π] (P : Kernel Θ X) [IsMarkovKernel P] :
    IsCompl (bayesOp π P).range (unbiasedOp π P).ker := by
  have : FiniteDimensional ℝ (Lp ℝ 2 (marginalModelMeasure π P)) :=
    finite_lp_finiteDimensional_data π P
  have : CompleteSpace (bayesOp π P).range :=
    (isClosed_range_bayesOp_of_finiteDimensional π P).completeSpace_coe
  simpa only [orthogonal_range_bayesOp] using (bayesOp π P).range.isCompl_orthogonal

/-- Rank–nullity on the parameter space: under full support,
`finrank (unbiasedOp π P).range + finrank (bayesOp π P).ker = Fintype.card Θ`. -/
theorem finrank_range_unbiasedOp_add_finrank_ker_bayesOp [Fintype Θ] [MeasurableSingletonClass Θ]
    (π : Measure Θ) [IsProbabilityMeasure π] (P : Kernel Θ X) [IsMarkovKernel P]
    (hπ : ∀ θ, 0 < π.real {θ}) :
    Module.finrank ℝ (unbiasedOp π P).range + Module.finrank ℝ (bayesOp π P).ker =
      Fintype.card Θ := by
  have : FiniteDimensional ℝ (Lp ℝ 2 π) := finite_lp_finiteDimensional_param π
  rw [← orthogonal_range_unbiasedOp, Submodule.finrank_add_finrank_orthogonal,
    finrank_lp_eq_card π hπ]

/-- Rank–nullity on the sample space: under full support,
`finrank (bayesOp π P).range + finrank (unbiasedOp π P).ker = Fintype.card X`. -/
theorem finrank_range_bayesOp_add_finrank_ker_unbiasedOp [Fintype X] [MeasurableSingletonClass X]
    (π : Measure Θ) [IsProbabilityMeasure π] (P : Kernel Θ X) [IsMarkovKernel P]
    (hm : ∀ x, 0 < (marginalModelMeasure π P).real {x}) :
    Module.finrank ℝ (bayesOp π P).range + Module.finrank ℝ (unbiasedOp π P).ker =
      Fintype.card X := by
  have : FiniteDimensional ℝ (Lp ℝ 2 (marginalModelMeasure π P)) :=
    finite_lp_finiteDimensional_data π P
  rw [← orthogonal_range_bayesOp, Submodule.finrank_add_finrank_orthogonal,
    finrank_lp_eq_card (marginalModelMeasure π P) hm]

/-- Dimension of `(bayesOp π P).ker` in terms of `Fintype.card Θ` and matrix rank. -/
theorem finrank_ker_bayesOp_eq_card_sub_rank [Fintype Θ] [Fintype X] [MeasurableSingletonClass Θ]
    [MeasurableSingletonClass X] (π : Measure Θ) [IsProbabilityMeasure π] (P : Kernel Θ X)
    [IsMarkovKernel P] (hπ : ∀ θ, 0 < π.real {θ})
    (hm : ∀ x, 0 < (marginalModelMeasure π P).real {x}) :
    Module.finrank ℝ (bayesOp π P).ker = Fintype.card Θ - (transitionMatrix P).rank := by
  have hsum := finrank_range_unbiasedOp_add_finrank_ker_bayesOp π P hπ
  rw [finrank_range_unbiasedOp_eq_rank π P hπ hm] at hsum; omega

/-- Dimension of `(unbiasedOp π P).ker` in terms of `Fintype.card X` and matrix rank. -/
theorem finrank_ker_unbiasedOp_eq_card_sub_rank [Finite Θ] [Fintype X] [MeasurableSingletonClass Θ]
    [MeasurableSingletonClass X] (π : Measure Θ) [IsProbabilityMeasure π] (P : Kernel Θ X)
    [IsMarkovKernel P] (hπ : ∀ θ, 0 < π.real {θ})
    (hm : ∀ x, 0 < (marginalModelMeasure π P).real {x}) :
    Module.finrank ℝ (unbiasedOp π P).ker = Fintype.card X - (transitionMatrix P).rank := by
  have : Fintype Θ := Fintype.ofFinite Θ
  have hsum := finrank_range_bayesOp_add_finrank_ker_unbiasedOp π P hm
  rw [finrank_range_bayesOp_eq_rank π P hπ hm,
    ← rank_transitionMatrix_eq_rank_posteriorMatrix π P hπ hm] at hsum
  omega

end RankAndDimensions

/-! ### Non-square rectangular witness ($K = 2$, $N = 3$) -/

section Witness

private noncomputable def rectPriorPMF : PMF (Fin 2) :=
  PMF.ofFintype (fun _ : Fin 2 ↦ ((1 / 2 : ℝ≥0) : ℝ≥0∞)) (by
    rw [Fin.sum_univ_two]; exact_mod_cast (by ext; norm_num : (1 / 2 + 1 / 2 : ℝ≥0) = 1))

private noncomputable def rectKernelPMF : Fin 2 → PMF (Fin 3)
  | 0 => PMF.ofFintype ![((1 / 2 : ℝ≥0) : ℝ≥0∞), ((1 / 3 : ℝ≥0) : ℝ≥0∞), ((1 / 6 : ℝ≥0) : ℝ≥0∞)]
    (by simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        exact_mod_cast (by ext; norm_num : (1 / 2 + 1 / 3 + 1 / 6 : ℝ≥0) = 1))
  | 1 => PMF.ofFintype ![((1 / 4 : ℝ≥0) : ℝ≥0∞), ((1 / 4 : ℝ≥0) : ℝ≥0∞), ((1 / 2 : ℝ≥0) : ℝ≥0∞)]
    (by simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        exact_mod_cast (by ext; norm_num : (1 / 4 + 1 / 4 + 1 / 2 : ℝ≥0) = 1))

/-- Concrete non-square finite model witness with $K = 2$ (`Fin 2`), $N = 3$ (`Fin 3`),
uniform prior, and asymmetric transition rows `(1/2, 1/3, 1/6)` and `(1/4, 1/4, 1/2)`, giving
`rank P = rank Π = 2`, `finrank (range U) = finrank (range B_π) = 2`, `finrank (ker U) = 1`,
and `finrank (ker B_π) = 0`. -/
theorem exists_rectangular_finite_model_witness :
    ∃ (π : Measure (Fin 2)) (_ : IsProbabilityMeasure π)
      (P : Kernel (Fin 2) (Fin 3)) (_ : IsMarkovKernel P),
      (∀ θ, 0 < π.real {θ}) ∧
      (∀ x, 0 < (marginalModelMeasure π P).real {x}) ∧
      (transitionMatrix P).rank = 2 ∧
      (posteriorMatrix π P).rank = 2 ∧
      Module.finrank ℝ (unbiasedOp π P).range = 2 ∧
      Module.finrank ℝ (bayesOp π P).range = 2 ∧
      Module.finrank ℝ (unbiasedOp π P).ker = 1 ∧
      Module.finrank ℝ (bayesOp π P).ker = 0 := by
  let π : Measure (Fin 2) := rectPriorPMF.toMeasure
  let P : Kernel (Fin 2) (Fin 3) := Kernel.ofPMF rectKernelPMF
  have hπ_val (θ : Fin 2) : π.real {θ} = 1 / 2 := by
    rw [measureReal_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton θ)]
    simp [rectPriorPMF, PMF.ofFintype_apply]
  have hπ_pos (θ : Fin 2) : 0 < π.real {θ} := by rw [hπ_val θ]; norm_num
  have hP_val (θ : Fin 2) (x : Fin 3) : transitionMatrix P θ x =
      if θ = 0 then (![1 / 2, 1 / 3, 1 / 6] : Fin 3 → ℝ) x
      else (![1 / 4, 1 / 4, 1 / 2] : Fin 3 → ℝ) x := by
    rw [transitionMatrix_apply, measureReal_def]
    fin_cases θ <;> fin_cases x <;>
      simp [P, Kernel.ofPMF_apply_singleton, rectKernelPMF, PMF.ofFintype_apply]
  have hm_pos (x : Fin 3) : 0 < (marginalModelMeasure π P).real {x} := by
    rw [marginalModelMeasure_real_singleton, Fin.sum_univ_two, hπ_val 0, hπ_val 1, hP_val 0 x,
      hP_val 1 x]
    fin_cases x <;> norm_num
  let colSub : Fin 2 → Fin 3 := Fin.castLE (by omega)
  let M : Matrix (Fin 2) (Fin 2) ℝ := (transitionMatrix P).submatrix id colSub
  have hM_det : M.det ≠ 0 := by
    rw [Matrix.det_fin_two]
    simp only [M, Matrix.submatrix_apply, id_eq, show colSub 0 = 0 from rfl,
      show colSub 1 = 1 from rfl]
    rw [hP_val 0 0, hP_val 0 1, hP_val 1 0, hP_val 1 1]; norm_num
  have hrank_P : (transitionMatrix P).rank = 2 := by
    refine le_antisymm ((transitionMatrix P).rank_le_card_height.trans_eq (Fintype.card_fin 2)) ?_
    calc 2 = Fintype.card (Fin 2) := (Fintype.card_fin 2).symm
      _ = M.rank := (Matrix.rank_of_det_ne_zero hM_det).symm
      _ ≤ (transitionMatrix P).rank := Matrix.rank_submatrix_le _ id colSub
  have hrank_Pi : (posteriorMatrix π P).rank = 2 :=
    (rank_transitionMatrix_eq_rank_posteriorMatrix π P hπ_pos hm_pos).symm.trans hrank_P
  refine ⟨π, inferInstance, P, inferInstance, hπ_pos, hm_pos, hrank_P, hrank_Pi,
    (finrank_range_unbiasedOp_eq_rank π P hπ_pos hm_pos).trans hrank_P,
    (finrank_range_bayesOp_eq_rank π P hπ_pos hm_pos).trans hrank_Pi, ?_, ?_⟩
  · rw [finrank_ker_unbiasedOp_eq_card_sub_rank π P hπ_pos hm_pos, Fintype.card_fin, hrank_P]
  · rw [finrank_ker_bayesOp_eq_card_sub_rank π P hπ_pos hm_pos, Fintype.card_fin, hrank_P]

end Witness

end Papers.arxiv_1512_03508
