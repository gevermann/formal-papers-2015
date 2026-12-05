module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marko A. Rodriguez, Jennifer H. Watkins,
   "Quantum Walks with Gremlin", arXiv:1511.06278, https://arxiv.org/abs/1511.06278. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import CslibFrontier.Foundations.LinearAlgebra.Matrix.UnitaryGroup
public import CslibFrontier.Foundations.Quantum.Measurement
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Probability.ProbabilityMassFunction.Basic

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Gremlin Traversal Machine, Wavefunctions, and Unitary Operators

This module formalizes Section 2 ("Introduction to Quantum Walks") of Rodriguez and Watkins,
*Quantum Walks with Gremlin* (`arXiv:1511.06278`, `main.tex`,
lines 38–236).

## Main definitions

- `Papers.arxiv_1511_06278.PropertyGraph`: directed attributed multigraph
  `G = (V, E, src, tgt, prop)` (`main.tex:44`).
- `Papers.arxiv_1511_06278.Traverser`: Gremlin traverser carrying graph location `loc` ($\mu$),
  program counter `pc` ($\psi$), positive bulk `bulk` ($\beta \in \mathbb{N}^+$), and sack/spin
  `sack` ($\varsigma$) (`main.tex:46-55`).
- `Papers.arxiv_1511_06278.mergeAt`: pairwise-addition merging of co-located traversers in the
  same location equivalence class $[t] = \{t' \in T \mid \mu(t') = \mu(t)\}$ (`main.tex:154-158`).
- `Papers.arxiv_1511_06278.wavefunctionOfDistributed` and
  `Papers.arxiv_1511_06278.distributedOfWavefunction`: linear equivalence between global
  wavefunctions in `EuclideanSpace ℂ (V × D)` and distributed Gremlin vertex-spin maps `V → D → ℂ`
  (`main.tex:160-175`).
- `Papers.arxiv_1511_06278.vertexProb` and `Papers.arxiv_1511_06278.vertexMeasure`: Born
  vertex measurement probability $\sum_d \|c_{v,d}\|^2$ and resulting `PMF V`, bridged to
  `Cslib.Quantum.measure` (`main.tex:176-192`).
- `Papers.arxiv_1511_06278.vertexCoinMatrix`: block-diagonal heterogeneous vertex-dependent coin
  operator $\bigoplus_v C_v$ (`main.tex:233, 551`).
- `Papers.arxiv_1511_06278.footnoteAdjoint`: literal 2×2 adjoint formula printed in the footnote
  at `main.tex:199-207`, accompanied by a disproof showing it omits diagonal conjugation.

## Main results

- `Papers.arxiv_1511_06278.sum_vertexProb_eq_norm_sq`: total probability across vertices equals
  the squared Euclidean norm of the global wavefunction (`main.tex:186-190`).
- `Papers.arxiv_1511_06278.unitaryGroup_pow_mem`, `unitaryGroup_kronecker_mem`,
  `permMatrix_mem_unitaryGroup`, `vertexCoinMatrix_mem_unitaryGroup`, and
  `sum_vertexProb_unitary_mulVec`: algebraic group properties, Kronecker closure, permutation and
  heterogeneous-coin unitarity, and probability conservation under unitary evolution
  (`main.tex:208-235, 551`).
- `Papers.arxiv_1511_06278.footnoteAdjoint_ne_conjTranspose` and
  `Papers.arxiv_1511_06278.footnoteAdjoint_mul_self_ne_one`: formalization-note counterexample
  for the unconjugated diagonal entries in the footnote at `main.tex:199-207`.
-/

public section

namespace Papers.arxiv_1511_06278

open scoped BigOperators Matrix Kronecker

/-! ### Section 2.1: Property graphs and Gremlin traversers -/

/-- A directed attributed property multigraph `G = (V, E, src, tgt, prop)` (`main.tex:44`),
where `V` is the vertex type, `E` is the directed edge type with endpoints `src, tgt : E → V`,
and `prop` attaches optional non-relational values of type `Val` to `(V ⊕ E) × Key`. -/
@[ext]
structure PropertyGraph (V E Key Val : Type*) where
  /-- Source vertex of a directed edge. -/
  src : E → V
  /-- Target vertex of a directed edge. -/
  tgt : E → V
  /-- Property lookup function on vertices and edges keyed by `Key`. -/
  prop : (V ⊕ E) → Key → Option Val

/-- A Gremlin traverser carrying its four core projections (`main.tex:46-55`):
graph location `loc` ($\mu$), traversal program counter `pc` ($\psi$),
positive bulk `bulk` ($\beta \in \mathbb{N}^+$), and sack/spin value `sack` ($\varsigma$). -/
@[ext]
structure Traverser (V P S : Type*) where
  /-- Graph location $\mu(t)$ of the traverser. -/
  loc : V
  /-- Traversal location (program counter) $\psi(t)$ of the traverser. -/
  pc : P
  /-- Representative bulk $\beta(t) \in \mathbb{N}^+$ of the traverser. -/
  bulk : ℕ
  /-- Positivity of the bulk ($\beta(t) \ge 1$). -/
  bulk_pos : 0 < bulk
  /-- Current sack / spin value $\varsigma(t)$ of the traverser. -/
  sack : S

/-- Equivalence relation grouping traversers located at the same graph vertex (`main.tex:154`):
`t₁` and `t₂` lie in the same equivalence class `[t]` iff `t₁.loc = t₂.loc`. -/
def sameLocation {V P S : Type*} (t₁ t₂ : Traverser V P S) : Prop :=
  t₁.loc = t₂.loc

/-- `sameLocation` is an equivalence relation on traversers. -/
theorem equivalence_sameLocation {V P S : Type*} :
    Equivalence (@sameLocation V P S) :=
  ⟨fun _ ↦ rfl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

/-- Pairwise vector-addition merging of sacks over the equivalence class of all traversers in a
finite multiset `T` located at vertex `v` (`main.tex:155-158`):
$\varsigma([v]) = \sum_{t \in T,\, \mu(t) = v} \varsigma(t)$. -/
def mergeAt {V P S : Type*} [DecidableEq V] [AddCommMonoid S]
    (T : Multiset (Traverser V P S)) (v : V) : S :=
  ((T.filter fun t ↦ t.loc = v).map Traverser.sack).sum

/-- Merging an empty collection of traversers yields zero spin at every vertex. -/
@[simp]
theorem mergeAt_zero {V P S : Type*} [DecidableEq V] [AddCommMonoid S] (v : V) :
    mergeAt (0 : Multiset (Traverser V P S)) v = 0 := by
  simp [mergeAt]

/-- Merging a single traverser places its sack at its own vertex and `0` elsewhere. -/
@[simp]
theorem mergeAt_singleton {V P S : Type*} [DecidableEq V] [AddCommMonoid S]
    (t : Traverser V P S) (v : V) :
    mergeAt ({t} : Multiset (Traverser V P S)) v = if t.loc = v then t.sack else 0 := by
  by_cases h : t.loc = v <;> simp [mergeAt, Multiset.filter_singleton, h]

/-- Merging distributes additively over multiset union of traverser populations. -/
@[simp]
theorem mergeAt_add {V P S : Type*} [DecidableEq V] [AddCommMonoid S]
    (T₁ T₂ : Multiset (Traverser V P S)) (v : V) :
    mergeAt (T₁ + T₂) v = mergeAt T₁ v + mergeAt T₂ v := by
  simp [mergeAt]

/-- Summing merged vertex spins across a finite vertex set recovers the total spin of all
traversers in `T`. -/
theorem sum_mergeAt {V P S : Type*} [Fintype V] [DecidableEq V] [AddCommMonoid S]
    (T : Multiset (Traverser V P S)) :
    ∑ v : V, mergeAt T v = (T.map Traverser.sack).sum := by
  induction T using Multiset.induction_on with
  | empty => simp
  | cons t s ih =>
    rw [← Multiset.singleton_add]
    simp only [mergeAt_add, mergeAt_singleton, Finset.sum_add_distrib, ih,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Multiset.map_add,
      Multiset.map_singleton, Multiset.sum_add, Multiset.sum_singleton]

/-! ### Sections 2.2–2.3: Wavefunctions, distributed states, and Born measurement -/

/-- Convert a distributed Gremlin vertex-spin map `ψ : V → D → ℂ` into a global complex
wavefunction in `EuclideanSpace ℂ (V × D)` (`main.tex:162-175`). -/
def wavefunctionOfDistributed {V D : Type*} (ψ : V → D → ℂ) : EuclideanSpace ℂ (V × D) :=
  WithLp.toLp 2 (fun p : V × D ↦ ψ p.1 p.2)

/-- Extract the distributed Gremlin spin vector at each vertex from a global wavefunction in
`EuclideanSpace ℂ (V × D)` (`main.tex:174`). -/
def distributedOfWavefunction {V D : Type*} (ψ : EuclideanSpace ℂ (V × D)) : V → D → ℂ :=
  fun v d ↦ ψ.ofLp (v, d)

/-- Coordinate evaluation of `wavefunctionOfDistributed`. -/
@[simp]
theorem wavefunctionOfDistributed_apply {V D : Type*} (ψ : V → D → ℂ) (v : V) (d : D) :
    (wavefunctionOfDistributed ψ).ofLp (v, d) = ψ v d := by
  rfl

/-- Coordinate evaluation of `distributedOfWavefunction`. -/
@[simp]
theorem distributedOfWavefunction_apply {V D : Type*} (ψ : EuclideanSpace ℂ (V × D))
    (v : V) (d : D) :
    distributedOfWavefunction ψ v d = ψ.ofLp (v, d) := by
  rfl

/-- Converting distributed → global → distributed is the identity. -/
@[simp]
theorem distributedOfWavefunction_wavefunctionOfDistributed {V D : Type*} (ψ : V → D → ℂ) :
    distributedOfWavefunction (wavefunctionOfDistributed ψ) = ψ := by
  rfl

/-- Converting global → distributed → global is the identity. -/
@[simp]
theorem wavefunctionOfDistributed_distributedOfWavefunction {V D : Type*}
    (ψ : EuclideanSpace ℂ (V × D)) :
    wavefunctionOfDistributed (distributedOfWavefunction ψ) = ψ := by
  ext ⟨v, d⟩
  rfl

/-- Born probability of observing the classical traverser at vertex `v`, defined as the squared
Euclidean modulus $\langle \varsigma(v) \mid \varsigma(v) \rangle = \sum_d |c_{v,d}|^2$
(`main.tex:176-189`). -/
noncomputable def vertexProb {V D : Type*} [Fintype D] (ψ : V → D → ℂ) (v : V) : ℝ :=
  ∑ d : D, ‖ψ v d‖ ^ 2

/-- Sum formula for `vertexProb`. -/
theorem vertexProb_eq_sum {V D : Type*} [Fintype D] (ψ : V → D → ℂ) (v : V) :
    vertexProb ψ v = ∑ d : D, ‖ψ v d‖ ^ 2 := by
  rfl

/-- Vertex measurement probabilities are nonnegative. -/
theorem vertexProb_nonneg {V D : Type*} [Fintype D] (ψ : V → D → ℂ) (v : V) :
    0 ≤ vertexProb ψ v :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- The vertex probability equals the inner product $\langle \varsigma(v) \mid \varsigma(v) \rangle$
(`main.tex:178-184`). -/
theorem vertexProb_eq_re_dotProduct_star {V D : Type*} [Fintype D] (ψ : V → D → ℂ) (v : V) :
    vertexProb ψ v = ((star (ψ v)) ⬝ᵥ ψ v).re := by
  simp only [vertexProb, dotProduct, Pi.star_apply, Complex.star_def, Complex.re_sum]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

/-- Total Born probability across all vertices equals the squared norm of the global wavefunction
(`main.tex:186-190`). -/
theorem sum_vertexProb_eq_norm_sq {V D : Type*} [Fintype V] [Fintype D] (ψ : V → D → ℂ) :
    ∑ v : V, vertexProb ψ v = ‖wavefunctionOfDistributed ψ‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [vertexProb]
  exact (Fintype.sum_prod_type (fun p : V × D ↦ ‖ψ p.1 p.2‖ ^ 2)).symm

/-- For a unit-norm global wavefunction, the vertex Born probabilities sum to `1`
(`main.tex:186-190`). -/
theorem sum_vertexProb_eq_one {V D : Type*} [Fintype V] [Fintype D] {ψ : V → D → ℂ}
    (hψ : ‖wavefunctionOfDistributed ψ‖ = 1) :
    ∑ v : V, vertexProb ψ v = 1 := by
  rw [sum_vertexProb_eq_norm_sq, hψ, one_pow]

/-- The vertex Born probability equals `Cslib.Quantum.measureProb` on the fiber `{v} × D`. -/
theorem vertexProb_eq_measureProb {V D : Type*} [Fintype D]
    (ψ : V → D → ℂ) (v : V) :
    vertexProb ψ v =
      Cslib.Quantum.measureProb (wavefunctionOfDistributed ψ)
        (({v} : Finset V) ×ˢ (Finset.univ : Finset D)) := by
  simp [vertexProb, Cslib.Quantum.measureProb]

/-- Vertex-location `PMF V` obtained by marginalizing `Cslib.Quantum.measure` over the spin
register (`main.tex:176-192`). -/
noncomputable def vertexMeasure {V D : Type*} [Fintype V] [Fintype D]
    (ψ : V → D → ℂ) (hψ : ‖wavefunctionOfDistributed ψ‖ = 1) : PMF V :=
  (Cslib.Quantum.measure (wavefunctionOfDistributed ψ) hψ).map Prod.fst

/-- Evaluating `vertexMeasure` at a vertex `v` yields `ENNReal.ofReal (vertexProb ψ v)`. -/
theorem vertexMeasure_apply {V D : Type*} [Fintype V] [Fintype D]
    (ψ : V → D → ℂ) (hψ : ‖wavefunctionOfDistributed ψ‖ = 1) (v : V) :
    vertexMeasure ψ hψ v = ENNReal.ofReal (vertexProb ψ v) := by
  classical
  simp only [vertexMeasure, PMF.map_apply, Cslib.Quantum.measure_apply, vertexProb]
  rw [tsum_fintype, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single v]
  · simp only [↓reduceIte, wavefunctionOfDistributed_apply]
    exact (ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ sq_nonneg _).symm
  · intro u _ huv
    simp [Ne.symm huv]
  · intro hv
    exact absurd (Finset.mem_univ v) hv

/-! ### Section 2.4: Unitary operators, Kronecker closure, permutations, and heterogeneous coins -/

/-- Any power `U ^ n` of a unitary matrix is unitary (`main.tex:235`). -/
theorem unitaryGroup_pow_mem {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ) (n : ℕ) :
    U ^ n ∈ Matrix.unitaryGroup ι ℂ :=
  Submonoid.pow_mem _ hU n

/-- The Kronecker (tensor) product of two unitary matrices is unitary (`main.tex:208`). -/
theorem unitaryGroup_kronecker_mem {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]
    {A : Matrix ι ι ℂ} {B : Matrix κ κ ℂ}
    (hA : A ∈ Matrix.unitaryGroup ι ℂ) (hB : B ∈ Matrix.unitaryGroup κ ℂ) :
    A ⊗ₖ B ∈ Matrix.unitaryGroup (ι × κ) ℂ :=
  Matrix.kronecker_mem_unitary hA hB

/-- Every permutation matrix over `ℂ` is unitary (`main.tex:228-235`). -/
theorem permMatrix_mem_unitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σ : Equiv.Perm ι) :
    σ.permMatrix ℂ ∈ Matrix.unitaryGroup ι ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  change (σ.permMatrix ℂ)ᴴ * σ.permMatrix ℂ = 1
  rw [Matrix.conjTranspose_permMatrix, ← Matrix.permMatrix_mul, mul_inv_cancel,
    Matrix.permMatrix_one]

/-- Unitary matrix multiplication preserves the Euclidean norm of a state (`main.tex:210`). -/
theorem norm_toLp_mulVec_of_unitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ) (ψ : EuclideanSpace ℂ ι) :
    ‖WithLp.toLp 2 (U *ᵥ ψ.ofLp)‖ = ‖ψ‖ := by
  have hnorm := (Matrix.mem_unitaryGroup_iff_forall_norm_toEuclideanCLM U).mp hU ψ
  have hclm :
      Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) U ψ = WithLp.toLp 2 (U *ᵥ ψ.ofLp) := by
    rw [← WithLp.toLp_ofLp 2 ψ, Matrix.toEuclideanCLM_toLp]
  rw [hclm] at hnorm
  exact hnorm

/-- Unitary evolution preserves total Born probability across all vertices (`main.tex:188, 210`). -/
theorem sum_vertexProb_unitary_mulVec {V D : Type*} [Fintype V] [Fintype D]
    [DecidableEq V] [DecidableEq D]
    {U : Matrix (V × D) (V × D) ℂ} (hU : U ∈ Matrix.unitaryGroup (V × D) ℂ)
    (ψ : V → D → ℂ) :
    ∑ v : V, vertexProb (fun v d ↦ (U *ᵥ (wavefunctionOfDistributed ψ).ofLp) (v, d)) v =
      ∑ v : V, vertexProb ψ v := by
  rw [sum_vertexProb_eq_norm_sq, sum_vertexProb_eq_norm_sq]
  have hnorm := norm_toLp_mulVec_of_unitary hU (wavefunctionOfDistributed ψ)
  have hEq : wavefunctionOfDistributed
      (fun v d ↦ (U *ᵥ (wavefunctionOfDistributed ψ).ofLp) (v, d)) =
      WithLp.toLp 2 (U *ᵥ (wavefunctionOfDistributed ψ).ofLp) := by
    ext ⟨v, d⟩
    rfl
  rw [hEq, hnorm]

/-- Iterating a unitary evolution `n` times and then its adjoint `(star U)` `n` times
reconstructs the exact initial state (`main.tex:208, 419`). -/
theorem unitary_reversible_pow {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ) (n : ℕ) (x : ι → ℂ) :
    (star U) ^ n *ᵥ (U ^ n *ᵥ x) = x := by
  rw [Matrix.mulVec_mulVec]
  have hstar : star U * U = 1 := (Matrix.mem_unitaryGroup_iff').mp hU
  have hpow : (star U) ^ n * U ^ n = 1 := by
    induction n with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, pow_succ', Matrix.mul_assoc, ← Matrix.mul_assoc (star U), hstar,
        Matrix.one_mul, ih]
  rw [hpow, Matrix.one_mulVec]

/-- Block-diagonal heterogeneous coin operator assigning a separate coin matrix `C v` to each
vertex `v` (`main.tex:551`). When `C v = C₀` is constant, this equals `1 ⊗ₖ C₀` (`main.tex:233`). -/
def vertexCoinMatrix {V D : Type*} [DecidableEq V] (C : V → Matrix D D ℂ) :
    Matrix (V × D) (V × D) ℂ :=
  Matrix.of fun p q ↦ if p.1 = q.1 then C p.1 p.2 q.2 else 0

/-- Entry formula for `vertexCoinMatrix`. -/
@[simp]
theorem vertexCoinMatrix_apply {V D : Type*} [DecidableEq V] (C : V → Matrix D D ℂ)
    (v w : V) (d e : D) :
    vertexCoinMatrix C (v, d) (w, e) = if v = w then C v d e else 0 := by
  rfl

/-- For a uniform vertex-independent coin `C₀`, `vertexCoinMatrix (fun _ ↦ C₀)` equals the
Kronecker product `(1 : Matrix V V ℂ) ⊗ₖ C₀` (`main.tex:233`). -/
theorem vertexCoinMatrix_const_eq_one_kronecker {V D : Type*} [DecidableEq V]
    (C₀ : Matrix D D ℂ) :
    vertexCoinMatrix (fun _ : V ↦ C₀) = (1 : Matrix V V ℂ) ⊗ₖ C₀ := by
  ext ⟨v, d⟩ ⟨w, e⟩
  by_cases h : v = w <;> simp [Matrix.kroneckerMap_apply, h]

/-- Conjugate transpose of a heterogeneous vertex-coin matrix acts coin-wise at each vertex. -/
theorem conjTranspose_vertexCoinMatrix {V D : Type*} [DecidableEq V] (C : V → Matrix D D ℂ) :
    (vertexCoinMatrix C)ᴴ = vertexCoinMatrix (fun v ↦ (C v)ᴴ) := by
  ext ⟨v, d⟩ ⟨w, e⟩
  by_cases h : v = w <;> simp [Matrix.conjTranspose_apply, h, eq_comm]

/-- Multiplying two heterogeneous vertex-coin matrices multiplies coins independently at each
vertex. -/
theorem vertexCoinMatrix_mul {V D : Type*} [Fintype V] [Fintype D] [DecidableEq V]
    (C₁ C₂ : V → Matrix D D ℂ) :
    vertexCoinMatrix C₁ * vertexCoinMatrix C₂ = vertexCoinMatrix (fun v ↦ C₁ v * C₂ v) := by
  ext ⟨v, d⟩ ⟨w, e⟩
  simp only [Matrix.mul_apply, vertexCoinMatrix_apply, Fintype.sum_prod_type]
  by_cases h : v = w
  · subst h
    simp only [↓reduceIte, mul_ite, mul_zero, ite_mul, zero_mul]
    rw [Finset.sum_eq_single v]
    · simp
    · intro u _ huv
      simp [huv.symm]
    · intro hv
      exact absurd (Finset.mem_univ v) hv
  · simp only [h, ↓reduceIte]
    refine Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hvu : v = u
    · subst hvu
      simp [h]
    · simp [hvu]

/-- A heterogeneous vertex-coin operator is unitary whenever every vertex coin `C v` is unitary
(`main.tex:551`). -/
theorem vertexCoinMatrix_mem_unitaryGroup {V D : Type*} [Fintype V] [Fintype D]
    [DecidableEq V] [DecidableEq D]
    {C : V → Matrix D D ℂ} (hC : ∀ v, C v ∈ Matrix.unitaryGroup D ℂ) :
    vertexCoinMatrix C ∈ Matrix.unitaryGroup (V × D) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  change (vertexCoinMatrix C)ᴴ * vertexCoinMatrix C = 1
  rw [conjTranspose_vertexCoinMatrix, vertexCoinMatrix_mul]
  ext ⟨v, d⟩ ⟨w, e⟩
  have hv : (C v)ᴴ * C v = 1 := (Matrix.mem_unitaryGroup_iff').mp (hC v)
  by_cases hvw : v = w
  · subst hvw
    simp [hv, Matrix.one_apply]
  · simp [hvw]

/-- Action of `vertexCoinMatrix C` on a vector applies `C v` independently to each vertex's spin. -/
theorem vertexCoinMatrix_mulVec {V D : Type*} [Fintype V] [Fintype D] [DecidableEq V]
    (C : V → Matrix D D ℂ) (ψ : V × D → ℂ) (v : V) (d : D) :
    (vertexCoinMatrix C *ᵥ ψ) (v, d) = (C v *ᵥ fun e ↦ ψ (v, e)) d := by
  simp only [Matrix.mulVec, dotProduct, vertexCoinMatrix_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single v]
  · simp
  · intro u _ huv
    simp [huv.symm]
  · intro hv
    exact absurd (Finset.mem_univ v) hv

/-! ### Formalization Note 1: Footnote conjugate-transpose formula (`main.tex:199-207`) -/

/-- The literal 2×2 adjoint formula printed in the footnote at `main.tex:199-207`, which
transposes and conjugates the off-diagonal entries while leaving the diagonal entries
unconjugated. -/
def footnoteAdjoint (A : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ if i = j then A i j else star (A j i)

/-- Disproof witness (`main.tex:199-207`): the footnote adjoint formula disagrees with the true
conjugate transpose `Matrix.conjTranspose` on the unitary scalar matrix `i • I₂`. -/
theorem footnoteAdjoint_ne_conjTranspose :
    footnoteAdjoint (Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ)) ≠
      (Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ))ᴴ := by
  intro h
  have h00 := congr_fun (congr_fun h 0) 0
  simp only [footnoteAdjoint, Matrix.of_apply, ↓reduceIte, Matrix.smul_apply, Matrix.one_apply_eq,
    smul_eq_mul, mul_one, Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_I] at h00
  have him := congr_arg Complex.im h00
  norm_num at him

/-- Under the literal footnote adjoint formula (`main.tex:199-207`), the unitary matrix `i • I₂`
fails `A† A = I` (producing `-I₂` instead), whereas `i • I₂ ∈ Matrix.unitaryGroup (Fin 2) ℂ`
under the true conjugate transpose. -/
theorem footnoteAdjoint_mul_self_ne_one :
    Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ) ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧
    footnoteAdjoint (Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ)) *
      (Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ)) ≠ 1 := by
  constructor
  · rw [Matrix.mem_unitaryGroup_iff']
    change (Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ))ᴴ *
      (Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ)) = 1
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, smul_smul, Complex.star_def, Complex.conj_I, neg_mul, Complex.I_mul_I,
      neg_neg, one_smul]
  · intro h
    have h00 := congr_fun (congr_fun h 0) 0
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp only [Matrix.mul_apply, footnoteAdjoint, Matrix.of_apply, Matrix.smul_apply,
      Matrix.one_apply, Fin.sum_univ_two, ↓reduceIte, smul_eq_mul, mul_one,
      Fin.zero_ne_one, h10, Complex.I_mul_I] at h00
    have hre := congr_arg Complex.re h00
    norm_num at hre

/-- Concrete non-vacuity witness for `PropertyGraph` and `Traverser`: a nontrivial 2-vertex
property graph with a `"left"`-labeled edge and two co-located traversers whose spins merge
by vector addition. -/
theorem machine_nonvacuity_witness :
    ∃ (G : PropertyGraph (Fin 2) (Fin 1) String String)
      (t₁ t₂ : Traverser (Fin 2) (Fin 1) (Fin 2 → ℂ)),
      G.src 0 = 1 ∧ G.tgt 0 = 0 ∧ G.prop (Sum.inr 0) "label" = some "left" ∧
      sameLocation t₁ t₂ ∧
      mergeAt ({t₁, t₂} : Multiset (Traverser (Fin 2) (Fin 1) (Fin 2 → ℂ))) 0 =
        fun i ↦ t₁.sack i + t₂.sack i := by
  refine ⟨⟨fun _ ↦ 1, fun _ ↦ 0, fun e k ↦
      if e = Sum.inr 0 ∧ k = "label" then some "left" else none⟩,
    ⟨0, 0, 1, Nat.one_pos, ![1, 0]⟩,
    ⟨0, 0, 1, Nat.one_pos, ![0, 1]⟩,
    rfl, rfl, rfl, rfl, ?_⟩
  ext i
  rw [Multiset.insert_eq_cons, ← Multiset.singleton_add, mergeAt_add, mergeAt_singleton,
    mergeAt_singleton]
  simp

end Papers.arxiv_1511_06278
